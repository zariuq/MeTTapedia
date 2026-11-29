import Mettapedia.OSLF.MeTTaIL.BinderReading

/-!
# The core of a row reads the signature only

The core reduction of a rule or equation (`CoreReduction.reduceRule`) reads the row and the language's name, sorts and
constructor declarations. It does not read the language's other rows. So:
- a language with other rows reduces every row as the language does (`reduceRewrite_withRows`,
  `reduceEquation_withRows`);
- the core of a language reduces each row on its own (`reduce_withRows`).

A core's constructor declarations are their own core (`canonicalGrammar_canonicalGrammar`), and its rows declare their
binding, so they are their own cores. Hence the core of a core is itself (`reduce_reduce`).
-/

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.CoreReduction

open Syntax
open Mettapedia.GSLT.LanguageDef.SchemaSortInference (inferRuleTypeContext inferEquationTypeContext)

/-- A language with the given equations and rewrites in place of its own. -/
def withRows (language : LanguageDef) (equations : List Equation) (rewrites : List RewriteRule) : LanguageDef :=
  { language with «equations» := equations, «rewrites» := rewrites }

variable (language : LanguageDef) (equations : List Equation) (rewrites : List RewriteRule)

@[simp] theorem paramsOf_withRows : paramsOf (withRows language equations rewrites) = paramsOf language := rfl

@[simp] theorem bareLabels_withRows : bareLabels (withRows language equations rewrites) = bareLabels language := rfl

/-! ## Metavariables in abstraction slots -/

/-- Finding the metavariables filling slots reads the grammar only (`BinderReading.slotDepths_congr`). -/
@[simp] theorem slotDepths_withRows (depth : Nat) (pattern : Pattern) :
    slotDepths (withRows language equations rewrites) depth pattern = slotDepths language depth pattern :=
  BinderReading.slotDepths_congr (first := withRows language equations rewrites) (second := language) rfl pattern depth

/-- Eta-expansion reads the grammar only (`BinderReading.etaLong_congr`). -/
@[simp] theorem etaLong_withRows (expanded : List (String × Nat)) (depth : Nat) (pattern : Pattern) :
    etaLong (withRows language equations rewrites) expanded depth pattern = etaLong language expanded depth pattern :=
  BinderReading.etaLong_congr (first := withRows language equations rewrites) (second := language) rfl expanded pattern
    depth

/-! ## The sort inference -/

section Sorts

open Mettapedia.GSLT.LanguageDef.EquationSortInference (constructorRule? collectionSort? rootSorts occurrences
  argumentOccurrences elementOccurrences occurrenceAt? candidates RelationArgument Occurrence)
open Mettapedia.GSLT.LanguageDef.SchemaSortInference

@[simp] theorem constructorRule?_withRows :
    constructorRule? (withRows language equations rewrites) = constructorRule? language := rfl

@[simp] theorem collectionSort?_withRows :
    collectionSort? (withRows language equations rewrites) = collectionSort? language := rfl

@[simp] theorem rootSorts_withRows (context : List (String × TypeExpr)) : ∀ pattern : Pattern,
    rootSorts (withRows language equations rewrites) context pattern = rootSorts language context pattern
  | .apply _ _ | .fvar _ | .bvar _ | .lambda _ _ | .multiLambda _ _ _ | .subst _ _ => rfl
  | .collection kind elements rest => by
      cases rest with
      | some _ => rfl
      | none =>
          cases elements with
          | nil => rfl
          | cons element _ =>
              simp only [rootSorts, rootSorts_withRows context element]
              rfl

mutual
  @[simp] theorem occurrences_withRows : ∀ (bound : List TypeExpr) (expected : TypeExpr) (pattern : Pattern),
      occurrences (withRows language equations rewrites) bound expected pattern =
        occurrences language bound expected pattern
    | _, _, .bvar _ | _, _, .fvar _ | _, _, .subst _ _ => rfl
    | bound, _, .apply label arguments => by
        simp only [occurrences, constructorRule?_withRows]
        split
        · exact argumentOccurrences_withRows bound arguments _
        · rfl
    | bound, expected, .lambda _ body => by
        simp only [occurrences]
        split
        · exact occurrences_withRows _ _ body
        · rfl
    | bound, expected, .multiLambda _ _ body => by
        simp only [occurrences]
        split
        · exact occurrences_withRows _ _ body
        · rfl
    | bound, expected, .collection kind elements rest => by
        simp only [occurrences, collectionSort?_withRows]
        split
        · rw [elementOccurrences_withRows bound _ elements]
        · rfl

  @[simp] theorem argumentOccurrences_withRows : ∀ (bound : List TypeExpr) (arguments : List Pattern)
      (parameters : List TermParam),
      argumentOccurrences (withRows language equations rewrites) bound arguments parameters =
        argumentOccurrences language bound arguments parameters
    | _, [], _ | _, _ :: _, [] => rfl
    | bound, argument :: arguments, parameter :: parameters => by
        simp only [argumentOccurrences, argumentOccurrences_withRows bound arguments parameters]
        split
        · rw [occurrences_withRows bound _ argument]
        · rfl

  @[simp] theorem elementOccurrences_withRows : ∀ (bound : List TypeExpr) (element : TypeExpr)
      (elements : List Pattern),
      elementOccurrences (withRows language equations rewrites) bound element elements =
        elementOccurrences language bound element elements
    | _, _, [] => rfl
    | bound, element, first :: others => by
        simp only [elementOccurrences, occurrences_withRows bound element first,
          elementOccurrences_withRows bound element others]
end

@[simp] theorem occurrenceAt?_withRows : ∀ (path : List Nat) (bound : List TypeExpr) (expected : TypeExpr)
    (pattern : Pattern),
    occurrenceAt? (withRows language equations rewrites) bound expected pattern path =
      occurrenceAt? language bound expected pattern path
  | [], _, _, pattern => by cases pattern <;> rfl
  | index :: path, bound, expected, pattern => by
      cases pattern with
      | apply label arguments =>
          simp only [occurrenceAt?, constructorRule?_withRows, occurrenceAt?_withRows path]
      | lambda _ body =>
          cases index with
          | zero => cases expected <;> simp only [occurrenceAt?, occurrenceAt?_withRows path]
          | succ _ => rfl
      | multiLambda _ _ body =>
          cases index with
          | zero =>
              cases expected with
              | arrow domain _ => cases domain <;> simp only [occurrenceAt?, occurrenceAt?_withRows path]
              | _ => rfl
          | succ _ => rfl
      | collection kind elements rest =>
          simp only [occurrenceAt?, collectionSort?_withRows, occurrenceAt?_withRows path]
      | bvar _ | fvar _ | subst _ _ => rfl

@[simp] theorem pairOccurrences_withRows (first second : Pattern) (type : TypeExpr) :
    pairOccurrences (withRows language equations rewrites) first second type = pairOccurrences language first second type := by
  simp only [pairOccurrences, occurrences_withRows]

@[simp] theorem rootCandidates_withRows (context : List (String × TypeExpr)) (pattern : Pattern) :
    rootCandidates (withRows language equations rewrites) context pattern = rootCandidates language context pattern := by
  simp only [rootCandidates, rootSorts_withRows]

@[simp] theorem stepReadings_withRows (context : List (String × TypeExpr)) (source target : Pattern) :
    stepReadings (withRows language equations rewrites) context source target = stepReadings language context source target := by
  simp only [stepReadings, stepCandidates, rootCandidates_withRows, pairOccurrences_withRows]

@[simp] theorem argumentReading_withRows (context : List (String × TypeExpr)) (argument : RelationArgument)
    (known : Option TypeExpr) (pattern : Pattern) :
    argumentReading (withRows language equations rewrites) context argument known pattern =
      argumentReading language context argument known pattern := by
  simp only [argumentReading, rootCandidates_withRows, occurrences_withRows]

@[simp] theorem argumentReadings_withRows (relationSorts : RelationArgument → Option TypeExpr)
    (context : List (String × TypeExpr)) (relation : String) (arity : Nat) :
    ∀ (index : Nat) (patterns : List Pattern),
      argumentReadings (withRows language equations rewrites) relationSorts context relation arity index patterns =
        argumentReadings language relationSorts context relation arity index patterns
  | _, [] => rfl
  | index, pattern :: patterns => by
      simp only [argumentReadings, argumentReading_withRows, argumentReadings_withRows relationSorts context relation
        arity (index + 1) patterns]

@[simp] theorem premiseReadings_withRows (relationSorts : RelationArgument → Option TypeExpr) :
    ∀ (context : List (String × TypeExpr)) (premise : Premise),
      premiseReadings (withRows language equations rewrites) relationSorts context premise =
        premiseReadings language relationSorts context premise
  | _, .freshness _ => rfl
  | context, .congruence source target => by simp only [premiseReadings, stepReadings_withRows]
  | context, .scopedStep step => by simp only [premiseReadings, stepReadings_withRows]
  | context, .relationQuery relation arguments => by simp only [premiseReadings, argumentReadings_withRows]
  | context, .forAll collection parameter body => by
      simp only [premiseReadings]
      split
      · rw [premiseReadings_withRows relationSorts _ body]
      · rfl

@[simp] theorem premisesReadings_withRows (relationSorts : RelationArgument → Option TypeExpr) (schema : Schema) :
    ∀ (found : List Occurrence) (premises : List Premise),
      premisesReadings (withRows language equations rewrites) relationSorts schema found premises =
        premisesReadings language relationSorts schema found premises
  | _, [] => rfl
  | found, premise :: premises => by
      simp only [premisesReadings, premiseReadings_withRows]
      congr 1
      funext attempt
      cases attempt with
      | ok more => exact premisesReadings_withRows relationSorts schema (found ++ more) premises
      | error _ => rfl

@[simp] theorem readingsAt_withRows (relationSorts : RelationArgument → Option TypeExpr) (schema : Schema) :
    readingsAt (withRows language equations rewrites) relationSorts schema = readingsAt language relationSorts schema := by
  funext type
  simp only [readingsAt, premisesReadings_withRows, pairOccurrences_withRows]

@[simp] theorem inferTypeContext_withRows (relationSorts : RelationArgument → Option TypeExpr) (schema : Schema)
    (sorts : List TypeExpr) :
    inferTypeContext (withRows language equations rewrites) relationSorts schema sorts =
      inferTypeContext language relationSorts schema sorts := by
  simp only [inferTypeContext, readings, attempts, readingsAt_withRows]

@[simp] theorem inferRuleTypeContext_withRows (signatures : List LogicRelationDecl) :
    inferRuleTypeContext (withRows language equations rewrites) signatures =
      inferRuleTypeContext language signatures := by
  funext rule
  simp only [inferRuleTypeContext, ruleCandidates, rootSorts_withRows, inferTypeContext_withRows]

@[simp] theorem inferEquationTypeContext_withRows (signatures : List LogicRelationDecl) :
    inferEquationTypeContext (withRows language equations rewrites) signatures =
      inferEquationTypeContext language signatures := by
  funext equation
  simp only [inferEquationTypeContext, candidates, rootSorts_withRows, inferTypeContext_withRows]

end Sorts

@[simp] theorem coreSpelling_withRows (expanded : List (String × Nat)) :
    coreSpelling (withRows language equations rewrites) expanded = coreSpelling language expanded := by
  funext pattern
  simp only [coreSpelling, bareLabels_withRows, etaLong_withRows]

theorem corePremise_withRows_at (expanded : List (String × Nat)) : ∀ premise : Premise,
    corePremise (withRows language equations rewrites) expanded premise = corePremise language expanded premise
  | .freshness _ | .scopedStep _ => rfl
  | .congruence source target => by simp only [corePremise, coreSpelling_withRows]
  | .relationQuery relation patterns => by simp only [corePremise, coreSpelling_withRows]
  | .forAll collection parameter body => by simp only [corePremise, corePremise_withRows_at expanded body]

@[simp] theorem corePremise_withRows (expanded : List (String × Nat)) :
    corePremise (withRows language equations rewrites) expanded = corePremise language expanded :=
  funext (corePremise_withRows_at language equations rewrites expanded)

@[simp] theorem coreRow_withRows (rule : AuthoredRule) :
    coreRow (withRows language equations rewrites) rule = coreRow language rule := by
  simp only [coreRow, bareLabels_withRows, slotDepths_withRows, coreSpelling_withRows, corePremise_withRows]

theorem bindingAt_withRows (sorts : List (String × TypeExpr)) (bound : List String) (premises : List Premise)
    (pattern : Pattern) (site : Site) :
    bindingAt (withRows language equations rewrites) sorts bound premises pattern site =
      bindingAt language sorts bound premises pattern site := by
  simp only [bindingAt, rootSorts_withRows, occurrenceAt?_withRows]

@[simp] theorem dependencySortsDeclared_withRows :
    RuleBinding.dependencySortsDeclared (withRows language equations rewrites) =
      RuleBinding.dependencySortsDeclared language := rfl

/-! ## Rows -/

theorem lowerPremise_withRows (rule : AuthoredRule) (expanded : List (String × Nat)) (authoredPremises : List Premise)
    (bound : List String) (sorts : List (String × TypeExpr)) (index : Nat) (premise : Premise) :
    ∀ (depth : Nat) (known : List Binding),
      coreAt.lowerPremise (withRows language equations rewrites) rule sorts expanded authoredPremises bound index
          depth known premise =
        coreAt.lowerPremise language rule sorts expanded authoredPremises bound index depth known premise := by
  induction premise with
  | freshness condition => intro depth known; simp only [coreAt.lowerPremise]
  | congruence source target =>
      intro depth known
      cases source <;> cases target <;>
        simp only [coreAt.lowerPremise, coreSpelling_withRows, bindingAt_withRows]
  | scopedStep step => intro depth known; simp only [coreAt.lowerPremise]
  | relationQuery relation patterns =>
      intro depth known
      simp only [coreAt.lowerPremise, coreSpelling_withRows, bindingAt_withRows]
  | forAll collection parameter body inner =>
      intro depth known
      simp only [coreAt.lowerPremise, inner]

theorem lowerPremises_withRows (rule : AuthoredRule) (expanded : List (String × Nat))
    (authoredPremises : List Premise) (bound : List String) (sorts : List (String × TypeExpr))
    (premises : List Premise) : ∀ (index : Nat) (known : List Binding),
      coreAt.lowerPremises (withRows language equations rewrites) rule sorts expanded authoredPremises bound index
          known premises =
        coreAt.lowerPremises language rule sorts expanded authoredPremises bound index known premises := by
  induction premises with
  | nil => intro index known; simp only [coreAt.lowerPremises]
  | cons premise premises inner =>
      intro index known
      simp only [coreAt.lowerPremises, lowerPremise_withRows, inner]

/-- **The core of a row reads the language's signature only.** -/
theorem coreAt_withRows (rule : AuthoredRule) (sorts : List (String × TypeExpr)) :
    coreAt (withRows language equations rewrites) rule sorts = coreAt language rule sorts := by
  simp only [coreAt, bareLabels_withRows, slotDepths_withRows, coreSpelling_withRows, bindingAt_withRows,
    lowerPremises_withRows]

theorem reduceRule_withRows
    (sortsOf : RewriteRule →
      Except Mettapedia.GSLT.LanguageDef.EquationSortInference.SortInferenceError (List (String × TypeExpr)))
    (rule : AuthoredRule) :
    reduceRule (withRows language equations rewrites) sortsOf rule = reduceRule language sortsOf rule := by
  simp only [reduceRule, coreRow_withRows, coreAt_withRows]

theorem reduceRewrite_withRows :
    reduceRewrite (withRows language equations rewrites) = reduceRewrite language := by
  funext rule
  simp only [reduceRewrite, inferRuleTypeContext_withRows,
    reduceRule_withRows, dependencySortsDeclared_withRows]
  rfl

theorem reduceEquation_withRows :
    reduceEquation (withRows language equations rewrites) = reduceEquation language := by
  funext equation
  simp only [reduceEquation, inferEquationTypeContext_withRows,
    reduceRule_withRows, dependencySortsDeclared_withRows]
  rfl

/-- The constructor declarations of a language with other rows are its own. -/
theorem canonicalGrammar_withRows :
    canonicalGrammar (withRows language equations rewrites) = withRows (canonicalGrammar language) equations rewrites :=
  rfl

/-- **The core of a language reduces each row on its own**: in a language with other rows, every row reduces as it
does in the language. -/
theorem reduce_withRows :
    reduce (withRows language equations rewrites) =
      (do
        let rewritten ← rewrites.mapM (reduceRewrite (canonicalGrammar language))
        let equated ← equations.mapM (reduceEquation (canonicalGrammar language))
        return { canonicalGrammar language with «rewrites» := rewritten, «equations» := equated }) := by
  simp only [reduce, canonicalGrammar_withRows, reduceRewrite_withRows, reduceEquation_withRows]
  rfl

/-! ## The core of a core -/

/-- A core parameter is its own core and drops no binder name. -/
theorem canonicalParam_canonicalParam (param : TermParam) :
    canonicalParam (canonicalParam param).1 = ((canonicalParam param).1, []) := by
  cases param with
  | multiAbstractionNamed names body type =>
      by_cases deep : 0 < telescopeDepth type
      · simp only [canonicalParam, deep, if_true]
      · simp only [canonicalParam, deep, if_false]
  | simple _ _ => rfl
  | abstractionNamed _ _ _ => rfl

theorem canonicalGrammarRule_canonicalGrammarRule (rule : GrammarRule) :
    canonicalGrammarRule (canonicalGrammarRule rule) = canonicalGrammarRule rule := by
  have dropped : ∀ params : List TermParam,
      (params.map fun param => ((canonicalParam param).1, ([] : List String))).flatMap (·.2) = [] := by
    simp
  simp [canonicalGrammarRule_eq, canonicalParam_canonicalParam, Function.comp_def, dropped, pruneItems_nil]

/-- **The constructor declarations of a core are their own core.** -/
theorem canonicalGrammar_canonicalGrammar (language : LanguageDef) :
    canonicalGrammar (canonicalGrammar language) = canonicalGrammar language := by
  simp only [canonicalGrammar, List.map_map]
  congr 1
  exact List.map_congr_left fun rule _ => canonicalGrammarRule_canonicalGrammarRule rule

/-- A rewrite with a binding declaration is its own core. -/
theorem reduceRewrite_of_declared {rule : RewriteRule} {spec : RuleBindingSpec} (declared : rule.bindings = some spec) :
    reduceRewrite language rule = .ok rule := by
  simp only [reduceRewrite, declared]
  rfl

/-- An equation with a binding declaration is its own core. -/
theorem reduceEquation_of_declared {equation : Equation} {spec : RuleBindingSpec}
    (declared : equation.bindings = some spec) : reduceEquation language equation = .ok equation := by
  simp only [reduceEquation, declared]
  rfl

/-- The core of a rewrite declares its binding. -/
theorem reduceRewrite_declared {rule result : RewriteRule} (reduced : reduceRewrite language rule = .ok result) :
    result.bindings.isSome := by
  unfold reduceRewrite at reduced
  cases declared : rule.bindings with
  | some spec =>
      simp only [declared] at reduced
      cases reduced
      simp [declared]
  | none =>
      simp only [declared] at reduced
      cases lowered : reduceRule language (inferRuleTypeContext language [])
          ⟨rule.name, rule.typeContext, rule.premises, rule.left, rule.right⟩ with
      | error problem => simp only [lowered, bind, Except.bind] at reduced; cases reduced
      | ok parts =>
          simp only [lowered, bind, Except.bind] at reduced
          split at reduced
          · cases reduced; rfl
          · cases reduced

/-- The core of an equation declares its binding. -/
theorem reduceEquation_declared {equation result : Equation}
    (reduced : reduceEquation language equation = .ok result) : result.bindings.isSome := by
  unfold reduceEquation at reduced
  cases declared : equation.bindings with
  | some spec =>
      simp only [declared] at reduced
      cases reduced
      simp [declared]
  | none =>
      simp only [declared] at reduced
      cases lowered : reduceRule language
          (fun row => inferEquationTypeContext language [] ⟨row.name, row.typeContext, row.premises, row.left,
            row.right, row.bindings⟩)
          ⟨equation.name, equation.typeContext, equation.premises, equation.left, equation.right⟩ with
      | error problem => simp only [lowered, bind, Except.bind] at reduced; cases reduced
      | ok parts =>
          simp only [lowered, bind, Except.bind] at reduced
          split at reduced
          · cases reduced; rfl
          · cases reduced

/-- Rows that are each their own image map to themselves. -/
theorem mapM_self {α ε : Type} (step : α → Except ε α) :
    ∀ rows : List α, (∀ row ∈ rows, step row = .ok row) → rows.mapM step = .ok rows
  | [], _ => rfl
  | row :: rows, fixed => by
      simp only [List.mapM_cons, fixed row (List.mem_cons_self ..),
        mapM_self step rows fun other mem => fixed other (List.mem_cons_of_mem _ mem)]
      rfl

/-- Every row a mapping produces is an image of a row. -/
theorem mapM_images {α β ε : Type} (step : α → Except ε β) :
    ∀ (rows : List α) (images : List β), rows.mapM step = .ok images →
      ∀ image ∈ images, ∃ row, step row = .ok image
  | [], images, mapped => by
      simp only [List.mapM_nil] at mapped
      cases mapped
      simp
  | row :: rows, images, mapped => by
      simp only [List.mapM_cons] at mapped
      cases first : step row with
      | error problem => simp only [first] at mapped; cases mapped
      | ok first' =>
          cases others : rows.mapM step with
          | error problem => simp only [first, others] at mapped; cases mapped
          | ok rest =>
              simp only [first, others] at mapped
              cases mapped
              intro image mem
              rcases List.mem_cons.mp mem with here | there
              · exact ⟨row, here ▸ first⟩
              · exact mapM_images step rows rest others image there

/-- **The core of a core is itself.** -/
theorem reduce_reduce {authored core : LanguageDef} (reduced : reduce authored = .ok core) :
    reduce core = .ok core := by
  unfold reduce at reduced
  cases rewritten : (canonicalGrammar authored).rewrites.mapM (reduceRewrite (canonicalGrammar authored)) with
  | error problem => simp only [rewritten] at reduced; cases reduced
  | ok rewrites =>
      cases equated : (canonicalGrammar authored).equations.mapM (reduceEquation (canonicalGrammar authored)) with
      | error problem => simp only [rewritten, equated] at reduced; cases reduced
      | ok equations =>
          simp only [rewritten, equated] at reduced
          cases reduced
          have shape : { canonicalGrammar authored with «rewrites» := rewrites, «equations» := equations } =
              withRows (canonicalGrammar authored) equations rewrites := rfl
          rw [shape, reduce_withRows, canonicalGrammar_canonicalGrammar]
          have rewritesFixed := mapM_self (reduceRewrite (canonicalGrammar authored)) rewrites fun row mem => by
            obtain ⟨source, image⟩ := mapM_images _ _ _ rewritten row mem
            obtain ⟨spec, declared⟩ := Option.isSome_iff_exists.mp (reduceRewrite_declared _ image)
            exact reduceRewrite_of_declared _ declared
          have equationsFixed := mapM_self (reduceEquation (canonicalGrammar authored)) equations fun row mem => by
            obtain ⟨source, image⟩ := mapM_images _ _ _ equated row mem
            obtain ⟨spec, declared⟩ := Option.isSome_iff_exists.mp (reduceEquation_declared _ image)
            exact reduceEquation_of_declared _ declared
          simp only [rewritesFixed, equationsFixed]
          rfl

end Mettapedia.OSLF.MeTTaIL.CoreReduction
