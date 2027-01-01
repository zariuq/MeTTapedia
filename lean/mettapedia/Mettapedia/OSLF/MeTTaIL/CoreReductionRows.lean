module

public import Mettapedia.OSLF.MeTTaIL.BinderReading
public import Mettapedia.OSLF.MeTTaIL.GeneralEquationCanonicalBinding

/-!
# A named declaration reads the signature at its own position

When the grammar is fixed, each rule or equation is read independently
(`present_withRows`). Taking its comparison either before or after
assembling all declarations gives the same result (`reduce_eq`).
Comparison is idempotent (`reduce_reduce`).

For an already resolved presentation the declaration computed from
the labels agrees with the checked declaration at that position
(`presentRewrite_readDeclaration`, `withReadDeclarations_core`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.CoreReduction

open Syntax
open Mettapedia.GSLT.LanguageDef.SchemaSortInference (inferRuleTypeContext inferEquationTypeContext)
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (canonicalDeclaration canonicalDeclaration_congr)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (orientedRule)

/-- A language with the given equations and rewrites in place of its own. -/
def withRows (language : LanguageDef.Source) (equations : List Equation) (rewrites : List RewriteRule) : LanguageDef.Source :=
  { language with «equations» := equations, «rewrites» := rewrites }

variable (language : LanguageDef.Source) (equations : List Equation) (rewrites : List RewriteRule)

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

theorem bindingAtSort_withRows (sorts : List (String × TypeExpr)) (bound : Anchors)
    (premises : List Premise) (binders : List TypeExpr) (expected : TypeExpr)
    (pattern : Pattern) (site : Site) :
    bindingAtSort (withRows language equations rewrites) sorts bound premises binders expected pattern site =
      bindingAtSort language sorts bound premises binders expected pattern site := by
  simp only [bindingAtSort,occurrenceAt?_withRows]

theorem bindingAt_withRows (sorts : List (String × TypeExpr)) (bound : Anchors) (premises : List Premise)
    (pattern : Pattern) (site : Site) :
    bindingAt (withRows language equations rewrites) sorts bound premises pattern site =
      bindingAt language sorts bound premises pattern site := by
  simp only [bindingAt,rootSorts_withRows,bindingAtSort_withRows]

@[simp] theorem dependencySortsDeclared_withRows :
    RuleBinding.dependencySortsDeclared (withRows language equations rewrites) =
      RuleBinding.dependencySortsDeclared language := rfl

@[simp] theorem coreRule_withRows : coreRule (withRows language equations rewrites) = coreRule language := rfl

@[simp] theorem coreEquation_withRows :
    coreEquation (withRows language equations rewrites) = coreEquation language := rfl

/-! ## Rows -/

theorem lowerPremise_withRows (rule : AuthoredRule) (expanded : List (String × Nat)) (authoredPremises : List Premise)
    (bound : Anchors) (sorts : List (String × TypeExpr)) (index : Nat) (premise : Premise) :
    ∀ (depth : Nat) (known : List Binding),
      coreAt.lowerPremise (withRows language equations rewrites) rule sorts expanded authoredPremises bound index
          depth known premise =
        coreAt.lowerPremise language rule sorts expanded authoredPremises bound index depth known premise := by
  induction premise with
  | freshness condition => intro depth known; simp only [coreAt.lowerPremise]
  | congruence source target =>
      intro depth known
      simp only [coreAt.lowerPremise, requestBindings, coreSpelling_withRows, bindingAt_withRows]
      rfl
  | scopedStep step =>
      intro depth known
      have signature :
          ({ withRows language equations rewrites with equations := [], rewrites := [] } : LanguageDef.Source) =
            { language with equations := [], rewrites := [] } := rfl
      obtain ⟨binders,result,source,target⟩ := step
      simp only [coreAt.lowerPremise,requestBindings,coreSpelling_withRows,bindingAtSort_withRows,signature]
  | relationQuery relation patterns =>
      intro depth known
      simp only [coreAt.lowerPremise, coreSpelling_withRows, bindingAt_withRows]
  | forAll collection parameter body inner =>
      intro depth known
      simp only [coreAt.lowerPremise, inner]

theorem lowerPremises_withRows (rule : AuthoredRule) (expanded : List (String × Nat))
    (authoredPremises : List Premise) (bound : Anchors) (sorts : List (String × TypeExpr))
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

@[simp] theorem readRewrite_withRows :
    readRewrite (withRows language equations rewrites) = readRewrite language := by
  funext rule
  simp only [readRewrite, inferRuleTypeContext_withRows, reduceRule_withRows]

@[simp] theorem readEquation_withRows :
    readEquation (withRows language equations rewrites) = readEquation language := by
  funext equation
  simp only [readEquation, inferEquationTypeContext_withRows, reduceRule_withRows]

theorem presentRewrite_withRows :
    presentRewrite (withRows language equations rewrites) = presentRewrite language := by
  funext rule
  simp only [presentRewrite, coreRule_withRows, readRewrite_withRows]
  rfl

theorem presentEquation_withRows :
    presentEquation (withRows language equations rewrites) = presentEquation language := by
  funext equation
  simp only [presentEquation, coreEquation_withRows, readEquation_withRows]
  rfl

/-- The constructor declarations of a language with other rows are its own. -/
theorem canonicalGrammar_withRows :
    canonicalGrammar (withRows language equations rewrites) = withRows (canonicalGrammar language) equations rewrites :=
  rfl

/-- Named reading uses the grammar of the whole language. Each rule or
equation keeps its original position. -/
theorem present_withRows :
    present (withRows language equations rewrites) =
      (do
        let rewritten ← rewrites.mapM (presentRewrite (canonicalGrammar language))
        let equated ← equations.mapM (presentEquation (canonicalGrammar language))
        return { language with «rewrites» := rewritten, «equations» := equated }) := by
  simp only [present, canonicalGrammar_withRows, presentRewrite_withRows, presentEquation_withRows]
  rfl

private theorem mapM_project {α β γ ε : Type} (f : α → Except ε β) (g : β → γ)
    (xs : List α) :
    xs.mapM (fun x => (f x).map g) = (xs.mapM f).map (List.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,List.mapM_cons,ih]
    cases f x <;> cases xs.mapM f <;> rfl

/-- Equality observations may project the named result once at the end
or take the same projection after each successful declaration. -/
theorem reduce_eq (authored : LanguageDef.Source) :
    reduce authored =
      (do
        let grammar := canonicalGrammar authored
        let rs ← authored.rewrites.mapM (reduceRewrite grammar)
        let es ← authored.equations.mapM (reduceEquation grammar)
        return {grammar with «rewrites» := rs, «equations» := es}) := by
  dsimp only [reduce,present]
  unfold reduceRewrite reduceEquation
  rw [mapM_project (presentRewrite (canonicalGrammar authored)) RewriteRule.eraseBinderMetadata,
    mapM_project (presentEquation (canonicalGrammar authored)) compareEquation]
  cases authored.rewrites.mapM (presentRewrite (canonicalGrammar authored)) <;>
    cases authored.equations.mapM (presentEquation (canonicalGrammar authored)) <;> rfl

theorem reduceRewrite_withRows :
    reduceRewrite (withRows language equations rewrites) = reduceRewrite language := by
  funext rule
  simp only [reduceRewrite, presentRewrite_withRows]

theorem reduceEquation_withRows :
    reduceEquation (withRows language equations rewrites) = reduceEquation language := by
  funext equation
  simp only [reduceEquation, presentEquation_withRows]

/-- **The core of a language reduces each row on its own**: in a language with other rows, every row reduces as it
does in the language. -/
theorem reduce_withRows :
    reduce (withRows language equations rewrites) =
      (do
        let rewritten ← rewrites.mapM (reduceRewrite (canonicalGrammar language))
        let equated ← equations.mapM (reduceEquation (canonicalGrammar language))
        return { canonicalGrammar language with «rewrites» := rewritten, «equations» := equated }) := by
  rw [reduce_eq]
  simp only [canonicalGrammar_withRows, reduceRewrite_withRows, reduceEquation_withRows]
  rfl

/-! ## The core of a core -/

/-- A core parameter is its own core and drops no binder name. -/
theorem canonicalParam_canonicalParam (param : TermParam) :
    canonicalParam (canonicalParam param).1 = ((canonicalParam param).1, []) := by
  cases param with
  | multiAbstractionNamed names body type =>
      by_cases deep : 0 < telescopeDepth type
      · simp only [canonicalParam, deep, ite_true]
      · simp only [canonicalParam, deep, ite_false]
  | simple _ _ => rfl
  | abstractionNamed _ _ _ => rfl

theorem canonicalGrammarRule_canonicalGrammarRule (rule : GrammarRule) :
    canonicalGrammarRule (canonicalGrammarRule rule) = canonicalGrammarRule rule := by
  have dropped : ∀ params : List TermParam,
      (params.map fun param => ((canonicalParam param).1, ([] : List String))).flatMap (·.2) = [] := by
    simp
  simp [canonicalGrammarRule_eq, canonicalParam_canonicalParam, Function.comp_def, dropped, pruneItems_nil]

/-- **The constructor declarations of a core are their own core.** -/
theorem canonicalGrammar_canonicalGrammar (language : LanguageDef.Source) :
    canonicalGrammar (canonicalGrammar language) = canonicalGrammar language := by
  simp only [canonicalGrammar, List.map_map]
  congr 1
  exact List.map_congr_left fun rule _ => canonicalGrammarRule_canonicalGrammarRule rule

theorem projected_rule {rule : RewriteRule} (ready : coreRule language rule = true) :
    rule.eraseBinderMetadata = rule := by
  unfold coreRule at ready
  split at ready
  · simp only [Bool.and_eq_true,corePattern,decide_eq_true_eq] at ready
    obtain ⟨⟨⟨⟨⟨left,_⟩,⟨right,_⟩⟩,_⟩,_⟩,ps⟩ := ready
    simp only [RewriteRule.eraseBinderMetadata,ps,
      Pattern.eraseBinderMetadata_eq_self_of_canonical left,
      Pattern.eraseBinderMetadata_eq_self_of_canonical right]
  · contradiction

theorem projected_equation {e : Equation} (ready : coreEquation language e = true) :
    compareEquation e = e := by
  have fixed := projected_rule language ready
  have ps := congrArg RewriteRule.premises fixed
  have left := congrArg RewriteRule.left fixed
  have right := congrArg RewriteRule.right fixed
  simp only [RewriteRule.eraseBinderMetadata] at ps left right
  simp only [compareEquation,ps,left,right]

/-- A rewrite in core form is its own core. -/
theorem reduceRewrite_of_core {rule : RewriteRule} (core : coreRule language rule = true) :
    reduceRewrite language rule = .ok rule := by
  simp only [reduceRewrite,presentRewrite,core,ite_true,pure,Except.pure,Except.map]
  exact congrArg Except.ok (projected_rule _ core)

/-- An equation in core form is its own core. -/
theorem reduceEquation_of_core {equation : Equation} (core : coreEquation language equation = true) :
    reduceEquation language equation = .ok equation := by
  simp only [reduceEquation,presentEquation,core,ite_true,pure,Except.pure,Except.map]
  exact congrArg Except.ok (projected_equation _ core)

/-- **The core of a rewrite is in core form.** -/
theorem reduceRewrite_core {rule result : RewriteRule} (reduced : reduceRewrite language rule = .ok result) :
    coreRule language result = true := by
  unfold reduceRewrite presentRewrite at reduced
  split at reduced
  · rename_i core
    simp only [pure,Except.pure,Except.map,Except.ok.injEq] at reduced
    obtain rfl := (projected_rule _ core).symm.trans reduced
    exact core
  · cases read : readRewrite language rule with
    | error problem => simp only [read, bind, Except.bind] at reduced; cases reduced
    | ok parts =>
        simp only [read, bind, Except.bind] at reduced
        split at reduced
        · split at reduced
          · rename_i admitted
            cases reduced
            exact admitted
          · cases reduced
        · cases reduced

/-- **The core of an equation is in core form.** -/
theorem reduceEquation_core {equation result : Equation}
    (reduced : reduceEquation language equation = .ok result) : coreEquation language result = true := by
  unfold reduceEquation presentEquation at reduced
  split at reduced
  · rename_i core
    simp only [pure,Except.pure,Except.map,Except.ok.injEq] at reduced
    obtain rfl := (projected_equation _ core).symm.trans reduced
    exact core
  · cases read : readEquation language equation with
    | error problem => simp only [read, bind, Except.bind] at reduced; cases reduced
    | ok parts =>
        simp only [read, bind, Except.bind] at reduced
        split at reduced
        · split at reduced
          · rename_i admitted
            cases reduced
            exact admitted
          · cases reduced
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

/-- A mapping's images, each the image of the row at its place. -/
theorem mapM_forall₂ {α β ε : Type} (step : α → Except ε β) :
    ∀ {rows : List α} {images : List β}, rows.mapM step = .ok images →
      List.Forall₂ (fun row image => step row = .ok image) rows images
  | [], images, mapped => by
      simp only [List.mapM_nil] at mapped
      cases mapped
      exact .nil
  | row :: rows, images, mapped => by
      simp only [List.mapM_cons] at mapped
      cases first : step row with
      | error problem => simp only [first] at mapped; cases mapped
      | ok image =>
          cases others : rows.mapM step with
          | error problem => simp only [first, others] at mapped; cases mapped
          | ok rest =>
              simp only [first, others] at mapped
              cases mapped
              exact .cons first (mapM_forall₂ step others)

/-- Recover exactly the resolved presentation behind an issued core. -/
theorem reduce_of_toCore {language : LanguageDef.Source} {core : CoreLanguageDef}
    (cored : language.toCore = .ok core) : reduce language = .ok core.presentation := by
  unfold LanguageDef.Source.toCore at cored
  cases reduced : reduce language with
  | error problem => simp only [reduced, bind, Except.bind] at cored; cases cored
  | ok result =>
      simp only [reduced, bind, Except.bind] at cored
      split at cored
      · cases cored; simp only [CoreLanguageDef.presentation_ofResolved]
      · cases cored

theorem present_of_toCore {language : LanguageDef.Source} {core : CoreLanguageDef}
    (cored : language.toCore = .ok core) :
    ∃ named, present language = .ok named ∧ comparison named = core.presentation := by
  have reduced := reduce_of_toCore cored
  unfold reduce at reduced
  cases h : present language with
  | error e => rw [h] at reduced; cases reduced
  | ok named =>
    rw [h] at reduced
    exact ⟨named, rfl, Except.ok.inj reduced⟩

section Projection

open CaptureBindingSpec RuleBinding GeneralEquationCanonicalTemplates

mutual
private theorem spines_erase (capture : String → Nat) (site : RulePatternSite) :
    ∀ (path : List Nat) (depth : Nat) (p : Pattern),
      spineOccurrences capture site path depth p.eraseBinderMetadata =
        spineOccurrences capture site path depth p
  | _, _, .bvar _ | _, _, .fvar _ => rfl
  | path, depth, .lambda _ body =>
      spines_erase capture site (path ++ [0]) (depth+1) body
  | path, depth, .multiLambda n _ body =>
      spines_erase capture site (path ++ [0]) (depth+n) body
  | path, depth, .apply _ xs => list_spines_erase capture site path depth 0 xs
  | path, depth, .subst a b => by
      simp only [Pattern.eraseBinderMetadata, spineOccurrences,
        spines_erase capture site _ _ a, spines_erase capture site _ _ b]
  | path, depth, .collection k xs rest => by
      rw [Pattern.eraseBinderMetadata, spineOccurrences, spineOccurrences,
        list_spines_erase, Pattern.eraseBinderMetadataList_eq_map, List.length_map]

private theorem list_spines_erase (capture : String → Nat) (site : RulePatternSite) :
    ∀ (path : List Nat) (depth i : Nat) (xs : List Pattern),
      spineOccurrencesList capture site path depth i (Pattern.eraseBinderMetadataList xs) =
        spineOccurrencesList capture site path depth i xs
  | _, _, _, [] => rfl
  | path, depth, i, x :: xs => by
      rw [Pattern.eraseBinderMetadataList, spineOccurrencesList, spineOccurrencesList,
        spines_erase, list_spines_erase]
end

/-- Display erasure preserves occurrence addresses, capture depths and
the decision whether the declaration is the implicit capture convention. -/
theorem declaration_erase (r : RewriteRule) :
    canonicalDeclaration r.eraseBinderMetadata = canonicalDeclaration r := by
  have args (d : RuleBindingSpec) (x : String) (site : RulePatternSite) (path : List Nat) :
      arguments? (normalizeRule r) d x site path = arguments? r d x site path := by
    simp only [arguments?, occurrenceDeclared_normalizeRule]
  refine (canonicalDeclaration_congr (first := r.eraseBinderMetadata) (second := normalizeRule r) rfl rfl rfl).trans ?_
  have hl : (normalizeRule r).left = r.left.eraseBinderMetadata := rfl
  have hr : (normalizeRule r).right = r.right.eraseBinderMetadata := rfl
  have hb : (normalizeRule r).bindings = r.bindings := rfl
  simp only [canonicalDeclaration, hb, isCaptureConvention, hl, hr, spines_erase, args]
  rfl

end Projection

/-- **The core of a core is itself.** -/
theorem reduce_reduce {authored core : LanguageDef.Source} (reduced : reduce authored = .ok core) :
    reduce core = .ok core := by
  rw [reduce_eq] at reduced
  cases rewritten : authored.rewrites.mapM (reduceRewrite (canonicalGrammar authored)) with
  | error problem => simp only [rewritten] at reduced; cases reduced
  | ok rewrites =>
      cases equated : authored.equations.mapM (reduceEquation (canonicalGrammar authored)) with
      | error problem => simp only [rewritten, equated] at reduced; cases reduced
      | ok equations =>
          simp only [rewritten, equated] at reduced
          cases reduced
          have shape : { canonicalGrammar authored with «rewrites» := rewrites, «equations» := equations } =
              withRows (canonicalGrammar authored) equations rewrites := rfl
          rw [shape, reduce_withRows, canonicalGrammar_canonicalGrammar]
          have rewritesFixed := mapM_self (reduceRewrite (canonicalGrammar authored)) rewrites fun row mem => by
            obtain ⟨source, image⟩ := mapM_images _ _ _ rewritten row mem
            exact reduceRewrite_of_core _ (reduceRewrite_core _ image)
          have equationsFixed := mapM_self (reduceEquation (canonicalGrammar authored)) equations fun row mem => by
            obtain ⟨source, image⟩ := mapM_images _ _ _ equated row mem
            exact reduceEquation_of_core _ (reduceEquation_core _ image)
          simp only [rewritesFixed, equationsFixed]
          rfl


/-! ## Rows carrying the declarations their binder names give -/

/-- **The core parts of a rule have the core's reading of its sides** (`coreRow`). -/
theorem reduceRule_sides
    {sortsOf : RewriteRule →
      Except Mettapedia.GSLT.LanguageDef.EquationSortInference.SortInferenceError (List (String × TypeExpr))}
    {rule : AuthoredRule} {core : Core} (reduced : reduceRule language sortsOf rule = .ok core) :
    core.left = (coreRow language rule).left ∧ core.right = (coreRow language rule).right := by
  unfold reduceRule at reduced
  cases sorted : sortsOf (coreRow language rule) with
  | error reason => simp [sorted, Except.mapError, bind, Except.bind] at reduced
  | ok sorts =>
      simp only [sorted, Except.mapError, bind, Except.bind] at reduced
      exact coreAt_sides reduced

/-- **The core's reading of a rule has the core's reading of its sides** (`coreRow`). -/
theorem readRewrite_sides {rule read : RewriteRule} (reduced : readRewrite language rule = .ok read) :
    read.left = (coreRow language ⟨rule.name, rule.typeContext, rule.premises, rule.left, rule.right, .rewrite⟩).left ∧
      read.right = (coreRow language ⟨rule.name, rule.typeContext, rule.premises, rule.left, rule.right, .rewrite⟩).right := by
  unfold readRewrite at reduced
  cases computed : reduceRule language (inferRuleTypeContext language [])
      ⟨rule.name, rule.typeContext, rule.premises, rule.left, rule.right, .rewrite⟩ with
  | error problem => simp [computed, bind, Except.bind] at reduced
  | ok parts =>
      simp only [computed, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at reduced
      subst reduced
      exact reduceRule_sides language computed

/-- **The core's reading of an equation has the core's reading of its sides** (`coreRow`). -/
theorem readEquation_sides {equation read : Equation} (reduced : readEquation language equation = .ok read) :
    read.left = (coreRow language ⟨equation.name, equation.typeContext, equation.premises, equation.left,
        equation.right, .equation⟩).left ∧
      read.right = (coreRow language ⟨equation.name, equation.typeContext, equation.premises, equation.left,
        equation.right, .equation⟩).right := by
  unfold readEquation at reduced
  cases computed : reduceRule language
      (fun row => inferEquationTypeContext language [] ⟨row.name, row.typeContext, row.premises, row.left, row.right,
        row.bindings⟩)
      ⟨equation.name, equation.typeContext, equation.premises, equation.left, equation.right, .equation⟩ with
  | error problem => simp [computed, bind, Except.bind] at reduced
  | ok parts =>
      simp only [computed, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at reduced
      subst reduced
      exact reduceRule_sides language computed

/-- A declaration already resident in the core is uniquely determined
by the two endpoint readings and the source declaration. -/
private theorem existing {rule read : RewriteRule} {spec : RuleBindingSpec}
    (canonical : rule.bindings = sourceDeclaration rule read)
    (carried : rule.bindings = some spec)
    (sides : read.left = rule.left ∧ read.right = rule.right) :
    rule.bindings = sourceDeclaration rule rule := by
  have declared : canonicalDeclaration read = some spec := by
    simpa [sourceDeclaration,fromCore,carried] using canonical.symm
  have same := canonicalDeclaration_congr (first := read) (second := rule)
    sides.1 sides.2 ((CaptureBindingSpec.canonicalDeclaration_bindings declared).trans carried.symm)
  simp [sourceDeclaration,fromCore,carried,← same,declared]

theorem presentRewrite_readDeclaration {rule result : RewriteRule}
    (fixed : ∀ read, readRewrite language rule = .ok read →
      read.left = rule.left ∧ read.right = rule.right)
    (selected : rule.bindings = (readRewrite language rule).toOption.bind (sourceDeclaration rule))
    (reduced : presentRewrite language rule = .ok result) :
    rule.bindings = sourceDeclaration rule result := by
  unfold presentRewrite at reduced
  split at reduced
  · rename_i core
    cases reduced
    simp only [coreRule] at core
    split at core
    · rename_i spec carried
      cases read : readRewrite language rule with
      | error problem => simp [read,carried, Except.toOption] at selected
      | ok parts =>
          simp only [read,Except.toOption,Option.bind_some] at selected
          exact existing selected carried (fixed _ read)
    · cases core
  · cases read : readRewrite language rule with
    | error problem => simp only [read,bind,Except.bind] at reduced; cases reduced
    | ok parts =>
        simp only [read,bind,Except.bind] at reduced
        split at reduced
        · split at reduced
          · cases reduced
            simpa only [read,Except.toOption,Option.bind_some] using selected
          · cases reduced
        · cases reduced

theorem presentEquation_readDeclaration {equation result : Equation}
    (fixed : ∀ read, readEquation language equation = .ok read →
      read.left = equation.left ∧ read.right = equation.right)
    (selected : equation.bindings = (readEquation language equation).toOption.bind
      (fun read => sourceDeclaration (orientedRule equation .forward) (orientedRule read .forward)))
    (reduced : presentEquation language equation = .ok result) :
    equation.bindings = sourceDeclaration (orientedRule equation .forward) (orientedRule result .forward) := by
  unfold presentEquation at reduced
  split at reduced
  · rename_i core
    cases reduced
    simp only [coreEquation,coreRule] at core
    split at core
    · rename_i spec carried
      cases read : readEquation language equation with
      | error problem => simp [read,carried,Except.toOption] at selected
      | ok parts =>
          simp only [read,Except.toOption,Option.bind_some] at selected
          exact existing (rule := orientedRule equation .forward) (read := orientedRule parts .forward)
            selected carried (fixed _ read)
    · cases core
  · cases read : readEquation language equation with
    | error problem => simp only [read,bind,Except.bind] at reduced; cases reduced
    | ok parts =>
        simp only [read,bind,Except.bind] at reduced
        split at reduced
        · split at reduced
          · cases reduced
            simpa only [read,Except.toOption,Option.bind_some] using selected
          · cases reduced
        · cases reduced

/-- Related lists whose left elements each satisfy a condition are related by what the condition and the relation
give. -/
theorem forall₂_imp_of_mem {α β : Type} {related other : α → β → Prop} {condition : α → Prop}
    (each : ∀ item image, condition item → related item image → other item image) :
    ∀ {items : List α} {images : List β}, (∀ item ∈ items, condition item) →
      List.Forall₂ related items images → List.Forall₂ other items images
  | [], [], _, .nil => .nil
  | item :: _, image :: _, held, .cons head tail =>
      .cons (each item image (held item List.mem_cons_self) head)
        (forall₂_imp_of_mem each (fun other member => held other (List.mem_cons_of_mem item member)) tail)

/-- **A language whose rows carry the declarations their binder names give carries its core's declarations**, when
the core reads every row's sides as they stand: each rule carries the canonical form of its core
rule's declaration, and each equation that of its core equation's forward rule. -/
theorem withReadDeclarations_core {core : LanguageDef.Source}
    (unchangedRules : ∀ rule ∈ language.rewrites, ∀ read, readRewrite (canonicalGrammar language) rule = .ok read →
      read.left = rule.left ∧ read.right = rule.right)
    (unchangedEquations : ∀ equation ∈ language.equations, ∀ read,
      readEquation (canonicalGrammar language) equation = .ok read →
        read.left = equation.left ∧ read.right = equation.right)
    (canonical : withReadDeclarations language = language)
    (reduced : present language = .ok core) :
    List.Forall₂ (fun rule reduced => rule.bindings = sourceDeclaration rule reduced)
        language.rewrites core.rewrites ∧
      List.Forall₂ (fun equation reduced => equation.bindings =
        sourceDeclaration (orientedRule equation .forward) (orientedRule reduced .forward))
        language.equations core.equations := by
  have writes := congrArg LanguageDef.Source.rewrites canonical
  have laws := congrArg LanguageDef.Source.equations canonical
  simp only [withReadDeclarations,List.map_eq_self_iff] at writes laws
  unfold present at reduced
  cases rewritten : language.rewrites.mapM (presentRewrite (canonicalGrammar language)) with
  | error problem => simp only [rewritten,bind,Except.bind] at reduced; cases reduced
  | ok rewrites =>
    cases equated : language.equations.mapM (presentEquation (canonicalGrammar language)) with
    | error problem => simp only [rewritten,equated,bind,Except.bind] at reduced; cases reduced
    | ok equations =>
      simp only [rewritten,equated,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at reduced
      subst reduced
      constructor
      · refine forall₂_imp_of_mem ?_ (fun r h => And.intro (unchangedRules r h) (writes r h))
          (mapM_forall₂ _ rewritten)
        intro rule image both read
        exact presentRewrite_readDeclaration (canonicalGrammar language) both.1
          (congrArg RewriteRule.bindings both.2.symm) read
      · refine forall₂_imp_of_mem ?_ (fun e h => And.intro (unchangedEquations e h) (laws e h))
          (mapM_forall₂ _ equated)
        intro equation image both read
        exact presentEquation_readDeclaration (canonicalGrammar language) both.1
          (congrArg Equation.bindings both.2.symm) read

end Mettapedia.OSLF.MeTTaIL.CoreReduction
