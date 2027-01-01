module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.BareCollectionSpelling
public import Mettapedia.OSLF.MeTTaIL.BinderReading
public import Mettapedia.OSLF.MeTTaIL.CoreReductionRows

/-!
# The rows of an elaborated language

Elaboration writes the rules and equations of a module's language as the core reading of a language reads them
(`ModuleSource.represent`): every abstraction slot is eta-long (`CoreReduction.etaLongLanguage`), every binder's name
used in its body is the binder (`CoreReduction.bindNamesLanguage`), every application of an abstraction is the
substitution it denotes (`CoreReduction.explicitSubstLanguage`), and every collection literal is at the kind of the
position it fills (`CollectionLiteralKinds.rekindLanguage`).

* `inferSorts_rows`: inferring the sorts of variables keeps every row normalization that reads no type context;
* `explicitSubstLanguage_elaborate`, `rekindLanguage_elaborate`: an elaborated language is its own explicit
  substitution and its own reading of literal kinds, as it is its own unwrapping
  (`BareCollectionSpelling.unwrapLanguage_elaborate`);
* `etaLongLanguage_elaborate`, `bindNamesLanguage_elaborate`: an elaborated language is eta-long and has its binder
  names bound; each later normalization keeps both (`BinderReading`, `etaLong_rekind`, `bindNames_rekind`);
* `canonicalGrammar_elaborate`: an elaborated language's grammar is the core's;
* `coreRow_elaborate`: the core reads the sides of an elaborated rule as they stand, including binder names;
* `elaborate_declarations`: an elaborated row carries the canonical declaration of its core row, so an elaborated
  language with a core is its own presentation with its core's declarations (`withCoreDeclarations_elaborate`).

**Nothing is lost** in reading the kinds of literals. A rule a side of which has a literal at another kind has no
typing (`CollectionLiteralKinds.not_ruleTyping_of_kindMismatch`), so when every rule the reading changes has one
(`KindSeparated`), every sorted step of a valid language is a sorted step of its reading
(`sortedStepAt_rekindLanguage`): a sorted step reads only typed rules (`sortedStepAt_of_typed_kept`). On object terms
of a presentation that types its redexes, every reference step is one of the reading (`step_rekindLanguage`); a rule
whose left side has a literal at another kind types its redexes vacuously (`ruleTypesRedexes_of_kindMismatch`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ElaboratedRows

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match (Bindings)
open Mettapedia.OSLF.MeTTaIL.CoreReduction (explicitSubstRule explicitSubstEquation explicitSubstLanguage
  withReadDeclarations)
open Mettapedia.OSLF.MeTTaIL.ExplicitSubstitution (explicitSubstLanguage_eq_self
  explicitSubstLanguage_explicitSubstLanguage)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (BasePremiseEvaluator)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext CollectionChoiceDeterministic)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (RuleTyping SortedStepAt SortedPremiseAt SortedPremisesAt
  SortedForAllAt)
open Mettapedia.GSLT.LanguageDef.ModuleSource.CollectionLiteralKinds
open Mettapedia.GSLT.LanguageDef.ModuleSource.BareCollectionSpelling (scopedHasType_of_terms_eq)

/-! ## Sort inference keeps the rows -/

/-- A row map fixes the rows it fixed after each row gets a context. -/
theorem forall₂_fixed {α : Type} {Context : Type} {inferred : α → Context → Prop}
    {withContext : α → Context → α} {normalize : α → α}
    (reads : ∀ row context, normalize (withContext row context) = withContext (normalize row) context) :
    ∀ {rows sorted : List α}, List.Forall₂ (fun row sortedRow => ∃ context, inferred row context ∧
        sortedRow = withContext row context) rows sorted →
      rows.map normalize = rows → sorted.map normalize = sorted
  | [], [], .nil, _ => rfl
  | row :: rows, sortedRow :: sorted, .cons head tail, fixed => by
      obtain ⟨context, -, rfl⟩ := head
      rw [List.map_cons, List.cons.injEq] at fixed
      rw [List.map_cons, reads, fixed.1, forall₂_fixed reads tail fixed.2]

/-- **Inferring the sorts of variables keeps every row normalization that reads no type context**: the rules and
equations a normalization fixes stay fixed with their inferred contexts. -/
theorem inferSorts_rows {normalizeRule : RewriteRule → RewriteRule} {normalizeEquation : Equation → Equation}
    (readsRule : ∀ (rule : RewriteRule) (context : List (String × TypeExpr)),
      normalizeRule { rule with typeContext := context } = { normalizeRule rule with typeContext := context })
    (readsEquation : ∀ (equation : Equation) (context : List (String × TypeExpr)),
      normalizeEquation { equation with typeContext := context } =
        { normalizeEquation equation with typeContext := context })
    {language : LanguageDef.Source} {sorted : LogicExtension.layer.Total} (computed : inferSorts language = .ok sorted)
    (rules : language.rewrites.map normalizeRule = language.rewrites)
    (equations : language.equations.map normalizeEquation = language.equations) :
    sorted.1.terms = language.terms ∧ sorted.1.rewrites.map normalizeRule = sorted.1.rewrites ∧
      sorted.1.equations.map normalizeEquation = sorted.1.equations := by
  obtain ⟨_, equationsSorted, _, equationsComputed, rulesComputed, _⟩ := inferSorts_spec computed
  obtain ⟨equationsShape, equationsPointwise⟩ := inferEquationSorts_spec equationsComputed
  obtain ⟨rulesShape, rulesPointwise⟩ := inferRuleSorts_spec rulesComputed
  have equationsFixed := forall₂_fixed readsEquation equationsPointwise equations
  have rulesWritten : equationsSorted.rewrites = language.rewrites := by
    rw [equationsShape]
  have rulesFixed := forall₂_fixed readsRule rulesPointwise (by rw [rulesWritten]; exact rules)
  refine ⟨?_, rulesFixed, ?_⟩
  · rw [rulesShape, equationsShape]
  · rw [rulesShape]
    exact equationsFixed

/-! ## An elaborated language's rows -/

/-- Elaboration infers the sorts of the language a module value denotes, and its rows carry the declarations their
binder names give. -/
theorem elaborate_spec {library : List (String × Module)} {module : Module} {language : LanguageDef.Source}
    (computed : elaborate library module = .ok language) :
    ∃ name value addressed basis total,
      ContextualApplications.language (represent name value) = .ok addressed ∧
      interpreted (represent name value) addressed = normalizeSyntax basis ∧
      inferSorts (normalizeSyntax basis) = .ok total ∧
      AppliedDeclarations.Installed total.2.1.relationDeclarations (represent name value) total.1 language := by
  unfold elaborate at computed
  cases logic : elaborateWithLogic library module with
  | error failure => simp [logic, Except.map] at computed
  | ok total =>
      simp only [logic, Except.map, Except.ok.injEq] at computed
      unfold elaborateWithLogic withEntry at logic
      cases entry : module.entry with
      | none => simp [entry] at logic
      | some pair =>
          obtain ⟨path, arguments⟩ := pair
          cases applied : applyTheory library module path arguments with
          | error failure => simp [entry, applied, bind, Except.bind] at logic
          | ok result =>
              simp only [entry, applied, bind, Except.bind] at logic
              obtain ⟨addressed,input,opened,inferred,installed,_⟩ := elaborateValue_ok logic
              obtain ⟨basis,formed⟩ := interpreted_source result.1 result.2 addressed
              rw [formed] at inferred
              exact ⟨result.1,result.2,addressed,_,input,opened,formed,inferred,computed ▸ installed⟩

/-- **The language a module value denotes has explicit substitutions.** -/
theorem explicitSubstLanguage_normalized (l : LanguageDef.Source) :
    explicitSubstLanguage (normalizeSyntax l) = normalizeSyntax l :=
  explicitSubstLanguage_rekindLanguage (explicitSubstLanguage_explicitSubstLanguage _)

/-- **The language a module value denotes has its literals at the kinds of their positions.** -/
theorem rekindLanguage_normalized (l : LanguageDef.Source) :
    rekindLanguage (normalizeSyntax l) = normalizeSyntax l :=
  rekindLanguage_rekindLanguage _

/-- **An elaborated module's applications are explicit substitutions**: every application of an abstraction in its
rules and equations is the substitution it denotes. -/
theorem explicitSubstLanguage_elaborate {library : List (String × Module)} {module : Module}
    {language : LanguageDef.Source} (computed : elaborate library module = .ok language) :
    explicitSubstLanguage language = language := by
  obtain ⟨_,_,_,basis,_,_,_,inferred,installed⟩ := elaborate_spec computed
  have fixed := explicitSubstLanguage_normalized basis
  obtain ⟨_, rules, equations⟩ := inferSorts_rows (fun _ _ => rfl) (fun _ _ => rfl) inferred
    (congrArg LanguageDef.Source.rewrites fixed) (congrArg LanguageDef.Source.equations fixed)
  obtain ⟨rules, equations⟩ := installed.rows (fun _ _ => rfl) (fun _ _ => rfl) rules equations
  exact explicitSubstLanguage_eq_self rules equations

/-- **An elaborated module's collection literals are at the kinds of their positions.** -/
theorem rekindLanguage_elaborate {library : List (String × Module)} {module : Module} {language : LanguageDef.Source}
    (computed : elaborate library module = .ok language) : rekindLanguage language = language := by
  obtain ⟨_,_,_,basis,_,_,_,inferred,installed⟩ := elaborate_spec computed
  have fixed := rekindLanguage_normalized basis
  obtain ⟨same, rules, equations⟩ := inferSorts_rows (normalizeRule := rekindRule (normalizeSyntax basis))
    (normalizeEquation := rekindEquation (normalizeSyntax basis)) (fun _ _ => rfl) (fun _ _ => rfl) inferred
    (congrArg LanguageDef.Source.rewrites fixed) (congrArg LanguageDef.Source.equations fixed)
  obtain ⟨rules, equations⟩ := installed.rows (fun _ _ => rfl) (fun _ _ => rfl) rules equations
  apply rekindLanguage_eq_self
  · rw [rekindRule_congr (first := language) (installed.terms.trans same)]
    exact rules
  · rw [rekindEquation_congr (first := language) (installed.terms.trans same)]
    exact equations

/-! ## Reading literal kinds keeps the binder reading -/

section Binders

open Mettapedia.OSLF.MeTTaIL.CoreReduction (bindNames bindNamesList_eq_map bindNamesPremise bindNamesRule
  bindNamesEquation bindNamesLanguage etaLong etaLongPremise etaLongRule etaLongEquation etaLongLanguage paramsOf
  slotDepth)
open Mettapedia.OSLF.MeTTaIL.BinderReading
open Mettapedia.GSLT.LanguageDef.WellSorted (parameterType?)
open Mettapedia.GSLT.LanguageDef.EquationSortInference (collectionSort?)
open List (map_eq_self_iff)

variable (language : LanguageDef.Source)

theorem rekindArguments_cons (parameter : TermParam) (parameters : List TermParam) (argument : Pattern)
    (arguments : List Pattern) :
    rekindArguments language (parameter :: parameters) (argument :: arguments) =
      rekind language (parameterType? parameter) argument :: rekindArguments language parameters arguments := by
  rw [rekindArguments]; rfl

theorem rekindArguments_nil_left :
    ∀ arguments : List Pattern, rekindArguments language [] arguments = arguments.map (rekind language none)
  | [] => by rw [rekindArguments]; rfl
  | argument :: arguments => by
      rw [rekindArguments, List.map_cons]
      exact congrArg _ (rekindArguments_nil_left arguments)

/-- **Reading literal kinds keeps names bound**: it changes kinds only. -/
theorem bindNames_rekind (pattern : Pattern) :
    ∀ {names : List (Option String)} (expected : Option TypeExpr), bindNames names pattern = pattern →
      bindNames names (rekind language expected pattern) = rekind language expected pattern := by
  induction pattern using Pattern.inductionOn with
  | hbvar _ => intros; rfl
  | hfvar _ => intro names expected fixed; exact fixed
  | happly label arguments ih =>
      intro names expected fixed
      simp only [bindNames, bindNamesList_eq_map, Pattern.apply.injEq, true_and, map_eq_self_iff] at fixed
      have spec := rekindArguments_spec language (paramsOf language label) arguments
      rw [rekind]
      simp only [bindNames, bindNamesList_eq_map, Pattern.apply.injEq, true_and, map_eq_self_iff]
      intro read member
      obtain ⟨written, writtenMember, expected', rfl⟩ := exists_of_forall₂_mem spec member
      exact ih written writtenMember expected' (fixed written writtenMember)
  | hlambda binder body ih =>
      intro names expected fixed
      simp only [bindNames, Pattern.lambda.injEq, true_and] at fixed
      simp only [rekind, bindNames, ih _ fixed]
  | hmultiLambda arity binders body ih =>
      intro names expected fixed
      simp only [bindNames, Pattern.multiLambda.injEq, true_and] at fixed
      simp only [rekind, bindNames, Mettapedia.OSLF.MeTTaIL.CoreReduction.opened] at fixed ⊢
      rw [ih _ fixed]
  | hsubst body replacement ihBody ihReplacement =>
      intro names expected fixed
      simp only [bindNames, Pattern.subst.injEq] at fixed
      simp only [rekind, bindNames, ihBody _ fixed.1, ihReplacement _ fixed.2]
  | hcollection kind elements rest ih =>
      intro names expected fixed
      simp only [bindNames, bindNamesList_eq_map, Pattern.collection.injEq, true_and, and_true,
        map_eq_self_iff] at fixed
      rw [rekind]
      split <;>
        · simp only [bindNames, bindNamesList_eq_map, rekindList_eq_map, List.map_map, Pattern.collection.injEq,
            true_and, and_true]
          exact List.map_congr_left fun element member => ih element member _ (fixed element member)

/-- **Reading literal kinds keeps a pattern eta-long**: at a collection parameter both read the parameter's kind. -/
theorem etaLong_rekind (pattern : Pattern) :
    ∀ {depth : Nat} (expected : Option TypeExpr), etaLong language [] depth pattern = pattern →
      etaLong language [] depth (rekind language expected pattern) = rekind language expected pattern := by
  induction pattern using Pattern.inductionOn with
  | hbvar _ => intros; rfl
  | hfvar _ => intro depth expected fixed; exact fixed
  | happly label arguments ih =>
      intro depth expected fixed
      rw [etaLong_apply] at fixed
      rw [rekind, etaLong_apply]
      split at fixed
      · rename_i evaluation
        rw [ite_eq_left evaluation, etaScope_nil, etaList_eq_map]
        simp only [etaScope_nil, etaList_eq_map, Pattern.apply.injEq, true_and, map_eq_self_iff] at fixed
        simp only [Pattern.apply.injEq, true_and, map_eq_self_iff]
        intro read member
        obtain ⟨written, writtenMember, expected', rfl⟩ :=
          exists_of_forall₂_mem (rekindArguments_spec language (paramsOf language label) arguments) member
        exact ih written writtenMember expected' (fixed written writtenMember)
      · rename_i evaluation
        rw [ite_eq_right evaluation]
        simp only [Pattern.apply.injEq, true_and] at fixed ⊢
        clear evaluation
        generalize paramsOf language label = parameters at fixed ⊢
        induction arguments generalizing parameters with
        | nil => cases parameters <;> rfl
        | cons argument arguments inner =>
            have later := fun parameters => inner (fun other member => ih other (List.mem_cons_of_mem _ member))
              (parameters := parameters)
            cases parameters with
            | nil =>
                simp only [etaArguments_nil_left, map_eq_self_iff] at fixed
                rw [rekindArguments_nil_left, etaArguments_nil_left, List.map_map]
                exact List.map_congr_left fun written member => ih written member none (fixed written member)
            | cons parameter parameters =>
                rw [rekindArguments_cons]
                by_cases fills : FillsCollection parameter argument
                · obtain ⟨name, kind, element, written, elements, tail, rfl, rfl⟩ := fills
                  rw [etaArguments_fillsCollection, List.cons.injEq, Pattern.collection.injEq] at fixed
                  obtain ⟨⟨same, elementsFixed, -⟩, fixedRest⟩ := fixed
                  subst same
                  have whole := ih _ List.mem_cons_self (depth := 0) (some (.collection kind element))
                    (by simp only [etaLong, elementsFixed])
                  simp only [parameterType?, rekind, Option.bind_some, collectionSort?] at whole ⊢
                  simp only [etaLong, Pattern.collection.injEq, true_and, and_true] at whole
                  rw [etaArguments_fillsCollection, whole, later parameters fixedRest]
                · rw [etaArguments_of_not_fillsCollection language [] parameters arguments fills,
                    List.cons.injEq] at fixed
                  have read : ¬ FillsCollection parameter (rekind language (parameterType? parameter) argument) := by
                    rintro ⟨name, kind, element, written, elements, tail, same, computed⟩
                    obtain ⟨original, originalElements, rfl⟩ := rekind_eq_collection computed
                    exact fills ⟨name, kind, element, original, originalElements, tail, same, rfl⟩
                  rw [etaArguments_of_not_fillsCollection language [] parameters _ read,
                    ih _ List.mem_cons_self _ fixed.1, later parameters fixed.2]
  | hlambda binder body ih =>
      intro depth expected fixed
      simp only [etaLong, Pattern.lambda.injEq, true_and] at fixed
      simp only [rekind, etaLong, ih _ fixed]
  | hmultiLambda arity binders body ih =>
      intro depth expected fixed
      by_cases fills : binders.length = arity ∧ 0 < arity ∧ arity ≤ depth
      · rw [etaLong_multiLambda_of_le language fills] at fixed
        exact absurd fixed (nestBinders_ne_multiLambda (by
          intro empty; rw [empty] at fills; simp at fills; omega) _ _ _ _)
      · rw [etaLong_multiLambda_of_not language fills, Pattern.multiLambda.injEq] at fixed
        rw [rekind, etaLong_multiLambda_of_not language fills, ih _ fixed.2.2]
  | hsubst body replacement ihBody ihReplacement =>
      intro depth expected fixed
      simp only [etaLong, Pattern.subst.injEq] at fixed
      simp only [rekind, etaLong, ihBody _ fixed.1, ihReplacement _ fixed.2]
  | hcollection kind elements rest ih =>
      intro depth expected fixed
      simp only [etaLong, etaList_eq_map, Pattern.collection.injEq, true_and, and_true, map_eq_self_iff] at fixed
      rw [rekind]
      split <;>
        · simp only [etaLong, etaList_eq_map, rekindList_eq_map, List.map_map, Pattern.collection.injEq, true_and,
            and_true]
          exact List.map_congr_left fun element member => ih element member _ (fixed element member)

theorem bindNamesPremise_rekindPremise : ∀ {premise : Premise}, bindNamesPremise premise = premise →
    bindNamesPremise (rekindPremise language premise) = rekindPremise language premise
  | .freshness condition, fixed => by
      simp only [bindNamesPremise, Premise.freshness.injEq] at fixed
      simp only [rekindPremise, bindNamesPremise, bindNames_rekind language _ none
        (congrArg FreshnessCondition.term fixed)]
  | .congruence _ _, fixed => by
      simp only [bindNamesPremise, Premise.congruence.injEq] at fixed
      simp only [rekindPremise, bindNamesPremise, bindNames_rekind language _ none fixed.1,
        bindNames_rekind language _ none fixed.2]
  | .scopedStep _, _ => rfl
  | .relationQuery _ arguments, fixed => by
      simp only [bindNamesPremise, Premise.relationQuery.injEq, true_and, map_eq_self_iff] at fixed
      simp only [rekindPremise, bindNamesPremise, rekindList_eq_map, List.map_map, Premise.relationQuery.injEq,
        true_and]
      exact List.map_congr_left fun argument member => bindNames_rekind language argument none (fixed argument member)
  | .forAll _ _ body, fixed => by
      simp only [bindNamesPremise, Premise.forAll.injEq, true_and] at fixed
      simp only [rekindPremise, bindNamesPremise, bindNamesPremise_rekindPremise fixed]

theorem etaLongPremise_rekindPremise : ∀ {premise : Premise}, etaLongPremise language [] premise = premise →
    etaLongPremise language [] (rekindPremise language premise) = rekindPremise language premise
  | .freshness _, _ => rfl
  | .congruence _ _, fixed => by
      simp only [etaLongPremise, Premise.congruence.injEq] at fixed
      simp only [rekindPremise, etaLongPremise, etaLong_rekind language _ none fixed.1,
        etaLong_rekind language _ none fixed.2]
  | .scopedStep _, _ => rfl
  | .relationQuery _ arguments, fixed => by
      simp only [etaLongPremise, Premise.relationQuery.injEq, true_and, map_eq_self_iff] at fixed
      simp only [rekindPremise, etaLongPremise, rekindList_eq_map, List.map_map, Premise.relationQuery.injEq,
        true_and]
      exact List.map_congr_left fun argument member => etaLong_rekind language argument none (fixed argument member)
  | .forAll _ _ body, fixed => by
      simp only [etaLongPremise, Premise.forAll.injEq, true_and] at fixed
      simp only [rekindPremise, etaLongPremise, etaLongPremise_rekindPremise fixed]

end Binders

open Mettapedia.OSLF.MeTTaIL.CoreReduction (bindNamesRule bindNamesEquation bindNamesLanguage etaLongRule
  etaLongEquation etaLongLanguage)
open Mettapedia.OSLF.MeTTaIL.BinderReading (bindNamesLanguage_eq_self bindNamesLanguage_bindNamesLanguage
  bindNamesLanguage_explicitSubstLanguage etaLongLanguage_eq_self etaLongLanguage_etaLongLanguage
  etaLongLanguage_bindNamesLanguage etaLongLanguage_explicitSubstLanguage etaLongRule_eq_self etaLongEquation_eq_self
  etaLong_of_etaLongRule etaLong_of_etaLongEquation etaLongRule_congr etaLongEquation_congr)

/-- **Reading literal kinds keeps a language's names bound.** -/
theorem bindNamesLanguage_rekindLanguage {language : LanguageDef.Source} (fixed : bindNamesLanguage language = language) :
    bindNamesLanguage (rekindLanguage language) = rekindLanguage language := by
  have rules := congrArg LanguageDef.Source.rewrites fixed
  have equations := congrArg LanguageDef.Source.equations fixed
  simp only [bindNamesLanguage, List.map_eq_self_iff] at rules equations
  apply bindNamesLanguage_eq_self
  · simp only [rekindLanguage]
    refine (List.map_eq_self_iff).mpr fun read member => ?_
    obtain ⟨rule, inside, rfl⟩ := List.mem_map.mp member
    have premises := congrArg RewriteRule.premises (rules rule inside)
    have left := congrArg RewriteRule.left (rules rule inside)
    have right := congrArg RewriteRule.right (rules rule inside)
    simp only [bindNamesRule, List.map_eq_self_iff] at premises left right
    simp only [bindNamesRule, rekindRule, bindNames_rekind language _ none left,
      bindNames_rekind language _ none right, List.map_map, RewriteRule.mk.injEq, and_true, true_and]
    exact List.map_congr_left fun premise member =>
      bindNamesPremise_rekindPremise language (premises premise member)
  · simp only [rekindLanguage]
    refine (List.map_eq_self_iff).mpr fun read member => ?_
    obtain ⟨equation, inside, rfl⟩ := List.mem_map.mp member
    have premises := congrArg Equation.premises (equations equation inside)
    have left := congrArg Equation.left (equations equation inside)
    have right := congrArg Equation.right (equations equation inside)
    simp only [bindNamesEquation, List.map_eq_self_iff] at premises left right
    simp only [bindNamesEquation, rekindEquation, bindNames_rekind language _ none left,
      bindNames_rekind language _ none right, List.map_map, Equation.mk.injEq, and_true, true_and]
    exact List.map_congr_left fun premise member =>
      bindNamesPremise_rekindPremise language (premises premise member)

/-- **Reading literal kinds keeps a language eta-long.** -/
theorem etaLongLanguage_rekindLanguage {language : LanguageDef.Source} (fixed : etaLongLanguage language = language) :
    etaLongLanguage (rekindLanguage language) = rekindLanguage language := by
  have rules := congrArg LanguageDef.Source.rewrites fixed
  have equations := congrArg LanguageDef.Source.equations fixed
  simp only [etaLongLanguage, List.map_eq_self_iff] at rules equations
  apply etaLongLanguage_eq_self
  · rw [etaLongRule_congr (first := rekindLanguage language) (second := language) rfl]
    simp only [rekindLanguage]
    refine (List.map_eq_self_iff).mpr fun read member => ?_
    obtain ⟨rule, inside, rfl⟩ := List.mem_map.mp member
    obtain ⟨left, right, premises⟩ := etaLong_of_etaLongRule language (rules rule inside)
    apply etaLongRule_eq_self
    · exact etaLong_rekind language _ none left
    · exact etaLong_rekind language _ none right
    · intro premise inPremises
      obtain ⟨premise, premiseInside, rfl⟩ := List.mem_map.mp inPremises
      exact etaLongPremise_rekindPremise language (premises premise premiseInside)
  · rw [etaLongEquation_congr (first := rekindLanguage language) (second := language) rfl]
    simp only [rekindLanguage]
    refine (List.map_eq_self_iff).mpr fun read member => ?_
    obtain ⟨equation, inside, rfl⟩ := List.mem_map.mp member
    obtain ⟨left, right, premises⟩ := etaLong_of_etaLongEquation language (equations equation inside)
    apply etaLongEquation_eq_self
    · exact etaLong_rekind language _ none left
    · exact etaLong_rekind language _ none right
    · intro premise inPremises
      obtain ⟨premise, premiseInside, rfl⟩ := List.mem_map.mp inPremises
      exact etaLongPremise_rekindPremise language (premises premise premiseInside)

/-- **The language a module value denotes has its binder names bound.** -/
theorem bindNamesLanguage_normalized (l : LanguageDef.Source) :
    bindNamesLanguage (normalizeSyntax l) = normalizeSyntax l :=
  bindNamesLanguage_rekindLanguage (bindNamesLanguage_explicitSubstLanguage (bindNamesLanguage_bindNamesLanguage _))

/-- **The language a module value denotes is eta-long.** -/
theorem etaLongLanguage_normalized (l : LanguageDef.Source) :
    etaLongLanguage (normalizeSyntax l) = normalizeSyntax l :=
  etaLongLanguage_rekindLanguage (etaLongLanguage_explicitSubstLanguage
    (etaLongLanguage_bindNamesLanguage (etaLongLanguage_etaLongLanguage _)))

/-- **An elaborated module's binder names used in their bodies are the binders.** -/
theorem bindNamesLanguage_elaborate {library : List (String × Module)} {module : Module} {language : LanguageDef.Source}
    (computed : elaborate library module = .ok language) : bindNamesLanguage language = language := by
  obtain ⟨_,_,_,basis,_,_,_,inferred,installed⟩ := elaborate_spec computed
  have fixed := bindNamesLanguage_normalized basis
  obtain ⟨_, rules, equations⟩ := inferSorts_rows (fun _ _ => rfl) (fun _ _ => rfl) inferred
    (congrArg LanguageDef.Source.rewrites fixed) (congrArg LanguageDef.Source.equations fixed)
  obtain ⟨rules, equations⟩ := installed.rows (fun _ _ => rfl) (fun _ _ => rfl) rules equations
  exact bindNamesLanguage_eq_self rules equations

/-- **An elaborated module's abstraction slots are eta-long.** -/
theorem etaLongLanguage_elaborate {library : List (String × Module)} {module : Module} {language : LanguageDef.Source}
    (computed : elaborate library module = .ok language) : etaLongLanguage language = language := by
  obtain ⟨_,_,_,basis,_,_,_,inferred,installed⟩ := elaborate_spec computed
  have fixed := etaLongLanguage_normalized basis
  obtain ⟨same, rules, equations⟩ := inferSorts_rows (normalizeRule := etaLongRule (normalizeSyntax basis))
    (normalizeEquation := etaLongEquation (normalizeSyntax basis)) (fun _ _ => rfl) (fun _ _ => rfl) inferred
    (congrArg LanguageDef.Source.rewrites fixed) (congrArg LanguageDef.Source.equations fixed)
  obtain ⟨rules, equations⟩ := installed.rows (fun _ _ => rfl) (fun _ _ => rfl) rules equations
  apply etaLongLanguage_eq_self
  · rw [etaLongRule_congr (first := language) (installed.terms.trans same)]
    exact rules
  · rw [etaLongEquation_congr (first := language) (installed.terms.trans same)]
    exact equations


/-- **An elaborated module's grammar is the core's**: elaboration declares its constructors as the core does
(`CoreReduction.canonicalGrammar`), and sort inference keeps the grammar. -/
theorem canonicalGrammar_elaborate {library : List (String × Module)} {module : Module} {language : LanguageDef.Source}
    (computed : elaborate library module = .ok language) :
    Mettapedia.OSLF.MeTTaIL.CoreReduction.canonicalGrammar language = language := by
  obtain ⟨_,_,_,basis,_,_,_,inferred,installed⟩ := elaborate_spec computed
  obtain ⟨same, -, -⟩ := inferSorts_rows (normalizeRule := id) (normalizeEquation := id) (fun _ _ => rfl)
    (fun _ _ => rfl) inferred (List.map_id _) (List.map_id _)
  have grammar : (normalizeSyntax basis).terms.map Mettapedia.OSLF.MeTTaIL.CoreReduction.canonicalGrammarRule =
      (normalizeSyntax basis).terms := by
    have fixed := Mettapedia.OSLF.MeTTaIL.CoreReduction.canonicalGrammar_canonicalGrammar basis
    exact congrArg LanguageDef.Source.terms fixed
  show { language with terms := language.terms.map Mettapedia.OSLF.MeTTaIL.CoreReduction.canonicalGrammarRule } = language
  rw [installed.terms.trans same, grammar, ← installed.terms.trans same]

/-- **The core reads an elaborated rule's sides as they stand**, at the grammar it reads (`reduce` reads the core's
grammar, which is the elaborated one: `canonicalGrammar_elaborate`), with their binder names. An elaborated side is
eta-long, so none of the rule's metavariables stands for an abstraction (`etaLongLanguage_elaborate`); it is in the
representation of its terms (`BareCollectionSpelling.unwrapLanguage_elaborate`), its binder names used in their bodies
are the binders (`bindNamesLanguage_elaborate`), and its applications are explicit substitutions
(`explicitSubstLanguage_elaborate`), so no application of an abstraction is left in it
(`ExplicitSubstitution.noAbstractionApplied_explicitSubst`) and the core's beta-normalization keeps it
(`ExplicitSubstitution.betaNormal_of_noAbstractionApplied`). -/
theorem coreRow_elaborate {library : List (String × Module)} {module : Module} {language : LanguageDef.Source}
    (computed : elaborate library module = .ok language) {rule : RewriteRule} (member : rule ∈ language.rewrites) :
    (Mettapedia.OSLF.MeTTaIL.CoreReduction.coreRow (Mettapedia.OSLF.MeTTaIL.CoreReduction.canonicalGrammar language)
        ⟨rule.name, rule.typeContext, rule.premises, rule.left, rule.right, .rewrite⟩).left = rule.left ∧
      (Mettapedia.OSLF.MeTTaIL.CoreReduction.coreRow (Mettapedia.OSLF.MeTTaIL.CoreReduction.canonicalGrammar language)
        ⟨rule.name, rule.typeContext, rule.premises, rule.left, rule.right, .rewrite⟩).right = rule.right := by
  rw [canonicalGrammar_elaborate computed]
  have eta : etaLongRule language rule = rule :=
    (List.map_eq_self_iff.mp (congrArg LanguageDef.Source.rewrites (etaLongLanguage_elaborate computed))) rule member
  have bound : bindNamesRule rule = rule :=
    (List.map_eq_self_iff.mp (congrArg LanguageDef.Source.rewrites (bindNamesLanguage_elaborate computed))) rule member
  have explicit : explicitSubstRule rule = rule :=
    (List.map_eq_self_iff.mp (congrArg LanguageDef.Source.rewrites (explicitSubstLanguage_elaborate computed))) rule member
  have unwrapped : Mettapedia.OSLF.MeTTaIL.CoreReduction.unwrapRule
      (Mettapedia.OSLF.MeTTaIL.CoreReduction.bareLabels language) rule = rule :=
    (List.map_eq_self_iff.mp (congrArg LanguageDef.Source.rewrites
      (BareCollectionSpelling.unwrapLanguage_elaborate computed))) rule member
  obtain ⟨etaLeft, etaRight, -⟩ := etaLong_of_etaLongRule language eta
  have noSlots := Mettapedia.OSLF.MeTTaIL.BinderReading.slotDepths_of_etaLong language rule.left etaLeft
  have boundLeft : Mettapedia.OSLF.MeTTaIL.CoreReduction.bindNames [] rule.left = rule.left :=
    congrArg RewriteRule.left bound
  have boundRight : Mettapedia.OSLF.MeTTaIL.CoreReduction.bindNames [] rule.right = rule.right :=
    congrArg RewriteRule.right bound
  have explicitLeft : Mettapedia.OSLF.MeTTaIL.CoreReduction.explicitSubst rule.left = rule.left :=
    congrArg RewriteRule.left explicit
  have explicitRight : Mettapedia.OSLF.MeTTaIL.CoreReduction.explicitSubst rule.right = rule.right :=
    congrArg RewriteRule.right explicit
  have leftBeta : Mettapedia.OSLF.MeTTaIL.CoreReduction.betaNormal rule.left = rule.left :=
    Mettapedia.OSLF.MeTTaIL.ExplicitSubstitution.betaNormal_of_noAbstractionApplied _
      (explicitLeft ▸ Mettapedia.OSLF.MeTTaIL.ExplicitSubstitution.noAbstractionApplied_explicitSubst _)
  have rightBeta : Mettapedia.OSLF.MeTTaIL.CoreReduction.betaNormal rule.right = rule.right :=
    Mettapedia.OSLF.MeTTaIL.ExplicitSubstitution.betaNormal_of_noAbstractionApplied _
      (explicitRight ▸ Mettapedia.OSLF.MeTTaIL.ExplicitSubstitution.noAbstractionApplied_explicitSubst _)
  have unwrappedLeft : Mettapedia.OSLF.MeTTaIL.CoreReduction.unwrap
      (Mettapedia.OSLF.MeTTaIL.CoreReduction.bareLabels language) rule.left = rule.left :=
    congrArg RewriteRule.left unwrapped
  have unwrappedRight : Mettapedia.OSLF.MeTTaIL.CoreReduction.unwrap
      (Mettapedia.OSLF.MeTTaIL.CoreReduction.bareLabels language) rule.right = rule.right :=
    congrArg RewriteRule.right unwrapped
  show Mettapedia.OSLF.MeTTaIL.CoreReduction.resolve []
        (Mettapedia.OSLF.MeTTaIL.CoreReduction.coreSpelling language
          (Mettapedia.OSLF.MeTTaIL.CoreReduction.slotDepths language 0 rule.left) rule.left) = _ ∧
      Mettapedia.OSLF.MeTTaIL.CoreReduction.resolve []
        (Mettapedia.OSLF.MeTTaIL.CoreReduction.coreSpelling language
          (Mettapedia.OSLF.MeTTaIL.CoreReduction.slotDepths language 0 rule.left) rule.right) = _
  rw [noSlots]
  simp only [Mettapedia.OSLF.MeTTaIL.CoreReduction.coreSpelling, Mettapedia.OSLF.MeTTaIL.CoreReduction.resolve,
    etaLeft, etaRight, leftBeta, rightBeta, unwrappedLeft, unwrappedRight, boundLeft, boundRight, explicitLeft,
    explicitRight, and_self]

/-- **The core reads an elaborated equation's sides as they stand**, with their binder names, as it reads a rule's
(`coreRow_elaborate`). -/
theorem coreRow_elaborate_equation {library : List (String × Module)} {module : Module} {language : LanguageDef.Source}
    (computed : elaborate library module = .ok language) {rule : Equation} (member : rule ∈ language.equations) :
    (Mettapedia.OSLF.MeTTaIL.CoreReduction.coreRow (Mettapedia.OSLF.MeTTaIL.CoreReduction.canonicalGrammar language)
        ⟨rule.name, rule.typeContext, rule.premises, rule.left, rule.right, .equation⟩).left = rule.left ∧
      (Mettapedia.OSLF.MeTTaIL.CoreReduction.coreRow (Mettapedia.OSLF.MeTTaIL.CoreReduction.canonicalGrammar language)
        ⟨rule.name, rule.typeContext, rule.premises, rule.left, rule.right, .equation⟩).right = rule.right := by
  rw [canonicalGrammar_elaborate computed]
  have eta : etaLongEquation language rule = rule :=
    (List.map_eq_self_iff.mp (congrArg LanguageDef.Source.equations (etaLongLanguage_elaborate computed))) rule member
  have bound : bindNamesEquation rule = rule :=
    (List.map_eq_self_iff.mp (congrArg LanguageDef.Source.equations (bindNamesLanguage_elaborate computed))) rule member
  have explicit : explicitSubstEquation rule = rule :=
    (List.map_eq_self_iff.mp (congrArg LanguageDef.Source.equations (explicitSubstLanguage_elaborate computed))) rule member
  have unwrapped : Mettapedia.OSLF.MeTTaIL.CoreReduction.unwrapEquation
      (Mettapedia.OSLF.MeTTaIL.CoreReduction.bareLabels language) rule = rule :=
    (List.map_eq_self_iff.mp (congrArg LanguageDef.Source.equations
      (BareCollectionSpelling.unwrapLanguage_elaborate computed))) rule member
  obtain ⟨etaLeft, etaRight, -⟩ := etaLong_of_etaLongEquation language eta
  have noSlots := Mettapedia.OSLF.MeTTaIL.BinderReading.slotDepths_of_etaLong language rule.left etaLeft
  have boundLeft : Mettapedia.OSLF.MeTTaIL.CoreReduction.bindNames [] rule.left = rule.left :=
    congrArg Equation.left bound
  have boundRight : Mettapedia.OSLF.MeTTaIL.CoreReduction.bindNames [] rule.right = rule.right :=
    congrArg Equation.right bound
  have explicitLeft : Mettapedia.OSLF.MeTTaIL.CoreReduction.explicitSubst rule.left = rule.left :=
    congrArg Equation.left explicit
  have explicitRight : Mettapedia.OSLF.MeTTaIL.CoreReduction.explicitSubst rule.right = rule.right :=
    congrArg Equation.right explicit
  have leftBeta : Mettapedia.OSLF.MeTTaIL.CoreReduction.betaNormal rule.left = rule.left :=
    Mettapedia.OSLF.MeTTaIL.ExplicitSubstitution.betaNormal_of_noAbstractionApplied _
      (explicitLeft ▸ Mettapedia.OSLF.MeTTaIL.ExplicitSubstitution.noAbstractionApplied_explicitSubst _)
  have rightBeta : Mettapedia.OSLF.MeTTaIL.CoreReduction.betaNormal rule.right = rule.right :=
    Mettapedia.OSLF.MeTTaIL.ExplicitSubstitution.betaNormal_of_noAbstractionApplied _
      (explicitRight ▸ Mettapedia.OSLF.MeTTaIL.ExplicitSubstitution.noAbstractionApplied_explicitSubst _)
  have unwrappedLeft : Mettapedia.OSLF.MeTTaIL.CoreReduction.unwrap
      (Mettapedia.OSLF.MeTTaIL.CoreReduction.bareLabels language) rule.left = rule.left :=
    congrArg Equation.left unwrapped
  have unwrappedRight : Mettapedia.OSLF.MeTTaIL.CoreReduction.unwrap
      (Mettapedia.OSLF.MeTTaIL.CoreReduction.bareLabels language) rule.right = rule.right :=
    congrArg Equation.right unwrapped
  show Mettapedia.OSLF.MeTTaIL.CoreReduction.resolve []
        (Mettapedia.OSLF.MeTTaIL.CoreReduction.coreSpelling language
          (Mettapedia.OSLF.MeTTaIL.CoreReduction.slotDepths language 0 rule.left) rule.left) = _ ∧
      Mettapedia.OSLF.MeTTaIL.CoreReduction.resolve []
        (Mettapedia.OSLF.MeTTaIL.CoreReduction.coreSpelling language
          (Mettapedia.OSLF.MeTTaIL.CoreReduction.slotDepths language 0 rule.left) rule.right) = _
  rw [noSlots]
  simp only [Mettapedia.OSLF.MeTTaIL.CoreReduction.coreSpelling, Mettapedia.OSLF.MeTTaIL.CoreReduction.resolve,
    etaLeft, etaRight, leftBeta, rightBeta, unwrappedLeft, unwrappedRight, boundLeft, boundRight, explicitLeft,
    explicitRight, and_self]

/-! ## The declarations of an elaborated language -/

/-- Literal agreement with the standalone core's storage convention uses
a separate condition. Its reader has an empty relation signature table
and canonicalizes explicit capture declarations. Source admission can
also retain an explicitly supplied declaration on an already erased row. -/
theorem elaborate_declarations {library : List (String × Module)} {module : Module} {language : LanguageDef.Source}
    (computed : elaborate library module = .ok language) {core : Mettapedia.OSLF.MeTTaIL.CoreLanguageDef}
    (cored : language.toCore = .ok core) (canonical : withReadDeclarations language = language) :
    List.Forall₂
        (fun rule reduced => rule.bindings = Mettapedia.OSLF.MeTTaIL.CoreReduction.sourceDeclaration rule reduced)
        language.rewrites core.language.rewrites ∧
      List.Forall₂ (fun equation reduced => equation.bindings =
          Mettapedia.OSLF.MeTTaIL.CoreReduction.sourceDeclaration
            (Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution.orientedRule equation .forward)
            (Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution.orientedRule reduced .forward))
        language.equations core.language.equations := by
  obtain ⟨named, original, projected⟩ := Mettapedia.OSLF.MeTTaIL.CoreReduction.present_of_toCore cored
  have declared := Mettapedia.OSLF.MeTTaIL.CoreReduction.withReadDeclarations_core language
    (fun rule inside read hr => by
      obtain ⟨hl,hh⟩ := coreRow_elaborate computed inside
      obtain ⟨rl,rh⟩ := Mettapedia.OSLF.MeTTaIL.CoreReduction.readRewrite_sides _ hr
      exact ⟨rl.trans hl,rh.trans hh⟩)
    (fun equation inside read hr => by
      obtain ⟨hl,hh⟩ := coreRow_elaborate_equation computed inside
      obtain ⟨rl,rh⟩ := Mettapedia.OSLF.MeTTaIL.CoreReduction.readEquation_sides _ hr
      exact ⟨rl.trans hl,rh.trans hh⟩) canonical original
  rw [core.emitted,← projected]
  open Mettapedia.OSLF.MeTTaIL in
    simp only [OrderedQueries.language,CoreReduction.comparison,List.forall₂_map_right_iff]
  constructor
  · refine declared.1.imp ?_
    intro r s h
    open Mettapedia.OSLF.MeTTaIL in
      simpa only [CoreReduction.sourceDeclaration, OrderedQueries.canonical,
        CoreReduction.declaration_erase] using h
  · refine declared.2.imp ?_
    intro r s h
    open Mettapedia.OSLF.MeTTaIL ScopedEquationExecution in
      change r.bindings = CoreReduction.sourceDeclaration (orientedRule r .forward)
        (OrderedQueries.rule _ (orientedRule (CoreReduction.compareEquation s) .forward))
      rw [CoreReduction.sourceDeclaration, OrderedQueries.canonical]
      exact h.trans (congrArg (Mettapedia.OSLF.MeTTaIL.CoreReduction.fromCore (orientedRule r .forward))
        (Mettapedia.OSLF.MeTTaIL.CoreReduction.declaration_erase (orientedRule s .forward)).symm)

/-- For canonical storage a theorem about the presentation with its
standalone core's declarations applies directly to the selected source. -/
theorem withCoreDeclarations_elaborate {library : List (String × Module)} {module : Module} {language : LanguageDef.Source}
    (computed : elaborate library module = .ok language) {core : Mettapedia.OSLF.MeTTaIL.CoreLanguageDef}
    (cored : language.toCore = .ok core) (canonical : withReadDeclarations language = language) :
    Mettapedia.OSLF.MeTTaIL.CoreReduction.withCoreDeclarations language core.language = language :=
  Mettapedia.OSLF.MeTTaIL.CoreReduction.withCoreDeclarations_self (elaborate_declarations computed cored canonical).1
    (elaborate_declarations computed cored canonical).2

/-! ## Nothing is lost -/

section Kept

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source} {free : FreeTypeContext}
  {rules : List RewriteRule} {equations : List Equation}

mutual
  /-- **A sorted step reads only typed rules**: a language with other rules and equations, among them every rule of
  the language with a typing, takes every sorted step the language takes, for a base evaluator that does not read the
  rows. -/
  theorem sortedStepAt_of_typed_kept
      (kept : ∀ rule ∈ language.rewrites, ∀ scope type, RuleTyping language rule scope type → rule ∈ rules)
      (independent : ∀ bindings premise,
        base { language with «rewrites» := rules, «equations» := equations } bindings premise =
          base language bindings premise)
      {fuel : Nat} {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern} :
      SortedStepAt base language free fuel bound type source target →
        SortedStepAt base { language with «rewrites» := rules, «equations» := equations } free fuel bound type
          source target
    | @SortedStepAt.rule _ _ _ _ _ _ _ _ rule scope _ _ member matched premises typing sorted spliced applied =>
        .rule (kept rule member scope _ typing) matched
          (sortedPremisesAt_of_typed_kept kept independent premises)
          ⟨scopedHasType_of_terms_eq (first := language)
              (second := { language with «rewrites» := rules, «equations» := equations }) rfl typing.left,
            scopedHasType_of_terms_eq (first := language)
              (second := { language with «rewrites» := rules, «equations» := equations }) rfl typing.right,
            typing.canonical⟩
          (fun name type declared =>
            let typed := sorted name type declared
            ⟨WellSorted.HasType.of_terms_subset (source := language)
              (target := { language with «rewrites» := rules, «equations» := equations })
              (fun _ inside => inside) typed.1, typed.2⟩)
          spliced applied

  theorem sortedPremisesAt_of_typed_kept
      (kept : ∀ rule ∈ language.rewrites, ∀ scope type, RuleTyping language rule scope type → rule ∈ rules)
      (independent : ∀ bindings premise,
        base { language with «rewrites» := rules, «equations» := equations } bindings premise =
          base language bindings premise)
      {fuel : Nat} {bindings : Bindings} {premises : List Premise} {final : Bindings} :
      SortedPremisesAt base language free fuel bindings premises final →
        SortedPremisesAt base { language with «rewrites» := rules, «equations» := equations } free fuel bindings
          premises final
    | .nil _ => .nil _
    | .cons head tail =>
        .cons (sortedPremiseAt_of_typed_kept kept independent head)
          (sortedPremisesAt_of_typed_kept kept independent tail)

  theorem sortedPremiseAt_of_typed_kept
      (kept : ∀ rule ∈ language.rewrites, ∀ scope type, RuleTyping language rule scope type → rule ∈ rules)
      (independent : ∀ bindings premise,
        base { language with «rewrites» := rules, «equations» := equations } bindings premise =
          base language bindings premise)
      {fuel : Nat} {bindings : Bindings} {premise : Premise} {result : Bindings} :
      SortedPremiseAt base language free fuel bindings premise result →
        SortedPremiseAt base { language with «rewrites» := rules, «equations» := equations } free fuel bindings
          premise result
    | .freshness answered => .freshness (by rw [independent]; exact answered)
    | .relationQuery answered => .relationQuery (by rw [independent]; exact answered)
    | .forAll found elements => .forAll found (sortedForAllAt_of_typed_kept kept independent elements)
    | .congruence step matched merged =>
        .congruence (sortedStepAt_of_typed_kept kept independent step) matched merged
    | .scopedRoot unscoped formed step matched merged =>
        .scopedRoot unscoped
          ⟨WellSorted.HasType.of_terms_subset (source := language)
            (target := { language with «rewrites» := rules, «equations» := equations })
            (fun _ inside => inside) formed.1, formed.2⟩
          (sortedStepAt_of_typed_kept kept independent step) matched merged

  theorem sortedForAllAt_of_typed_kept
      (kept : ∀ rule ∈ language.rewrites, ∀ scope type, RuleTyping language rule scope type → rule ∈ rules)
      (independent : ∀ bindings premise,
        base { language with «rewrites» := rules, «equations» := equations } bindings premise =
          base language bindings premise)
      {fuel : Nat} {bindings : Bindings} {parameter : String} {body : Premise} {elements : List Pattern} :
      SortedForAllAt base language free fuel bindings parameter body elements →
        SortedForAllAt base { language with «rewrites» := rules, «equations» := equations } free fuel bindings
          parameter body elements
    | .nil => .nil
    | .cons head tail =>
        .cons (sortedPremiseAt_of_typed_kept kept independent head)
          (sortedForAllAt_of_typed_kept kept independent tail)
end

end Kept

/-- **Kind separated**: reading the kinds changes only rules a side of which has a literal at another kind, rules
which have no typing (`CollectionLiteralKinds.not_ruleTyping_of_kindMismatch`). -/
def KindSeparated (language : LanguageDef.Source) : Prop :=
  ∀ rule ∈ language.rewrites, rekindRule language rule = rule ∨
    kindMismatch language none rule.left = true ∨ kindMismatch language none rule.right = true

/-- Whether a language is kind separated, rule by rule. -/
def checkKindSeparated (language : LanguageDef.Source) : Bool :=
  language.rewrites.all fun rule => decide (rekindRule language rule = rule) ||
    kindMismatch language none rule.left || kindMismatch language none rule.right

theorem kindSeparated_of_check {language : LanguageDef.Source} (checked : checkKindSeparated language = true) :
    KindSeparated language := by
  intro rule member
  have holds := List.all_eq_true.mp checked rule member
  simp only [Bool.or_eq_true, decide_eq_true_eq] at holds
  rcases holds with (fixed | left) | right
  · exact .inl fixed
  · exact .inr (.inl left)
  · exact .inr (.inr right)

/-- **Nothing is lost**: when reading the kinds changes only rules a side of which has a literal at another kind,
every sorted step of a valid language is a sorted step of its reading, for a base evaluator that does not read the
rows. -/
theorem sortedStepAt_rekindLanguage {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    {free : FreeTypeContext} (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (separated : KindSeparated language)
    (independent : ∀ bindings premise,
      base (rekindLanguage language) bindings premise = base language bindings premise)
    {fuel : Nat} {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern}
    (step : SortedStepAt base language free fuel bound type source target) :
    SortedStepAt base (rekindLanguage language) free fuel bound type source target :=
  sortedStepAt_of_typed_kept (rules := language.rewrites.map (rekindRule language))
    (equations := language.equations.map (rekindEquation language))
    (fun rule member _ _ typing => by
      have fixed : rekindRule language rule = rule := (separated rule member).resolve_right fun sides => by
        rw [scopedHasType_kindMismatch valid choice typing.left (.inl rfl),
          scopedHasType_kindMismatch valid choice typing.right (.inl rfl)] at sides
        simp at sides
      exact fixed ▸ List.mem_map_of_mem member)
    independent step

/-- The engine's base evaluator does not read the rows, so **nothing is lost** under it. -/
theorem sortedStepAt_rekindLanguage_engine {relEnv : Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv}
    {language : LanguageDef.Source} {free : FreeTypeContext} (valid : language.validate = [])
    (choice : CollectionChoiceDeterministic language) (separated : KindSeparated language) {fuel : Nat}
    {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern}
    (step : SortedStepAt (Mettapedia.OSLF.MeTTaIL.ContextualStep.engineBasePremises relEnv) language free fuel bound
      type source target) :
    SortedStepAt (Mettapedia.OSLF.MeTTaIL.ContextualStep.engineBasePremises relEnv) (rekindLanguage language) free
      fuel bound type source target :=
  sortedStepAt_rekindLanguage valid choice separated
    (fun bindings premise => Mettapedia.OSLF.MeTTaIL.ContextualStep.engineBasePremises_language_independent relEnv
      _ _ bindings premise) step

/-- **A rule whose left side has a literal at another kind types its redexes vacuously**: no object term is one. -/
theorem ruleTypesRedexes_of_kindMismatch {signatures : List LogicRelationDecl} {language : LanguageDef.Source}
    (valid : language.validate = []) (choice : CollectionChoiceDeterministic language) {free : FreeTypeContext}
    {contexts : Set (List TypeExpr)} {rule : RewriteRule} (mismatched : kindMismatch language none rule.left = true) :
    SortedRewriting.RuleTypesRedexes signatures language free contexts rule := by
  intro _ _ _ _ _ sourceObject matched
  have reflected := matchRel_kindMismatch matched mismatched
  rw [hasType_kindMismatch valid choice sourceObject.1 (.inl rfl)] at reflected
  cases reflected

/-- **Nothing is lost on object terms.** For a valid presentation that types its redexes, under a sorted base
evaluator that does not read the rows, every reference step from an object term is a reference step of the
presentation's reading of literal kinds, when the reading changes only rules a side of which has a literal at another
kind. -/
theorem step_rekindLanguage {signatures : List LogicRelationDecl} {base : BasePremiseEvaluator}
    {language : LanguageDef.Source} (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    {free : FreeTypeContext} {contexts : Set (List TypeExpr)}
    (evaluator : SortedRewriting.SortedEvaluator signatures base language free)
    (presentation : SortedRewriting.TypesRedexes signatures language free contexts)
    (separated : KindSeparated language)
    (independent : ∀ bindings premise,
      base (rekindLanguage language) bindings premise = base language bindings premise)
    {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern} (inContext : bound ∈ contexts)
    (sourceObject : WellSorted.OpenPatternWellSorted language free bound type source)
    (step : Mettapedia.OSLF.MeTTaIL.ContextualStep.Step base language source target) :
    Mettapedia.OSLF.MeTTaIL.ContextualStep.Step base (rekindLanguage language) source target :=
  let ⟨fuel, sorted⟩ :=
    (SortedRewriting.step_iff_sortedStep valid choice evaluator presentation inContext sourceObject).mp step
  SortedRewriting.step_of_sortedStep ⟨fuel, sortedStepAt_rekindLanguage valid choice separated independent sorted⟩

#print axioms inferSorts_rows
#print axioms explicitSubstLanguage_elaborate
#print axioms rekindLanguage_elaborate
#print axioms bindNamesLanguage_elaborate
#print axioms etaLongLanguage_elaborate
#print axioms coreRow_elaborate
#print axioms coreRow_elaborate_equation
#print axioms sortedStepAt_of_typed_kept
#print axioms sortedStepAt_rekindLanguage
#print axioms sortedStepAt_rekindLanguage_engine
#print axioms ruleTypesRedexes_of_kindMismatch
#print axioms step_rekindLanguage

end Mettapedia.GSLT.LanguageDef.ModuleSource.ElaboratedRows
