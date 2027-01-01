module

public import Mettapedia.OSLF.MeTTaIL.ExplicitSubstitution
public import Mettapedia.Data.List.MapFixed

/-!
# The binder reading of rows

The core reads the binders of a row in two ways that read no sorts, and module elaboration writes its rows so
(`ModuleSource.represent`).

**Bound names.** In the locally nameless representation a binder's name used in its body is that binder's de Bruijn
index (`CoreReduction.bindNames`). Scoping is lexical: the innermost binder of a name binds it, whatever the row's
context declares.

* `bindNames_bindNames`: binding names is idempotent, and so is it on a language (`bindNamesLanguage_bindNamesLanguage`);
* `bindNames_explicitSubst`: explicit substitution keeps the names of a pattern bound, and so does lifting
  (`bindNames_liftBVars`);
* `bindNames_fvar_eq_self_iff`: a reference stays a metavariable exactly when no enclosing binder has its name.

**Eta-long slots.** An abstraction slot is eta-long: a metavariable filling it whole is the body metavariable under the
slot's binders (`CoreReduction.etaLong`).

* `etaLong_etaLong`: eta-expansion is idempotent, an eta-long pattern having no metavariable left that fills a slot
  (`slotDepths_of_etaLong`), and so is it on a language (`etaLongLanguage_etaLongLanguage`);
* `etaLong_bindNames`, `etaLong_explicitSubst`: binding names and explicit substitution keep a pattern eta-long, and a
  language (`etaLongLanguage_bindNamesLanguage`, `etaLongLanguage_explicitSubstLanguage`);
* `etaLong_congr`, `slotDepths_congr`: eta-expansion reads only the grammar.

**Bare collections.** Binding names commutes with writing bare collections (`unwrap_bindNames`), and eta-expansion
keeps a pattern in the representation of its terms (`unwrap_etaLong`); so do they a language
(`unwrapLanguage_bindNamesLanguage`, `unwrapLanguage_etaLongLanguage`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.BinderReading

open Syntax CoreReduction
open Substitution (liftBVars liftBVarsList liftBVarsList_eq_map)
open ExplicitSubstitution (liftBVars_bvar_of_le liftBVars_bvar_of_lt explicitSubst_liftBVars)
open List (map_eq_self_iff)

/-! ## Bound names -/

/-- **A reference stays a metavariable exactly when no enclosing binder has its name.** -/
theorem bindNames_fvar_eq_self_iff (names : List (Option String)) (name : String) :
    bindNames names (.fvar name) = .fvar name ↔ some name ∉ names := by
  have none_iff := List.findIdx?_eq_none_iff (xs := names) (p := (· == some name))
  simp only [beq_eq_false_iff_ne, ne_eq] at none_iff
  cases found : names.findIdx? (· == some name) with
  | none =>
      simp only [bindNames, found, true_iff]
      intro member
      exact (none_iff.mp found) _ member rfl
  | some index =>
      simp only [bindNames, found, reduceCtorEq, false_iff, not_not]
      by_contra absent
      have : names.findIdx? (· == some name) = none :=
        none_iff.mpr fun entry member same => absent (same ▸ member)
      rw [found] at this
      cases this

/-- **Fewer names, fewer references resolved**: a pattern none of whose references `names` binds has none bound by
names that open no other name. -/
theorem bindNames_of_fixed (pattern : Pattern) :
    ∀ {names fewer : List (Option String)}, (∀ name, some name ∈ fewer → some name ∈ names) →
      bindNames names pattern = pattern → bindNames fewer pattern = pattern := by
  induction pattern using Pattern.inductionOn with
  | hbvar _ => intros; rfl
  | hfvar name =>
      intro names fewer included fixed
      rw [bindNames_fvar_eq_self_iff] at fixed ⊢
      exact fun member => fixed (included name member)
  | happly label arguments ih =>
      intro names fewer included fixed
      simp only [bindNames, bindNamesList_eq_map, Pattern.apply.injEq, true_and, map_eq_self_iff] at fixed ⊢
      exact fun argument member => ih argument member included (fixed argument member)
  | hlambda binder body ih =>
      intro names fewer included fixed
      simp only [bindNames, Pattern.lambda.injEq, true_and] at fixed ⊢
      refine ih (fun name member => ?_) fixed
      rcases List.mem_cons.mp member with same | inside
      · exact same ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (included name inside)
  | hmultiLambda arity binders body ih =>
      intro names fewer included fixed
      simp only [bindNames, Pattern.multiLambda.injEq, true_and] at fixed ⊢
      refine ih (fun name member => ?_) fixed
      rcases List.mem_append.mp member with opens | inside
      · exact List.mem_append_left _ opens
      · exact List.mem_append_right _ (included name inside)
  | hsubst body replacement ihBody ihReplacement =>
      intro names fewer included fixed
      simp only [bindNames, Pattern.subst.injEq] at fixed ⊢
      refine ⟨ihBody (fun name member => ?_) fixed.1, ihReplacement included fixed.2⟩
      rcases List.mem_cons.mp member with same | inside
      · cases same
      · exact List.mem_cons_of_mem _ (included name inside)
  | hcollection kind elements rest ih =>
      intro names fewer included fixed
      simp only [bindNames, bindNamesList_eq_map, Pattern.collection.injEq, true_and, and_true,
        map_eq_self_iff] at fixed ⊢
      exact fun element member => ih element member included (fixed element member)

/-- A pattern with its names bound under `names` has them bound under an unnamed binder too. -/
theorem bindNames_none_cons {names : List (Option String)} {pattern : Pattern}
    (fixed : bindNames names pattern = pattern) : bindNames (none :: names) pattern = pattern :=
  bindNames_of_fixed pattern (fun _ member => by
    rcases List.mem_cons.mp member with same | inside
    · cases same
    · exact inside) fixed

/-- **Binding names is idempotent.** -/
theorem bindNames_bindNames (pattern : Pattern) :
    ∀ names : List (Option String), bindNames names (bindNames names pattern) = bindNames names pattern := by
  induction pattern using Pattern.inductionOn with
  | hbvar _ => intro; rfl
  | hfvar name =>
      intro names
      cases found : names.findIdx? (· == some name) with
      | none => simp only [bindNames, found]
      | some index => simp only [bindNames, found]
  | happly label arguments ih =>
      intro names
      simp only [bindNames, bindNamesList_eq_map, List.map_map]
      exact congrArg (Pattern.apply label) (List.map_congr_left fun argument member => ih argument member names)
  | hlambda binder body ih => intro names; simp only [bindNames, ih]
  | hmultiLambda arity binders body ih => intro names; simp only [bindNames, opened, ih]
  | hsubst body replacement ihBody ihReplacement => intro names; simp only [bindNames, ihBody, ihReplacement]
  | hcollection kind elements rest ih =>
      intro names
      simp only [bindNames, bindNamesList_eq_map, List.map_map]
      exact congrArg (fun patterns => Pattern.collection kind patterns rest)
        (List.map_congr_left fun element member => ih element member names)

/-- **Lifting keeps names bound**: it moves indices and no reference. -/
theorem bindNames_liftBVars (pattern : Pattern) :
    ∀ {names : List (Option String)} (cutoff shift : Nat), bindNames names pattern = pattern →
      bindNames names (liftBVars cutoff shift pattern) = liftBVars cutoff shift pattern := by
  induction pattern using Pattern.inductionOn with
  | hbvar index =>
      intro names cutoff shift _
      by_cases above : cutoff ≤ index
      · rw [liftBVars_bvar_of_le above]; rfl
      · rw [liftBVars_bvar_of_lt (Nat.lt_of_not_le above)]; rfl
  | hfvar name => intro names cutoff shift fixed; exact fixed
  | happly label arguments ih =>
      intro names cutoff shift fixed
      simp only [bindNames, bindNamesList_eq_map, Pattern.apply.injEq, true_and, map_eq_self_iff] at fixed
      simp only [liftBVars, liftBVarsList_eq_map, bindNames, bindNamesList_eq_map, List.map_map,
        Pattern.apply.injEq, true_and]
      exact List.map_congr_left fun argument member => ih argument member cutoff shift (fixed argument member)
  | hlambda binder body ih =>
      intro names cutoff shift fixed
      simp only [bindNames, Pattern.lambda.injEq, true_and] at fixed
      simp only [liftBVars, bindNames, ih (cutoff + 1) shift fixed]
  | hmultiLambda arity binders body ih =>
      intro names cutoff shift fixed
      simp only [bindNames, opened, Pattern.multiLambda.injEq, true_and] at fixed
      simp only [liftBVars, bindNames, opened, ih (cutoff + arity) shift fixed]
  | hsubst body replacement ihBody ihReplacement =>
      intro names cutoff shift fixed
      simp only [bindNames, Pattern.subst.injEq] at fixed
      simp only [liftBVars, bindNames, ihBody (cutoff + 1) shift fixed.1, ihReplacement cutoff shift fixed.2]
  | hcollection kind elements rest ih =>
      intro names cutoff shift fixed
      simp only [bindNames, bindNamesList_eq_map, Pattern.collection.injEq, true_and, and_true,
        map_eq_self_iff] at fixed
      simp only [liftBVars, liftBVarsList_eq_map, bindNames, bindNamesList_eq_map, List.map_map,
        Pattern.collection.injEq, true_and, and_true]
      exact List.map_congr_left fun element member => ih element member cutoff shift (fixed element member)

/-- The substitution an application of patterns with bound names denotes has bound names. -/
theorem bindNames_applicationSubst? :
    ∀ {function argument result : Pattern} {names : List (Option String)},
      bindNames names function = function → bindNames names argument = argument →
        applicationSubst? function argument = some result → bindNames names result = result
  | .lambda binder body, argument, result, names, function, fixed, computed => by
      simp only [applicationSubst?, Option.some.injEq] at computed
      subst computed
      simp only [bindNames, Pattern.lambda.injEq, true_and] at function
      have body : bindNames (none :: names) body = body :=
        bindNames_of_fixed body (fun name member => by
          rcases List.mem_cons.mp member with same | inside
          · cases same
          · exact List.mem_cons_of_mem _ inside) function
      simp only [bindNames, body, fixed]
  | .subst inner replacement, argument, result, names, function, fixed, computed => by
      simp only [applicationSubst?, Option.map_eq_some_iff] at computed
      obtain ⟨found, inside, rfl⟩ := computed
      simp only [bindNames, Pattern.subst.injEq] at function
      have lifted : bindNames (none :: names) (liftBVars 0 1 argument) = liftBVars 0 1 argument :=
        bindNames_liftBVars argument 0 1 (bindNames_none_cons fixed)
      simp only [bindNames, bindNames_applicationSubst? function.1 lifted inside, function.2]
  | .multiLambda 1 binders body, argument, result, names, function, fixed, computed => by
      simp only [applicationSubst?, Option.some.injEq] at computed
      subst computed
      simp only [bindNames, Pattern.multiLambda.injEq, true_and] at function
      have body : bindNames (none :: names) body = body :=
        bindNames_of_fixed body (fun name member => by
          rcases List.mem_cons.mp member with same | inside
          · cases same
          · exact List.mem_append_right _ inside) function
      simp only [bindNames, body, fixed]
  | .multiLambda (arity + 2) binders body, argument, result, names, function, fixed, computed => by
      simp only [applicationSubst?, Option.some.injEq] at computed
      subst computed
      simp only [bindNames, Pattern.multiLambda.injEq, true_and] at function
      have body : bindNames (opened (.multiLambda (arity + 1) (binders.drop 1) body) ++ none :: names) body = body :=
        bindNames_of_fixed body (fun name member => by
          rcases List.mem_append.mp member with inner | outer
          · simp only [opened, List.length_drop] at inner
            split at inner
            · rename_i fits
              have whole : binders.length = arity + 2 := by omega
              simp only [opened, whole, ite_true, List.mem_append, List.mem_reverse, List.mem_map]
              simp only [List.mem_reverse, List.mem_map] at inner
              obtain ⟨binder, inside, same⟩ := inner
              exact .inl ⟨binder, List.mem_of_mem_drop inside, same⟩
            · simp at inner
          · rcases List.mem_cons.mp outer with same | inside
            · cases same
            · exact List.mem_append_right _ inside) function
      simp only [bindNames, body, fixed]
  | .multiLambda 0 _ _, _, _, _, _, _, computed => by simp [applicationSubst?] at computed
  | .bvar _, _, _, _, _, _, computed => by cases computed
  | .fvar _, _, _, _, _, _, computed => by cases computed
  | .apply _ _, _, _, _, _, _, computed => by cases computed
  | .collection _ _ _, _, _, _, _, _, computed => by cases computed

/-- **Explicit substitution keeps names bound.** -/
theorem bindNames_explicitSubst (pattern : Pattern) :
    ∀ {names : List (Option String)}, bindNames names pattern = pattern →
      bindNames names (explicitSubst pattern) = explicitSubst pattern := by
  induction pattern using Pattern.inductionOn with
  | hbvar _ => intros; rfl
  | hfvar _ => intro names fixed; exact fixed
  | happly label arguments ih =>
      intro names fixed
      simp only [bindNames, bindNamesList_eq_map, Pattern.apply.injEq, true_and, map_eq_self_iff] at fixed
      have arguments_fixed : ∀ argument ∈ arguments.map explicitSubst, bindNames names argument = argument := by
        intro argument member
        obtain ⟨original, inside, rfl⟩ := List.mem_map.mp member
        exact ih original inside (fixed original inside)
      rw [explicitSubst, explicitSubstList_eq_map]
      rcases applicationOf_eq_or label (arguments.map explicitSubst) with node |
        ⟨function, argument, result, shape, _, computed, same⟩
      · rw [node]
        simp only [bindNames, bindNamesList_eq_map, Pattern.apply.injEq, true_and, map_eq_self_iff]
        exact arguments_fixed
      · rw [same]
        rw [shape] at arguments_fixed
        exact bindNames_applicationSubst? (arguments_fixed function (by simp))
          (arguments_fixed argument (by simp)) computed
  | hlambda binder body ih =>
      intro names fixed
      simp only [bindNames, Pattern.lambda.injEq, true_and] at fixed
      simp only [explicitSubst, bindNames, ih fixed]
  | hmultiLambda arity binders body ih =>
      intro names fixed
      simp only [bindNames, Pattern.multiLambda.injEq, true_and] at fixed
      simp only [explicitSubst, bindNames, opened] at fixed ⊢
      rw [ih fixed]
  | hsubst body replacement ihBody ihReplacement =>
      intro names fixed
      simp only [bindNames, Pattern.subst.injEq] at fixed
      simp only [explicitSubst, bindNames, ihBody fixed.1, ihReplacement fixed.2]
  | hcollection kind elements rest ih =>
      intro names fixed
      simp only [bindNames, bindNamesList_eq_map, Pattern.collection.injEq, true_and, and_true,
        map_eq_self_iff] at fixed
      simp only [explicitSubst, explicitSubstList_eq_map, bindNames, bindNamesList_eq_map, List.map_map,
        Pattern.collection.injEq, true_and, and_true]
      exact List.map_congr_left fun element member => ih element member (fixed element member)

/-! ### Rows and languages -/

theorem bindNamesPremise_bindNamesPremise :
    ∀ premise : Premise, bindNamesPremise (bindNamesPremise premise) = bindNamesPremise premise
  | .freshness _ => by simp only [bindNamesPremise, bindNames_bindNames]
  | .congruence _ _ => by simp only [bindNamesPremise, bindNames_bindNames]
  | .scopedStep _ => rfl
  | .relationQuery _ arguments => by
      simp only [bindNamesPremise, List.map_map, Premise.relationQuery.injEq, true_and]
      exact List.map_congr_left fun argument _ => bindNames_bindNames argument []
  | .forAll _ _ body => by simp only [bindNamesPremise, bindNamesPremise_bindNamesPremise body]

theorem bindNamesRule_bindNamesRule (rule : RewriteRule) :
    bindNamesRule (bindNamesRule rule) = bindNamesRule rule := by
  simp only [bindNamesRule, bindNames_bindNames, List.map_map, RewriteRule.mk.injEq, and_true, true_and]
  exact List.map_congr_left fun premise _ => bindNamesPremise_bindNamesPremise premise

theorem bindNamesEquation_bindNamesEquation (equation : Equation) :
    bindNamesEquation (bindNamesEquation equation) = bindNamesEquation equation := by
  simp only [bindNamesEquation, bindNames_bindNames, List.map_map, Equation.mk.injEq, and_true, true_and]
  exact List.map_congr_left fun premise _ => bindNamesPremise_bindNamesPremise premise

/-- A language whose rules and equations binding names changes none of has its names bound. -/
theorem bindNamesLanguage_eq_self {language : LanguageDef.Source}
    (rules : language.rewrites.map bindNamesRule = language.rewrites)
    (equations : language.equations.map bindNamesEquation = language.equations) :
    bindNamesLanguage language = language := by
  simp only [bindNamesLanguage, rules, equations]

/-- **Binding the names of a language is idempotent.** -/
theorem bindNamesLanguage_bindNamesLanguage (language : LanguageDef.Source) :
    bindNamesLanguage (bindNamesLanguage language) = bindNamesLanguage language := by
  apply bindNamesLanguage_eq_self
  · simp only [bindNamesLanguage, List.map_map]
    exact List.map_congr_left fun rule _ => bindNamesRule_bindNamesRule rule
  · simp only [bindNamesLanguage, List.map_map]
    exact List.map_congr_left fun equation _ => bindNamesEquation_bindNamesEquation equation

/-- Explicit substitution keeps the names of a premise bound. -/
theorem bindNamesPremise_explicitSubstPremise :
    ∀ {premise : Premise}, bindNamesPremise premise = premise →
      bindNamesPremise (explicitSubstPremise premise) = explicitSubstPremise premise
  | .freshness condition, fixed => by
      simp only [bindNamesPremise, Premise.freshness.injEq] at fixed
      simp only [explicitSubstPremise, bindNamesPremise, Premise.freshness.injEq]
      rw [bindNames_explicitSubst _ (congrArg FreshnessCondition.term fixed)]
  | .congruence source target, fixed => by
      simp only [bindNamesPremise, Premise.congruence.injEq] at fixed
      simp only [explicitSubstPremise, bindNamesPremise, bindNames_explicitSubst _ fixed.1,
        bindNames_explicitSubst _ fixed.2]
  | .scopedStep _, _ => rfl
  | .relationQuery relation arguments, fixed => by
      simp only [bindNamesPremise, Premise.relationQuery.injEq, true_and, map_eq_self_iff] at fixed
      simp only [explicitSubstPremise, bindNamesPremise, List.map_map, Premise.relationQuery.injEq, true_and]
      exact List.map_congr_left fun argument member => bindNames_explicitSubst argument (fixed argument member)
  | .forAll collection element body, fixed => by
      simp only [bindNamesPremise, Premise.forAll.injEq, true_and] at fixed
      simp only [explicitSubstPremise, bindNamesPremise, bindNamesPremise_explicitSubstPremise fixed]

/-- **Explicit substitution keeps a rule's names bound.** -/
theorem bindNamesRule_explicitSubstRule {rule : RewriteRule} (fixed : bindNamesRule rule = rule) :
    bindNamesRule (explicitSubstRule rule) = explicitSubstRule rule := by
  have premises := congrArg RewriteRule.premises fixed
  have left := congrArg RewriteRule.left fixed
  have right := congrArg RewriteRule.right fixed
  simp only [bindNamesRule, map_eq_self_iff] at premises left right
  simp only [bindNamesRule, explicitSubstRule, bindNames_explicitSubst _ left, bindNames_explicitSubst _ right,
    List.map_map, RewriteRule.mk.injEq, and_true, true_and]
  exact List.map_congr_left fun premise member => bindNamesPremise_explicitSubstPremise (premises premise member)

/-- **Explicit substitution keeps an equation's names bound.** -/
theorem bindNamesEquation_explicitSubstEquation {equation : Equation} (fixed : bindNamesEquation equation = equation) :
    bindNamesEquation (explicitSubstEquation equation) = explicitSubstEquation equation := by
  have premises := congrArg Equation.premises fixed
  have left := congrArg Equation.left fixed
  have right := congrArg Equation.right fixed
  simp only [bindNamesEquation, map_eq_self_iff] at premises left right
  simp only [bindNamesEquation, explicitSubstEquation, bindNames_explicitSubst _ left,
    bindNames_explicitSubst _ right, List.map_map, Equation.mk.injEq, and_true, true_and]
  exact List.map_congr_left fun premise member => bindNamesPremise_explicitSubstPremise (premises premise member)

/-- **Explicit substitution keeps a language's names bound.** -/
theorem bindNamesLanguage_explicitSubstLanguage {language : LanguageDef.Source}
    (fixed : bindNamesLanguage language = language) :
    bindNamesLanguage (explicitSubstLanguage language) = explicitSubstLanguage language := by
  have rules := congrArg LanguageDef.Source.rewrites fixed
  have equations := congrArg LanguageDef.Source.equations fixed
  simp only [bindNamesLanguage, map_eq_self_iff] at rules equations
  apply bindNamesLanguage_eq_self
  · simp only [explicitSubstLanguage, List.map_map]
    exact List.map_congr_left fun rule member => bindNamesRule_explicitSubstRule (rules rule member)
  · simp only [explicitSubstLanguage, List.map_map]
    exact List.map_congr_left fun equation member =>
      bindNamesEquation_explicitSubstEquation (equations equation member)

/-! ## Eta-long slots -/

section EtaLong

variable (language : LanguageDef.Source)

@[simp] theorem etaList_eq_map (expanded : List (String × Nat)) :
    ∀ patterns : List Pattern, etaList language expanded patterns = patterns.map (etaLong language expanded 0)
  | [] => rfl
  | pattern :: patterns => by rw [etaList, etaList_eq_map expanded patterns, List.map_cons]

@[simp] theorem slotList_eq_flatMap :
    ∀ patterns : List Pattern, slotList language patterns = patterns.flatMap (slotDepths language 0)
  | [] => rfl
  | pattern :: patterns => by rw [slotList, slotList_eq_flatMap patterns, List.flatMap_cons]

/-- The arguments of an application: a metavariable at its head that stands for an abstraction gets its binders, and
the rest are read at no slot. -/
theorem etaScope_fvar_cons (expanded : List (String × Nat)) (name : String) (patterns : List Pattern) :
    etaScope language expanded (.fvar name :: patterns) =
      wrapBinders ((expanded.lookup name).getD 0) (.fvar name) :: etaList language expanded patterns := rfl

/-- An application whose head is no metavariable has every argument read at no slot. -/
theorem etaScope_cons_of_ne (expanded : List (String × Nat)) {pattern : Pattern}
    (notName : ∀ name, pattern ≠ .fvar name) (patterns : List Pattern) :
    etaScope language expanded (pattern :: patterns) =
      etaLong language expanded 0 pattern :: etaList language expanded patterns := by
  cases pattern with
  | fvar name => exact absurd rfl (notName name)
  | _ => rfl

/-- **With nothing standing for an abstraction, an application's arguments are read at no slot.** -/
theorem etaScope_nil : ∀ patterns : List Pattern, etaScope language [] patterns = etaList language [] patterns
  | [] => rfl
  | pattern :: patterns => by cases pattern <;> rfl

/-- A collection literal filling a collection parameter, which takes the parameter's kind. -/
def FillsCollection (parameter : TermParam) (argument : Pattern) : Prop :=
  ∃ name kind element written elements tail,
    parameter = .simple name (.collection kind element) ∧ argument = .collection written elements tail

theorem etaArguments_fillsCollection (expanded : List (String × Nat)) (name : String) (kind : CollType)
    (element : TypeExpr) (parameters : List TermParam) (written : CollType) (elements : List Pattern)
    (tail : Option String) (arguments : List Pattern) :
    etaArguments language expanded (.simple name (.collection kind element) :: parameters)
        (.collection written elements tail :: arguments) =
      .collection kind (etaList language expanded elements) tail :: etaArguments language expanded parameters arguments :=
  rfl

/-- Any other argument of a constructor is read at its parameter's slot. -/
theorem etaArguments_of_not_fillsCollection (expanded : List (String × Nat)) {parameter : TermParam}
    (parameters : List TermParam) {argument : Pattern} (arguments : List Pattern)
    (other : ¬ FillsCollection parameter argument) :
    etaArguments language expanded (parameter :: parameters) (argument :: arguments) =
      etaLong language expanded (slotDepth parameter) argument :: etaArguments language expanded parameters arguments := by
  cases parameter with
  | simple name type =>
      cases type with
      | collection kind element =>
          cases argument with
          | collection written elements tail => exact absurd ⟨_, _, _, _, _, _, rfl, rfl⟩ other
          | _ => rfl
      | _ => cases argument <;> rfl
  | _ => cases argument <;> rfl

@[simp] theorem etaArguments_nil_left (expanded : List (String × Nat)) :
    ∀ arguments : List Pattern, etaArguments language expanded [] arguments = arguments.map (etaLong language expanded 0)
  | [] => rfl
  | argument :: arguments => by
      rw [etaArguments, etaArguments_nil_left expanded arguments, List.map_cons]

theorem slotArguments_cons (parameter : TermParam) (parameters : List TermParam) (argument : Pattern)
    (arguments : List Pattern) :
    slotArguments language (parameter :: parameters) (argument :: arguments) =
      slotDepths language (slotDepth parameter) argument ++ slotArguments language parameters arguments := rfl

@[simp] theorem slotArguments_nil_left :
    ∀ arguments : List Pattern, slotArguments language [] arguments = arguments.flatMap (slotDepths language 0)
  | [] => rfl
  | argument :: arguments => by rw [slotArguments, slotArguments_nil_left arguments, List.flatMap_cons]

/-- Binders around a metavariable, read in a slot: they open the slot's first binders, and the metavariable gets the
rest. -/
theorem etaLong_wrapBinders (expanded : List (String × Nat)) (name : String) :
    ∀ count depth : Nat, etaLong language expanded depth (wrapBinders count (.fvar name)) =
      wrapBinders count (wrapBinders (depth - count) (.fvar name))
  | 0, depth => by simp only [wrapBinders, etaLong, Nat.sub_zero]
  | count + 1, depth => by
      rw [wrapBinders, etaLong, etaLong_wrapBinders expanded name count (depth - 1), Nat.sub_sub, Nat.add_comm 1 count]
      rfl

theorem slotDepths_wrapBinders (name : String) :
    ∀ count depth : Nat, slotDepths language depth (wrapBinders count (.fvar name)) =
      slotDepths language (depth - count) (.fvar name)
  | 0, depth => by simp only [wrapBinders, Nat.sub_zero]
  | count + 1, depth => by
      rw [wrapBinders, slotDepths, slotDepths_wrapBinders name count (depth - 1), Nat.sub_sub, Nat.add_comm 1 count]

theorem nestBinders_cons (name : String) (names : List String) (body : Pattern) :
    nestBinders (name :: names) body = .lambda (some name) (nestBinders names body) := rfl

theorem etaLong_nestBinders (expanded : List (String × Nat)) (body : Pattern) :
    ∀ (names : List String) (depth : Nat), etaLong language expanded depth (nestBinders names body) =
      nestBinders names (etaLong language expanded (depth - names.length) body)
  | [], depth => by simp only [nestBinders, List.foldr_nil, List.length_nil, Nat.sub_zero]
  | name :: names, depth => by
      rw [nestBinders_cons, etaLong, etaLong_nestBinders expanded body names (depth - 1), nestBinders_cons,
        List.length_cons, Nat.sub_sub, Nat.add_comm 1 names.length]

theorem nestBinders_ne_multiLambda {names : List String} (nonempty : names ≠ []) (body : Pattern) (arity : Nat)
    (binders : List String) (inner : Pattern) : nestBinders names body ≠ .multiLambda arity binders inner := by
  cases names with
  | nil => exact absurd rfl nonempty
  | cons name names => rw [nestBinders_cons]; exact fun same => by cases same

theorem etaLong_multiLambda_of_le {expanded : List (String × Nat)} {depth arity : Nat} {binders : List String}
    {body : Pattern} (fills : binders.length = arity ∧ 0 < arity ∧ arity ≤ depth) :
    etaLong language expanded depth (.multiLambda arity binders body) =
      nestBinders binders (etaLong language expanded (depth - arity) body) := by
  rw [etaLong, ite_eq_left fills]

theorem etaLong_multiLambda_of_not {expanded : List (String × Nat)} {depth arity : Nat} {binders : List String}
    {body : Pattern} (fills : ¬ (binders.length = arity ∧ 0 < arity ∧ arity ≤ depth)) :
    etaLong language expanded depth (.multiLambda arity binders body) =
      .multiLambda arity binders (etaLong language expanded 0 body) := by
  rw [etaLong, ite_eq_right fills]

theorem slotDepths_multiLambda_of_not {depth arity : Nat} {binders : List String} {body : Pattern}
    (fills : ¬ (binders.length = arity ∧ 0 < arity ∧ arity ≤ depth)) :
    slotDepths language depth (.multiLambda arity binders body) = slotDepths language 0 body := by
  rw [slotDepths, ite_eq_right fills]

/-- An application read at any slot is its arguments read as an application or at its constructor's parameters. -/
theorem etaLong_apply (expanded : List (String × Nat)) (depth : Nat) (label : String) (arguments : List Pattern) :
    etaLong language expanded depth (.apply label arguments) =
      if label == Pattern.evalHead then .apply label (etaScope language expanded arguments)
      else .apply label (etaArguments language expanded (paramsOf language label) arguments) := by
  rw [etaLong]

theorem slotDepths_apply (depth : Nat) (label : String) (arguments : List Pattern) :
    slotDepths language depth (.apply label arguments) =
      if label == Pattern.evalHead then slotList language arguments
      else slotArguments language (paramsOf language label) arguments := by
  rw [slotDepths]

/-- `etaLong` reads a collection as a collection, and nothing else as one. -/
theorem etaLong_eq_collection {expanded : List (String × Nat)} {depth : Nat} {pattern : Pattern} {kind : CollType}
    {elements : List Pattern} {rest : Option String}
    (computed : etaLong language expanded depth pattern = .collection kind elements rest) :
    ∃ written, pattern = .collection kind written rest := by
  match pattern, computed with
  | .collection _ written _, computed =>
      simp only [etaLong, Pattern.collection.injEq] at computed
      exact ⟨written, by rw [computed.1, computed.2.2]⟩
  | .fvar name, computed =>
      rw [etaLong] at computed
      cases depth with
      | zero => cases computed
      | succ depth => cases computed
  | .apply label arguments, computed =>
      rw [etaLong_apply] at computed
      split at computed <;> cases computed
  | .multiLambda arity binders body, computed =>
      by_cases fills : binders.length = arity ∧ 0 < arity ∧ arity ≤ depth
      · rw [etaLong_multiLambda_of_le language fills] at computed
        cases binders with
        | nil => simp at fills; omega
        | cons name names => rw [nestBinders_cons] at computed; cases computed
      · rw [etaLong_multiLambda_of_not language fills] at computed; cases computed

/-- An argument `etaLong` reads is a collection literal filling a collection parameter only when the argument is one. -/
theorem fillsCollection_of_etaLong {expanded : List (String × Nat)} {depth : Nat} {parameter : TermParam}
    {argument : Pattern} (fills : FillsCollection parameter (etaLong language expanded depth argument)) :
    FillsCollection parameter argument := by
  obtain ⟨name, kind, element, written, elements, tail, same, computed⟩ := fills
  obtain ⟨original, rfl⟩ := etaLong_eq_collection language computed
  exact ⟨name, kind, element, written, original, tail, same, rfl⟩

/-! ### Eta-expansion is idempotent -/

/-- Eta-expansion once more expands nothing at the arguments of an application. -/
theorem etaList_etaScope {expanded : List (String × Nat)} :
    ∀ {arguments : List Pattern},
      (∀ argument ∈ arguments, ∀ depth, etaLong language [] depth (etaLong language expanded depth argument) =
        etaLong language expanded depth argument) →
      etaList language [] (etaScope language expanded arguments) = etaScope language expanded arguments
  | [], _ => rfl
  | argument :: arguments, ih => by
      have tail : etaList language [] (etaList language expanded arguments) = etaList language expanded arguments := by
        simp only [etaList_eq_map, List.map_map]
        exact List.map_congr_left fun other member => ih other (List.mem_cons_of_mem _ member) 0
      cases argument with
      | fvar name =>
          rw [etaScope_fvar_cons, etaList, tail, etaLong_wrapBinders, Nat.zero_sub, wrapBinders]
      | _ =>
          rw [etaScope_cons_of_ne language expanded (fun _ same => by cases same), etaList, tail,
            ih _ List.mem_cons_self 0]

/-- Eta-expansion once more expands nothing at the arguments of a constructor. -/
theorem etaArguments_etaArguments {expanded : List (String × Nat)} :
    ∀ {parameters : List TermParam} {arguments : List Pattern},
      (∀ argument ∈ arguments, ∀ depth, etaLong language [] depth (etaLong language expanded depth argument) =
        etaLong language expanded depth argument) →
      etaArguments language [] parameters (etaArguments language expanded parameters arguments) =
        etaArguments language expanded parameters arguments
  | [], [], _ => rfl
  | _ :: _, [], _ => rfl
  | [], argument :: arguments, ih => by
      simp only [etaArguments_nil_left, List.map_map]
      exact List.map_congr_left fun other member => ih other member 0
  | parameter :: parameters, argument :: arguments, ih => by
      have later := etaArguments_etaArguments (parameters := parameters) (arguments := arguments)
        (fun other member => ih other (List.mem_cons_of_mem _ member))
      by_cases fills : FillsCollection parameter argument
      · obtain ⟨name, kind, element, written, elements, tail, rfl, rfl⟩ := fills
        have whole := ih _ List.mem_cons_self 0
        simp only [etaLong, Pattern.collection.injEq, true_and, and_true] at whole
        rw [etaArguments_fillsCollection, etaArguments_fillsCollection, later, whole]
      · rw [etaArguments_of_not_fillsCollection language expanded parameters arguments fills,
          etaArguments_of_not_fillsCollection language [] parameters _
            (fun refills => fills (fillsCollection_of_etaLong language refills)),
          later, ih _ List.mem_cons_self]

/-- **Eta-expansion is idempotent**: once eta-long, a pattern has no metavariable left to expand, whichever
metavariables stood for abstractions. -/
theorem etaLong_etaLong (expanded : List (String × Nat)) (pattern : Pattern) :
    ∀ depth, etaLong language [] depth (etaLong language expanded depth pattern) =
      etaLong language expanded depth pattern := by
  induction pattern using Pattern.inductionOn with
  | hbvar _ => intro; rfl
  | hfvar name =>
      intro depth
      rw [etaLong, etaLong_wrapBinders, Nat.sub_self, wrapBinders]
  | happly label arguments ih =>
      intro depth
      rw [etaLong_apply]
      split
      · rename_i evaluation
        rw [etaLong_apply, ite_eq_left evaluation, etaScope_nil, etaList_etaScope language ih]
      · rename_i evaluation
        rw [etaLong_apply, ite_eq_right evaluation, etaArguments_etaArguments language ih]
  | hlambda binder body ih => intro depth; simp only [etaLong, ih]
  | hmultiLambda arity binders body ih =>
      intro depth
      by_cases fills : binders.length = arity ∧ 0 < arity ∧ arity ≤ depth
      · rw [etaLong_multiLambda_of_le language fills, etaLong_nestBinders, fills.1, ih]
      · rw [etaLong_multiLambda_of_not language fills, etaLong_multiLambda_of_not language fills, ih]
  | hsubst body replacement ihBody ihReplacement => intro depth; simp only [etaLong, ihBody, ihReplacement]
  | hcollection kind elements rest ih =>
      intro depth
      simp only [etaLong, etaList_eq_map, List.map_map]
      exact congrArg (fun patterns => Pattern.collection kind patterns rest)
        (List.map_congr_left fun element member => ih element member 0)

/-! ### An eta-long pattern has no metavariable filling a slot -/

/-- **An eta-long pattern has no metavariable filling a slot**: every metavariable at a slot is under the slot's
binders. -/
theorem slotDepths_of_etaLong {expanded : List (String × Nat)} (pattern : Pattern) :
    ∀ {depth : Nat}, etaLong language expanded depth pattern = pattern → slotDepths language depth pattern = [] := by
  induction pattern using Pattern.inductionOn with
  | hbvar _ => intros; rfl
  | hfvar name =>
      intro depth fixed
      cases depth with
      | zero => rfl
      | succ depth => rw [etaLong, wrapBinders] at fixed; cases fixed
  | happly label arguments ih =>
      intro depth fixed
      rw [etaLong_apply] at fixed
      rw [slotDepths_apply]
      split at fixed
      · rename_i evaluation
        rw [ite_eq_left evaluation, slotList_eq_flatMap, List.flatMap_eq_nil_iff]
        simp only [Pattern.apply.injEq, true_and] at fixed
        clear evaluation
        cases arguments with
        | nil => intro _ member; cases member
        | cons argument arguments =>
            intro other member
            have rest : ∀ later ∈ arguments, etaLong language expanded 0 later = later := by
              cases argument with
              | fvar name =>
                  rw [etaScope_fvar_cons, List.cons.injEq, etaList_eq_map, map_eq_self_iff] at fixed
                  exact fixed.2
              | _ =>
                  rw [etaScope_cons_of_ne language expanded (fun _ same => by cases same), List.cons.injEq,
                    etaList_eq_map, map_eq_self_iff] at fixed
                  exact fixed.2
            rcases List.mem_cons.mp member with rfl | later
            · cases other with
              | fvar name => rfl
              | _ =>
                  rw [etaScope_cons_of_ne language expanded (fun _ same => by cases same), List.cons.injEq] at fixed
                  exact ih _ List.mem_cons_self fixed.1
            · exact ih other (List.mem_cons_of_mem _ later) (rest other later)
      · rename_i evaluation
        rw [ite_eq_right evaluation]
        simp only [Pattern.apply.injEq, true_and] at fixed
        clear evaluation
        generalize paramsOf language label = parameters at fixed ⊢
        induction arguments generalizing parameters with
        | nil => cases parameters <;> rfl
        | cons argument arguments inner =>
            have below := inner (fun other member => ih other (List.mem_cons_of_mem _ member))
            cases parameters with
            | nil =>
                simp only [etaArguments_nil_left, map_eq_self_iff] at fixed
                simp only [slotArguments_nil_left, List.flatMap_eq_nil_iff]
                exact fun other member => ih other member (fixed other member)
            | cons parameter parameters =>
                rw [slotArguments_cons]
                by_cases fills : FillsCollection parameter argument
                · obtain ⟨name, kind, element, written, elements, tail, rfl, rfl⟩ := fills
                  rw [etaArguments_fillsCollection, List.cons.injEq, Pattern.collection.injEq] at fixed
                  rw [below parameters fixed.2, List.append_nil]
                  refine ih _ List.mem_cons_self ?_
                  simp only [etaLong, fixed.1.2.1]
                · rw [etaArguments_of_not_fillsCollection language expanded parameters arguments fills,
                    List.cons.injEq] at fixed
                  rw [below parameters fixed.2, List.append_nil]
                  exact ih _ List.mem_cons_self fixed.1
  | hlambda binder body ih =>
      intro depth fixed
      simp only [etaLong, Pattern.lambda.injEq, true_and] at fixed
      rw [slotDepths]
      exact ih fixed
  | hmultiLambda arity binders body ih =>
      intro depth fixed
      by_cases fills : binders.length = arity ∧ 0 < arity ∧ arity ≤ depth
      · rw [etaLong_multiLambda_of_le language fills] at fixed
        exact absurd fixed (nestBinders_ne_multiLambda (by
          intro empty; rw [empty] at fills; simp at fills; omega) _ _ _ _)
      · rw [etaLong_multiLambda_of_not language fills, Pattern.multiLambda.injEq] at fixed
        rw [slotDepths_multiLambda_of_not language fills]
        exact ih fixed.2.2
  | hsubst body replacement ihBody ihReplacement =>
      intro depth fixed
      simp only [etaLong, Pattern.subst.injEq] at fixed
      rw [slotDepths, ihBody fixed.1, ihReplacement fixed.2, List.append_nil]
  | hcollection kind elements rest ih =>
      intro depth fixed
      simp only [etaLong, etaList_eq_map, Pattern.collection.injEq, true_and, and_true, map_eq_self_iff] at fixed
      rw [slotDepths, slotList_eq_flatMap, List.flatMap_eq_nil_iff]
      exact fun element member => ih element member (fixed element member)

/-- **An eta-expanded pattern has no metavariable filling a slot.** -/
theorem slotDepths_etaLong (expanded : List (String × Nat)) (depth : Nat) (pattern : Pattern) :
    slotDepths language depth (etaLong language expanded depth pattern) = [] :=
  slotDepths_of_etaLong language _ (etaLong_etaLong language expanded pattern depth)


/-! ### Lifting, binding names and explicit substitution keep a pattern eta-long -/

theorem liftBVars_wrapBinders (name : String) :
    ∀ count cutoff shift : Nat, liftBVars cutoff shift (wrapBinders count (.fvar name)) = wrapBinders count (.fvar name)
  | 0, _, _ => rfl
  | count + 1, cutoff, shift => by rw [wrapBinders, liftBVars, liftBVars_wrapBinders name count]

theorem liftBVars_nestBinders (body : Pattern) :
    ∀ (names : List String) (cutoff shift : Nat),
      liftBVars cutoff shift (nestBinders names body) = nestBinders names (liftBVars (cutoff + names.length) shift body)
  | [], cutoff, shift => by simp only [nestBinders, List.foldr_nil, List.length_nil, Nat.add_zero]
  | name :: names, cutoff, shift => by
      rw [nestBinders_cons, liftBVars, liftBVars_nestBinders body names, nestBinders_cons, List.length_cons,
        Nat.add_assoc, Nat.add_comm 1 names.length]

theorem liftBVars_eq_fvar {cutoff shift : Nat} {pattern : Pattern} {name : String}
    (lifted : liftBVars cutoff shift pattern = .fvar name) : pattern = .fvar name := by
  match pattern, lifted with
  | .fvar _, lifted => exact lifted
  | .bvar index, lifted =>
      by_cases above : cutoff ≤ index
      · rw [liftBVars_bvar_of_le above] at lifted; cases lifted
      · rw [liftBVars_bvar_of_lt (Nat.lt_of_not_le above)] at lifted; cases lifted

/-- **Eta-expansion commutes with lifting.** -/
theorem etaLong_liftBVars (expanded : List (String × Nat)) (pattern : Pattern) :
    ∀ depth cutoff shift : Nat, etaLong language expanded depth (liftBVars cutoff shift pattern) =
      liftBVars cutoff shift (etaLong language expanded depth pattern) := by
  induction pattern using Pattern.inductionOn with
  | hbvar index =>
      intro depth cutoff shift
      have read : ∀ index, etaLong language expanded depth (.bvar index) = .bvar index := fun _ => rfl
      by_cases above : cutoff ≤ index
      · rw [liftBVars_bvar_of_le above, read, read, liftBVars_bvar_of_le above]
      · rw [liftBVars_bvar_of_lt (Nat.lt_of_not_le above), read, liftBVars_bvar_of_lt (Nat.lt_of_not_le above)]
  | hfvar name => intro depth cutoff shift; rw [liftBVars, etaLong, liftBVars_wrapBinders]
  | happly label arguments ih =>
      intro depth cutoff shift
      rw [liftBVars, liftBVarsList_eq_map, etaLong_apply, etaLong_apply]
      have scope : ∀ {arguments' : List Pattern}, (∀ argument ∈ arguments', argument ∈ arguments) →
          etaScope language expanded (arguments'.map (liftBVars cutoff shift)) =
            (etaScope language expanded arguments').map (liftBVars cutoff shift) := by
        intro arguments' inside
        induction arguments' with
        | nil => rfl
        | cons argument arguments' inner =>
            have tail : arguments'.map (etaLong language expanded 0 ∘ liftBVars cutoff shift) =
                arguments'.map (liftBVars cutoff shift ∘ etaLong language expanded 0) :=
              List.map_congr_left fun other member =>
                ih other (inside other (List.mem_cons_of_mem _ member)) 0 cutoff shift
            rw [List.map_cons]
            by_cases isName : ∃ name, argument = .fvar name
            · obtain ⟨name, rfl⟩ := isName
              rw [liftBVars, etaScope_fvar_cons, etaScope_fvar_cons, etaList_eq_map, etaList_eq_map, List.map_cons,
                List.map_map, List.map_map, tail, liftBVars_wrapBinders]
            · have notName : ∀ name, argument ≠ .fvar name := fun name same => isName ⟨name, same⟩
              rw [etaScope_cons_of_ne language expanded (fun name same => notName name (liftBVars_eq_fvar same)),
                etaScope_cons_of_ne language expanded notName, etaList_eq_map, etaList_eq_map, List.map_cons,
                List.map_map, List.map_map, tail, ih _ (inside _ List.mem_cons_self) 0 cutoff shift]
      have constructor : ∀ {parameters : List TermParam} {arguments' : List Pattern},
          (∀ argument ∈ arguments', argument ∈ arguments) →
          etaArguments language expanded parameters (arguments'.map (liftBVars cutoff shift)) =
            (etaArguments language expanded parameters arguments').map (liftBVars cutoff shift) := by
        intro parameters arguments' inside
        induction arguments' generalizing parameters with
        | nil => cases parameters <;> rfl
        | cons argument arguments' inner =>
            have later := fun parameters => inner (parameters := parameters)
              (fun other member => inside other (List.mem_cons_of_mem _ member))
            cases parameters with
            | nil =>
                simp only [etaArguments_nil_left, List.map_map]
                exact List.map_congr_left fun other member => ih other (inside other member) 0 cutoff shift
            | cons parameter parameters =>
                rw [List.map_cons]
                by_cases fills : FillsCollection parameter argument
                · obtain ⟨name, kind, element, written, elements, tail, rfl, rfl⟩ := fills
                  have whole := ih _ (inside _ List.mem_cons_self) 0 cutoff shift
                  simp only [etaLong, liftBVars, liftBVarsList_eq_map, Pattern.collection.injEq, true_and,
                    and_true] at whole
                  simp only [liftBVars, liftBVarsList_eq_map]
                  rw [etaArguments_fillsCollection, etaArguments_fillsCollection, later, List.map_cons]
                  simp only [liftBVars, liftBVarsList_eq_map, whole]
                · have lifted : ¬ FillsCollection parameter (liftBVars cutoff shift argument) := by
                    rintro ⟨name, kind, element, written, elements, tail, same, computed⟩
                    obtain ⟨original, rfl⟩ := ExplicitSubstitution.liftBVars_eq_collection computed
                    exact fills ⟨name, kind, element, written, original, tail, same, rfl⟩
                  rw [etaArguments_of_not_fillsCollection language expanded parameters _ lifted,
                    etaArguments_of_not_fillsCollection language expanded parameters _ fills, later, List.map_cons,
                    ih _ (inside _ List.mem_cons_self)]
      split
      · rw [scope fun _ member => member, liftBVars, liftBVarsList_eq_map]
      · rw [constructor fun _ member => member, liftBVars, liftBVarsList_eq_map]
  | hlambda binder body ih => intro depth cutoff shift; simp only [liftBVars, etaLong, ih]
  | hmultiLambda arity binders body ih =>
      intro depth cutoff shift
      rw [liftBVars]
      by_cases fills : binders.length = arity ∧ 0 < arity ∧ arity ≤ depth
      · rw [etaLong_multiLambda_of_le language fills, etaLong_multiLambda_of_le language fills,
          liftBVars_nestBinders, fills.1, ih]
      · rw [etaLong_multiLambda_of_not language fills, etaLong_multiLambda_of_not language fills, liftBVars, ih]
  | hsubst body replacement ihBody ihReplacement =>
      intro depth cutoff shift; simp only [liftBVars, etaLong, ihBody, ihReplacement]
  | hcollection kind elements rest ih =>
      intro depth cutoff shift
      simp only [liftBVars, liftBVarsList_eq_map, etaLong, etaList_eq_map, List.map_map]
      exact congrArg (fun patterns => Pattern.collection kind patterns rest)
        (List.map_congr_left fun element member => ih element member 0 cutoff shift)

/-- A map that reads a collection as a collection of its elements' images, and nothing else as a collection, keeps the
arguments of a constructor eta-long when it keeps each of them eta-long. -/
theorem etaArguments_map {map : Pattern → Pattern}
    (collection : ∀ kind elements rest, map (.collection kind elements rest) = .collection kind (elements.map map) rest)
    (reflects : ∀ {pattern kind elements rest}, map pattern = .collection kind elements rest →
      ∃ written, pattern = .collection kind written rest) :
    ∀ {parameters : List TermParam} {arguments : List Pattern},
      etaArguments language [] parameters arguments = arguments →
      (∀ argument ∈ arguments, ∀ depth, etaLong language [] depth argument = argument →
        etaLong language [] depth (map argument) = map argument) →
      etaArguments language [] parameters (arguments.map map) = arguments.map map
  | [], [], _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | [], argument :: arguments, fixed, ih => by
      simp only [etaArguments_nil_left, map_eq_self_iff] at fixed
      simp only [etaArguments_nil_left, List.map_map]
      exact List.map_congr_left fun other member => ih other member 0 (fixed other member)
  | parameter :: parameters, argument :: arguments, fixed, ih => by
      have later := fun (fixedRest : etaArguments language [] parameters arguments = arguments) =>
        etaArguments_map collection reflects fixedRest
          (fun other member => ih other (List.mem_cons_of_mem _ member))
      rw [List.map_cons]
      by_cases fills : FillsCollection parameter argument
      · obtain ⟨name, kind, element, written, elements, tail, rfl, rfl⟩ := fills
        rw [etaArguments_fillsCollection, List.cons.injEq, Pattern.collection.injEq] at fixed
        obtain ⟨⟨same, elementsFixed, -⟩, fixedRest⟩ := fixed
        subst same
        have whole := ih _ List.mem_cons_self 0 (by simp only [etaLong, elementsFixed])
        rw [collection] at whole ⊢
        simp only [etaLong, Pattern.collection.injEq, true_and, and_true] at whole
        rw [etaArguments_fillsCollection, whole, later fixedRest]
      · rw [etaArguments_of_not_fillsCollection language [] parameters arguments fills, List.cons.injEq] at fixed
        have mapped : ¬ FillsCollection parameter (map argument) := by
          rintro ⟨name, kind, element, written, elements, tail, same, computed⟩
          obtain ⟨original, rfl⟩ := reflects computed
          exact fills ⟨name, kind, element, written, original, tail, same, rfl⟩
        rw [etaArguments_of_not_fillsCollection language [] parameters _ mapped,
          ih _ List.mem_cons_self _ fixed.1, later fixed.2]

/-- The substitution an application of eta-long patterns denotes is eta-long, at every slot. -/
theorem etaLong_applicationSubst? :
    ∀ {function argument result : Pattern}, etaLong language [] 0 function = function →
      etaLong language [] 0 argument = argument → applicationSubst? function argument = some result →
        ∀ depth, etaLong language [] depth result = result
  | .lambda binder body, argument, result, function, fixed, computed => by
      simp only [applicationSubst?, Option.some.injEq] at computed
      subst computed
      simp only [etaLong, Nat.zero_sub, Pattern.lambda.injEq, true_and] at function
      intro depth
      simp only [etaLong, function, fixed]
  | .subst inner replacement, argument, result, function, fixed, computed => by
      simp only [applicationSubst?, Option.map_eq_some_iff] at computed
      obtain ⟨found, inside, rfl⟩ := computed
      simp only [etaLong, Pattern.subst.injEq] at function
      have lifted : etaLong language [] 0 (liftBVars 0 1 argument) = liftBVars 0 1 argument := by
        rw [etaLong_liftBVars, fixed]
      intro depth
      simp only [etaLong, etaLong_applicationSubst? function.1 lifted inside 0, function.2]
  | .multiLambda 1 binders body, argument, result, function, fixed, computed => by
      simp only [applicationSubst?, Option.some.injEq] at computed
      subst computed
      have inner : etaLong language [] 0 body = body := by
        simp only [etaLong] at function
        rw [ite_eq_right (by omega)] at function
        exact (Pattern.multiLambda.inj function).2.2
      intro depth
      simp only [etaLong, inner, fixed]
  | .multiLambda (arity + 2) binders body, argument, result, function, fixed, computed => by
      simp only [applicationSubst?, Option.some.injEq] at computed
      subst computed
      have inner : etaLong language [] 0 body = body := by
        simp only [etaLong] at function
        rw [ite_eq_right (by omega)] at function
        exact (Pattern.multiLambda.inj function).2.2
      intro depth
      simp only [etaLong]
      rw [ite_eq_right (by omega), inner, fixed]
  | .multiLambda 0 _ _, _, _, _, _, computed => by simp [applicationSubst?] at computed
  | .bvar _, _, _, _, _, computed => by cases computed
  | .fvar _, _, _, _, _, computed => by cases computed
  | .apply _ _, _, _, _, _, computed => by cases computed
  | .collection _ _ _, _, _, _, _, computed => by cases computed

/-- **Explicit substitution keeps a pattern eta-long.** -/
theorem etaLong_explicitSubst (pattern : Pattern) :
    ∀ {depth : Nat}, etaLong language [] depth pattern = pattern →
      etaLong language [] depth (explicitSubst pattern) = explicitSubst pattern := by
  induction pattern using Pattern.inductionOn with
  | hbvar _ => intros; rfl
  | hfvar _ => intro depth fixed; exact fixed
  | happly label arguments ih =>
      intro depth fixed
      rw [explicitSubst, explicitSubstList_eq_map]
      rw [etaLong_apply] at fixed
      rcases applicationOf_eq_or label (arguments.map explicitSubst) with node |
        ⟨function, argument, result, shape, evaluation, computed, same⟩
      · rw [node, etaLong_apply]
        split at fixed
        · rename_i evaluation
          rw [ite_eq_left evaluation, etaScope_nil, etaList_eq_map]
          simp only [etaScope_nil, etaList_eq_map, Pattern.apply.injEq, true_and, map_eq_self_iff] at fixed
          simp only [List.map_map, Pattern.apply.injEq, true_and]
          exact List.map_congr_left fun other member => ih other member (fixed other member)
        · rename_i evaluation
          rw [ite_eq_right evaluation]
          simp only [Pattern.apply.injEq, true_and] at fixed
          simp only [Pattern.apply.injEq, true_and]
          exact etaArguments_map language (map := explicitSubst)
            (fun kind elements rest => by simp only [explicitSubst, explicitSubstList_eq_map])
            (fun computed => by
              obtain ⟨written, same, -⟩ := ExplicitSubstitution.explicitSubst_eq_collection.mp computed
              exact ⟨written, same⟩) fixed
            (fun other member _ fixedOther => ih other member fixedOther)
      · rw [same]
        subst evaluation
        rw [ite_eq_left (beq_self_eq_true _), etaScope_nil, etaList_eq_map] at fixed
        simp only [Pattern.apply.injEq, true_and, map_eq_self_iff] at fixed
        have fixedImages : ∀ image ∈ arguments.map explicitSubst, etaLong language [] 0 image = image := by
          intro image member
          obtain ⟨original, inside, rfl⟩ := List.mem_map.mp member
          exact ih original inside (fixed original inside)
        rw [shape] at fixedImages
        exact etaLong_applicationSubst? language (fixedImages function (by simp)) (fixedImages argument (by simp))
          computed depth
  | hlambda binder body ih =>
      intro depth fixed
      simp only [etaLong, Pattern.lambda.injEq, true_and] at fixed
      simp only [explicitSubst, etaLong, ih fixed]
  | hmultiLambda arity binders body ih =>
      intro depth fixed
      by_cases fills : binders.length = arity ∧ 0 < arity ∧ arity ≤ depth
      · rw [etaLong_multiLambda_of_le language fills] at fixed
        exact absurd fixed (nestBinders_ne_multiLambda (by
          intro empty; rw [empty] at fills; simp at fills; omega) _ _ _ _)
      · rw [etaLong_multiLambda_of_not language fills, Pattern.multiLambda.injEq] at fixed
        rw [explicitSubst, etaLong_multiLambda_of_not language fills, ih fixed.2.2]
  | hsubst body replacement ihBody ihReplacement =>
      intro depth fixed
      simp only [etaLong, Pattern.subst.injEq] at fixed
      simp only [explicitSubst, etaLong, ihBody fixed.1, ihReplacement fixed.2]
  | hcollection kind elements rest ih =>
      intro depth fixed
      simp only [etaLong, etaList_eq_map, Pattern.collection.injEq, true_and, and_true, map_eq_self_iff] at fixed
      simp only [explicitSubst, explicitSubstList_eq_map, etaLong, etaList_eq_map, List.map_map,
        Pattern.collection.injEq, true_and, and_true]
      exact List.map_congr_left fun element member => ih element member (fixed element member)

/-- **Binding names keeps a pattern eta-long.** -/
theorem etaLong_bindNames (pattern : Pattern) :
    ∀ {names : List (Option String)} {depth : Nat}, etaLong language [] depth pattern = pattern →
      etaLong language [] depth (bindNames names pattern) = bindNames names pattern := by
  induction pattern using Pattern.inductionOn with
  | hbvar _ => intros; rfl
  | hfvar name =>
      intro names depth fixed
      cases depth with
      | succ depth => rw [etaLong, wrapBinders] at fixed; cases fixed
      | zero =>
          cases found : names.findIdx? (· == some name) with
          | none => simp only [bindNames, found]; rfl
          | some index => simp only [bindNames, found]; rfl
  | happly label arguments ih =>
      intro names depth fixed
      rw [etaLong_apply] at fixed
      simp only [bindNames, bindNamesList_eq_map]
      rw [etaLong_apply]
      split at fixed
      · rename_i evaluation
        rw [ite_eq_left evaluation, etaScope_nil, etaList_eq_map]
        simp only [etaScope_nil, etaList_eq_map, Pattern.apply.injEq, true_and, map_eq_self_iff] at fixed
        simp only [List.map_map, Pattern.apply.injEq, true_and]
        exact List.map_congr_left fun other member => ih other member (fixed other member)
      · rename_i evaluation
        rw [ite_eq_right evaluation]
        simp only [Pattern.apply.injEq, true_and] at fixed ⊢
        refine etaArguments_map language (map := bindNames names)
          (fun kind elements rest => by simp only [bindNames, bindNamesList_eq_map]) ?_ fixed
          (fun other member _ fixedOther => ih other member fixedOther)
        intro pattern kind elements rest bound
        cases pattern with
        | collection written original tail =>
            simp only [bindNames, Pattern.collection.injEq] at bound
            exact ⟨original, by rw [bound.1, bound.2.2]⟩
        | fvar name =>
            cases found : names.findIdx? (· == some name) with
            | none => simp only [bindNames, found] at bound; cases bound
            | some index => simp only [bindNames, found] at bound; cases bound
        | _ => cases bound
  | hlambda binder body ih =>
      intro names depth fixed
      simp only [etaLong, Pattern.lambda.injEq, true_and] at fixed
      simp only [bindNames, etaLong, ih fixed]
  | hmultiLambda arity binders body ih =>
      intro names depth fixed
      by_cases fills : binders.length = arity ∧ 0 < arity ∧ arity ≤ depth
      · rw [etaLong_multiLambda_of_le language fills] at fixed
        exact absurd fixed (nestBinders_ne_multiLambda (by
          intro empty; rw [empty] at fills; simp at fills; omega) _ _ _ _)
      · rw [etaLong_multiLambda_of_not language fills, Pattern.multiLambda.injEq] at fixed
        rw [bindNames, etaLong_multiLambda_of_not language fills, ih fixed.2.2]
  | hsubst body replacement ihBody ihReplacement =>
      intro names depth fixed
      simp only [etaLong, Pattern.subst.injEq] at fixed
      simp only [bindNames, etaLong, ihBody fixed.1, ihReplacement fixed.2]
  | hcollection kind elements rest ih =>
      intro names depth fixed
      simp only [etaLong, etaList_eq_map, Pattern.collection.injEq, true_and, and_true, map_eq_self_iff] at fixed
      simp only [bindNames, bindNamesList_eq_map, etaLong, etaList_eq_map, List.map_map,
        Pattern.collection.injEq, true_and, and_true]
      exact List.map_congr_left fun element member => ih element member (fixed element member)

/-! ### Bare collections -/

section Unwrap

theorem length_etaScope (expanded : List (String × Nat)) :
    ∀ arguments : List Pattern, (etaScope language expanded arguments).length = arguments.length
  | [] => rfl
  | argument :: arguments => by
      cases argument with
      | fvar name => rw [etaScope_fvar_cons, List.length_cons, List.length_cons, etaList_eq_map, List.length_map]
      | _ =>
          rw [etaScope_cons_of_ne language expanded (fun _ same => by cases same), List.length_cons, List.length_cons,
            etaList_eq_map, List.length_map]

theorem length_etaArguments (expanded : List (String × Nat)) :
    ∀ (parameters : List TermParam) (arguments : List Pattern),
      (etaArguments language expanded parameters arguments).length = arguments.length
  | [], [] => rfl
  | _ :: _, [] => rfl
  | [], arguments => by rw [etaArguments_nil_left, List.length_map]
  | parameter :: parameters, argument :: arguments => by
      by_cases fills : FillsCollection parameter argument
      · obtain ⟨name, kind, element, written, elements, tail, rfl, rfl⟩ := fills
        rw [etaArguments_fillsCollection, List.length_cons, List.length_cons, length_etaArguments]
      · rw [etaArguments_of_not_fillsCollection language expanded parameters arguments fills, List.length_cons,
          List.length_cons, length_etaArguments]

variable (bare : List (String × CollType))

/-- An application is in the representation of its terms exactly when its arguments are and it is no application of a
bare constructor to one collection. -/
theorem unwrap_apply_eq_self_iff (label : String) (arguments : List Pattern) :
    unwrap bare (.apply label arguments) = .apply label arguments ↔
      arguments.map (unwrap bare) = arguments ∧
        ∀ declared kind elements rest, bare.lookup label = some declared →
          arguments ≠ [.collection kind elements rest] := by
  by_cases collapses : ∃ declared kind elements rest, bare.lookup label = some declared ∧
      arguments.map (unwrap bare) = [.collection kind elements rest]
  · obtain ⟨declared, kind, elements, rest, found, shape⟩ := collapses
    rw [unwrap_apply_collection found shape]
    simp only [reduceCtorEq, false_iff, not_and, not_forall, not_not]
    intro fixed
    exact ⟨declared, kind, elements, rest, found, by rw [← fixed, shape]⟩
  · have other : ∀ declared kind elements rest, bare.lookup label = some declared →
        arguments.map (unwrap bare) ≠ [.collection kind elements rest] :=
      fun declared kind elements rest found shape => collapses ⟨declared, kind, elements, rest, found, shape⟩
    rw [unwrap_apply_of_not_collection other, Pattern.apply.injEq]
    simp only [true_and]
    constructor
    · intro fixed
      refine ⟨fixed, fun declared kind elements rest found same => other declared kind elements rest found ?_⟩
      rw [fixed, same]
    · exact fun fixed => fixed.1

theorem unwrap_wrapBinders (name : String) :
    ∀ count : Nat, unwrap bare (wrapBinders count (.fvar name)) = wrapBinders count (.fvar name)
  | 0 => rfl
  | count + 1 => by rw [wrapBinders, unwrap, unwrap_wrapBinders name count]

theorem unwrap_nestBinders (body : Pattern) :
    ∀ names : List String, unwrap bare (nestBinders names body) = nestBinders names (unwrap bare body)
  | [] => rfl
  | name :: names => by rw [nestBinders_cons, unwrap, unwrap_nestBinders body names, nestBinders_cons]

theorem wrapBinders_ne_collection (name : String) (count : Nat) (kind : CollType) (elements : List Pattern)
    (rest : Option String) : wrapBinders count (.fvar name) ≠ .collection kind elements rest := by
  cases count <;> exact fun same => by cases same

theorem bindNames_eq_collection {names : List (Option String)} {pattern : Pattern} {kind : CollType}
    {elements : List Pattern} {rest : Option String} (bound : bindNames names pattern = .collection kind elements rest) :
    ∃ written, pattern = .collection kind written rest ∧ elements = written.map (bindNames names) := by
  cases pattern with
  | collection written original tail =>
      simp only [bindNames, bindNamesList_eq_map, Pattern.collection.injEq] at bound
      exact ⟨original, by rw [bound.1, bound.2.2], bound.2.1.symm⟩
  | fvar name =>
      cases found : names.findIdx? (· == some name) with
      | none => simp only [bindNames, found] at bound; cases bound
      | some index => simp only [bindNames, found] at bound; cases bound
  | _ => cases bound

/-- **Binding names commutes with writing bare collections.** -/
theorem unwrap_bindNames (pattern : Pattern) :
    ∀ names : List (Option String), unwrap bare (bindNames names pattern) = bindNames names (unwrap bare pattern) := by
  induction pattern using Pattern.inductionOn with
  | hbvar _ => intro; rfl
  | hfvar name =>
      intro names
      cases found : names.findIdx? (· == some name) with
      | none => simp only [unwrap, bindNames, found]
      | some index => simp only [unwrap, bindNames, found]
  | happly label arguments ih =>
      intro names
      have inner : (arguments.map (bindNames names)).map (unwrap bare) =
          (arguments.map (unwrap bare)).map (bindNames names) := by
        simp only [List.map_map]
        exact List.map_congr_left fun argument member => ih argument member names
      simp only [bindNames, bindNamesList_eq_map]
      by_cases collapses : ∃ declared kind elements rest, bare.lookup label = some declared ∧
          arguments.map (unwrap bare) = [.collection kind elements rest]
      · obtain ⟨declared, kind, elements, rest, found, shape⟩ := collapses
        rw [unwrap_apply_collection found shape, unwrap_apply_collection (kind := kind)
          (elements := elements.map (bindNames names)) (rest := rest) found (by
            rw [inner, shape, List.map_cons, List.map_nil]
            simp only [bindNames, bindNamesList_eq_map])]
        simp only [bindNames, bindNamesList_eq_map]
      · have other : ∀ declared kind elements rest, bare.lookup label = some declared →
            arguments.map (unwrap bare) ≠ [.collection kind elements rest] :=
          fun declared kind elements rest found shape => collapses ⟨declared, kind, elements, rest, found, shape⟩
        rw [unwrap_apply_of_not_collection other, unwrap_apply_of_not_collection, inner]
        · simp only [bindNames, bindNamesList_eq_map]
        · intro declared kind elements rest found written
          rw [inner] at written
          match unwritten : arguments.map (unwrap bare), written with
          | [single], written =>
              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at written
              obtain ⟨original, rfl, -⟩ := bindNames_eq_collection written
              exact other declared kind original rest found unwritten
          | [], written => simp at written
          | _ :: _ :: _, written => simp at written
  | hlambda binder body ih => intro names; simp only [bindNames, unwrap, ih]
  | hmultiLambda arity binders body ih => intro names; simp only [bindNames, unwrap, opened, ih]
  | hsubst body replacement ihBody ihReplacement => intro names; simp only [bindNames, unwrap, ihBody, ihReplacement]
  | hcollection kind elements rest ih =>
      intro names
      simp only [bindNames, bindNamesList_eq_map, unwrap, unwrapList_eq_map, List.map_map]
      exact congrArg (fun patterns => Pattern.collection kind patterns rest)
        (List.map_congr_left fun element member => ih element member names)

/-- **Eta-expansion keeps a pattern in the representation of its terms**: it writes no application of a bare
constructor to one collection. -/
theorem unwrap_etaLong (expanded : List (String × Nat)) (pattern : Pattern) :
    ∀ {depth : Nat}, unwrap bare pattern = pattern →
      unwrap bare (etaLong language expanded depth pattern) = etaLong language expanded depth pattern := by
  induction pattern using Pattern.inductionOn with
  | hbvar _ => intros; rfl
  | hfvar name => intro depth _; rw [etaLong, unwrap_wrapBinders]
  | happly label arguments ih =>
      intro depth fixed
      obtain ⟨argumentsFixed, notBare⟩ := (unwrap_apply_eq_self_iff bare label arguments).mp fixed
      have each : ∀ argument ∈ arguments, unwrap bare argument = argument :=
        (map_eq_self_iff).mp argumentsFixed
      rw [etaLong_apply]
      split
      · -- an application: its head may get binders
        refine (unwrap_apply_eq_self_iff bare label _).mpr ⟨?_, ?_⟩
        · have scope : ∀ {arguments' : List Pattern}, (∀ argument ∈ arguments', argument ∈ arguments) →
              (etaScope language expanded arguments').map (unwrap bare) = etaScope language expanded arguments' := by
            intro arguments' inside
            cases arguments' with
            | nil => rfl
            | cons argument arguments' =>
                have tail : (etaList language expanded arguments').map (unwrap bare) =
                    etaList language expanded arguments' := by
                  simp only [etaList_eq_map, List.map_map]
                  exact List.map_congr_left fun other member => ih other (inside other (List.mem_cons_of_mem _ member))
                    (each other (inside other (List.mem_cons_of_mem _ member)))
                cases argument with
                | fvar name => rw [etaScope_fvar_cons, List.map_cons, tail, unwrap_wrapBinders]
                | _ =>
                    rw [etaScope_cons_of_ne language expanded (fun _ same => by cases same), List.map_cons, tail,
                      ih _ (inside _ List.mem_cons_self) (each _ (inside _ List.mem_cons_self))]
          exact scope fun _ member => member
        · intro declared kind elements rest found single
          have one := congrArg List.length single
          rw [length_etaScope, List.length_singleton] at one
          obtain ⟨argument, rfl⟩ := List.length_eq_one_iff.mp one
          by_cases isName : ∃ name, argument = .fvar name
          · obtain ⟨name, rfl⟩ := isName
            rw [etaScope_fvar_cons, List.cons.injEq] at single
            exact wrapBinders_ne_collection name _ kind elements rest single.1
          · rw [etaScope_cons_of_ne language expanded (fun name same => isName ⟨name, same⟩),
              List.cons.injEq] at single
            obtain ⟨original, rfl⟩ := etaLong_eq_collection language single.1
            exact notBare declared kind original rest found rfl
      · -- a constructor: its arguments at their parameters' slots
        refine (unwrap_apply_eq_self_iff bare label _).mpr ⟨?_, ?_⟩
        · generalize paramsOf language label = parameters
          have constructor : ∀ {parameters : List TermParam} {arguments' : List Pattern},
              (∀ argument ∈ arguments', argument ∈ arguments) →
              (etaArguments language expanded parameters arguments').map (unwrap bare) =
                etaArguments language expanded parameters arguments' := by
            intro parameters arguments' inside
            induction arguments' generalizing parameters with
            | nil => cases parameters <;> rfl
            | cons argument arguments' inner =>
                have later := fun parameters => inner (parameters := parameters)
                  (fun other member => inside other (List.mem_cons_of_mem _ member))
                have head := inside _ List.mem_cons_self
                cases parameters with
                | nil =>
                    simp only [etaArguments_nil_left, List.map_map]
                    exact List.map_congr_left fun other member =>
                      ih other (inside other member) (each other (inside other member))
                | cons parameter parameters =>
                    by_cases fills : FillsCollection parameter argument
                    · obtain ⟨name, kind, element, written, elements, tail, rfl, rfl⟩ := fills
                      have whole := ih _ head (depth := 0) (each _ head)
                      simp only [etaLong, unwrap, unwrapList_eq_map, Pattern.collection.injEq, true_and,
                        and_true] at whole
                      rw [etaArguments_fillsCollection, List.map_cons, later parameters]
                      simp only [unwrap, unwrapList_eq_map, whole]
                    · rw [etaArguments_of_not_fillsCollection language expanded parameters arguments' fills,
                        List.map_cons, later parameters, ih _ head (each _ head)]
          exact constructor fun _ member => member
        · intro declared kind elements rest found single
          generalize paramsOf language label = parameters at single
          have one := congrArg List.length single
          rw [length_etaArguments, List.length_singleton] at one
          obtain ⟨argument, rfl⟩ := List.length_eq_one_iff.mp one
          cases parameters with
          | nil =>
              rw [etaArguments_nil_left, List.map_cons, List.map_nil, List.cons.injEq] at single
              obtain ⟨original, rfl⟩ := etaLong_eq_collection language single.1
              exact notBare declared kind original rest found rfl
          | cons parameter parameters =>
              by_cases fills : FillsCollection parameter argument
              · obtain ⟨name, kind', element, written, elements', tail, rfl, rfl⟩ := fills
                exact notBare declared written elements' tail found rfl
              · rw [etaArguments_of_not_fillsCollection language expanded parameters [] fills,
                  List.cons.injEq] at single
                obtain ⟨original, rfl⟩ := etaLong_eq_collection language single.1
                exact notBare declared kind original rest found rfl
  | hlambda binder body ih =>
      intro depth fixed
      simp only [unwrap, Pattern.lambda.injEq, true_and] at fixed
      simp only [etaLong, unwrap, ih fixed]
  | hmultiLambda arity binders body ih =>
      intro depth fixed
      simp only [unwrap, Pattern.multiLambda.injEq, true_and] at fixed
      by_cases fills : binders.length = arity ∧ 0 < arity ∧ arity ≤ depth
      · rw [etaLong_multiLambda_of_le language fills, unwrap_nestBinders, ih fixed]
      · rw [etaLong_multiLambda_of_not language fills, unwrap, ih fixed]
  | hsubst body replacement ihBody ihReplacement =>
      intro depth fixed
      simp only [unwrap, Pattern.subst.injEq] at fixed
      simp only [etaLong, unwrap, ihBody fixed.1, ihReplacement fixed.2]
  | hcollection kind elements rest ih =>
      intro depth fixed
      simp only [unwrap, unwrapList_eq_map, Pattern.collection.injEq, true_and, and_true, map_eq_self_iff] at fixed
      simp only [etaLong, etaList_eq_map, unwrap, unwrapList_eq_map, List.map_map, Pattern.collection.injEq, true_and,
        and_true]
      exact List.map_congr_left fun element member => ih element member (fixed element member)

theorem unwrapPremise_bindNamesPremise : ∀ premise : Premise,
    unwrapPremise bare (bindNamesPremise premise) = bindNamesPremise (unwrapPremise bare premise)
  | .freshness _ => by simp only [bindNamesPremise, unwrapPremise, unwrap_bindNames]
  | .congruence _ _ => by simp only [bindNamesPremise, unwrapPremise, unwrap_bindNames]
  | .scopedStep _ => rfl
  | .relationQuery _ arguments => by
      simp only [bindNamesPremise, unwrapPremise, List.map_map]
      exact congrArg _ (List.map_congr_left fun argument _ => unwrap_bindNames bare argument [])
  | .forAll _ _ body => by simp only [bindNamesPremise, unwrapPremise, unwrapPremise_bindNamesPremise body]

theorem unwrapPremise_etaLongPremise (expanded : List (String × Nat)) : ∀ {premise : Premise},
    unwrapPremise bare premise = premise →
      unwrapPremise bare (etaLongPremise language expanded premise) = etaLongPremise language expanded premise
  | .freshness _, fixed => fixed
  | .congruence _ _, fixed => by
      simp only [unwrapPremise, Premise.congruence.injEq] at fixed
      simp only [etaLongPremise, unwrapPremise, unwrap_etaLong language bare expanded _ fixed.1,
        unwrap_etaLong language bare expanded _ fixed.2]
  | .scopedStep _, fixed => fixed
  | .relationQuery _ arguments, fixed => by
      simp only [unwrapPremise, Premise.relationQuery.injEq, true_and, map_eq_self_iff] at fixed
      simp only [etaLongPremise, unwrapPremise, List.map_map, Premise.relationQuery.injEq, true_and]
      exact List.map_congr_left fun argument member =>
        unwrap_etaLong language bare expanded argument (fixed argument member)
  | .forAll _ _ body, fixed => by
      simp only [unwrapPremise, Premise.forAll.injEq, true_and] at fixed
      simp only [etaLongPremise, unwrapPremise, unwrapPremise_etaLongPremise expanded fixed]

end Unwrap


/-! ### Reading at one grammar -/

/-- **Eta-expansion reads only the grammar**: two languages with one grammar read every pattern alike. -/
theorem etaLong_congr {first second : LanguageDef.Source} (same : first.terms = second.terms)
    (expanded : List (String × Nat)) (pattern : Pattern) :
    ∀ depth, etaLong first expanded depth pattern = etaLong second expanded depth pattern := by
  induction pattern using Pattern.inductionOn with
  | hbvar _ => intro; rfl
  | hfvar _ => intro; rfl
  | happly label arguments ih =>
      intro depth
      rw [etaLong_apply, etaLong_apply, paramsOf_congr same]
      have scope : ∀ {arguments' : List Pattern}, (∀ argument ∈ arguments', argument ∈ arguments) →
          etaScope first expanded arguments' = etaScope second expanded arguments' := by
        intro arguments' inside
        induction arguments' with
        | nil => rfl
        | cons argument arguments' inner =>
            have tail := List.map_congr_left fun other member =>
              ih other (inside other (List.mem_cons_of_mem _ member)) 0
            cases argument with
            | fvar name => rw [etaScope_fvar_cons, etaScope_fvar_cons, etaList_eq_map, etaList_eq_map, tail]
            | _ =>
                rw [etaScope_cons_of_ne first expanded (fun _ same => by cases same),
                  etaScope_cons_of_ne second expanded (fun _ same => by cases same), etaList_eq_map, etaList_eq_map,
                  tail, ih _ (inside _ List.mem_cons_self) 0]
      have constructor : ∀ {parameters : List TermParam} {arguments' : List Pattern},
          (∀ argument ∈ arguments', argument ∈ arguments) →
          etaArguments first expanded parameters arguments' = etaArguments second expanded parameters arguments' := by
        intro parameters arguments' inside
        induction arguments' generalizing parameters with
        | nil => cases parameters <;> rfl
        | cons argument arguments' inner =>
            have later := fun parameters => inner (parameters := parameters)
              (fun other member => inside other (List.mem_cons_of_mem _ member))
            cases parameters with
            | nil =>
                simp only [etaArguments_nil_left]
                exact List.map_congr_left fun other member =>
                  ih other (inside other (by simpa using member)) 0
            | cons parameter parameters =>
                by_cases fills : FillsCollection parameter argument
                · obtain ⟨name, kind, element, written, elements, tail, rfl, rfl⟩ := fills
                  have whole := ih _ (inside _ List.mem_cons_self) 0
                  simp only [etaLong, Pattern.collection.injEq, true_and, and_true] at whole
                  rw [etaArguments_fillsCollection, etaArguments_fillsCollection, whole, later]
                · rw [etaArguments_of_not_fillsCollection first expanded parameters arguments' fills,
                    etaArguments_of_not_fillsCollection second expanded parameters arguments' fills,
                    ih _ (inside _ List.mem_cons_self), later]
      split
      · rw [scope fun _ member => member]
      · rw [constructor fun _ member => member]
  | hlambda binder body ih => intro depth; simp only [etaLong, ih]
  | hmultiLambda arity binders body ih => intro depth; simp only [etaLong, ih]
  | hsubst body replacement ihBody ihReplacement => intro depth; simp only [etaLong, ihBody, ihReplacement]
  | hcollection kind elements rest ih =>
      intro depth
      simp only [etaLong, etaList_eq_map]
      rw [List.map_congr_left fun element member => ih element member 0]

/-- **Finding the metavariables filling slots reads only the grammar.** -/
theorem slotDepths_congr {first second : LanguageDef.Source} (same : first.terms = second.terms) (pattern : Pattern) :
    ∀ depth, slotDepths first depth pattern = slotDepths second depth pattern := by
  induction pattern using Pattern.inductionOn with
  | hbvar _ => intro; rfl
  | hfvar _ => intro depth; cases depth <;> rfl
  | happly label arguments ih =>
      intro depth
      rw [slotDepths_apply, slotDepths_apply, paramsOf_congr same]
      have constructor : ∀ {parameters : List TermParam} {arguments' : List Pattern},
          (∀ argument ∈ arguments', argument ∈ arguments) →
          slotArguments first parameters arguments' = slotArguments second parameters arguments' := by
        intro parameters arguments' inside
        induction arguments' generalizing parameters with
        | nil => cases parameters <;> rfl
        | cons argument arguments' inner =>
            cases parameters with
            | nil =>
                simp only [slotArguments_nil_left]
                exact List.flatMap_congr fun other member => ih other (inside other member) 0
            | cons parameter parameters =>
                rw [slotArguments_cons, slotArguments_cons, ih _ (inside _ List.mem_cons_self),
                  inner (fun other member => inside other (List.mem_cons_of_mem _ member))]
      split
      · simp only [slotList_eq_flatMap]
        exact List.flatMap_congr fun other member => ih other member 0
      · exact constructor fun _ member => member
  | hlambda binder body ih => intro depth; simp only [slotDepths, ih]
  | hmultiLambda arity binders body ih => intro depth; simp only [slotDepths, ih]
  | hsubst body replacement ihBody ihReplacement => intro depth; simp only [slotDepths, ihBody, ihReplacement]
  | hcollection kind elements rest ih =>
      intro depth
      simp only [slotDepths, slotList_eq_flatMap]
      exact List.flatMap_congr fun element member => ih element member 0

theorem etaLongPremise_congr {first second : LanguageDef.Source} (same : first.terms = second.terms)
    (expanded : List (String × Nat)) : ∀ premise : Premise,
      etaLongPremise first expanded premise = etaLongPremise second expanded premise
  | .freshness _ => rfl
  | .congruence _ _ => by simp only [etaLongPremise, etaLong_congr same]
  | .scopedStep _ => rfl
  | .relationQuery _ _ => by simp only [etaLongPremise, funext (etaLong_congr same expanded · 0)]
  | .forAll _ _ body => by simp only [etaLongPremise, etaLongPremise_congr same expanded body]

theorem etaLongRule_congr {first second : LanguageDef.Source} (same : first.terms = second.terms) :
    etaLongRule first = etaLongRule second := by
  funext rule
  simp only [etaLongRule, slotDepths_congr same, etaLong_congr same, funext (etaLongPremise_congr same _)]

theorem etaLongEquation_congr {first second : LanguageDef.Source} (same : first.terms = second.terms) :
    etaLongEquation first = etaLongEquation second := by
  funext equation
  simp only [etaLongEquation, slotDepths_congr same, etaLong_congr same, funext (etaLongPremise_congr same _)]

/-! ### Rows and languages -/

theorem etaLongPremise_etaLongPremise (expanded : List (String × Nat)) : ∀ premise : Premise,
    etaLongPremise language [] (etaLongPremise language expanded premise) = etaLongPremise language expanded premise
  | .freshness _ => rfl
  | .congruence _ _ => by simp only [etaLongPremise, etaLong_etaLong]
  | .scopedStep _ => rfl
  | .relationQuery _ arguments => by
      simp only [etaLongPremise, List.map_map, Premise.relationQuery.injEq, true_and]
      exact List.map_congr_left fun argument _ => etaLong_etaLong language expanded argument 0
  | .forAll _ _ body => by simp only [etaLongPremise, etaLongPremise_etaLongPremise expanded body]

/-- **A rule is eta-long when its sides and premises are**: none of its metavariables fills a slot of its left side, so
none stands for an abstraction. -/
theorem etaLongRule_eq_self {rule : RewriteRule} (left : etaLong language [] 0 rule.left = rule.left)
    (right : etaLong language [] 0 rule.right = rule.right)
    (premises : ∀ premise ∈ rule.premises, etaLongPremise language [] premise = premise) :
    etaLongRule language rule = rule := by
  simp only [etaLongRule, slotDepths_of_etaLong language rule.left left, left, right,
    (map_eq_self_iff).mpr premises]

theorem etaLongEquation_eq_self {equation : Equation} (left : etaLong language [] 0 equation.left = equation.left)
    (right : etaLong language [] 0 equation.right = equation.right)
    (premises : ∀ premise ∈ equation.premises, etaLongPremise language [] premise = premise) :
    etaLongEquation language equation = equation := by
  simp only [etaLongEquation, slotDepths_of_etaLong language equation.left left, left, right,
    (map_eq_self_iff).mpr premises]

/-- **An eta-long rule's sides and premises are eta-long**, with nothing standing for an abstraction. -/
theorem etaLong_of_etaLongRule {rule : RewriteRule} (fixed : etaLongRule language rule = rule) :
    etaLong language [] 0 rule.left = rule.left ∧ etaLong language [] 0 rule.right = rule.right ∧
      ∀ premise ∈ rule.premises, etaLongPremise language [] premise = premise := by
  have left := congrArg RewriteRule.left fixed
  have right := congrArg RewriteRule.right fixed
  have premises := congrArg RewriteRule.premises fixed
  simp only [etaLongRule] at left right premises
  have none : slotDepths language 0 rule.left = [] := slotDepths_of_etaLong language rule.left left
  rw [none] at left right premises
  exact ⟨left, right, (map_eq_self_iff).mp premises⟩

theorem etaLong_of_etaLongEquation {equation : Equation} (fixed : etaLongEquation language equation = equation) :
    etaLong language [] 0 equation.left = equation.left ∧ etaLong language [] 0 equation.right = equation.right ∧
      ∀ premise ∈ equation.premises, etaLongPremise language [] premise = premise := by
  have left := congrArg Equation.left fixed
  have right := congrArg Equation.right fixed
  have premises := congrArg Equation.premises fixed
  simp only [etaLongEquation] at left right premises
  have none : slotDepths language 0 equation.left = [] := slotDepths_of_etaLong language equation.left left
  rw [none] at left right premises
  exact ⟨left, right, (map_eq_self_iff).mp premises⟩

theorem etaLongRule_etaLongRule (rule : RewriteRule) :
    etaLongRule language (etaLongRule language rule) = etaLongRule language rule := by
  apply etaLongRule_eq_self
  · exact etaLong_etaLong language _ rule.left 0
  · exact etaLong_etaLong language _ rule.right 0
  · intro premise member
    obtain ⟨original, _, rfl⟩ := List.mem_map.mp member
    exact etaLongPremise_etaLongPremise language _ original

theorem etaLongEquation_etaLongEquation (equation : Equation) :
    etaLongEquation language (etaLongEquation language equation) = etaLongEquation language equation := by
  apply etaLongEquation_eq_self
  · exact etaLong_etaLong language _ equation.left 0
  · exact etaLong_etaLong language _ equation.right 0
  · intro premise member
    obtain ⟨original, _, rfl⟩ := List.mem_map.mp member
    exact etaLongPremise_etaLongPremise language _ original


theorem etaLongPremise_bindNamesPremise : ∀ {premise : Premise}, etaLongPremise language [] premise = premise →
    etaLongPremise language [] (bindNamesPremise premise) = bindNamesPremise premise
  | .freshness _, _ => rfl
  | .congruence _ _, fixed => by
      simp only [etaLongPremise, Premise.congruence.injEq] at fixed
      simp only [bindNamesPremise, etaLongPremise, etaLong_bindNames language _ fixed.1,
        etaLong_bindNames language _ fixed.2]
  | .scopedStep _, _ => rfl
  | .relationQuery _ arguments, fixed => by
      simp only [etaLongPremise, Premise.relationQuery.injEq, true_and, map_eq_self_iff] at fixed
      simp only [bindNamesPremise, etaLongPremise, List.map_map, Premise.relationQuery.injEq, true_and]
      exact List.map_congr_left fun argument member => etaLong_bindNames language argument (fixed argument member)
  | .forAll _ _ body, fixed => by
      simp only [etaLongPremise, Premise.forAll.injEq, true_and] at fixed
      simp only [bindNamesPremise, etaLongPremise, etaLongPremise_bindNamesPremise fixed]

theorem etaLongPremise_explicitSubstPremise : ∀ {premise : Premise}, etaLongPremise language [] premise = premise →
    etaLongPremise language [] (explicitSubstPremise premise) = explicitSubstPremise premise
  | .freshness _, _ => rfl
  | .congruence _ _, fixed => by
      simp only [etaLongPremise, Premise.congruence.injEq] at fixed
      simp only [explicitSubstPremise, etaLongPremise, etaLong_explicitSubst language _ fixed.1,
        etaLong_explicitSubst language _ fixed.2]
  | .scopedStep _, _ => rfl
  | .relationQuery _ arguments, fixed => by
      simp only [etaLongPremise, Premise.relationQuery.injEq, true_and, map_eq_self_iff] at fixed
      simp only [explicitSubstPremise, etaLongPremise, List.map_map, Premise.relationQuery.injEq, true_and]
      exact List.map_congr_left fun argument member => etaLong_explicitSubst language argument (fixed argument member)
  | .forAll _ _ body, fixed => by
      simp only [etaLongPremise, Premise.forAll.injEq, true_and] at fixed
      simp only [explicitSubstPremise, etaLongPremise, etaLongPremise_explicitSubstPremise fixed]

end EtaLong

/-- A language whose rules and equations eta-expansion changes none of is eta-long. -/
theorem etaLongLanguage_eq_self {language : LanguageDef.Source}
    (rules : language.rewrites.map (etaLongRule language) = language.rewrites)
    (equations : language.equations.map (etaLongEquation language) = language.equations) :
    etaLongLanguage language = language := by
  simp only [etaLongLanguage, rules, equations]

/-- **Eta-expansion of a language is idempotent.** -/
theorem etaLongLanguage_etaLongLanguage (language : LanguageDef.Source) :
    etaLongLanguage (etaLongLanguage language) = etaLongLanguage language := by
  apply etaLongLanguage_eq_self
  · rw [etaLongRule_congr (first := etaLongLanguage language) (second := language) rfl]
    simp only [etaLongLanguage, List.map_map]
    exact List.map_congr_left fun rule _ => etaLongRule_etaLongRule language rule
  · rw [etaLongEquation_congr (first := etaLongLanguage language) (second := language) rfl]
    simp only [etaLongLanguage, List.map_map]
    exact List.map_congr_left fun equation _ => etaLongEquation_etaLongEquation language equation


/-- **Binding names keeps a language eta-long.** -/
theorem etaLongLanguage_bindNamesLanguage {language : LanguageDef.Source} (fixed : etaLongLanguage language = language) :
    etaLongLanguage (bindNamesLanguage language) = bindNamesLanguage language := by
  have rules := congrArg LanguageDef.Source.rewrites fixed
  have equations := congrArg LanguageDef.Source.equations fixed
  simp only [etaLongLanguage, map_eq_self_iff] at rules equations
  apply etaLongLanguage_eq_self
  · rw [etaLongRule_congr (first := bindNamesLanguage language) (second := language) rfl]
    simp only [bindNamesLanguage]
    refine (map_eq_self_iff).mpr fun rule member => ?_
    obtain ⟨original, inside, rfl⟩ := List.mem_map.mp member
    obtain ⟨left, right, premises⟩ := etaLong_of_etaLongRule language (rules original inside)
    apply etaLongRule_eq_self
    · exact etaLong_bindNames language _ left
    · exact etaLong_bindNames language _ right
    · intro premise inPremises
      obtain ⟨premise, premiseInside, rfl⟩ := List.mem_map.mp inPremises
      exact etaLongPremise_bindNamesPremise language (premises premise premiseInside)
  · rw [etaLongEquation_congr (first := bindNamesLanguage language) (second := language) rfl]
    simp only [bindNamesLanguage]
    refine (map_eq_self_iff).mpr fun equation member => ?_
    obtain ⟨original, inside, rfl⟩ := List.mem_map.mp member
    obtain ⟨left, right, premises⟩ := etaLong_of_etaLongEquation language (equations original inside)
    apply etaLongEquation_eq_self
    · exact etaLong_bindNames language _ left
    · exact etaLong_bindNames language _ right
    · intro premise inPremises
      obtain ⟨premise, premiseInside, rfl⟩ := List.mem_map.mp inPremises
      exact etaLongPremise_bindNamesPremise language (premises premise premiseInside)

/-- **Explicit substitution keeps a language eta-long.** -/
theorem etaLongLanguage_explicitSubstLanguage {language : LanguageDef.Source} (fixed : etaLongLanguage language = language) :
    etaLongLanguage (explicitSubstLanguage language) = explicitSubstLanguage language := by
  have rules := congrArg LanguageDef.Source.rewrites fixed
  have equations := congrArg LanguageDef.Source.equations fixed
  simp only [etaLongLanguage, map_eq_self_iff] at rules equations
  apply etaLongLanguage_eq_self
  · rw [etaLongRule_congr (first := explicitSubstLanguage language) (second := language) rfl]
    simp only [explicitSubstLanguage]
    refine (map_eq_self_iff).mpr fun rule member => ?_
    obtain ⟨original, inside, rfl⟩ := List.mem_map.mp member
    obtain ⟨left, right, premises⟩ := etaLong_of_etaLongRule language (rules original inside)
    apply etaLongRule_eq_self
    · exact etaLong_explicitSubst language _ left
    · exact etaLong_explicitSubst language _ right
    · intro premise inPremises
      obtain ⟨premise, premiseInside, rfl⟩ := List.mem_map.mp inPremises
      exact etaLongPremise_explicitSubstPremise language (premises premise premiseInside)
  · rw [etaLongEquation_congr (first := explicitSubstLanguage language) (second := language) rfl]
    simp only [explicitSubstLanguage]
    refine (map_eq_self_iff).mpr fun equation member => ?_
    obtain ⟨original, inside, rfl⟩ := List.mem_map.mp member
    obtain ⟨left, right, premises⟩ := etaLong_of_etaLongEquation language (equations original inside)
    apply etaLongEquation_eq_self
    · exact etaLong_explicitSubst language _ left
    · exact etaLong_explicitSubst language _ right
    · intro premise inPremises
      obtain ⟨premise, premiseInside, rfl⟩ := List.mem_map.mp inPremises
      exact etaLongPremise_explicitSubstPremise language (premises premise premiseInside)


theorem unwrapRule_bindNamesRule (bare : List (String × CollType)) (rule : RewriteRule) :
    unwrapRule bare (bindNamesRule rule) = bindNamesRule (unwrapRule bare rule) := by
  simp only [unwrapRule, bindNamesRule, unwrap_bindNames, List.map_map]
  congr 1
  exact List.map_congr_left fun premise _ => unwrapPremise_bindNamesPremise bare premise

theorem unwrapEquation_bindNamesEquation (bare : List (String × CollType)) (equation : Equation) :
    unwrapEquation bare (bindNamesEquation equation) = bindNamesEquation (unwrapEquation bare equation) := by
  simp only [unwrapEquation, bindNamesEquation, unwrap_bindNames, List.map_map]
  congr 1
  exact List.map_congr_left fun premise _ => unwrapPremise_bindNamesPremise bare premise

/-- **Binding names keeps a language in the representation of its terms.** -/
theorem unwrapLanguage_bindNamesLanguage {language : LanguageDef.Source} (fixed : unwrapLanguage language = language) :
    unwrapLanguage (bindNamesLanguage language) = bindNamesLanguage language := by
  have rules : language.rewrites.map (unwrapRule (bareLabels language)) = language.rewrites := by
    simpa only [unwrapLanguage] using congrArg LanguageDef.Source.rewrites fixed
  have equations : language.equations.map (unwrapEquation (bareLabels language)) = language.equations := by
    simpa only [unwrapLanguage] using congrArg LanguageDef.Source.equations fixed
  have rulesFixed : (language.rewrites.map bindNamesRule).map (unwrapRule (bareLabels language)) =
      language.rewrites.map bindNamesRule := by
    conv_rhs => rw [← rules]
    simp only [List.map_map]
    exact List.map_congr_left fun rule _ => unwrapRule_bindNamesRule _ rule
  have equationsFixed : (language.equations.map bindNamesEquation).map (unwrapEquation (bareLabels language)) =
      language.equations.map bindNamesEquation := by
    conv_rhs => rw [← equations]
    simp only [List.map_map]
    exact List.map_congr_left fun equation _ => unwrapEquation_bindNamesEquation _ equation
  show { bindNamesLanguage language with
      «rewrites» := (language.rewrites.map bindNamesRule).map (unwrapRule (bareLabels language))
      «equations» := (language.equations.map bindNamesEquation).map (unwrapEquation (bareLabels language)) } =
    bindNamesLanguage language
  rw [rulesFixed, equationsFixed]
  rfl

/-- **Eta-expansion keeps a language in the representation of its terms.** -/
theorem unwrapLanguage_etaLongLanguage {language : LanguageDef.Source} (fixed : unwrapLanguage language = language) :
    unwrapLanguage (etaLongLanguage language) = etaLongLanguage language := by
  have rules : ∀ rule ∈ language.rewrites, unwrapRule (bareLabels language) rule = rule := by
    have := congrArg LanguageDef.Source.rewrites fixed
    simp only [unwrapLanguage, map_eq_self_iff] at this
    exact this
  have equations : ∀ equation ∈ language.equations, unwrapEquation (bareLabels language) equation = equation := by
    have := congrArg LanguageDef.Source.equations fixed
    simp only [unwrapLanguage, map_eq_self_iff] at this
    exact this
  have rulesFixed : (language.rewrites.map (etaLongRule language)).map (unwrapRule (bareLabels language)) =
      language.rewrites.map (etaLongRule language) := by
    refine (map_eq_self_iff).mpr fun read member => ?_
    obtain ⟨rule, inside, rfl⟩ := List.mem_map.mp member
    have premises := congrArg RewriteRule.premises (rules rule inside)
    have left := congrArg RewriteRule.left (rules rule inside)
    have right := congrArg RewriteRule.right (rules rule inside)
    simp only [unwrapRule, map_eq_self_iff] at premises left right
    simp only [unwrapRule, etaLongRule, unwrap_etaLong language _ _ _ left, unwrap_etaLong language _ _ _ right,
      List.map_map, RewriteRule.mk.injEq, and_true, true_and]
    exact List.map_congr_left fun premise member =>
      unwrapPremise_etaLongPremise language _ _ (premises premise member)
  have equationsFixed : (language.equations.map (etaLongEquation language)).map
      (unwrapEquation (bareLabels language)) = language.equations.map (etaLongEquation language) := by
    refine (map_eq_self_iff).mpr fun read member => ?_
    obtain ⟨equation, inside, rfl⟩ := List.mem_map.mp member
    have premises := congrArg Equation.premises (equations equation inside)
    have left := congrArg Equation.left (equations equation inside)
    have right := congrArg Equation.right (equations equation inside)
    simp only [unwrapEquation, map_eq_self_iff] at premises left right
    simp only [unwrapEquation, etaLongEquation, unwrap_etaLong language _ _ _ left,
      unwrap_etaLong language _ _ _ right, List.map_map, Equation.mk.injEq, and_true, true_and]
    exact List.map_congr_left fun premise member =>
      unwrapPremise_etaLongPremise language _ _ (premises premise member)
  show { etaLongLanguage language with
      «rewrites» := (language.rewrites.map (etaLongRule language)).map (unwrapRule (bareLabels language))
      «equations» := (language.equations.map (etaLongEquation language)).map
        (unwrapEquation (bareLabels language)) } = etaLongLanguage language
  rw [rulesFixed, equationsFixed]
  rfl

#print axioms bindNames_fvar_eq_self_iff
#print axioms bindNames_bindNames
#print axioms bindNamesLanguage_bindNamesLanguage
#print axioms bindNames_liftBVars
#print axioms bindNames_explicitSubst
#print axioms bindNamesLanguage_explicitSubstLanguage
#print axioms etaLong_etaLong
#print axioms slotDepths_of_etaLong
#print axioms slotDepths_etaLong
#print axioms etaLong_liftBVars
#print axioms etaLong_explicitSubst
#print axioms etaLong_bindNames
#print axioms etaLong_congr
#print axioms etaLongLanguage_etaLongLanguage
#print axioms etaLongLanguage_bindNamesLanguage
#print axioms etaLongLanguage_explicitSubstLanguage
#print axioms unwrap_bindNames
#print axioms unwrap_etaLong
#print axioms unwrapLanguage_bindNamesLanguage
#print axioms unwrapLanguage_etaLongLanguage

end Mettapedia.OSLF.MeTTaIL.BinderReading
