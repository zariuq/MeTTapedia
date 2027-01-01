module

public import Mettapedia.OSLF.MeTTaIL.CoreLanguageDef

/-!
# Applications of abstractions as explicit substitutions

An application `(eval f a)` of an abstraction denotes a substitution: `(eval ^x.b a)` is `[a/#0]b`, and a
chain `(eval (eval ^x.^y.b q) a)` is `[q/#0]([a/#0]b)` (`CoreReduction.applicationSubst?`).
`CoreReduction.explicitSubst` writes every such application as its substitution, innermost first, in the
locally nameless representation. The core reading of a language resolves its binder names through the same
node (`CoreReduction.resolve`, `CoreReduction.applicationOf`), and module elaboration writes its rules and
equations so.

* `liftBVars_liftBVars_of_le`: lifts at two cutoffs commute;
* `explicitSubst_liftBVars`: explicit substitution commutes with lifting;
* `explicitSubst_explicitSubst`: it is idempotent, and so is it on a language
  (`explicitSubstLanguage_explicitSubstLanguage`);
* `unwrap_explicitSubst`: it commutes with writing bare collections (`CoreReduction.unwrap`), so a language in the
  representation of its terms stays there (`unwrapLanguage_explicitSubstLanguage`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.CoreReduction

open Syntax

/-- An application of a bare constructor to a collection is the collection, at the declared kind. -/
theorem unwrap_apply_collection {bare : List (String × CollType)} {label : String}
    {arguments : List Pattern} {declared : CollType} (found : bare.lookup label = some declared)
    {kind : CollType} {elements : List Pattern} {rest : Option String}
    (shape : arguments.map (unwrap bare) = [.collection kind elements rest]) :
    unwrap bare (.apply label arguments) = .collection declared elements rest := by
  rw [unwrap, found, unwrapList_eq_map]
  simp only [shape]

/-- An application that is not a bare constructor's to one collection stays an application. -/
theorem unwrap_apply_of_not_collection {bare : List (String × CollType)} {label : String}
    {arguments : List Pattern}
    (shape : ∀ declared kind elements rest, bare.lookup label = some declared →
      arguments.map (unwrap bare) ≠ [.collection kind elements rest]) :
    unwrap bare (.apply label arguments) = .apply label (arguments.map (unwrap bare)) := by
  rw [unwrap, unwrapList_eq_map]
  cases found : bare.lookup label with
  | none => rfl
  | some declared =>
      dsimp only
      split
      · rename_i kind elements rest written
        exact absurd written (shape _ _ _ _ found)
      · rfl

/-- The substitution an application denotes is a substitution node. -/
theorem applicationSubst?_eq_subst :
    ∀ {function argument result : Pattern}, applicationSubst? function argument = some result →
      ∃ body replacement, result = .subst body replacement
  | .lambda _ body, argument, _, computed => by
      simp only [applicationSubst?, Option.some.injEq] at computed
      exact ⟨body, argument, computed.symm⟩
  | .subst _ replacement, _, _, computed => by
      simp only [applicationSubst?, Option.map_eq_some_iff] at computed
      obtain ⟨inner, _, rfl⟩ := computed
      exact ⟨inner, replacement, rfl⟩
  | .multiLambda 1 _ body, argument, _, computed => by
      simp only [applicationSubst?, Option.some.injEq] at computed
      exact ⟨body, argument, computed.symm⟩
  | .multiLambda (_ + 2) _ _, argument, _, computed => by
      simp only [applicationSubst?, Option.some.injEq] at computed
      exact ⟨_, argument, computed.symm⟩
  | .multiLambda 0 _ _, _, _, computed => by simp [applicationSubst?] at computed
  | .bvar _, _, _, computed => by cases computed
  | .fvar _, _, _, computed => by cases computed
  | .apply _ _, _, _, computed => by cases computed
  | .collection _ _ _, _, _, computed => by cases computed

/-- **An application node is its node, or the substitution its two arguments denote.** -/
theorem applicationOf_eq_or (label : String) (arguments : List Pattern) :
    applicationOf label arguments = .apply label arguments ∨
      ∃ function argument result, arguments = [function, argument] ∧ label = Pattern.evalHead ∧
        applicationSubst? function argument = some result ∧ applicationOf label arguments = result := by
  unfold applicationOf
  split
  · rename_i evaluation
    match arguments with
    | [function, argument] =>
        cases computed : applicationSubst? function argument with
        | none => exact .inl (by simp [computed])
        | some result =>
            exact .inr ⟨function, argument, result, rfl, eq_of_beq evaluation, computed, by simp [computed]⟩
    | [] => exact .inl rfl
    | [_] => exact .inl rfl
    | _ :: _ :: _ :: _ => exact .inl rfl
  · exact .inl rfl

/-- The node of an application of an evaluation to two arguments. -/
theorem applicationOf_evalHead (function argument : Pattern) :
    applicationOf Pattern.evalHead [function, argument] =
      (applicationSubst? function argument).getD (.apply Pattern.evalHead [function, argument]) := by
  simp [applicationOf]

end Mettapedia.OSLF.MeTTaIL.CoreReduction

namespace Mettapedia.OSLF.MeTTaIL.ExplicitSubstitution

open Syntax
open CoreReduction
open Substitution (liftBVars liftBVarsList liftBVarsList_eq_map)

/-! ## Lifting -/

theorem liftBVars_bvar_of_le {cutoff index : Nat} (above : cutoff ≤ index) (shift : Nat) :
    liftBVars cutoff shift (.bvar index) = .bvar (index + shift) := by
  simp [liftBVars, above]

theorem liftBVars_bvar_of_lt {cutoff index : Nat} (below : index < cutoff) (shift : Nat) :
    liftBVars cutoff shift (.bvar index) = .bvar index := by
  simp only [liftBVars, ge_iff_le, Nat.not_le.mpr below, ite_false]

/-- A lift is a collection exactly when it lifts one, of its kind and rest. -/
theorem liftBVars_eq_collection {cutoff shift : Nat} {pattern : Pattern} {kind : CollType}
    {elements : List Pattern} {rest : Option String}
    (lifted : liftBVars cutoff shift pattern = .collection kind elements rest) :
    ∃ written, pattern = .collection kind written rest := by
  match pattern, lifted with
  | .collection _ written _, lifted =>
      simp only [liftBVars, Pattern.collection.injEq] at lifted
      exact ⟨written, by rw [lifted.1, lifted.2.2]⟩
  | .bvar index, lifted =>
      by_cases above : cutoff ≤ index
      · rw [liftBVars_bvar_of_le above] at lifted; cases lifted
      · rw [liftBVars_bvar_of_lt (Nat.lt_of_not_le above)] at lifted; cases lifted

/-- **Lifts at two cutoffs commute**: lifting by `lowShift` at a cutoff below `high` moves the cutoff `high` up by
`lowShift`. -/
theorem liftBVars_liftBVars_of_le (pattern : Pattern) :
    ∀ {low high : Nat} (lowShift highShift : Nat), low ≤ high →
      liftBVars low lowShift (liftBVars high highShift pattern) =
        liftBVars (high + lowShift) highShift (liftBVars low lowShift pattern) := by
  induction pattern using Pattern.inductionOn with
  | hbvar index =>
      intro low high lowShift highShift ordered
      by_cases above : high ≤ index
      · rw [liftBVars_bvar_of_le above, liftBVars_bvar_of_le (by omega),
          liftBVars_bvar_of_le (by omega : low ≤ index),
          liftBVars_bvar_of_le (by omega : high + lowShift ≤ index + lowShift)]
        congr 1
        omega
      · by_cases aboveLow : low ≤ index
        · rw [liftBVars_bvar_of_lt (by omega), liftBVars_bvar_of_le aboveLow,
            liftBVars_bvar_of_lt (by omega : index + lowShift < high + lowShift)]
        · rw [liftBVars_bvar_of_lt (by omega), liftBVars_bvar_of_lt (by omega),
            liftBVars_bvar_of_lt (by omega : index < high + lowShift)]
  | hfvar _ => intros; rfl
  | happly constructor arguments ih =>
      intro low high lowShift highShift ordered
      simp only [liftBVars, liftBVarsList_eq_map, List.map_map]
      exact congrArg (Pattern.apply constructor)
        (List.map_congr_left fun argument member => ih argument member lowShift highShift ordered)
  | hlambda binder body ih =>
      intro low high lowShift highShift ordered
      simp only [liftBVars]
      rw [ih lowShift highShift (by omega), Nat.add_right_comm]
  | hmultiLambda arity binders body ih =>
      intro low high lowShift highShift ordered
      simp only [liftBVars]
      rw [ih lowShift highShift (by omega), Nat.add_right_comm]
  | hsubst body replacement ihBody ihReplacement =>
      intro low high lowShift highShift ordered
      simp only [liftBVars]
      rw [ihBody lowShift highShift (by omega), ihReplacement lowShift highShift ordered, Nat.add_right_comm]
  | hcollection kind elements rest ih =>
      intro low high lowShift highShift ordered
      simp only [liftBVars, liftBVarsList_eq_map, List.map_map]
      exact congrArg (fun patterns => Pattern.collection kind patterns rest)
        (List.map_congr_left fun element member => ih element member lowShift highShift ordered)

/-- **The substitution an application denotes commutes with lifting.** -/
theorem applicationSubst?_liftBVars :
    ∀ (function argument : Pattern) (cutoff shift : Nat),
      applicationSubst? (liftBVars cutoff shift function) (liftBVars cutoff shift argument) =
        (applicationSubst? function argument).map (liftBVars cutoff shift)
  | .bvar index, _, cutoff, shift => by
      by_cases above : cutoff ≤ index
      · rw [liftBVars_bvar_of_le above]; rfl
      · rw [liftBVars_bvar_of_lt (by omega)]; rfl
  | .fvar _, _, _, _ => rfl
  | .apply _ _, _, _, _ => rfl
  | .lambda _ _, _, _, _ => by simp [liftBVars, applicationSubst?]
  | .multiLambda 0 _ _, _, _, _ => by simp [liftBVars, applicationSubst?]
  | .multiLambda 1 _ _, _, _, _ => by simp [liftBVars, applicationSubst?]
  | .multiLambda (arity + 2) _ _, _, cutoff, _ => by
      simp only [liftBVars, applicationSubst?, Option.map_some, Option.some.injEq, Pattern.subst.injEq,
        Pattern.multiLambda.injEq, true_and, and_true]
      rw [show cutoff + 1 + (arity + 1) = cutoff + (arity + 2) by omega]
  | .subst function replacement, argument, cutoff, shift => by
      simp only [liftBVars, applicationSubst?]
      rw [liftBVars_liftBVars_of_le argument 1 shift (Nat.zero_le cutoff),
        applicationSubst?_liftBVars function _ (cutoff + 1) shift]
      cases applicationSubst? function (liftBVars 0 1 argument) <;> simp [liftBVars]
  | .collection _ _ _, _, _, _ => rfl

theorem applicationOf_liftBVars (label : String) (arguments : List Pattern) (cutoff shift : Nat) :
    applicationOf label (arguments.map (liftBVars cutoff shift)) =
      liftBVars cutoff shift (applicationOf label arguments) := by
  rcases applicationOf_eq_or label arguments with node | ⟨function, argument, result, rfl, rfl, computed, rfl⟩
  · rw [node]
    rcases applicationOf_eq_or label (arguments.map (liftBVars cutoff shift)) with lifted |
      ⟨function, argument, result, shape, rfl, computed, rfl⟩
    · rw [lifted, liftBVars, liftBVarsList_eq_map]
    · exfalso
      match arguments, shape with
      | [first, second], shape =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at shape
          obtain ⟨rfl, rfl⟩ := shape
          rw [applicationSubst?_liftBVars, Option.map_eq_some_iff] at computed
          obtain ⟨found, inside, -⟩ := computed
          rw [applicationOf_evalHead, inside, Option.getD_some] at node
          obtain ⟨_, _, rfl⟩ := applicationSubst?_eq_subst inside
          cases node
  · simp only [List.map_cons, List.map_nil]
    rw [applicationOf_evalHead, applicationSubst?_liftBVars, computed, Option.map_some, Option.getD_some]

/-- **Explicit substitution commutes with lifting.** -/
theorem explicitSubst_liftBVars (pattern : Pattern) :
    ∀ cutoff shift : Nat,
      explicitSubst (liftBVars cutoff shift pattern) = liftBVars cutoff shift (explicitSubst pattern) := by
  induction pattern using Pattern.inductionOn with
  | hbvar index =>
      intro cutoff shift
      by_cases above : cutoff ≤ index
      · simp only [explicitSubst, liftBVars_bvar_of_le above]
      · simp only [explicitSubst, liftBVars_bvar_of_lt (Nat.lt_of_not_le above)]
  | hfvar _ => intros; rfl
  | happly label arguments ih =>
      intro cutoff shift
      simp only [liftBVars, liftBVarsList_eq_map, explicitSubst, explicitSubstList_eq_map, List.map_map]
      rw [← applicationOf_liftBVars, List.map_map]
      exact congrArg (applicationOf label)
        (List.map_congr_left fun argument member => ih argument member cutoff shift)
  | hlambda binder body ih => intro cutoff shift; simp only [liftBVars, explicitSubst, ih]
  | hmultiLambda arity binders body ih => intro cutoff shift; simp only [liftBVars, explicitSubst, ih]
  | hsubst body replacement ihBody ihReplacement =>
      intro cutoff shift; simp only [liftBVars, explicitSubst, ihBody, ihReplacement]
  | hcollection kind elements rest ih =>
      intro cutoff shift
      simp only [liftBVars, liftBVarsList_eq_map, explicitSubst, explicitSubstList_eq_map, List.map_map]
      exact congrArg (fun patterns => Pattern.collection kind patterns rest)
        (List.map_congr_left fun element member => ih element member cutoff shift)

/-! ## Idempotence -/

/-- The substitution an application of explicit substitutions denotes has explicit substitutions. -/
theorem explicitSubst_of_applicationSubst? :
    ∀ {function argument result : Pattern}, explicitSubst function = function →
      explicitSubst argument = argument → applicationSubst? function argument = some result →
        explicitSubst result = result
  | .lambda binder body, argument, result, function, fixed, computed => by
      simp only [applicationSubst?, Option.some.injEq] at computed
      subst computed
      simp only [explicitSubst, Pattern.lambda.injEq, true_and] at function
      simp only [explicitSubst, function, fixed]
  | .subst inner replacement, argument, result, function, fixed, computed => by
      simp only [applicationSubst?, Option.map_eq_some_iff] at computed
      obtain ⟨found, inside, rfl⟩ := computed
      simp only [explicitSubst, Pattern.subst.injEq] at function
      have lifted : explicitSubst (liftBVars 0 1 argument) = liftBVars 0 1 argument := by
        rw [explicitSubst_liftBVars, fixed]
      simp only [explicitSubst, explicitSubst_of_applicationSubst? function.1 lifted inside, function.2]
  | .multiLambda 1 binders body, argument, result, function, fixed, computed => by
      simp only [applicationSubst?, Option.some.injEq] at computed
      subst computed
      simp only [explicitSubst, Pattern.multiLambda.injEq, true_and] at function
      simp only [explicitSubst, function, fixed]
  | .multiLambda (arity + 2) binders body, argument, result, function, fixed, computed => by
      simp only [applicationSubst?, Option.some.injEq] at computed
      subst computed
      simp only [explicitSubst, Pattern.multiLambda.injEq, true_and] at function
      simp only [explicitSubst, function, fixed]
  | .multiLambda 0 _ _, _, _, _, _, computed => by simp [applicationSubst?] at computed
  | .bvar _, _, _, _, _, computed => by cases computed
  | .fvar _, _, _, _, _, computed => by cases computed
  | .apply _ _, _, _, _, _, computed => by cases computed
  | .collection _ _ _, _, _, _, _, computed => by cases computed

/-- The node of an application of patterns with explicit substitutions has explicit substitutions. -/
theorem explicitSubst_applicationOf {label : String} {arguments : List Pattern}
    (fixed : arguments.map explicitSubst = arguments) :
    explicitSubst (applicationOf label arguments) = applicationOf label arguments := by
  rcases applicationOf_eq_or label arguments with node | ⟨function, argument, result, rfl, rfl, computed, rfl⟩
  · rw [node, explicitSubst, explicitSubstList_eq_map, fixed, node]
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at fixed
    exact explicitSubst_of_applicationSubst? fixed.1 fixed.2 computed

/-- **Explicit substitution is idempotent.** -/
theorem explicitSubst_explicitSubst (pattern : Pattern) :
    explicitSubst (explicitSubst pattern) = explicitSubst pattern := by
  induction pattern using Pattern.inductionOn with
  | hbvar _ => rfl
  | hfvar _ => rfl
  | happly label arguments ih =>
      rw [explicitSubst, explicitSubstList_eq_map]
      exact explicitSubst_applicationOf (by
        rw [List.map_map]
        exact List.map_congr_left fun argument member => ih argument member)
  | hlambda binder body ih => simp only [explicitSubst, ih]
  | hmultiLambda arity binders body ih => simp only [explicitSubst, ih]
  | hsubst body replacement ihBody ihReplacement => simp only [explicitSubst, ihBody, ihReplacement]
  | hcollection kind elements rest ih =>
      simp only [explicitSubst, explicitSubstList_eq_map, List.map_map]
      exact congrArg (fun patterns => Pattern.collection kind patterns rest)
        (List.map_congr_left fun element member => ih element member)

theorem map_explicitSubst_explicitSubst (patterns : List Pattern) :
    (patterns.map explicitSubst).map explicitSubst = patterns.map explicitSubst := by
  rw [List.map_map]
  exact List.map_congr_left fun pattern _ => explicitSubst_explicitSubst pattern

theorem explicitSubstPremise_explicitSubstPremise :
    ∀ premise : Premise, explicitSubstPremise (explicitSubstPremise premise) = explicitSubstPremise premise
  | .freshness _ => by simp only [explicitSubstPremise, explicitSubst_explicitSubst]
  | .congruence _ _ => by simp only [explicitSubstPremise, explicitSubst_explicitSubst]
  | .scopedStep _ => by simp only [explicitSubstPremise, explicitSubst_explicitSubst]
  | .relationQuery _ arguments => by simp only [explicitSubstPremise, map_explicitSubst_explicitSubst]
  | .forAll _ _ body => by simp only [explicitSubstPremise, explicitSubstPremise_explicitSubstPremise body]

theorem map_explicitSubstPremise_explicitSubstPremise (premises : List Premise) :
    (premises.map explicitSubstPremise).map explicitSubstPremise = premises.map explicitSubstPremise := by
  rw [List.map_map]
  exact List.map_congr_left fun premise _ => explicitSubstPremise_explicitSubstPremise premise

theorem explicitSubstRule_explicitSubstRule (rule : RewriteRule) :
    explicitSubstRule (explicitSubstRule rule) = explicitSubstRule rule := by
  simp only [explicitSubstRule, explicitSubst_explicitSubst, map_explicitSubstPremise_explicitSubstPremise]

theorem explicitSubstEquation_explicitSubstEquation (equation : Equation) :
    explicitSubstEquation (explicitSubstEquation equation) = explicitSubstEquation equation := by
  simp only [explicitSubstEquation, explicitSubst_explicitSubst, map_explicitSubstPremise_explicitSubstPremise]

/-- A language whose rules and equations explicit substitution changes none of is its own explicit
substitution. -/
theorem explicitSubstLanguage_eq_self {language : LanguageDef.Source}
    (rules : language.rewrites.map explicitSubstRule = language.rewrites)
    (equations : language.equations.map explicitSubstEquation = language.equations) :
    explicitSubstLanguage language = language := by
  simp only [explicitSubstLanguage, rules, equations]

/-- **Explicit substitution of a language is idempotent.** -/
theorem explicitSubstLanguage_explicitSubstLanguage (language : LanguageDef.Source) :
    explicitSubstLanguage (explicitSubstLanguage language) = explicitSubstLanguage language := by
  apply explicitSubstLanguage_eq_self
  · simp only [explicitSubstLanguage, List.map_map]
    exact List.map_congr_left fun rule _ => explicitSubstRule_explicitSubstRule rule
  · simp only [explicitSubstLanguage, List.map_map]
    exact List.map_congr_left fun equation _ => explicitSubstEquation_explicitSubstEquation equation

/-! ## Bare collections -/

/-- Writing bare collections commutes with lifting. -/
theorem unwrap_liftBVars (bare : List (String × CollType)) (pattern : Pattern) :
    ∀ cutoff shift : Nat,
      unwrap bare (liftBVars cutoff shift pattern) = liftBVars cutoff shift (unwrap bare pattern) := by
  induction pattern using Pattern.inductionOn with
  | hbvar index =>
      intro cutoff shift
      by_cases above : cutoff ≤ index
      · simp only [unwrap, liftBVars_bvar_of_le above]
      · simp only [unwrap, liftBVars_bvar_of_lt (Nat.lt_of_not_le above)]
  | hfvar _ => intros; rfl
  | happly label arguments ih =>
      intro cutoff shift
      have inner : (arguments.map (liftBVars cutoff shift)).map (unwrap bare) =
          (arguments.map (unwrap bare)).map (liftBVars cutoff shift) := by
        simp only [List.map_map]
        exact List.map_congr_left fun argument member => ih argument member cutoff shift
      rw [liftBVars, liftBVarsList_eq_map]
      by_cases collection : ∃ declared kind elements rest, bare.lookup label = some declared ∧
          arguments.map (unwrap bare) = [.collection kind elements rest]
      · obtain ⟨declared, kind, elements, rest, found, shape⟩ := collection
        rw [unwrap_apply_collection found shape, unwrap_apply_collection found (by rw [inner, shape]; rfl)]
        simp [liftBVars]
      · have other : ∀ declared kind elements rest, bare.lookup label = some declared →
            arguments.map (unwrap bare) ≠ [.collection kind elements rest] :=
          fun declared kind elements rest found shape => collection ⟨declared, kind, elements, rest, found, shape⟩
        rw [unwrap_apply_of_not_collection other, unwrap_apply_of_not_collection ?_, inner, liftBVars,
          liftBVarsList_eq_map]
        intro declared kind elements rest found shape
        rw [inner] at shape
        obtain ⟨single, written, lifted⟩ : ∃ single, arguments.map (unwrap bare) = [single] ∧
            liftBVars cutoff shift single = .collection kind elements rest := by
          match arguments.map (unwrap bare), shape with
          | [single], shape => exact ⟨single, rfl, by simpa using shape⟩
          | [], shape => simp at shape
          | _ :: _ :: _, shape => simp at shape
        obtain ⟨writtenElements, rfl⟩ := liftBVars_eq_collection lifted
        exact other declared kind writtenElements rest found written
  | hlambda binder body ih => intro cutoff shift; simp only [liftBVars, unwrap, ih]
  | hmultiLambda arity binders body ih => intro cutoff shift; simp only [liftBVars, unwrap, ih]
  | hsubst body replacement ihBody ihReplacement =>
      intro cutoff shift; simp only [liftBVars, unwrap, ihBody, ihReplacement]
  | hcollection kind elements rest ih =>
      intro cutoff shift
      simp only [liftBVars, liftBVarsList_eq_map, unwrap, unwrapList_eq_map, List.map_map]
      exact congrArg (fun patterns => Pattern.collection kind patterns rest)
        (List.map_congr_left fun element member => ih element member cutoff shift)

/-- Writing bare collections commutes with the substitution an application denotes. -/
theorem applicationSubst?_unwrap (bare : List (String × CollType)) :
    ∀ function argument : Pattern,
      applicationSubst? (unwrap bare function) (unwrap bare argument) =
        (applicationSubst? function argument).map (unwrap bare)
  | .bvar _, _ => rfl
  | .fvar _, _ => rfl
  | .apply label arguments, _ => by
      by_cases collection : ∃ declared kind elements rest, bare.lookup label = some declared ∧
          arguments.map (unwrap bare) = [.collection kind elements rest]
      · obtain ⟨declared, kind, elements, rest, found, shape⟩ := collection
        rw [unwrap_apply_collection found shape]
        rfl
      · rw [unwrap_apply_of_not_collection fun declared kind elements rest found shape =>
          collection ⟨declared, kind, elements, rest, found, shape⟩]
        rfl
  | .lambda _ _, _ => by simp [unwrap, applicationSubst?]
  | .multiLambda 0 _ _, _ => by simp [unwrap, applicationSubst?]
  | .multiLambda 1 _ _, _ => by simp [unwrap, applicationSubst?]
  | .multiLambda (_ + 2) _ _, _ => by simp [unwrap, applicationSubst?]
  | .subst function replacement, argument => by
      simp only [unwrap, applicationSubst?]
      rw [← unwrap_liftBVars, applicationSubst?_unwrap bare function]
      cases applicationSubst? function (liftBVars 0 1 argument) <;> simp [unwrap]
  | .collection _ _ _, _ => rfl

/-- **An explicit substitution is a collection exactly when it explicitly substitutes one**, of its kind and
rest. -/
theorem explicitSubst_eq_collection {pattern : Pattern} {kind : CollType} {elements : List Pattern}
    {rest : Option String} :
    explicitSubst pattern = .collection kind elements rest ↔
      ∃ written, pattern = .collection kind written rest ∧ elements = written.map explicitSubst := by
  constructor
  · intro computed
    match pattern, computed with
    | .collection _ written _, computed =>
        simp only [explicitSubst, explicitSubstList_eq_map, Pattern.collection.injEq] at computed
        exact ⟨written, by rw [computed.1, computed.2.2], computed.2.1.symm⟩
    | .apply label arguments, computed =>
        exfalso
        rw [explicitSubst, explicitSubstList_eq_map] at computed
        rcases applicationOf_eq_or label (arguments.map explicitSubst) with node |
          ⟨_, _, result, _, _, inside, lowered⟩
        · rw [node] at computed
          cases computed
        · obtain ⟨_, _, rfl⟩ := applicationSubst?_eq_subst inside
          rw [lowered] at computed
          cases computed
  · rintro ⟨written, rfl, rfl⟩
    simp [explicitSubst]

/-- An application node that is its node stays its node when bare collections are written. -/
theorem applicationOf_map_unwrap (bare : List (String × CollType)) {label : String} {arguments : List Pattern}
    (node : applicationOf label arguments = .apply label arguments) :
    applicationOf label (arguments.map (unwrap bare)) = .apply label (arguments.map (unwrap bare)) := by
  rcases applicationOf_eq_or label (arguments.map (unwrap bare)) with written |
    ⟨function, argument, result, shape, rfl, computed, rfl⟩
  · exact written
  · exfalso
    match arguments, shape with
    | [first, second], shape =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at shape
        obtain ⟨rfl, rfl⟩ := shape
        rw [applicationSubst?_unwrap, Option.map_eq_some_iff] at computed
        obtain ⟨found, inside, -⟩ := computed
        rw [applicationOf_evalHead, inside, Option.getD_some] at node
        obtain ⟨_, _, rfl⟩ := applicationSubst?_eq_subst inside
        cases node

/-- **Explicit substitution commutes with writing bare collections.** -/
theorem unwrap_explicitSubst (bare : List (String × CollType)) (pattern : Pattern) :
    unwrap bare (explicitSubst pattern) = explicitSubst (unwrap bare pattern) := by
  induction pattern using Pattern.inductionOn with
  | hbvar _ => rfl
  | hfvar _ => rfl
  | happly label arguments ih =>
      have inner : (arguments.map explicitSubst).map (unwrap bare) =
          (arguments.map (unwrap bare)).map explicitSubst := by
        simp only [List.map_map]
        exact List.map_congr_left fun argument member => ih argument member
      rw [explicitSubst, explicitSubstList_eq_map]
      rcases applicationOf_eq_or label (arguments.map explicitSubst) with node |
        ⟨function, argument, result, shape, rfl, computed, rfl⟩
      · rw [node]
        by_cases collection : ∃ declared kind elements rest, bare.lookup label = some declared ∧
            arguments.map (unwrap bare) = [.collection kind elements rest]
        · obtain ⟨declared, kind, elements, rest, found, shape⟩ := collection
          rw [unwrap_apply_collection found shape, unwrap_apply_collection found (by rw [inner, shape]; rfl)]
          simp [explicitSubst]
        · have other : ∀ declared kind elements rest, bare.lookup label = some declared →
              arguments.map (unwrap bare) ≠ [.collection kind elements rest] :=
            fun declared kind elements rest found shape =>
              collection ⟨declared, kind, elements, rest, found, shape⟩
          rw [unwrap_apply_of_not_collection other, explicitSubst, explicitSubstList_eq_map, ← inner,
            applicationOf_map_unwrap bare node, unwrap_apply_of_not_collection]
          intro declared kind elements rest found written
          rw [inner] at written
          obtain ⟨single, unwritten, substituted⟩ : ∃ single, arguments.map (unwrap bare) = [single] ∧
              explicitSubst single = .collection kind elements rest := by
            match arguments.map (unwrap bare), written with
            | [single], written => exact ⟨single, rfl, by simpa using written⟩
            | [], written => simp at written
            | _ :: _ :: _, written => simp at written
          obtain ⟨writtenElements, rfl, -⟩ := explicitSubst_eq_collection.mp substituted
          exact other declared kind writtenElements rest found unwritten
      · match arguments, shape with
        | [first, second], shape =>
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at shape
            obtain ⟨rfl, rfl⟩ := shape
            rw [unwrap_apply_of_not_collection (by intros; simp), explicitSubst, explicitSubstList_eq_map]
            simp only [List.map_cons, List.map_nil] at computed ⊢
            rw [← ih first (by simp), ← ih second (by simp),
              applicationOf_evalHead (unwrap bare (explicitSubst first)), applicationSubst?_unwrap, computed,
              Option.map_some, Option.getD_some]
  | hlambda binder body ih => simp only [explicitSubst, unwrap, ih]
  | hmultiLambda arity binders body ih => simp only [explicitSubst, unwrap, ih]
  | hsubst body replacement ihBody ihReplacement => simp only [explicitSubst, unwrap, ihBody, ihReplacement]
  | hcollection kind elements rest ih =>
      simp only [explicitSubst, explicitSubstList_eq_map, unwrap, unwrapList_eq_map, List.map_map]
      exact congrArg (fun patterns => Pattern.collection kind patterns rest)
        (List.map_congr_left fun element member => ih element member)

theorem unwrapPremise_explicitSubstPremise (bare : List (String × CollType)) :
    ∀ premise : Premise, unwrapPremise bare (explicitSubstPremise premise) =
      explicitSubstPremise (unwrapPremise bare premise)
  | .freshness _ => by simp only [explicitSubstPremise, unwrapPremise, unwrap_explicitSubst]
  | .congruence _ _ => by simp only [explicitSubstPremise, unwrapPremise, unwrap_explicitSubst]
  | .scopedStep _ => by simp only [explicitSubstPremise, unwrapPremise, unwrap_explicitSubst]
  | .relationQuery _ arguments => by
      simp only [explicitSubstPremise, unwrapPremise, List.map_map]
      exact congrArg _ (List.map_congr_left fun argument _ => unwrap_explicitSubst bare argument)
  | .forAll _ _ body => by
      simp only [explicitSubstPremise, unwrapPremise, unwrapPremise_explicitSubstPremise bare body]

theorem unwrapRule_explicitSubstRule (bare : List (String × CollType)) (rule : RewriteRule) :
    unwrapRule bare (explicitSubstRule rule) = explicitSubstRule (unwrapRule bare rule) := by
  simp only [unwrapRule, explicitSubstRule, unwrap_explicitSubst, List.map_map]
  congr 1
  exact List.map_congr_left fun premise _ => unwrapPremise_explicitSubstPremise bare premise

theorem unwrapEquation_explicitSubstEquation (bare : List (String × CollType)) (equation : Equation) :
    unwrapEquation bare (explicitSubstEquation equation) = explicitSubstEquation (unwrapEquation bare equation) := by
  simp only [unwrapEquation, explicitSubstEquation, unwrap_explicitSubst, List.map_map]
  congr 1
  exact List.map_congr_left fun premise _ => unwrapPremise_explicitSubstPremise bare premise

/-- **A language in the representation of its terms stays there under explicit substitution.** -/
theorem unwrapLanguage_explicitSubstLanguage {language : LanguageDef.Source}
    (fixed : unwrapLanguage language = language) :
    unwrapLanguage (explicitSubstLanguage language) = explicitSubstLanguage language := by
  have rules : language.rewrites.map (unwrapRule (bareLabels language)) = language.rewrites := by
    simpa only [unwrapLanguage] using congrArg LanguageDef.Source.rewrites fixed
  have equations : language.equations.map (unwrapEquation (bareLabels language)) = language.equations := by
    simpa only [unwrapLanguage] using congrArg LanguageDef.Source.equations fixed
  have rulesFixed : (language.rewrites.map explicitSubstRule).map (unwrapRule (bareLabels language)) =
      language.rewrites.map explicitSubstRule := by
    conv_rhs => rw [← rules]
    simp only [List.map_map]
    exact List.map_congr_left fun rule _ => unwrapRule_explicitSubstRule _ rule
  have equationsFixed : (language.equations.map explicitSubstEquation).map (unwrapEquation (bareLabels language)) =
      language.equations.map explicitSubstEquation := by
    conv_rhs => rw [← equations]
    simp only [List.map_map]
    exact List.map_congr_left fun equation _ => unwrapEquation_explicitSubstEquation _ equation
  show { explicitSubstLanguage language with
      «rewrites» := (language.rewrites.map explicitSubstRule).map (unwrapRule (bareLabels language))
      «equations» := (language.equations.map explicitSubstEquation).map (unwrapEquation (bareLabels language)) } =
    explicitSubstLanguage language
  rw [rulesFixed, equationsFixed]
  rfl

/-! ## No application of an abstraction remains

An application `(eval f a)` denotes a substitution exactly when `f` is an abstraction, possibly under explicit
substitutions (`applicationSubst?_isSome`). Explicit substitution writes every such application as its substitution,
so none remains in its result (`noAbstractionApplied_explicitSubst`): the application chains of a pattern need no
further normalization. -/

/-- **An abstraction under explicit substitutions**: a single or simultaneous binder of positive arity, possibly
under substitutions. -/
def abstractionHeaded : Pattern → Bool
  | .lambda _ _ => true
  | .multiLambda arity _ _ => 0 < arity
  | .subst function _ => abstractionHeaded function
  | _ => false

/-- **An application denotes a substitution exactly when its function is an abstraction.** -/
theorem applicationSubst?_isSome : ∀ (function argument : Pattern),
    (applicationSubst? function argument).isSome = abstractionHeaded function
  | .lambda _ _, _ => rfl
  | .multiLambda 0 _ _, _ => by simp [applicationSubst?, abstractionHeaded]
  | .multiLambda 1 _ _, _ => by simp [applicationSubst?, abstractionHeaded]
  | .multiLambda (_ + 2) _ _, _ => by simp [applicationSubst?, abstractionHeaded]
  | .subst function _, argument => by
      simp only [applicationSubst?, Option.isSome_map, abstractionHeaded]
      exact applicationSubst?_isSome function _
  | .bvar _, _ => rfl
  | .fvar _, _ => rfl
  | .apply _ _, _ => rfl
  | .collection _ _ _, _ => rfl

/-- The arguments of an evaluation apply an abstraction: there are two, the first an abstraction. -/
def appliesAbstraction : List Pattern → Bool
  | [function, _] => abstractionHeaded function
  | _ => false

mutual
/-- **No application of an abstraction**: no `eval` node of a pattern applies an abstraction. -/
def noAbstractionApplied : Pattern → Bool
  | .bvar _ => true
  | .fvar _ => true
  | .apply label arguments =>
      !(label == Pattern.evalHead && appliesAbstraction arguments) && noAbstractionAppliedList arguments
  | .lambda _ body => noAbstractionApplied body
  | .multiLambda _ _ body => noAbstractionApplied body
  | .subst body replacement => noAbstractionApplied body && noAbstractionApplied replacement
  | .collection _ elements _ => noAbstractionAppliedList elements

/-- `noAbstractionApplied` at each pattern of a list (`noAbstractionAppliedList_eq_all`). -/
def noAbstractionAppliedList : List Pattern → Bool
  | [] => true
  | pattern :: patterns => noAbstractionApplied pattern && noAbstractionAppliedList patterns
end

@[simp] theorem noAbstractionAppliedList_eq_all :
    ∀ patterns : List Pattern, noAbstractionAppliedList patterns = patterns.all noAbstractionApplied
  | [] => rfl
  | pattern :: patterns => by
      rw [noAbstractionAppliedList, noAbstractionAppliedList_eq_all patterns, List.all_cons]

theorem abstractionHeaded_liftBVars : ∀ (pattern : Pattern) (cutoff shift : Nat),
    abstractionHeaded (liftBVars cutoff shift pattern) = abstractionHeaded pattern
  | .bvar index, cutoff, shift => by
      by_cases above : cutoff ≤ index
      · rw [liftBVars_bvar_of_le above]; rfl
      · rw [liftBVars_bvar_of_lt (by omega)]
  | .fvar _, _, _ => rfl
  | .apply _ _, _, _ => rfl
  | .lambda _ _, _, _ => rfl
  | .multiLambda _ _ _, _, _ => rfl
  | .subst function _, cutoff, shift => by
      simp only [liftBVars, abstractionHeaded]
      exact abstractionHeaded_liftBVars function _ _
  | .collection _ _ _, _, _ => rfl

theorem appliesAbstraction_liftBVars (arguments : List Pattern) (cutoff shift : Nat) :
    appliesAbstraction (arguments.map (liftBVars cutoff shift)) = appliesAbstraction arguments := by
  match arguments with
  | [function, _] => simp only [List.map_cons, List.map_nil, appliesAbstraction, abstractionHeaded_liftBVars]
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ :: _ => rfl

theorem noAbstractionApplied_liftBVars (pattern : Pattern) : ∀ cutoff shift : Nat,
    noAbstractionApplied (liftBVars cutoff shift pattern) = noAbstractionApplied pattern := by
  induction pattern using Pattern.inductionOn with
  | hbvar index =>
      intro cutoff shift
      by_cases above : cutoff ≤ index
      · rw [liftBVars_bvar_of_le above]; simp [noAbstractionApplied]
      · rw [liftBVars_bvar_of_lt (by omega)]
  | hfvar _ => intros; rfl
  | happly label arguments ih =>
      intro cutoff shift
      simp only [liftBVars, liftBVarsList_eq_map, noAbstractionApplied, noAbstractionAppliedList_eq_all,
        appliesAbstraction_liftBVars, List.all_map]
      congr 1
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      exact ⟨fun held argument member => by
          have := held argument member
          rwa [Function.comp_apply, ih argument member cutoff shift] at this,
        fun held argument member => by
          rw [Function.comp_apply, ih argument member cutoff shift]
          exact held argument member⟩
  | hlambda _ body ih => intro cutoff shift; simp only [liftBVars, noAbstractionApplied, ih]
  | hmultiLambda _ _ body ih => intro cutoff shift; simp only [liftBVars, noAbstractionApplied, ih]
  | hsubst body replacement ihBody ihReplacement =>
      intro cutoff shift; simp only [liftBVars, noAbstractionApplied, ihBody, ihReplacement]
  | hcollection kind elements rest ih =>
      intro cutoff shift
      simp only [liftBVars, liftBVarsList_eq_map, noAbstractionApplied, noAbstractionAppliedList_eq_all,
        List.all_map]
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      exact ⟨fun held element member => by
          have := held element member
          rwa [Function.comp_apply, ih element member cutoff shift] at this,
        fun held element member => by
          rw [Function.comp_apply, ih element member cutoff shift]
          exact held element member⟩

/-- The substitution an application denotes applies no abstraction when its function and argument apply none. -/
theorem noAbstractionApplied_applicationSubst? :
    ∀ {function argument result : Pattern}, noAbstractionApplied function = true →
      noAbstractionApplied argument = true → applicationSubst? function argument = some result →
        noAbstractionApplied result = true
  | .lambda _ body, argument, result, function, applied, computed => by
      simp only [applicationSubst?, Option.some.injEq] at computed
      subst computed
      simp only [noAbstractionApplied] at function
      simp [noAbstractionApplied, function, applied]
  | .multiLambda 1 _ body, argument, result, function, applied, computed => by
      simp only [applicationSubst?, Option.some.injEq] at computed
      subst computed
      simp only [noAbstractionApplied] at function
      simp [noAbstractionApplied, function, applied]
  | .multiLambda (_ + 2) _ body, argument, result, function, applied, computed => by
      simp only [applicationSubst?, Option.some.injEq] at computed
      subst computed
      simp only [noAbstractionApplied] at function
      simp [noAbstractionApplied, function, applied]
  | .multiLambda 0 _ _, _, _, _, _, computed => by simp [applicationSubst?] at computed
  | .subst inner replacement, argument, result, function, applied, computed => by
      simp only [applicationSubst?, Option.map_eq_some_iff] at computed
      obtain ⟨found, inside, rfl⟩ := computed
      simp only [noAbstractionApplied, Bool.and_eq_true] at function
      have lifted : noAbstractionApplied (liftBVars 0 1 argument) = true := by
        rw [noAbstractionApplied_liftBVars, applied]
      simp [noAbstractionApplied, noAbstractionApplied_applicationSubst? function.1 lifted inside, function.2]
  | .bvar _, _, _, _, _, computed => by cases computed
  | .fvar _, _, _, _, _, computed => by cases computed
  | .apply _ _, _, _, _, _, computed => by cases computed
  | .collection _ _ _, _, _, _, _, computed => by cases computed

/-- The node of an evaluation that `applicationOf` keeps applies no abstraction. -/
theorem appliesAbstraction_of_applicationOf_node {label : String} {arguments : List Pattern}
    (node : applicationOf label arguments = .apply label arguments) :
    (label == Pattern.evalHead && appliesAbstraction arguments) = false := by
  cases evaluation : (label == Pattern.evalHead) with
  | false => rfl
  | true =>
      have same := eq_of_beq evaluation
      subst same
      match arguments, node with
      | [function, argument], node =>
          simp only [Bool.true_and, appliesAbstraction]
          rw [applicationOf_evalHead] at node
          cases found : applicationSubst? function argument with
          | none =>
              have isSome := applicationSubst?_isSome function argument
              rw [found] at isSome
              simpa using isSome.symm
          | some result =>
              rw [found, Option.getD_some] at node
              obtain ⟨_, _, rfl⟩ := applicationSubst?_eq_subst found
              cases node
      | [], _ => rfl
      | [_], _ => rfl
      | _ :: _ :: _ :: _, _ => rfl

/-- A function that is no abstraction, and applies none, is applied as written by the core's beta-normalization. -/
theorem applyInside_of_noAbstractionApplied (fuel : Nat) {function : Pattern} (argument : Pattern)
    (headed : abstractionHeaded function = false) (applied : noAbstractionApplied function = true) :
    applyInside fuel function argument = .apply Pattern.evalHead [function, argument] := by
  unfold applyInside
  split
  · split
    · rename_i evaluation
      simp [noAbstractionApplied, appliesAbstraction, abstractionHeaded, evaluation] at applied
    · rfl
  · split
    · rename_i curried
      simp [abstractionHeaded] at headed
      omega
    · rfl
  · rfl

/-- **A pattern that applies no abstraction is beta-normal.** -/
theorem betaNormal_of_noAbstractionApplied (pattern : Pattern) :
    noAbstractionApplied pattern = true → betaNormal pattern = pattern := by
  induction pattern using Pattern.inductionOn with
  | hbvar _ => intro; simp [betaNormal]
  | hfvar _ => intro; simp [betaNormal]
  | happly label arguments ih =>
      intro applied
      simp only [noAbstractionApplied, noAbstractionAppliedList_eq_all, Bool.and_eq_true, Bool.not_eq_true',
        List.all_eq_true] at applied
      obtain ⟨node, each⟩ := applied
      have fixed : arguments.map betaNormal = arguments :=
        (List.map_congr_left fun argument member => ih argument member (each argument member)).trans (List.map_id _)
      rw [betaNormal, betaNormalList_eq_map, fixed]
      split
      · rename_i evaluation
        have same := eq_of_beq evaluation
        subst same
        match arguments, node, each with
        | [function, argument], node, each =>
            simp only [beq_self_eq_true, Bool.true_and, appliesAbstraction] at node
            exact applyInside_of_noAbstractionApplied _ argument node (each function (by simp))
        | [], _, _ => rfl
        | [_], _, _ => rfl
        | _ :: _ :: _ :: _, _, _ => rfl
      · rfl
  | hlambda binder body ih =>
      intro applied
      simp only [noAbstractionApplied] at applied
      rw [betaNormal, ih applied]
  | hmultiLambda arity binders body ih =>
      intro applied
      simp only [noAbstractionApplied] at applied
      rw [betaNormal, ih applied]
  | hsubst body replacement ihBody ihReplacement =>
      intro applied
      simp only [noAbstractionApplied, Bool.and_eq_true] at applied
      rw [betaNormal, ihBody applied.1, ihReplacement applied.2]
  | hcollection kind elements rest ih =>
      intro applied
      simp only [noAbstractionApplied, noAbstractionAppliedList_eq_all, List.all_eq_true] at applied
      rw [betaNormal, betaNormalList_eq_map]
      congr 1
      exact (List.map_congr_left fun element member => ih element member (applied element member)).trans
        (List.map_id _)

/-- **Explicit substitution leaves no application of an abstraction.** -/
theorem noAbstractionApplied_explicitSubst (pattern : Pattern) :
    noAbstractionApplied (explicitSubst pattern) = true := by
  induction pattern using Pattern.inductionOn with
  | hbvar _ => rfl
  | hfvar _ => rfl
  | happly label arguments ih =>
      have images : ∀ argument ∈ arguments.map explicitSubst, noAbstractionApplied argument = true := by
        intro argument member
        obtain ⟨original, inside, rfl⟩ := List.mem_map.mp member
        exact ih original inside
      rw [explicitSubst, explicitSubstList_eq_map]
      rcases applicationOf_eq_or label (arguments.map explicitSubst) with node |
          ⟨function, argument, result, shape, rfl, computed, same⟩
      · rw [node]
        simp only [noAbstractionApplied, noAbstractionAppliedList_eq_all, appliesAbstraction_of_applicationOf_node node,
          Bool.not_false, Bool.true_and, List.all_eq_true]
        exact images
      · rw [same]
        rw [shape] at images
        exact noAbstractionApplied_applicationSubst? (images function (by simp)) (images argument (by simp)) computed
  | hlambda _ body ih => simpa only [explicitSubst, noAbstractionApplied] using ih
  | hmultiLambda _ _ body ih => simpa only [explicitSubst, noAbstractionApplied] using ih
  | hsubst body replacement ihBody ihReplacement =>
      simp only [explicitSubst, noAbstractionApplied, ihBody, ihReplacement, Bool.and_self]
  | hcollection kind elements rest ih =>
      simp only [explicitSubst, explicitSubstList_eq_map, noAbstractionApplied, noAbstractionAppliedList_eq_all,
        List.all_map]
      exact List.all_eq_true.mpr fun element member => ih element member

#print axioms liftBVars_liftBVars_of_le
#print axioms explicitSubst_liftBVars
#print axioms explicitSubst_explicitSubst
#print axioms explicitSubstLanguage_explicitSubstLanguage
#print axioms unwrap_explicitSubst
#print axioms unwrapLanguage_explicitSubstLanguage
#print axioms noAbstractionApplied_explicitSubst
#print axioms betaNormal_of_noAbstractionApplied

end Mettapedia.OSLF.MeTTaIL.ExplicitSubstitution
