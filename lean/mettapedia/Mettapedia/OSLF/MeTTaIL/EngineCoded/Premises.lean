module

public import Mettapedia.OSLF.MeTTaIL.EngineCoded.RuleApplication
public import Mettapedia.OSLF.MeTTaIL.ContextualStep
public import Batteries.Tactic.OpenPrivate
import all Mettapedia.OSLF.MeTTaIL.Engine

/-!
# Base premises computed on codes

A rule's premises are fixed by its language, so they are constants here. For a
relation environment whose tuples are computable on codes, every premise that
the base evaluator answers is computable on codes as a function of the bindings
it extends (`basePremise_computable`): a freshness condition, a relation query,
a quantified premise, which holds when its body does at every element of a
closed collection (`forAllStep_computable`), and the premises it leaves to the
contextual step (congruence, scoped steps). Choosing among a fixed list of
computable functions by position is computable (`table_computable`).

A premise that asks the step itself reads the answers from a table listing
answers for terms (`lookupTable`); a table listing a stepper's answers for some
terms reads as the stepper at those terms (`lookupTable_zip`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.EngineCoded

open Mettapedia.Computability
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.Substitution
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (bindParameter)
open Mettapedia.OSLF.MeTTaIL.PatternCode
open Mettapedia.OSLF.MeTTaIL.PatternCode.CodeComputable'
open CodeComputable

/-- **Choosing among a fixed list of computable functions by position is computable on codes.** -/
theorem table_computable {α β : Type} [Coded α] [Coded β] (fallback : β) :
    ∀ functions : List (α → β), (∀ f ∈ functions, CodeComputable f) →
      CodeComputable fun input : ℕ × α => (functions.getD input.1 (fun _ => fallback)) input.2
  | [], _ => (const fallback).of_eq fun _ => rfl
  | f :: rest, computable => by
      have later := table_computable fallback rest fun g member => computable g (List.mem_cons_of_mem _ member)
      refine (CodeComputable.ite (nat_eq fst (const 0)) ((computable f List.mem_cons_self).comp snd)
        (later.comp (pair (nat_sub fst (const 1)) snd))).of_eq fun input => ?_
      rcases input with ⟨index, argument⟩
      cases index <;> simp

/-- Choosing by position among a fixed list of computable functions, with a computable fallback beyond
the list, is computable on codes. -/
theorem tableOr_computable {α β : Type} [Coded α] [Coded β] {fallback : α → β}
    (hFallback : CodeComputable fallback) :
    ∀ functions : List (α → β), (∀ f ∈ functions, CodeComputable f) →
      CodeComputable fun input : ℕ × α => (functions.getD input.1 fallback) input.2
  | [], _ => (hFallback.comp snd).of_eq fun _ => rfl
  | f :: rest, computable => by
      have later := tableOr_computable hFallback rest fun g member => computable g (List.mem_cons_of_mem _ member)
      refine (CodeComputable.ite (nat_eq fst (const 0)) ((computable f List.mem_cons_self).comp snd)
        (later.comp (pair (nat_sub fst (const 1)) snd))).of_eq fun input => ?_
      rcases input with ⟨index, argument⟩
      cases index <;> simp

/-! ## Relation queries -/

theorem matchRelationArgument_of_not_fvar {argument : Pattern} (notName : ∀ name, argument ≠ .fvar name)
    (bindings : Bindings) (value : Pattern) :
    matchRelationArgument bindings argument value = matchPattern argument value := by
  cases argument with
  | fvar name => exact absurd rfl (notName name)
  | _ => rfl

theorem matchRelationArgument_computable (argument : Pattern) :
    CodeComputable fun input : Bindings × Pattern => matchRelationArgument input.1 argument input.2 := by
  by_cases isName : ∃ name, argument = .fvar name
  · obtain ⟨name, rfl⟩ := isName
    have lookedUp : CodeComputable fun input : Bindings × Pattern => input.1.lookup name :=
      lookup_computable.comp (pair fst (const name))
    have absent : CodeComputable fun input : Bindings × Pattern => [[(name, input.2)]] :=
      list_cons (list_cons (pair (const name) snd) (const [])) (const [])
    have present : CodeComputable₂ fun (input : Bindings × Pattern) (existing : Pattern) =>
        (if existing = input.2 then [[]] else [] : List Bindings) :=
      (CodeComputable.ite (patternEq.comp (pair snd (snd.comp fst))) (const [[]]) (const [])).of_eq fun y => by
        by_cases same : y.2 = y.1.2 <;> simp [same]
    refine (option_casesOn lookedUp absent present).of_eq fun input => ?_
    simp only [matchRelationArgument]
    cases input.1.lookup name <;> rfl
  · have notName : ∀ name, argument ≠ .fvar name := fun name same => isName ⟨name, same⟩
    exact (matchPattern_computable.comp (pair (const argument) snd)).of_eq fun input =>
      (matchRelationArgument_of_not_fvar notName input.1 input.2).symm

theorem matchRelationArgs_computable : ∀ arguments : List Pattern,
    CodeComputable fun input : Bindings × List Pattern => matchRelationArgs input.1 arguments input.2
  | [] => by
      refine (CodeComputable.ite (nat_eq (list_length snd) (const 0)) (const [[]]) (const [])).of_eq
        fun input => ?_
      rcases input with ⟨seed, values⟩
      cases values <;> simp [matchRelationArgs]
  | argument :: arguments => by
      have later := matchRelationArgs_computable arguments
      have firstValue : CodeComputable fun input : Bindings × List Pattern => input.2.getD 0 (Pattern.bvar 0) :=
        list_getD (Pattern.bvar 0) snd (const 0)
      have heads : CodeComputable fun input : Bindings × List Pattern =>
          matchRelationArgument input.1 argument (input.2.getD 0 (Pattern.bvar 0)) :=
        (matchRelationArgument_computable argument).comp (pair fst firstValue)
      have mergeHead : CodeComputable₂ fun (z : ((Bindings × List Pattern) × Bindings) × Bindings)
          (tail : Bindings) => mergeBindings z.1.2 tail :=
        mergeBindings_computable.comp (pair (snd.comp (fst.comp fst)) snd)
      have extendWith : CodeComputable₂ fun (y : (Bindings × List Pattern) × Bindings) (extended : Bindings) =>
          (matchRelationArgs extended arguments y.1.2.tail).filterMap (mergeBindings y.2) :=
        list_filterMap (later.comp (pair snd (list_tail (snd.comp (fst.comp fst))))) mergeHead
      have branch : CodeComputable₂ fun (input : Bindings × List Pattern) (head : Bindings) =>
          Option.casesOn (motive := fun _ => List Bindings) (mergeBindings input.1 head) []
            fun extended => (matchRelationArgs extended arguments input.2.tail).filterMap (mergeBindings head) :=
        option_casesOn (mergeBindings_computable.comp (pair (fst.comp fst) snd)) (const []) extendWith
      refine (CodeComputable.ite (nat_eq (list_length snd) (const 0)) (const [])
        (list_flatMap heads branch)).of_eq fun input => ?_
      rcases input with ⟨seed, values⟩
      cases values with
      | nil => simp [matchRelationArgs]
      | cons value values =>
          simp only [List.length_cons, Nat.add_one_ne_zero, decide_false, Bool.false_eq_true, ite_false,
            List.getD_cons_zero, List.tail_cons]
          rw [matchRelationArgs]
          congr 1
          funext head
          cases mergeBindings seed head <;> rfl

theorem builtinRelationTuples_computable (language : LanguageDef.Source) (relation : String) :
    CodeComputable fun arguments : List Pattern => builtinRelationTuples language relation arguments := by
  by_cases equality : relation = "eq"
  · subst equality
    have first := list_getD (Pattern.bvar 0) (id : CodeComputable fun arguments : List Pattern => arguments) (const 0)
    have second := list_getD (Pattern.bvar 0) (id : CodeComputable fun arguments : List Pattern => arguments) (const 1)
    refine (CodeComputable.ite (nat_eq (list_length id) (const 2))
      (list_cons (list_cons first (list_cons first (const [])))
        (list_cons (list_cons second (list_cons second (const []))) (const []))) (const [])).of_eq
      fun arguments => ?_
    match arguments with
    | [] => rfl
    | [_] => rfl
    | [_, _] => rfl
    | _ :: _ :: _ :: _ => simp [builtinRelationTuples]
  · refine (const ([] : List (List Pattern))).of_eq fun arguments => ?_
    rcases arguments with _ | ⟨first, _ | ⟨second, _ | ⟨third, rest⟩⟩⟩ <;>
      simp [builtinRelationTuples, equality]

/-- **A relation query with fixed name and arguments is computable on codes** in the bindings it extends. -/
theorem relationQueryStep_computable (relEnv : RelationEnv) (relations : CodeComputable₂ relEnv.tuples)
    (language : LanguageDef.Source) (relation : String) (arguments : List Pattern) :
    CodeComputable fun bindings : Bindings => relationQueryStep relEnv language bindings relation arguments := by
  have instantiated : CodeComputable fun bindings : Bindings => arguments.map (applyBindings bindings) :=
    list_map (const arguments) applyBindings_computable
  have tuples : CodeComputable fun bindings : Bindings =>
      builtinRelationTuples language relation (arguments.map (applyBindings bindings)) ++
        relEnv.tuples relation (arguments.map (applyBindings bindings)) :=
    list_append ((builtinRelationTuples_computable language relation).comp instantiated)
      (relations.comp (pair (const relation) instantiated))
  exact (list_flatMap tuples (list_filterMap ((matchRelationArgs_computable arguments).comp (pair fst snd))
    (mergeBindings_computable.comp (pair (fst.comp fst) snd)))).of_eq fun _ => rfl

/-! ## Freshness -/

theorem resolveFreshVarName_computable (name : String) :
    CodeComputable fun bindings : Bindings => resolveFreshVarName bindings name := by
  have lookedUp : CodeComputable fun bindings : Bindings => bindings.lookup name :=
    lookup_computable.comp (pair id (const name))
  have value : CodeComputable₂ fun (_ : Bindings) (value : Pattern) =>
      @Pattern.casesOn (fun _ => Option String) value (fun _ => none) (fun other => some other)
        (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none) (fun _ _ => none) (fun _ _ _ => none) :=
    (casesOn (pattern := fun input : Bindings × Pattern => input.2) (onBVar := fun _ _ => (none : Option String))
      (onFVar := fun _ other => some other) (onApply := fun _ _ _ => none) (onLambda := fun _ _ _ => none)
      (onMultiLambda := fun _ _ _ _ => none) (onSubst := fun _ _ _ => none) (onCollection := fun _ _ _ _ => none)
      snd (const none) (optionString_some snd) (const none) (const none) (const none) (const none)
      (const none)).of_eq fun _ => rfl
  refine (option_casesOn lookedUp (const (some name)) value).of_eq fun bindings => ?_
  unfold resolveFreshVarName
  cases bindings.lookup name with
  | none => rfl
  | some found => cases found <;> rfl

theorem freshness_computable (relEnv : RelationEnv) (language : LanguageDef.Source) (condition : FreshnessCondition) :
    CodeComputable fun bindings : Bindings => premiseStepWithEnv relEnv language bindings (.freshness condition) := by
  have instantiated : CodeComputable fun bindings : Bindings => applyBindings bindings condition.term :=
    applyBindings_computable.comp (pair id (const condition.term))
  have fresh : CodeComputable₂ fun (bindings : Bindings) (name : String) =>
      (if checkFreshness { varName := name, term := applyBindings bindings condition.term } then [bindings]
        else [] : List Bindings) :=
    (CodeComputable.ite (CodeComputable.not (list_contains stringCode_injective'
      (freeVars_computable.comp (instantiated.comp fst)) snd)) (list_cons fst (const [])) (const [])).of_eq
      fun _ => rfl
  refine (optionString_casesOn (resolveFreshVarName_computable condition.varName) (const []) fresh).of_eq
    fun bindings => ?_
  simp only [premiseStepWithEnv, runCall_input]
  cases resolveFreshVarName bindings condition.varName <;> rfl

/-! ## Quantified premises -/

/-- The elements of a closed collection. -/
def collectionElements : Option Pattern → Option (List Pattern)
  | some (.collection _ elements none) => some elements
  | _ => none

theorem collectionElements_computable : CodeComputable collectionElements := by
  have onValue : CodeComputable₂ fun (_ : Option Pattern) (value : Pattern) =>
      @Pattern.casesOn (fun _ => Option (List Pattern)) value (fun _ => none) (fun _ => none) (fun _ _ => none)
        (fun _ _ => none) (fun _ _ _ => none) (fun _ _ => none)
        (fun _ elements rest => Option.casesOn (motive := fun _ => Option (List Pattern)) rest (some elements)
          fun _ => none) :=
    (casesOn (pattern := fun input : Option Pattern × Pattern => input.2) snd (const none) (const none)
      (const none) (const none) (const none) (const none)
      (optionString_casesOn (snd.comp (snd.comp snd)) (option_some (fst.comp (snd.comp snd))) (const none))).of_eq
      fun _ => rfl
  refine (option_casesOn id (const none) onValue).of_eq fun option => ?_
  rcases option with _ | ⟨_ | _ | _ | _ | _ | _ | ⟨_, _, _ | _⟩⟩ <;> rfl

theorem bindParameter_computable (parameter : String) :
    CodeComputable fun input : Bindings × Pattern => bindParameter input.1 parameter input.2 := by
  have kept : CodeComputable fun input : Bindings × Pattern => input.1.filter (·.1 != parameter) :=
    list_filter fst (CodeComputable.not (stringBEq.comp (pair (fst.comp snd) (const parameter))))
  exact (list_cons (pair (const parameter) snd) kept).of_eq fun _ => rfl

/-- A quantified premise holds at the elements of the closed collection its name is bound to. -/
theorem forAllStep_eq (body : Bindings → List Bindings) (bindings : Bindings) (collection parameter : String) :
    forAllStep body bindings collection parameter =
      Option.casesOn (motive := fun _ => List Bindings) (collectionElements (bindings.lookup collection)) []
        fun elements =>
          if elements.all fun element => !(body (bindParameter bindings parameter element)).isEmpty then
            [bindings] else [] := by
  unfold forAllStep
  rcases bindings.lookup collection with _ | ⟨_ | _ | _ | _ | _ | _ | ⟨_, _, _ | _⟩⟩ <;> rfl

/-- **A quantified premise depends on its body only at the elements of its collection.** -/
theorem forAllStep_congr {body other : Bindings → List Bindings} {bindings : Bindings} {collection parameter : String}
    (agree : ∀ elements, collectionElements (bindings.lookup collection) = some elements → ∀ element ∈ elements,
      body (bindParameter bindings parameter element) = other (bindParameter bindings parameter element)) :
    forAllStep body bindings collection parameter = forAllStep other bindings collection parameter := by
  rw [forAllStep_eq, forAllStep_eq]
  cases found : collectionElements (bindings.lookup collection) with
  | none => rfl
  | some elements =>
      have same : (elements.all fun element => !(body (bindParameter bindings parameter element)).isEmpty) =
          elements.all fun element => !(other (bindParameter bindings parameter element)).isEmpty :=
        Bool.eq_iff_iff.mpr (by
          simp only [List.all_eq_true]
          exact forall₂_congr fun element member => by rw [agree elements found element member])
      dsimp only
      rw [same]

/-- **A quantified premise whose body is computable on codes is computable on codes.** -/
theorem forAllStep_computable {α : Type} [Coded α] {body : α → Bindings → List Bindings} {bindings : α → Bindings}
    (hBody : CodeComputable fun input : α × Bindings => body input.1 input.2) (hBindings : CodeComputable bindings)
    (collection parameter : String) :
    CodeComputable fun input : α => forAllStep (body input) (bindings input) collection parameter := by
  have elementsOf : CodeComputable fun input : α => collectionElements ((bindings input).lookup collection) :=
    collectionElements_computable.comp (lookup_computable.comp (pair hBindings (const collection)))
  have answered : CodeComputable fun y : (α × List Pattern) × Pattern =>
      body y.1.1 (bindParameter (bindings y.1.1) parameter y.2) :=
    hBody.comp (pair (fst.comp fst) ((bindParameter_computable parameter).comp (pair (hBindings.comp (fst.comp fst)) snd)))
  have holds : CodeComputable₂ fun (x : α × List Pattern) (element : Pattern) =>
      !(body x.1 (bindParameter (bindings x.1) parameter element)).isEmpty :=
    (CodeComputable.not (nat_eq (list_length answered) (const 0))).of_eq fun y => by
      beta_reduce
      cases body y.1.1 (bindParameter (bindings y.1.1) parameter y.2) <;> rfl
  have decided : CodeComputable₂ fun (input : α) (elements : List Pattern) =>
      if elements.all (fun element => !(body input (bindParameter (bindings input) parameter element)).isEmpty) then
        [bindings input] else [] :=
    CodeComputable.ite (list_all snd holds) (list_cons (hBindings.comp fst) (const [])) (const [])
  exact (option_casesOn elementsOf (const []) decided).of_eq fun input => (forAllStep_eq _ _ _ _).symm

/-- **Every premise of the base evaluator is computable on codes** in the bindings it extends, when the
relation environment is. -/
theorem basePremise_computable (relEnv : RelationEnv) (relations : CodeComputable₂ relEnv.tuples)
    (language : LanguageDef.Source) :
    ∀ premise : Premise, CodeComputable fun bindings : Bindings => engineBasePremises relEnv language bindings premise
  | .freshness condition => freshness_computable relEnv language condition
  | .congruence _ _ => (const []).of_eq fun _ => rfl
  | .scopedStep _ => (const []).of_eq fun _ => rfl
  | .relationQuery relation arguments => relationQueryStep_computable relEnv relations language relation arguments
  | .forAll collection parameter body =>
      (forAllStep_computable (body := fun _ inner => engineBasePremises relEnv language inner body)
        ((basePremise_computable relEnv relations language body).comp snd) id collection parameter).of_eq
        fun bindings => by
          simp only [engineBasePremises_eq_premiseStepWithEnv, premiseStepWithEnv]

/-! ## Tables of answers -/

/-- Answers listed for terms. -/
abbrev Table (β : Type) := List (Pattern × List β)

/-- **A table read as a stepper**: the answers listed for a term, or none. -/
def lookupTable {β : Type} (table : Table β) (term : Pattern) : List β :=
  ((table.find? fun entry => entry.1 == term).map Prod.snd).getD []

theorem lookupTable_computable {β : Type} [Coded β] : CodeComputable₂ (lookupTable (β := β)) :=
  (option_getD (option_map (list_find? fst (patternBEq.comp (pair (fst.comp snd) (snd.comp fst))))
    (snd.comp snd)) (const [])).of_eq fun _ => rfl

/-- A table listing a stepper's answers for some terms reads as the stepper at those terms. -/
theorem lookupTable_zip {β : Type} (recursive : Pattern → List β) (questions : List Pattern) {question : Pattern}
    (asked : question ∈ questions) :
    lookupTable (questions.zip (questions.map recursive)) question = recursive question := by
  unfold lookupTable
  cases found : (questions.zip (questions.map recursive)).find? fun entry => entry.1 == question with
  | none =>
      exfalso
      have absent := List.find?_eq_none.mp found (question, recursive question)
        (List.mem_iff_getElem.mpr (by
          obtain ⟨index, bound, same⟩ := List.mem_iff_getElem.mp asked
          exact ⟨index, by simpa using bound, by simp [same]⟩))
      simp at absent
  | some entry =>
      have keyed := List.find?_some found
      have member := List.mem_of_find?_eq_some found
      obtain ⟨index, bound, same⟩ := List.mem_iff_getElem.mp member
      have key : entry.1 = question := by simpa using keyed
      simp only [Option.map_some, Option.getD_some]
      rw [← same, ← key, ← same]
      simp

end Mettapedia.OSLF.MeTTaIL.EngineCoded

#print axioms Mettapedia.OSLF.MeTTaIL.EngineCoded.basePremise_computable
