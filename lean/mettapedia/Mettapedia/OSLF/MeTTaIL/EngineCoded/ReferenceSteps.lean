module

public import Mettapedia.OSLF.MeTTaIL.EngineCoded.ReferencePremises
public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Rewriting
public import Mettapedia.OSLF.MeTTaIL.EngineCoded.ReferenceMatching
public import Mettapedia.Computability.CodedRelations

/-!
# The reference relation computed on codes

`stepsAt fuel source` lists the reference steps of a term with their witnesses, every derivation at
most `fuel` rule layers deep. One more layer is a dialogue with the layer below (`instancesAfter`): in
round `r` every rule instance still running asks what the `r`-th premise of its rule asks the step
(`questionsOf`), all the questions of the round are answered together, and every instance passes its
premise reading its answers from the round's table (`passItem`). An instance depends on its stepper
only through its questions (`passItem_congr`), so after as many rounds as the longest premise list,
the instances are the complete premise derivations (`proceedFor_passItem`, `stepsAt_succ_eq`).

So the reference executor is computable on codes when the relation environment is
(`stepsAt_computable`), and **the reference relation of every language is recursively enumerable on
codes** when its relation environment is computable on codes (`referenceStep_enumerable`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.EngineCoded

open Mettapedia.Computability
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open Mettapedia.OSLF.MeTTaIL.PatternCode
open CodeComputable

/-! ## Questions of a fixed premise -/

theorem questionsOf_computable (sites : Pattern) :
    ∀ premise : Premise, CodeComputable fun bindings : Bindings => questionsOf sites bindings premise
  | .freshness _ => (const []).of_eq fun _ => rfl
  | .relationQuery _ _ => (const []).of_eq fun _ => rfl
  | .congruence source target => by
      have single : CodeComputable₂ fun (_ : Bindings) (instantiated : Pattern) => [instantiated] :=
        list_cons snd (const [])
      refine (option_casesOn (applyBindingsMoved?_computable sites (stepDepth sites (.congruence source target)) source)
        (const []) single).of_eq fun bindings => ?_
      simp only [questionsOf]
      cases applyBindingsMoved? sites bindings (stepDepth sites (.congruence source target)) source <;> rfl
  | .scopedStep step => by
      have single : CodeComputable₂ fun (_ : Bindings) (instantiated : Pattern) => [instantiated] :=
        list_cons snd (const [])
      refine (option_casesOn (applyBindingsMoved?_computable sites (stepDepth sites (.scopedStep step)) step.source)
        (const []) single).of_eq fun bindings => ?_
      simp only [questionsOf]
      cases applyBindingsMoved? sites bindings (stepDepth sites (.scopedStep step)) step.source <;> rfl
  | .forAll collection parameter body => by
      have inner := questionsOf_computable (bodySites sites collection parameter) body
      have each : CodeComputable₂ fun (bindings : Bindings) (elements : List Pattern) =>
          elements.flatMap fun element =>
            questionsOf (bodySites sites collection parameter) (bindParameter bindings parameter element) body :=
        list_flatMap snd (inner.comp ((bindParameter_computable parameter).comp (pair (fst.comp fst) snd)))
      refine (option_casesOn (collectionElements_computable.comp (lookup_computable.comp (pair id (const collection))))
        (const []) each).of_eq fun bindings => ?_
      simp only [questionsOf]
      cases collectionElements (bindings.lookup collection) <;> rfl

/-! ## Rules and premises by position -/

variable (relEnv : RelationEnv) (language : LanguageDef)

/-- Where the rule at a position binds its metavariables. -/
def sitesAt (index : ℕ) : Pattern := captureSites (ruleAt language index)

theorem questionsAt_computable :
    CodeComputable fun input : ℕ × ℕ × Bindings =>
      questionsOf (sitesAt language input.1) input.2.2 (premiseAt language input.1 input.2.1) :=
  (atPremise_computable language (evaluate := fun rule premise bindings => questionsOf (captureSites rule) bindings premise)
    fun rule premise => questionsOf_computable (captureSites rule) premise).of_eq fun _ => rfl

theorem premiseTableAt_computable (relations : CodeComputable₂ relEnv.tuples) :
    CodeComputable fun input : ℕ × ℕ × Table (Witness × Pattern) × Bindings =>
      premiseAtUsing relEnv language (lookupTable input.2.2.1) (sitesAt language input.1) input.2.2.2
        (premiseAt language input.1 input.2.1) :=
  (atPremise_computable language (evaluate := fun rule premise (input : Table (Witness × Pattern) × Bindings) =>
      premiseAtUsing relEnv language (lookupTable input.1) (captureSites rule) input.2 premise)
    fun rule premise => premiseAtTable_computable relEnv language relations (captureSites rule) premise).of_eq
    fun _ => rfl

theorem ruleReductAt_computable :
    CodeComputable fun input : ℕ × Bindings => ruleReduct? (ruleAt language input.1) input.2 :=
  atRule_computable language (evaluate := fun rule bindings => ruleReduct? rule bindings) ruleReduct?_computable

/-- **The reference match of the rule at a position is computable on codes.** -/
theorem matchRuleAt_computable :
    CodeComputable fun input : ℕ × Pattern => matchRule (ruleAt language input.1) input.2 :=
  atRule_computable language (evaluate := matchRule) matchRule_computable

/-! ## One layer as rounds of questions -/

/-- A rule instance under way: the rule's position, the bindings from matching its left side, the
bindings so far, and the witnesses of its premises so far. -/
abbrev Item := ℕ × Bindings × Bindings × List Witness

/-- The rule instances that match a term. -/
def startOf (source : Pattern) : List Item :=
  (List.range language.rewrites.length).flatMap fun index =>
    (matchRule (ruleAt language index) source).map fun initial => (index, initial, initial, [])

/-- What an instance asks in a round: what the premise of its rule there asks. -/
def itemQuestions (round : ℕ) (item : Item) : List Pattern :=
  questionsOf (sitesAt language item.1) item.2.2.1 (premiseAt language item.1 round)

/-- An instance passes its premise of a round with a stepper; an instance whose premises are all passed
stays as it is. -/
def passItem (round : ℕ) (recursive : Pattern → List (Witness × Pattern)) (item : Item) : List Item :=
  if round < countAt language item.1 then
    (premiseAtUsing relEnv language recursive (sitesAt language item.1) item.2.2.1
      (premiseAt language item.1 round)).map fun entry => (item.1, item.2.1, entry.2, item.2.2.2 ++ [entry.1])
  else [item]

/-- The questions of the next round. -/
def askItems (source : Pattern) (answers : List (List (List (Witness × Pattern)))) : List Pattern :=
  nextQuestions (itemQuestions language) (passItem relEnv language) (startOf language source) answers

/-- The steps of the rule instances after the last round. -/
def finishItems (source : Pattern) (answers : List (List (List (Witness × Pattern)))) : List (Witness × Pattern) :=
  (instancesAfter (itemQuestions language) (passItem relEnv language) (startOf language source) answers).filterMap
    fun item => (ruleReduct? (ruleAt language item.1) item.2.2.1).map fun target =>
      (.rule item.1 item.2.1 item.2.2.2, target)

theorem premisesAtUsing_append (recursive : Pattern → List (Witness × Pattern)) (sites : Pattern) :
    ∀ (first second : List Premise) (bindings : Bindings),
      premisesAtUsing relEnv language recursive sites bindings (first ++ second) =
        (premisesAtUsing relEnv language recursive sites bindings first).flatMap fun entry =>
          (premisesAtUsing relEnv language recursive sites entry.2 second).map fun rest => (entry.1 ++ rest.1, rest.2)
  | [], second, bindings => by simp [premisesAtUsing]
  | premise :: first, second, bindings => by
      simp only [List.cons_append, premisesAtUsing, List.flatMap_assoc, List.flatMap_map]
      congr 1
      funext entry
      rw [premisesAtUsing_append recursive sites first second entry.2, List.map_flatMap]
      congr 1
      funext middle
      simp [Function.comp_def]

theorem flatMap_singleton_eq_map {α β : Type} (f : α → β) :
    ∀ items : List α, (items.flatMap fun item => [f item]) = items.map f
  | [] => rfl
  | item :: items => by rw [List.flatMap_cons, List.map_cons, flatMap_singleton_eq_map f items]; rfl

theorem premisesAtUsing_single (recursive : Pattern → List (Witness × Pattern)) (sites : Pattern)
    (bindings : Bindings) (premise : Premise) :
    premisesAtUsing relEnv language recursive sites bindings [premise] =
      (premiseAtUsing relEnv language recursive sites bindings premise).map fun entry => ([entry.1], entry.2) := by
  simp only [premisesAtUsing, List.map_cons, List.map_nil]
  exact flatMap_singleton_eq_map _ _

/-- An instance depends on its stepper only through its questions. -/
theorem passItem_congr (round : ℕ) (item : Item) {recursive other : Pattern → List (Witness × Pattern)}
    (agree : ∀ question ∈ itemQuestions language round item, other question = recursive question) :
    passItem relEnv language round other item = passItem relEnv language round recursive item := by
  unfold passItem
  rw [premiseAtUsing_congr relEnv language _ _ _ agree]

/-- An instance passes its premise of a round as the premise list does. -/
theorem passItem_eq (recursive : Pattern → List (Witness × Pattern)) (round : ℕ) (item : Item) :
    passItem relEnv language round recursive item =
      (premisesAtUsing relEnv language recursive (sitesAt language item.1) item.2.2.1
        ((ruleAt language item.1).premises[round]?.toList)).map fun rest =>
          (item.1, item.2.1, rest.2, item.2.2.2 ++ rest.1) := by
  unfold passItem countAt
  by_cases within : round < (ruleAt language item.1).premises.length
  · rw [ite_eq_left within, List.getElem?_eq_getElem within, Option.toList_some]
    have same : premiseAt language item.1 round = (ruleAt language item.1).premises[round] := by
      unfold premiseAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem within, Option.getD_some]
    rw [same, premisesAtUsing_single, List.map_map]
    rfl
  · rw [ite_eq_right within, List.getElem?_eq_none (Nat.le_of_not_lt within), Option.toList_none]
    simp [premisesAtUsing]

/-- **After `r` rounds, the instances are the derivations of the first `r` premises of each rule.** -/
theorem proceedFor_passItem (recursive : Pattern → List (Witness × Pattern)) (source : Pattern) :
    ∀ r : ℕ, proceedFor (passItem relEnv language) recursive (startOf language source) r =
      (startOf language source).flatMap fun item =>
        (premisesAtUsing relEnv language recursive (sitesAt language item.1) item.2.2.1
          ((ruleAt language item.1).premises.take r)).map fun entry => (item.1, item.2.1, entry.2, item.2.2.2 ++ entry.1)
  | 0 => by simp [proceedFor, premisesAtUsing]
  | r + 1 => by
      show (proceedFor (passItem relEnv language) recursive (startOf language source) r).flatMap _ = _
      rw [proceedFor_passItem recursive source r, List.flatMap_assoc]
      refine List.flatMap_congr fun item _ => ?_
      rw [List.flatMap_map, List.take_add_one, premisesAtUsing_append, List.map_flatMap]
      refine List.flatMap_congr fun entry _ => ?_
      rw [passItem_eq, List.map_map]
      congr 1
      funext rest
      simp [List.append_assoc]

/-- **One more layer is a dialogue with the layer below**: as many rounds as the longest premise list. -/
theorem stepsAt_succ_eq (k : ℕ) (source : Pattern) :
    stepsAt relEnv language (k + 1) source =
      conversation (fun _ source answers => askItems relEnv language source answers)
        (fun _ source answers => finishItems relEnv language source answers) (stepsAt relEnv language k) k source
        (roundsOf language) [] := by
  rw [conversation_eq]
  unfold askItems finishItems
  rw [instancesAfter_rounds (stepsAt relEnv language k) (startOf language source)
      (fun r item _ agree => passItem_congr relEnv language r item agree) (roundsOf language),
    proceedFor_passItem relEnv language (stepsAt relEnv language k) source (roundsOf language)]
  unfold startOf
  rw [stepsAt, List.flatMap_assoc, List.filterMap_flatMap]
  refine List.flatMap_congr fun index inRange => ?_
  have within : index < language.rewrites.length := List.mem_range.mp inRange
  have found : language.rewrites[index]? = some (ruleAt language index) := by
    rw [List.getElem?_eq_getElem within]
    unfold ruleAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem within, Option.getD_some]
  rw [found]
  dsimp only
  rw [List.flatMap_map, List.filterMap_flatMap]
  congr 1
  funext initial
  rw [List.take_of_length_le (countAt_le_roundsOf language index), List.filterMap_map]
  rfl

/-! ## Computability -/

theorem startOf_computable : CodeComputable (startOf language) := by
  have image : CodeComputable₂ fun (source : Pattern) (index : ℕ) =>
      (matchRule (ruleAt language index) source).map fun initial =>
        ((index, initial, initial, []) : Item) :=
    list_map ((matchRuleAt_computable language).comp (pair snd fst))
      (pair (snd.comp fst) (pair snd (pair snd (const []))))
  exact (list_flatMap (list_range (const language.rewrites.length)) image).of_eq fun _ => rfl

theorem itemQuestions_computable :
    CodeComputable fun input : ℕ × Item => itemQuestions language input.1 input.2 :=
  ((questionsAt_computable language).comp (pair (fst.comp snd)
    (pair fst (fst.comp (snd.comp (snd.comp snd)))))).of_eq fun _ => rfl

theorem passItem_computable (relations : CodeComputable₂ relEnv.tuples) :
    CodeComputable fun input : ℕ × Table (Witness × Pattern) × Item =>
      passItem relEnv language input.1 (lookupTable input.2.1) input.2.2 := by
  have evaluated : CodeComputable fun input : ℕ × Table (Witness × Pattern) × Item =>
      premiseAtUsing relEnv language (lookupTable input.2.1) (sitesAt language input.2.2.1) input.2.2.2.2.1
        (premiseAt language input.2.2.1 input.1) :=
    (premiseTableAt_computable relEnv language relations).comp (pair (fst.comp (snd.comp snd))
      (pair fst (pair (fst.comp snd) (fst.comp (snd.comp (snd.comp (snd.comp snd)))))))
  have extended : CodeComputable₂ fun (input : ℕ × Table (Witness × Pattern) × Item) (entry : Witness × Bindings) =>
      ((input.2.2.1, input.2.2.2.1, entry.2, input.2.2.2.2.2 ++ [entry.1]) : Item) :=
    pair (fst.comp (snd.comp (snd.comp fst))) (pair (fst.comp (snd.comp (snd.comp (snd.comp fst))))
      (pair (snd.comp snd) (list_append (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp fst)))))
        (list_cons (fst.comp snd) (const [])))))
  refine (CodeComputable.ite (nat_lt fst ((countAt_computable language).comp (fst.comp (snd.comp snd))))
    (list_map evaluated extended) (list_cons (snd.comp snd) (const []))).of_eq fun input => ?_
  unfold passItem
  by_cases within : input.1 < countAt language input.2.2.1 <;> simp [within]

theorem finishImage_computable :
    CodeComputable₂ fun (_ : ℕ × Pattern × List (List (List (Witness × Pattern)))) (item : Item) =>
      (ruleReduct? (ruleAt language item.1) item.2.2.1).map fun target =>
        ((Witness.rule item.1 item.2.1 item.2.2.2 : Witness), target) :=
  option_map (image := fun (input : (ℕ × Pattern × List (List (List (Witness × Pattern)))) × Item) target =>
      ((Witness.rule input.2.1 input.2.2.1 input.2.2.2.2 : Witness), target))
    ((ruleReductAt_computable language).comp (pair (fst.comp snd) (fst.comp (snd.comp (snd.comp snd)))))
    (pair (rule_computable.comp (pair (fst.comp (snd.comp fst)) (pair (fst.comp (snd.comp (snd.comp fst)))
      (snd.comp (snd.comp (snd.comp (snd.comp fst))))))) snd)

/-- **The reference executor is computable on codes** in the depth and the term, when the relation
environment is. -/
theorem stepsAt_computable (relations : CodeComputable₂ relEnv.tuples) :
    CodeComputable₂ (stepsAt relEnv language) :=
  rounds (base := fun _ => []) (count := fun _ _ => roundsOf language)
    (ask := fun _ source answers => askItems relEnv language source answers)
    (finish := fun _ source answers => finishItems relEnv language source answers)
    (fun _ => rfl) (stepsAt_succ_eq relEnv language) (const []) (const _)
    ((nextQuestions_computable (itemQuestions_computable language) (passItem_computable relEnv language relations)
      (startOf_computable language)).comp snd)
    ((list_filterMap ((instancesAfter_computable (itemQuestions_computable language)
      (passItem_computable relEnv language relations) (startOf_computable language)).comp snd)
      (finishImage_computable language)).of_eq fun _ => rfl)

/-- **The reference relation is recursively enumerable on codes** when its relation environment is
computable on codes. -/
theorem referenceStep_enumerable (relations : CodeComputable₂ relEnv.tuples) :
    EnumerableOnCodes (ReferenceStep.Step relEnv language) :=
  enumerableOnCodes_of_bounded patternCode_injective'
    (listing := fun fuel source => (stepsAt relEnv language fuel source).map Prod.snd)
    (list_map (stepsAt_computable relEnv language relations) (snd.comp snd)) fun source target => by
      rw [step_iff_exists_mem_stepsAt]
      simp only [List.mem_map, Prod.exists, exists_eq_right]

end Mettapedia.OSLF.MeTTaIL.EngineCoded

#print axioms Mettapedia.OSLF.MeTTaIL.EngineCoded.referenceStep_enumerable
