module

public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Premises

/-!
# The executable rule engine computed on codes

`rewriteAt base language fuel term` lists the reducts of a term justified within a
contextual depth. A premise that asks the step itself asks about terms built from
the bindings it extends (`contextualQuestions`): a step premise asks about its
instantiated source, and a quantified premise asks what its body asks at each
element of its collection. A premise evaluated against any stepper that agrees
with another on these questions gives the same result (`premiseStepUsing_congr`).

So the reducts at depth `fuel + 1` are a dialogue with depth `fuel`: in round `r`
every rule instance still running asks what the `r`-th premise of its rule asks,
all the questions of the round are answered together, and every instance passes
its premise reading its answers from the round's table (`advance`). When every
instance depends on its stepper only through its questions, the instances after
`r` rounds are the ones the stepper itself leads to (`instancesAfter_rounds`).
After as many rounds as the longest premise list, the instances are the complete
premise derivations, and their reducts are the reducts of the term
(`rewriteAt_succ_eq`). With a base evaluator computable on codes, the engine is
computable on codes (`rewriteAt_computable`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.EngineCoded

open Mettapedia.Computability
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (bindParameter)
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical (matchPatternForRule)
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution (applyBindingsForRule)
open Mettapedia.OSLF.MeTTaIL.PatternCode
open CodeComputable

/-! ## Premise lists -/

theorem premisesUsing_append (base : BasePremiseEvaluator) (language : LanguageDef.Source)
    (recursive : Pattern → List Pattern) : ∀ (first second : List Premise) (bindings : Bindings),
      premisesUsing base language recursive (first ++ second) bindings =
        (premisesUsing base language recursive first bindings).flatMap
          (premisesUsing base language recursive second)
  | [], second, bindings => by simp [premisesUsing]
  | premise :: first, second, bindings => by
      simp only [List.cons_append, premisesUsing, List.flatMap_assoc]
      congr 1
      funext middle
      exact premisesUsing_append base language recursive first second middle

theorem premisesUsing_single (base : BasePremiseEvaluator) (language : LanguageDef.Source)
    (recursive : Pattern → List Pattern) (premise : Premise) (bindings : Bindings) :
    premisesUsing base language recursive [premise] bindings =
      premiseStepUsing base language recursive bindings premise := by
  simp [premisesUsing]

/-! ## The rules and premises of a language, by position -/

/-- A rule without premises that never fires, for positions beyond the rules. -/
def noRule : RewriteRule := { name := "", typeContext := [], premises := [], left := .bvar 0, right := .bvar 0 }

/-- A premise for positions beyond a rule's premises. -/
def noPremise : Premise := .relationQuery "" []

/-- The rule at a position. -/
def ruleAt (language : LanguageDef.Source) (index : ℕ) : RewriteRule := language.rewrites.getD index noRule

/-- The premise of a rule at a position. -/
def premiseAt (language : LanguageDef.Source) (index round : ℕ) : Premise :=
  (ruleAt language index).premises.getD round noPremise

/-- How many premises the rule at a position has. -/
def countAt (language : LanguageDef.Source) (index : ℕ) : ℕ := (ruleAt language index).premises.length

theorem countAt_computable (language : LanguageDef.Source) : CodeComputable (countAt language) :=
  (list_getD 0 (const (language.rewrites.map fun rule => rule.premises.length)) id).of_eq fun index => by
    simp only [countAt, ruleAt, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases language.rewrites[index]? <;> rfl

/-- **Evaluating the rule at a position is computable on codes** when evaluating every rule is. -/
theorem atRule_computable {γ δ : Type} [Coded γ] [Coded δ] (language : LanguageDef.Source)
    {evaluate : RewriteRule → γ → δ} (computable : ∀ rule, CodeComputable (evaluate rule)) :
    CodeComputable fun input : ℕ × γ => evaluate (ruleAt language input.1) input.2 := by
  refine (tableOr_computable (computable noRule) (language.rewrites.map evaluate) (fun f member => ?_)).of_eq
    fun input => ?_
  · obtain ⟨rule, _, rfl⟩ := List.mem_map.mp member
    exact computable rule
  · simp only [ruleAt, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases language.rewrites[input.1]? <;> rfl

/-- **Evaluating the premise at a position is computable on codes** when evaluating every premise of every rule
is. -/
theorem atPremise_computable {γ δ : Type} [Coded γ] [Coded δ] (language : LanguageDef.Source)
    {evaluate : RewriteRule → Premise → γ → δ} (computable : ∀ rule premise, CodeComputable (evaluate rule premise)) :
    CodeComputable fun input : ℕ × ℕ × γ =>
      evaluate (ruleAt language input.1) (premiseAt language input.1 input.2.1) input.2.2 := by
  have perRule : ∀ rule : RewriteRule, CodeComputable fun input : ℕ × γ =>
      evaluate rule (rule.premises.getD input.1 noPremise) input.2 := by
    intro rule
    refine (tableOr_computable (computable rule noPremise) (rule.premises.map (evaluate rule))
      (fun f member => ?_)).of_eq fun input => ?_
    · obtain ⟨premise, _, rfl⟩ := List.mem_map.mp member
      exact computable rule premise
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases rule.premises[input.1]? <;> rfl
  exact (atRule_computable language perRule).of_eq fun _ => rfl

theorem matchAt_computable (language : LanguageDef.Source) :
    CodeComputable fun input : ℕ × Pattern => matchPatternForRule language (ruleAt language input.1) input.2 :=
  atRule_computable language (evaluate := fun rule term => matchPatternForRule language rule term)
    (matchPatternForRule_computable language)

theorem reductAt_computable (language : LanguageDef.Source) :
    CodeComputable fun input : ℕ × Bindings => applyBindingsForRule language (ruleAt language input.1) input.2 :=
  atRule_computable language (evaluate := fun rule bindings => applyBindingsForRule language rule bindings)
    (applyBindingsForRule_computable language)

/-- The length of the longest premise list of a language. -/
def roundsOf (language : LanguageDef.Source) : ℕ := (language.rewrites.map fun rule => rule.premises.length).foldr max 0

theorem le_foldr_max : ∀ (values : List ℕ) (value : ℕ), value ∈ values → value ≤ values.foldr max 0
  | [], _, member => absurd member List.not_mem_nil
  | first :: rest, value, member => by
      rcases List.mem_cons.mp member with same | later
      · rw [same, List.foldr_cons]; exact le_max_left _ _
      · rw [List.foldr_cons]; exact le_trans (le_foldr_max rest value later) (le_max_right _ _)

theorem countAt_le_roundsOf (language : LanguageDef.Source) (index : ℕ) : countAt language index ≤ roundsOf language := by
  unfold countAt ruleAt roundsOf
  rw [List.getD_eq_getElem?_getD]
  cases found : language.rewrites[index]? with
  | none => exact Nat.zero_le _
  | some rule =>
      exact le_foldr_max _ _ (List.mem_map.mpr ⟨rule, List.mem_of_getElem? found, rfl⟩)

/-! ## Rounds of questions answered together -/

section Dialogue

variable {ι β : Type}

/-- **One round of a dialogue**: the questions of every instance are answered together, and every instance
proceeds reading its answers from the round's table. -/
def advance (questions : ι → List Pattern) (proceed : (Pattern → List β) → ι → List ι) (items : List ι)
    (answers : List (List β)) : List ι :=
  items.flatMap (proceed (lookupTable ((items.flatMap questions).zip answers)))

/-- The instances after the rounds answered so far, round `r` asking `questions r` and proceeding by
`proceed r`. -/
def instancesAfter (questions : ℕ → ι → List Pattern) (proceed : ℕ → (Pattern → List β) → ι → List ι)
    (start : List ι) (answers : List (List (List β))) : List ι :=
  (answers.foldl (fun progress round =>
      (progress.1 + 1, advance (questions progress.1) (proceed progress.1) progress.2 round)) (0, start)).2

/-- The questions of the next round. -/
def nextQuestions (questions : ℕ → ι → List Pattern) (proceed : ℕ → (Pattern → List β) → ι → List ι)
    (start : List ι) (answers : List (List (List β))) : List Pattern :=
  (instancesAfter questions proceed start answers).flatMap (questions answers.length)

/-- The instances after `r` rounds in which a stepper answers every question. -/
def proceedFor (proceed : ℕ → (Pattern → List β) → ι → List ι) (stepper : Pattern → List β) (start : List ι) :
    ℕ → List ι
  | 0 => start
  | r + 1 => (proceedFor proceed stepper start r).flatMap (proceed r stepper)

theorem foldl_counts {σ τ : Type} (f : ℕ → σ → τ → σ) : ∀ (items : List τ) (start : ℕ) (state : σ),
    (items.foldl (fun progress item => (progress.1 + 1, f progress.1 progress.2 item)) (start, state)).1 =
      start + items.length
  | [], start, state => by simp
  | item :: items, start, state => by
      have later := foldl_counts f items (start + 1) (f start state item)
      simp only [List.foldl_cons, List.length_cons]
      rw [later]
      omega

theorem instancesAfter_append (questions : ℕ → ι → List Pattern) (proceed : ℕ → (Pattern → List β) → ι → List ι)
    (start : List ι) (answers : List (List (List β))) (round : List (List β)) :
    instancesAfter questions proceed start (answers ++ [round]) =
      advance (questions answers.length) (proceed answers.length) (instancesAfter questions proceed start answers)
        round := by
  unfold instancesAfter
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  rw [foldl_counts (fun r items round => advance (questions r) (proceed r) items round), Nat.zero_add]

theorem conversation_eq {α γ : Type} (ask : ℕ → α → List (List γ) → List α)
    (finish : ℕ → α → List (List γ) → γ) (value : α → γ) (k : ℕ) (argument : α) :
    ∀ (r : ℕ) (answers : List (List γ)), conversation ask finish value k argument r answers =
      finish k argument ((fun answers => answers ++ [(ask k argument answers).map value])^[r] answers)
  | 0, _ => rfl
  | r + 1, answers => by
      rw [Function.iterate_succ_apply, ← conversation_eq ask finish value k argument r]
      rfl

theorem iterate_length {γ : Type} (grow : List γ → List γ) (grows : ∀ answers, (grow answers).length =
    answers.length + 1) : ∀ (r : ℕ) (answers : List γ), (grow^[r] answers).length = answers.length + r
  | 0, _ => rfl
  | r + 1, answers => by
      rw [Function.iterate_succ_apply, iterate_length grow grows r, grows]
      omega

/-- **After `r` rounds answered by a stepper, the instances are the ones the stepper itself leads to**, when
every instance depends on its stepper only through its questions. -/
theorem instancesAfter_rounds {questions : ℕ → ι → List Pattern} {proceed : ℕ → (Pattern → List β) → ι → List ι}
    (stepper : Pattern → List β) (start : List ι)
    (locality : ∀ r item (other : Pattern → List β), (∀ question ∈ questions r item, other question = stepper question) →
      proceed r other item = proceed r stepper item) :
    ∀ r : ℕ, instancesAfter questions proceed start
        ((fun answers => answers ++ [(nextQuestions questions proceed start answers).map stepper])^[r] []) =
      proceedFor proceed stepper start r
  | 0 => rfl
  | r + 1 => by
      have counted := iterate_length (fun answers => answers ++
        [(nextQuestions questions proceed start answers).map stepper]) (fun _ => by simp) r []
      rw [List.length_nil, Nat.zero_add] at counted
      rw [Function.iterate_succ_apply', instancesAfter_append, counted, nextQuestions, counted,
        instancesAfter_rounds stepper start locality r]
      show (proceedFor proceed stepper start r).flatMap _ = (proceedFor proceed stepper start r).flatMap _
      refine List.flatMap_congr fun item started => locality r item _ fun question asked => lookupTable_zip _ _ ?_
      exact List.mem_flatMap.mpr ⟨item, started, asked⟩

theorem advance_computable [Coded ι] [Coded β] {questions : ℕ → ι → List Pattern}
    {proceed : ℕ → (Pattern → List β) → ι → List ι}
    (hQuestions : CodeComputable fun input : ℕ × ι => questions input.1 input.2)
    (hProceed : CodeComputable fun input : ℕ × Table β × ι => proceed input.1 (lookupTable input.2.1) input.2.2) :
    CodeComputable fun input : ℕ × List ι × List (List β) =>
      advance (questions input.1) (proceed input.1) input.2.1 input.2.2 := by
  have asked : CodeComputable fun input : ℕ × List ι × List (List β) => input.2.1.flatMap (questions input.1) :=
    list_flatMap (fst.comp snd) (hQuestions.comp (pair (fst.comp fst) snd))
  have table : CodeComputable fun input : ℕ × List ι × List (List β) =>
      (input.2.1.flatMap (questions input.1)).zip input.2.2 :=
    (list_zipWith (combine := fun _ (question : Pattern) (answer : List β) => (question, answer))
      (Pattern.bvar 0) [] asked (snd.comp snd) (pair (fst.comp snd) (snd.comp snd))).of_eq fun _ => rfl
  exact (list_flatMap (fst.comp snd) (hProceed.comp (pair (fst.comp fst) (pair (table.comp fst) snd)))).of_eq
    fun _ => rfl

theorem instancesAfter_computable [Coded ι] [Coded β] {α : Type} [Coded α] {questions : ℕ → ι → List Pattern}
    {proceed : ℕ → (Pattern → List β) → ι → List ι} {start : α → List ι}
    (hQuestions : CodeComputable fun input : ℕ × ι => questions input.1 input.2)
    (hProceed : CodeComputable fun input : ℕ × Table β × ι => proceed input.1 (lookupTable input.2.1) input.2.2)
    (hStart : CodeComputable start) :
    CodeComputable fun input : α × List (List (List β)) => instancesAfter questions proceed (start input.1) input.2 := by
  have stepped : CodeComputable fun y : (α × List (List (List β))) × (ℕ × List ι) × List (List β) =>
      (y.2.1.1 + 1, advance (questions y.2.1.1) (proceed y.2.1.1) y.2.1.2 y.2.2) :=
    pair (nat_add (fst.comp (fst.comp snd)) (const 1))
      ((advance_computable hQuestions hProceed).comp (pair (fst.comp (fst.comp snd))
        (pair (snd.comp (fst.comp snd)) (snd.comp snd))))
  exact (snd.comp (list_foldl snd (pair (const 0) (hStart.comp fst)) stepped)).of_eq fun _ => rfl

theorem nextQuestions_computable [Coded ι] [Coded β] {α : Type} [Coded α] {questions : ℕ → ι → List Pattern}
    {proceed : ℕ → (Pattern → List β) → ι → List ι} {start : α → List ι}
    (hQuestions : CodeComputable fun input : ℕ × ι => questions input.1 input.2)
    (hProceed : CodeComputable fun input : ℕ × Table β × ι => proceed input.1 (lookupTable input.2.1) input.2.2)
    (hStart : CodeComputable start) :
    CodeComputable fun input : α × List (List (List β)) => nextQuestions questions proceed (start input.1) input.2 :=
  (list_flatMap (instancesAfter_computable hQuestions hProceed hStart)
    (hQuestions.comp (pair (list_length (snd.comp fst)) snd))).of_eq fun _ => rfl

end Dialogue

/-! ## What a premise asks the step -/

/-- **What a premise asks the step**: the instantiated source of a step premise, and what a quantified
premise's body asks at each element of its collection. -/
def contextualQuestions : Bindings → Premise → List Pattern
  | bindings, .forAll collection parameter body =>
      match collectionElements (bindings.lookup collection) with
      | none => []
      | some elements => elements.flatMap fun element =>
          contextualQuestions (bindParameter bindings parameter element) body
  | bindings, .congruence source _ => [Match.applyBindings bindings source]
  | bindings, .scopedStep step => if step.binders.isEmpty then [Match.applyBindings bindings step.source] else []
  | _, .freshness _ => []
  | _, .relationQuery _ _ => []

/-- **A premise depends on its stepper only through its questions.** -/
theorem premiseStepUsing_congr (base : BasePremiseEvaluator) (language : LanguageDef.Source)
    {recursive other : Pattern → List Pattern} :
    ∀ (premise : Premise) (bindings : Bindings),
      (∀ question ∈ contextualQuestions bindings premise, recursive question = other question) →
        premiseStepUsing base language recursive bindings premise =
          premiseStepUsing base language other bindings premise
  | .freshness _, _, _ => rfl
  | .relationQuery _ _, _, _ => rfl
  | .congruence source target, bindings, agree => by
      simp only [premiseStepUsing]
      rw [agree _ (List.mem_singleton_self _)]
  | .scopedStep step, bindings, agree => by
      by_cases empty : step.binders.isEmpty
      · have asked := agree (Match.applyBindings bindings step.source) (by simp [contextualQuestions, empty])
        simp only [premiseStepUsing, empty, ↓reduceIte, asked]
      · simp [premiseStepUsing, empty]
  | .forAll collection parameter body, bindings, agree => by
      simp only [premiseStepUsing]
      refine forAllStep_congr fun elements found element member =>
        premiseStepUsing_congr base language body _ fun question asked => agree question ?_
      simp only [contextualQuestions, found, List.mem_flatMap]
      exact ⟨element, member, asked⟩

theorem contextualQuestions_computable :
    ∀ premise : Premise, CodeComputable fun bindings : Bindings => contextualQuestions bindings premise
  | .freshness _ => (const []).of_eq fun _ => rfl
  | .relationQuery _ _ => (const []).of_eq fun _ => rfl
  | .congruence source _ =>
      (list_cons (applyBindings_computable.comp (pair id (const source))) (const [])).of_eq fun _ => rfl
  | .scopedStep step => by
      by_cases empty : step.binders.isEmpty
      · exact (list_cons (applyBindings_computable.comp (pair id (const step.source))) (const [])).of_eq
          fun _ => by simp [contextualQuestions, empty]
      · exact (const []).of_eq fun _ => by simp [contextualQuestions, empty]
  | .forAll collection parameter body => by
      have inner := contextualQuestions_computable body
      have each : CodeComputable₂ fun (bindings : Bindings) (elements : List Pattern) =>
          elements.flatMap fun element => contextualQuestions (bindParameter bindings parameter element) body :=
        list_flatMap snd (inner.comp ((bindParameter_computable parameter).comp (pair (fst.comp fst) snd)))
      refine (option_casesOn (collectionElements_computable.comp (lookup_computable.comp (pair id (const collection))))
        (const []) each).of_eq fun bindings => ?_
      simp only [contextualQuestions]
      cases collectionElements (bindings.lookup collection) <;> rfl

/-- A step premise against a table: the bindings extended by the listed reducts of its instantiated source
that match its target. -/
theorem stepPremiseTable_computable (source target : Pattern) :
    CodeComputable fun input : Table Pattern × Bindings =>
      (lookupTable input.1 (Match.applyBindings input.2 source)).flatMap fun candidate =>
        (matchPattern target candidate).filterMap fun premiseBindings => mergeBindings input.2 premiseBindings :=
  list_flatMap (lookupTable_computable.comp (pair fst (applyBindings_computable.comp (pair snd (const source)))))
    (list_filterMap (matchPattern_computable.comp (pair (const target) snd))
      (mergeBindings_computable.comp (pair (snd.comp (fst.comp fst)) snd)))

/-- **A fixed premise against a table is computable on codes** in the table and the bindings, when the base
premises are. -/
theorem premiseStepUsingTable_computable (base : BasePremiseEvaluator) (language : LanguageDef.Source)
    (hBase : ∀ premise, CodeComputable fun bindings : Bindings => base language bindings premise) :
    ∀ premise : Premise, CodeComputable fun input : Table Pattern × Bindings =>
      premiseStepUsing base language (lookupTable input.1) input.2 premise
  | .freshness _ => ((hBase _).comp snd).of_eq fun _ => rfl
  | .relationQuery _ _ => ((hBase _).comp snd).of_eq fun _ => rfl
  | .congruence source target => (stepPremiseTable_computable source target).of_eq fun _ => rfl
  | .scopedStep step => by
      by_cases empty : step.binders.isEmpty
      · exact (stepPremiseTable_computable step.source step.target).of_eq fun _ => by
          simp [premiseStepUsing, empty]
      · exact (const []).of_eq fun _ => by simp [premiseStepUsing, empty]
  | .forAll collection parameter body =>
      (forAllStep_computable (body := fun input inner => premiseStepUsing base language (lookupTable input.1) inner body)
        ((premiseStepUsingTable_computable base language hBase body).comp (pair (fst.comp fst) snd)) snd collection
        parameter).of_eq fun _ => rfl

/-! ## One depth as a dialogue -/

/-- The rule instances that match a term: the position of each rule with the bindings of its left side. -/
def matchesOf (language : LanguageDef.Source) (term : Pattern) : List (ℕ × Bindings) :=
  (List.range language.rewrites.length).flatMap fun index =>
    (matchPatternForRule language (ruleAt language index) term).map fun bindings => (index, bindings)

/-- What a rule instance asks in a round: what the premise of its rule there asks. -/
def instanceQuestions (language : LanguageDef.Source) (round : ℕ) (item : ℕ × Bindings) : List Pattern :=
  contextualQuestions item.2 (premiseAt language item.1 round)

/-- A rule instance passes its premise of a round with a stepper; an instance whose premises are all passed
stays as it is. -/
def passOf (base : BasePremiseEvaluator) (language : LanguageDef.Source) (round : ℕ) (recursive : Pattern → List Pattern)
    (item : ℕ × Bindings) : List (ℕ × Bindings) :=
  if round < countAt language item.1 then
    (premiseStepUsing base language recursive item.2 (premiseAt language item.1 round)).map fun bindings =>
      (item.1, bindings)
  else [item]

/-- The questions of the next round. -/
def askOf (base : BasePremiseEvaluator) (language : LanguageDef.Source) (term : Pattern)
    (answers : List (List (List Pattern))) : List Pattern :=
  nextQuestions (instanceQuestions language) (passOf base language) (matchesOf language term) answers

/-- The reducts of the rule instances after the last round. -/
def finishOf (base : BasePremiseEvaluator) (language : LanguageDef.Source) (term : Pattern)
    (answers : List (List (List Pattern))) : List Pattern :=
  (instancesAfter (instanceQuestions language) (passOf base language) (matchesOf language term) answers).map
    fun item => applyBindingsForRule language (ruleAt language item.1) item.2

/-- A rule instance depends on its stepper only through its questions. -/
theorem passOf_congr (base : BasePremiseEvaluator) (language : LanguageDef.Source) (round : ℕ) (item : ℕ × Bindings)
    {recursive other : Pattern → List Pattern}
    (agree : ∀ question ∈ instanceQuestions language round item, other question = recursive question) :
    passOf base language round other item = passOf base language round recursive item := by
  unfold passOf
  rw [premiseStepUsing_congr base language (premiseAt language item.1 round) item.2 agree]

/-- A rule instance passes its premise of a round as the premise list does. -/
theorem passOf_eq (base : BasePremiseEvaluator) (language : LanguageDef.Source) (recursive : Pattern → List Pattern)
    (round : ℕ) (item : ℕ × Bindings) :
    passOf base language round recursive item =
      (premisesUsing base language recursive ((ruleAt language item.1).premises[round]?.toList) item.2).map
        fun bindings => (item.1, bindings) := by
  unfold passOf countAt
  by_cases within : round < (ruleAt language item.1).premises.length
  · rw [ite_eq_left within, List.getElem?_eq_getElem within, Option.toList_some, premisesUsing_single]
    have same : premiseAt language item.1 round = (ruleAt language item.1).premises[round] := by
      unfold premiseAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem within, Option.getD_some]
    rw [same]
  · rw [ite_eq_right within, List.getElem?_eq_none (Nat.le_of_not_lt within), Option.toList_none]
    simp [premisesUsing]

/-- **After `r` rounds, the rule instances are the derivations of the first `r` premises of each rule.** -/
theorem proceedFor_passOf (base : BasePremiseEvaluator) (language : LanguageDef.Source) (recursive : Pattern → List Pattern)
    (term : Pattern) :
    ∀ r : ℕ, proceedFor (passOf base language) recursive (matchesOf language term) r =
      (matchesOf language term).flatMap fun item =>
        (premisesUsing base language recursive ((ruleAt language item.1).premises.take r) item.2).map
          fun bindings => (item.1, bindings)
  | 0 => by simp [proceedFor, premisesUsing]
  | r + 1 => by
      show (proceedFor (passOf base language) recursive (matchesOf language term) r).flatMap _ = _
      rw [proceedFor_passOf base language recursive term r, List.flatMap_assoc]
      refine List.flatMap_congr fun item _ => ?_
      rw [List.take_add_one, premisesUsing_append, List.map_flatMap, List.flatMap_map]
      refine List.flatMap_congr fun bindings _ => ?_
      exact passOf_eq base language recursive r (item.1, bindings)

/-- **One more depth is a dialogue with the depth before**: as many rounds as the longest premise list. -/
theorem rewriteAt_succ_eq (base : BasePremiseEvaluator) (language : LanguageDef.Source) (k : ℕ) (term : Pattern) :
    rewriteAt base language (k + 1) term =
      conversation (fun _ term answers => askOf base language term answers)
        (fun _ term answers => finishOf base language term answers) (rewriteAt base language k) k term
        (roundsOf language) [] := by
  rw [conversation_eq]
  unfold askOf finishOf
  rw [instancesAfter_rounds (rewriteAt base language k) (matchesOf language term)
      (fun r item _ agree => passOf_congr base language r item agree) (roundsOf language),
    proceedFor_passOf base language (rewriteAt base language k) term (roundsOf language)]
  unfold matchesOf
  rw [rewriteAt, ← map_getD_range language.rewrites noRule, List.flatMap_map, List.length_map,
    List.length_range, List.flatMap_assoc, List.map_flatMap]
  congr 1
  funext index
  show applyRuleUsing base language (rewriteAt base language k) (ruleAt language index) term = _
  unfold applyRuleUsing
  rw [List.flatMap_map, List.map_flatMap]
  congr 1
  funext bindings
  dsimp only
  rw [List.take_of_length_le (countAt_le_roundsOf language index), List.map_map]
  rfl

/-! ## Computability -/

theorem matchesOf_computable (language : LanguageDef.Source) : CodeComputable (matchesOf language) := by
  have image : CodeComputable₂ fun (term : Pattern) (index : ℕ) =>
      (matchPatternForRule language (ruleAt language index) term).map fun bindings => (index, bindings) :=
    list_map ((matchAt_computable language).comp (pair snd fst)) (pair (snd.comp fst) snd)
  exact (list_flatMap (list_range (const language.rewrites.length)) image).of_eq fun _ => rfl

theorem instanceQuestions_computable (language : LanguageDef.Source) :
    CodeComputable fun input : ℕ × (ℕ × Bindings) => instanceQuestions language input.1 input.2 :=
  ((atPremise_computable language (evaluate := fun _ premise bindings => contextualQuestions bindings premise)
    fun _ premise => contextualQuestions_computable premise).comp
      (pair (fst.comp snd) (pair fst (snd.comp snd)))).of_eq fun _ => rfl

theorem passOf_computable (base : BasePremiseEvaluator) (language : LanguageDef.Source)
    (hBase : ∀ premise, CodeComputable fun bindings : Bindings => base language bindings premise) :
    CodeComputable fun input : ℕ × Table Pattern × (ℕ × Bindings) =>
      passOf base language input.1 (lookupTable input.2.1) input.2.2 := by
  have evaluated : CodeComputable fun input : ℕ × Table Pattern × (ℕ × Bindings) =>
      premiseStepUsing base language (lookupTable input.2.1) input.2.2.2 (premiseAt language input.2.2.1 input.1) :=
    ((atPremise_computable language (evaluate := fun _ premise (input : Table Pattern × Bindings) =>
      premiseStepUsing base language (lookupTable input.1) input.2 premise)
      fun _ premise => premiseStepUsingTable_computable base language hBase premise).comp
        (pair (fst.comp (snd.comp snd)) (pair fst (pair (fst.comp snd) (snd.comp (snd.comp snd)))))).of_eq
      fun _ => rfl
  have passed : CodeComputable fun input : ℕ × Table Pattern × (ℕ × Bindings) =>
      (premiseStepUsing base language (lookupTable input.2.1) input.2.2.2 (premiseAt language input.2.2.1 input.1)).map
        fun bindings => (input.2.2.1, bindings) :=
    list_map evaluated (pair (fst.comp (snd.comp (snd.comp fst))) snd)
  have stays : CodeComputable fun input : ℕ × Table Pattern × (ℕ × Bindings) => [input.2.2] :=
    list_cons (snd.comp snd) (const [])
  refine (CodeComputable.ite (nat_lt fst ((countAt_computable language).comp (fst.comp (snd.comp snd)))) passed
    stays).of_eq fun input => ?_
  unfold passOf
  by_cases within : input.1 < countAt language input.2.2.1 <;> simp [within]

theorem askOf_computable (base : BasePremiseEvaluator) (language : LanguageDef.Source)
    (hBase : ∀ premise, CodeComputable fun bindings : Bindings => base language bindings premise) :
    CodeComputable fun input : Pattern × List (List (List Pattern)) => askOf base language input.1 input.2 :=
  (nextQuestions_computable (instanceQuestions_computable language) (passOf_computable base language hBase)
    (matchesOf_computable language)).of_eq fun _ => rfl

theorem finishOf_computable (base : BasePremiseEvaluator) (language : LanguageDef.Source)
    (hBase : ∀ premise, CodeComputable fun bindings : Bindings => base language bindings premise) :
    CodeComputable fun input : Pattern × List (List (List Pattern)) => finishOf base language input.1 input.2 :=
  (list_map (instancesAfter_computable (instanceQuestions_computable language) (passOf_computable base language hBase)
    (matchesOf_computable language)) ((reductAt_computable language).comp snd)).of_eq fun _ => rfl

/-- **The rule engine is computable on codes** in the depth and the term, when its base premises are. -/
theorem rewriteAt_computable (base : BasePremiseEvaluator) (language : LanguageDef.Source)
    (hBase : ∀ premise, CodeComputable fun bindings : Bindings => base language bindings premise) :
    CodeComputable₂ (rewriteAt base language) :=
  rounds (base := fun _ => []) (count := fun _ _ => roundsOf language)
    (ask := fun _ term answers => askOf base language term answers)
    (finish := fun _ term answers => finishOf base language term answers)
    (fun _ => rfl) (rewriteAt_succ_eq base language) (const []) (const _)
    ((askOf_computable base language hBase).comp snd) ((finishOf_computable base language hBase).comp snd)

/-- **The executable rule engine with a relation environment computable on codes is computable on codes.** -/
theorem reductsUsing_computable (relEnv : RelationEnv) (relations : CodeComputable₂ relEnv.tuples)
    (language : LanguageDef.Source) : CodeComputable₂ (reductsUsing relEnv language) :=
  rewriteAt_computable (engineBasePremises relEnv) language (basePremise_computable relEnv relations language)

end Mettapedia.OSLF.MeTTaIL.EngineCoded

#print axioms Mettapedia.OSLF.MeTTaIL.EngineCoded.reductsUsing_computable
