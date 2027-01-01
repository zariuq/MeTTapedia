module

public import Mettapedia.GSLT.Compilation.EvaluationPremiseDescent

/-! # A source bound for steps at captured binder depth

A step on a captured part can open the binders of that occurrence. The
part is strictly smaller than the constructor rooted input, and later
premises only extend the match. The bound is stated for the source
relation, independently of any call or matching implementation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.EvaluationScopedPremiseDescent

open Mettapedia.OSLF.MeTTaIL Syntax Match MatchSpec ReferenceStep
open LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (sourceHeight sourceListHeight)
open CaptureBindingSpec (spineOccurrences spineOccurrencesList)

mutual
def tree : Pattern → Bool
  | .fvar _ | .bvar _ => true
  | .apply _ children => trees children
  | .lambda _ body | .multiLambda _ _ body => tree body
  | _ => false

def trees : List Pattern → Bool
  | [] => true
  | first :: rest => tree first && trees rest
end

private theorem singleArgs (patterns : List Pattern)
    (single : ∀ pattern ∈ patterns, ∀ subject, ∃ found : Option Bindings,
      matchPattern pattern subject = found.toList) (subjects : List Pattern) :
    ∃ found : Option Bindings, matchArgs patterns subjects = found.toList := by
  induction patterns generalizing subjects with
  | nil =>
    cases subjects with
    | nil => exact ⟨some [],by rw [matchArgs]; rfl⟩
    | cons => exact ⟨none,by simp [matchArgs]⟩
  | cons pattern rest ih =>
    cases subjects with
    | nil => exact ⟨none,by simp [matchArgs]⟩
    | cons subject remaining =>
      obtain ⟨head,seen⟩ := single pattern List.mem_cons_self subject
      obtain ⟨tail,more⟩ := ih (fun p member => single p (List.mem_cons_of_mem _ member)) remaining
      rw [matchArgs,seen,more]
      cases head with
      | none => exact ⟨none,rfl⟩
      | some head =>
        cases tail with
        | none => exact ⟨none,rfl⟩
        | some tail =>
          refine ⟨mergeBindings head tail,?_⟩
          cases result : mergeBindings head tail <;> simp [result]

/-- Tree patterns, including binders and repeated captures, contribute
at most one match to each ordered proof choice. -/
theorem tree_match_single (pattern : Pattern) :
    ∀ subject, tree pattern = true → ∃ found : Option Bindings,
      matchPattern pattern subject = found.toList := by
  induction pattern using Pattern.inductionOn with
  | hfvar name => intro subject _; exact ⟨some [(name,subject)],by rw [matchPattern]; rfl⟩
  | hbvar index =>
    intro subject _
    cases subject <;> simp only [matchPattern]
    all_goals first | exact ⟨none,rfl⟩ | split <;> first | exact ⟨some [],rfl⟩ | exact ⟨none,rfl⟩
  | happly head patterns ih =>
    intro subject shaped
    have allTree (p : Pattern) (inside : p ∈ patterns) : tree p = true := by
      simp only [tree] at shaped
      induction patterns with
      | nil => simp at inside
      | cons first tail induction_ =>
        simp only [trees,Bool.and_eq_true] at shaped
        rcases List.mem_cons.mp inside with rfl | later
        · exact shaped.1
        · exact induction_ (fun p mem => ih p (List.mem_cons_of_mem _ mem)) shaped.2 later
    cases subject <;> simp only [matchPattern]
    all_goals try exact ⟨none,rfl⟩
    split
    · exact singleArgs patterns (fun p present term => ih p present term (allTree p present)) _
    · exact ⟨none,rfl⟩
  | hlambda _ body ih =>
    intro subject shaped
    cases subject <;> simp only [matchPattern]
    all_goals first | exact ⟨none,rfl⟩ | exact ih _ (by simpa only [tree] using shaped)
  | hmultiLambda _ _ body ih =>
    intro subject shaped
    cases subject <;> simp only [matchPattern]
    all_goals try exact ⟨none,rfl⟩
    split
    · exact ih _ (by simpa only [tree] using shaped)
    · exact ⟨none,rfl⟩
  | hsubst | hcollection => simp [tree]

mutual
/-- The proper parts of a constructor schema together with their
lexical binder depth. Meta-variable leaves have no further parts. -/
def descendants (depth : Nat) : Pattern → List (Nat × Pattern)
  | .apply _ arguments => descendantFields depth arguments
  | .lambda _ body => (depth + 1,body) :: descendants (depth + 1) body
  | .multiLambda count _ body => (depth + count,body) :: descendants (depth + count) body
  | _ => []

def descendantFields (depth : Nat) : List Pattern → List (Nat × Pattern)
  | [] => []
  | first :: rest => (depth,first) :: (descendants depth first ++ descendantFields depth rest)
end

mutual
/-- A selected proper part has smaller syntax height even when the path
crosses a binder. -/
theorem descendants_height (depth : Nat) (pattern : Pattern) {part : Nat × Pattern}
    (selected : part ∈ descendants depth pattern) : sourceHeight part.2 < sourceHeight pattern := by
  cases pattern with
  | apply _ fields =>
    exact Nat.lt_succ_of_le (descendantFields_height depth fields selected)
  | lambda _ body =>
    rcases List.mem_cons.mp selected with rfl | later
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (descendants_height (depth + 1) body later)
  | multiLambda count _ body =>
    rcases List.mem_cons.mp selected with rfl | later
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (descendants_height (depth + count) body later)
  | bvar | fvar | subst | collection => simp [descendants] at selected

theorem descendantFields_height (depth : Nat) (fields : List Pattern) {part : Nat × Pattern}
    (selected : part ∈ descendantFields depth fields) : sourceHeight part.2 ≤ sourceListHeight fields := by
  cases fields with
  | nil => simp [descendantFields] at selected
  | cons first rest =>
    rcases List.mem_cons.mp selected with rfl | later
    · exact Nat.le_max_left ..
    · rcases List.mem_append.mp later with within | trailing
      · exact (descendants_height depth first within).le.trans (Nat.le_max_left ..)
      · exact (descendantFields_height depth rest trailing).trans (Nat.le_max_right ..)
end

private theorem names_before_premises {rule : RewriteRule} {name : String} {depth : Nat}
    (found : captureDepth name 0 rule.left = some depth) : captureDepth name 0 (captureSites rule) = some depth := by
  obtain ⟨rest,head⟩ := captureSitesOf_head rule.left rule.premises
  rw [captureSites,head]
  simp [captureDepth,captureDepthList,found]

private def fixed (rule : RewriteRule) (initial : Bindings) (depth : Nat) (pattern value : Pattern) : Prop :=
  ∀ current, BindingsExtends initial current →
    applyBindingsMoved? (captureSites rule) current depth pattern = some value

private def fixedFields (rule : RewriteRule) (initial : Bindings) (depth : Nat)
    (patterns values : List Pattern) : Prop :=
  ∀ current, BindingsExtends initial current →
    applyBindingsMovedList? (captureSites rule) current depth patterns = some values

mutual
private theorem readMatched {rule : RewriteRule} {pat term : Pattern} {b initial : Bindings}
    (shape : tree pat = true) (matched : MatchRel pat term b) (extends_ : BindingsExtends b initial)
    (path : List Nat) (depth : Nat)
    (aligned : ∀ entry ∈ spineOccurrences (leftCapture rule) .left path depth pat,
      captureDepth entry.occurrence.name 0 rule.left = some entry.depth) :
    (∃ value, sourceHeight value = sourceHeight term ∧ fixed rule initial depth pat value) ∧
      ∀ part ∈ descendants depth pat, ∃ value,
        sourceHeight value < sourceHeight term ∧ fixed rule initial part.1 part.2 value := by
  cases matched with
  | @fvar name term =>
    have same : captureDepth name 0 rule.left = some depth := by
      simpa only [spineOccurrences,List.mem_singleton,forall_eq] using aligned
    refine ⟨⟨term,rfl,?_⟩,by simp [descendants]⟩
    intro current grown
    have binding := grown name term (extends_ name term (by simp))
    simp [applyBindingsMoved?,binding,names_before_premises same,moveBVars,Substitution.liftBVars_zero]
  | bvar => exact ⟨⟨_,rfl,fun _ _ => rfl⟩,by simp [descendants]⟩
  | @apply pats terms b head children _ =>
    obtain ⟨⟨values,height,computed⟩,pieces⟩ := readMatchedFields shape children extends_ path depth 0 aligned
    refine ⟨⟨.apply head values,by simp [sourceHeight,height],?_⟩,?_⟩
    · intro current grown
      simp [applyBindingsMoved?,computed current grown]
    · intro part seen
      obtain ⟨value,small,computed⟩ := pieces part seen
      exact ⟨value,Nat.lt_succ_of_le small,computed⟩
  | @lambda pat term b name other body =>
    obtain ⟨⟨value,height,computed⟩,pieces⟩ := readMatched (by simpa only [tree] using shape)
      body extends_ (path ++ [0]) (depth + 1) (by simpa only [spineOccurrences] using aligned)
    refine ⟨⟨.lambda name value,by simp [sourceHeight,height],?_⟩,?_⟩
    · intro current grown
      simp [applyBindingsMoved?,computed current grown]
    · intro part seen
      rcases List.mem_cons.mp seen with rfl | later
      · exact ⟨value,by simp [sourceHeight,height],computed⟩
      · obtain ⟨result,small,read⟩ := pieces part later
        exact ⟨result,Nat.lt_succ_of_lt small,read⟩
  | @multiLambda pat term b arity names others body =>
    obtain ⟨⟨value,height,computed⟩,pieces⟩ := readMatched (by simpa only [tree] using shape)
      body extends_ (path ++ [0]) (depth + arity) (by simpa only [spineOccurrences] using aligned)
    refine ⟨⟨.multiLambda arity names value,by simp [sourceHeight,height],?_⟩,?_⟩
    · intro current grown
      simp [applyBindingsMoved?,computed current grown]
    · intro part seen
      rcases List.mem_cons.mp seen with rfl | later
      · exact ⟨value,by simp [sourceHeight,height],computed⟩
      · obtain ⟨result,small,read⟩ := pieces part later
        exact ⟨result,Nat.lt_succ_of_lt small,read⟩
  | collection | vector | vectorRest | subst => simp [tree] at shape

private theorem readMatchedFields {rule : RewriteRule} {pats terms : List Pattern} {b initial : Bindings}
    (shape : trees pats = true) (matched : MatchArgsRel pats terms b) (extends_ : BindingsExtends b initial)
    (path : List Nat) (depth index : Nat)
    (aligned : ∀ entry ∈ spineOccurrencesList (leftCapture rule) .left path depth index pats,
      captureDepth entry.occurrence.name 0 rule.left = some entry.depth) :
    (∃ values, sourceListHeight values = sourceListHeight terms ∧ fixedFields rule initial depth pats values) ∧
      ∀ part ∈ descendantFields depth pats, ∃ value,
        sourceHeight value ≤ sourceListHeight terms ∧ fixed rule initial part.1 part.2 value := by
  cases matched with
  | nil => exact ⟨⟨[],rfl,fun _ _ => rfl⟩,by simp [descendantFields]⟩
  | @cons pat term first pats terms rest b head tail merge =>
    simp only [trees,Bool.and_eq_true] at shape
    simp only [spineOccurrencesList,List.mem_append] at aligned
    obtain ⟨⟨value,headHeight,headRead⟩,headParts⟩ := readMatched shape.1 head
      (fun x v read => extends_ x v (mergeBindings_subsumed_left merge read))
      (path ++ [index]) depth (fun entry inside => aligned entry (.inl inside))
    obtain ⟨⟨values,tailHeight,tailRead⟩,tailParts⟩ := readMatchedFields shape.2 tail
      (fun x v read => extends_ x v (mergeBindings_subsumed_right merge read))
      path depth (index + 1) (fun entry inside => aligned entry (.inr inside))
    refine ⟨⟨value :: values,by simp [sourceListHeight,headHeight,tailHeight],?_⟩,?_⟩
    · intro current grown
      simp [applyBindingsMovedList?,headRead current grown,tailRead current grown]
    · intro part seen
      rcases List.mem_cons.mp seen with rfl | rest
      · exact ⟨value,headHeight.le.trans (Nat.le_max_left ..),headRead⟩
      · rcases List.mem_append.mp rest with inside | later
        · obtain ⟨result,small,read⟩ := headParts part inside
          exact ⟨result,small.le.trans (Nat.le_max_left ..),read⟩
        · obtain ⟨result,small,read⟩ := tailParts part later
          exact ⟨result,small.trans (Nat.le_max_right ..),read⟩
end

def atCapture (rule : RewriteRule) (premise : Premise) : Bool :=
  match stepEndpoints premise with
  | some (source, _) => (descendants 0 rule.left).contains (stepDepth (captureSites rule) premise,source)
  | none => false

def ruleAdmitted (rule : RewriteRule) : Bool :=
  rule.premises.isEmpty ||
    (match rule.left with | .apply .. => true | _ => false) &&
      tree rule.left && leftByCapture rule && rule.premises.all (atCapture rule)

def Admitted (language : LanguageDef.Source) : Prop := ∀ rule ∈ language.rewrites, ruleAdmitted rule = true

private theorem atCapture_read {rule : RewriteRule} {premise : Premise} (checked : atCapture rule premise = true) :
    ∃ source target, stepEndpoints premise = some (source,target) ∧
      (stepDepth (captureSites rule) premise,source) ∈ descendants 0 rule.left := by
  unfold atCapture at checked
  split at checked
  next source target endpoints => exact ⟨source,target,endpoints,List.contains_iff_mem.mp checked⟩
  next _ => cases checked

private theorem fixedInput {rule : RewriteRule} {input : Pattern} {initial : Bindings}
    (shape : tree rule.left = true)
    (capture : leftByCapture rule = true) (matched : initial ∈ matchRule rule input)
    {part : Nat × Pattern} (found : part ∈ descendants 0 rule.left) :
    ∃ value, sourceHeight value < sourceHeight input ∧ fixed rule initial part.1 part.2 value := by
  rw [matchRule_eq_matchPattern capture] at matched
  have align : ∀ entry ∈ spineOccurrences (leftCapture rule) .left [] 0 rule.left,
      captureDepth entry.occurrence.name 0 rule.left = some entry.depth := by
    intro entry inside
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp capture entry inside)).1
  exact (readMatched shape (matchPattern_sound matched) (fun _ _ read => read) [] 0 align).2 part found

/-- Every request can be prepared from the initial match. Matching an
earlier premise's reply can constrain later replies, but their inputs
continue to name exactly the same smaller captured parts. -/
theorem captured_request {rule : RewriteRule} {input : Pattern} {initial : Bindings}
    {premise : Premise} (admitted : ruleAdmitted rule = true) (present : premise ∈ rule.premises)
    (matched : initial ∈ matchRule rule input) :
    ∃ source target value,
      stepEndpoints premise = some (source,target) ∧ sourceHeight value < sourceHeight input ∧
      ∀ current, BindingsExtends initial current →
        applyBindingsMoved? (captureSites rule) current (stepDepth (captureSites rule) premise) source =
          some value := by
  cases rules : rule.premises with
  | nil => simp [rules] at present
  | cons first rest =>
    simp only [ruleAdmitted,rules,List.isEmpty_cons,Bool.false_or,Bool.and_eq_true] at admitted
    obtain ⟨⟨⟨_,shape⟩,capture⟩,each⟩ := admitted
    have member : premise ∈ first :: rest := by simpa only [rules] using present
    obtain ⟨source,target,endpoints,found⟩ := atCapture_read (List.all_eq_true.mp each premise member)
    obtain ⟨value,strict,agrees⟩ := fixedInput shape capture matched found
    exact ⟨source,target,value,endpoints,strict,agrees⟩

private theorem premiseBound {environment : Engine.RelationEnv} {language : LanguageDef.Source}
    {rule : RewriteRule} {input : Pattern} {initial : Bindings}
    (shape : tree rule.left = true)
    (capture : leftByCapture rule = true) (matched : initial ∈ matchRule rule input)
    (children : ∀ {source witness target}, sourceHeight source < sourceHeight input →
      Fixed.StepValid environment language source witness target → witness.depth ≤ sourceHeight source)
    {remaining : List Premise} (admitted : ∀ p ∈ remaining, atCapture rule p = true)
    {current final : Bindings} {witnesses : List Witness}
    (grows : BindingsExtends initial current)
    (valid : Fixed.PremisesValid environment language (captureSites rule) current remaining witnesses final) :
    ∀ w ∈ witnesses, w.depth < sourceHeight input := by
  induction remaining generalizing current final witnesses with
  | nil => cases valid; simp
  | cons premise rest ih =>
    obtain ⟨source,target,endpoints,found⟩ := atCapture_read (admitted premise List.mem_cons_self)
    cases valid with
    | cons first tail =>
      cases first with
      | base test _ => cases premise <;> simp [isBase,stepEndpoints] at test endpoints
      | @step _ _ _ _ _ source actual instantiated candidate proof described moved call read merge =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (described.symm.trans endpoints))
        obtain ⟨value,strict,agrees⟩ := fixedInput shape capture matched found
        have inputRead := Option.some.inj (moved.symm.trans (agrees current grows))
        subst instantiated
        intro event member
        rcases List.mem_cons.mp member with rfl | laterIn
        · exact (children strict call).trans_lt strict
        · exact ih (fun p inside => admitted p (List.mem_cons_of_mem _ inside))
            (fun x v old => mergeBindings_subsumed_left merge (grows x v old)) tail event laterIn
      | forAll => simp [stepEndpoints] at endpoints

theorem witness_bound {language : LanguageDef.Source} {environment : Engine.RelationEnv}
    (admitted : Admitted language) {source target : Pattern} {witness : Witness}
    (valid : Fixed.StepValid environment language source witness target) : witness.depth ≤ sourceHeight source := by
  induction bound : sourceHeight source using Nat.strong_induction_on generalizing source target witness with
  | ind height ih =>
    cases valid with
    | @rule _ _ ordinal rule initial final witnesses selected matched premises reduced =>
      have good := admitted rule (List.mem_of_getElem? selected)
      cases empty : rule.premises with
      | nil =>
        rw [empty] at premises
        cases premises
        cases source <;> simp [Witness.depth,Witness.depthList,sourceHeight] at bound ⊢ <;> omega
      | cons first rest =>
        simp only [ruleAdmitted,empty,List.isEmpty_cons,Bool.false_or,Bool.and_eq_true] at good
        obtain ⟨⟨⟨_,shape⟩,capture⟩,each⟩ := good
        rw [empty] at premises
        have strict := premiseBound shape capture matched
          (fun smaller step => ih _ (by simpa [bound] using smaller) step rfl)
          (List.all_eq_true.mp each) (fun _ _ read => read) premises
        have limits : Witness.depthList witnesses ≤ sourceHeight source - 1 :=
          Witness.depthList_le_iff.mpr (fun w h => by have smaller := strict w h; omega)
        have positive : 0 < sourceHeight source := by cases source <;> simp [sourceHeight]
        simp only [Witness.depth]
        omega

theorem roots_exact {language : LanguageDef.Source} {environment : Engine.RelationEnv} (admitted : Admitted language)
    (source target : Pattern) (witness : Witness) :
    (witness,target) ∈ stepsAt environment language (sourceHeight source) source ↔
      Fixed.StepValid environment language source witness target :=
  ⟨stepValid_of_mem_stepsAt environment language,
    fun valid => mem_stepsAt_of_stepValid environment language valid (witness_bound admitted valid)⟩

private theorem premises_environment (language : LanguageDef.Source) (first second : Engine.RelationEnv)
    (call : Pattern → EvaluationPremiseMachine.Answers) (sites : Pattern) (initial : Bindings)
    (premises : List Premise) (pureSteps : ∀ p ∈ premises, (stepEndpoints p).isSome) :
    premisesAtUsing first language call sites initial premises =
      premisesAtUsing second language call sites initial premises := by
  induction premises generalizing initial with
  | nil => rfl
  | cons p rest ih =>
    have pure := pureSteps p List.mem_cons_self
    have tail (b : Bindings) := ih b (fun a h => pureSteps a (List.mem_cons_of_mem _ h))
    cases p <;> simp [stepEndpoints] at pure <;> simp [premisesAtUsing,premiseAtUsing,isBase,tail]

theorem steps_environment {language : LanguageDef.Source} (admitted : Admitted language)
    (first second : Engine.RelationEnv) (fuel : Nat) (source : Pattern) :
    stepsAt first language fuel source = stepsAt second language fuel source := by
  induction fuel generalizing source with
  | zero => rfl
  | succ fuel ih =>
    simp only [stepsAt,funext ih]
    apply List.flatMap_congr
    intro index _
    cases found : language.rewrites[index]? with
    | none => rfl
    | some rule =>
      apply List.flatMap_congr
      intro initial _
      rw [premises_environment]
      intro premise member
      have checked := admitted rule (List.mem_of_getElem? found)
      have nonempty : rule.premises.isEmpty = false := by
        cases read : rule.premises with
        | nil => simp [read] at member
        | cons => rfl
      simp only [ruleAdmitted,nonempty,Bool.false_or,Bool.and_eq_true] at checked
      obtain ⟨name,target,reads,_⟩ := atCapture_read (List.all_eq_true.mp checked.2 premise member)
      simp [reads]

theorem step_environment {language : LanguageDef.Source} {environment : Engine.RelationEnv}
    (admitted : Admitted language) (source : Pattern) (witness : Witness) (target : Pattern) :
    Fixed.StepValid .empty language source witness target ↔ Fixed.StepValid environment language source witness target := by
  rw [← roots_exact admitted,← roots_exact admitted,steps_environment admitted .empty environment]

end Mettapedia.GSLT.Compilation.EvaluationScopedPremiseDescent
