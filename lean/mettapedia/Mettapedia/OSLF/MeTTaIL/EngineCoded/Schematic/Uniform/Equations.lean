module

public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.Checker
public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.Decoding
public import Mettapedia.OSLF.MeTTaIL.ConditionalEquations

/-!
# The tests an equation instance consults, on codes

An instance of an authored equation in the public reading (`ReferenceStep.EquationClosure.Instance`) first decides
how the oriented equation reads its sides: by the capture convention when it declares nothing or only binder-free,
nullary sides (`readsRaw`), through a local assignment when a declared application reads a value supplied elsewhere
(`needsAssignment`), and otherwise by inverting its declared occurrences. These tests read only the equation. Here the
equation is an input, coded by its fields, and each test is computable on codes: the orientation
(`orientedRule_computable`), the raw reading (`readsRaw_computable`), the admission of a declaration
(`admittedFor_computable`, `admittedCalls_computable`) and the choice of an assignment (`needsAssignment_computable`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform

open Mettapedia.Computability
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match (Bindings binderFree binderFreeList)
open Mettapedia.OSLF.MeTTaIL.PatternCode
open Mettapedia.OSLF.MeTTaIL.PatternCode.CodeComputable'
open Mettapedia.OSLF.MeTTaIL.RuleBinding (occurrenceDepthAt? siteBinderDepth? occurrenceDepthAtSite? sitePattern?
  quantifiedBody? occurrenceDeclared dependencies? admittedFor earlier available explicitPart admittedCalls supplied)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (Orientation orientedRule exchangeSite exchangeOccurrence
  exchangeBindings)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (readsRaw nullary)
open Mettapedia.OSLF.MeTTaIL.EngineCoded (stringBEq parts_computable)
open CodeComputable

variable {α : Type} [Coded α]

/-! ## Equations and orientations

An equation is coded by its fields (`Uniform.Codes`). -/

/-- The code of an orientation. -/
def orientationCode : Orientation → ℕ
  | .forward => 0
  | .reverse => 1

instance : Coded Orientation := ⟨orientationCode⟩

theorem equation_fields : CodeComputable fun e : Equation =>
    (e.name, e.typeContext, e.premises, e.left, e.right, e.bindings) := ⟨fun n => n, Computable.id, fun _ => rfl⟩

theorem equation_typeContext : CodeComputable fun e : Equation => e.typeContext :=
  (fst.comp snd).comp equation_fields
theorem equation_premises : CodeComputable fun e : Equation => e.premises :=
  (fst.comp (snd.comp snd)).comp equation_fields
theorem equation_left : CodeComputable fun e : Equation => e.left :=
  (fst.comp (snd.comp (snd.comp snd))).comp equation_fields
theorem equation_right : CodeComputable fun e : Equation => e.right :=
  (fst.comp (snd.comp (snd.comp (snd.comp snd)))).comp equation_fields
theorem equation_bindings : CodeComputable fun e : Equation => e.bindings :=
  (snd.comp (snd.comp (snd.comp (snd.comp snd)))).comp equation_fields

theorem code_computable {β : Type} [Coded β] : CodeComputable fun b : β => code b :=
  ⟨fun n => n, Computable.id, fun _ => rfl⟩

/-- The orientation a number names: zero is forward. -/
def orientationOf (n : ℕ) : Orientation := if n = 0 then .forward else .reverse

theorem orientationOf_code (orientation : Orientation) : orientationOf (code orientation) = orientation := by
  cases orientation <;> rfl

theorem orientation_injective : Function.Injective (code : Orientation → ℕ) :=
  Function.LeftInverse.injective orientationOf_code

theorem orientationOf_computable : CodeComputable orientationOf :=
  (CodeComputable.ite (nat_eq CodeComputable.id (const 0)) (const Orientation.forward)
    (const Orientation.reverse)).of_eq fun n => by
    unfold orientationOf
    by_cases zero : n = 0 <;> simp [zero]

/-- Orientations are read back from their codes. -/
def Decode.orientation : Decoder Orientation := ⟨orientationOf, orientationOf_code, orientationOf_computable⟩

theorem rule_mk : CodeComputable fun x : String × List (String × TypeExpr) × List Premise × Pattern × Pattern ×
    Option RuleBindingSpec => (⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩ : RewriteRule) :=
  ⟨fun n => n, Computable.id, fun _ => rfl⟩

theorem exchangeSite_computable : CodeComputable exchangeSite :=
  (site_cases (site := fun site : RulePatternSite => site) (onLeft := fun _ => RulePatternSite.right)
    (onRight := fun _ => RulePatternSite.left)
    (onPremise := fun _ index quantifiers argument => RulePatternSite.premise index quantifiers argument)
    CodeComputable.id (const _) (const _) (premiseSite_computable.comp snd)).of_eq fun site => by
    cases site <;> rfl

theorem exchangeOccurrence_computable : CodeComputable exchangeOccurrence :=
  (occurrence_mk.comp (pair occurrence_name (pair (exchangeSite_computable.comp occurrence_site)
    (pair occurrence_path occurrence_arguments)))).of_eq fun _ => rfl

theorem exchangeBindings_computable : CodeComputable exchangeBindings :=
  (spec_mk.comp (pair spec_dependencies (list_map spec_occurrences
    (exchangeOccurrence_computable.comp snd)))).of_eq fun _ => rfl

/-- **An equation read in an orientation is a rule computable on codes** in the equation and the orientation. -/
theorem orientedRule_computable : CodeComputable₂ orientedRule := by
  have same : CodeComputable fun e : Equation => orientedRule e .forward := ⟨fun n => n, Computable.id, fun _ => rfl⟩
  have forward : CodeComputable fun x : Equation × Orientation => orientedRule x.1 .forward := same.comp fst
  have reverse : CodeComputable fun x : Equation × Orientation => orientedRule x.1 .reverse :=
    (rule_mk.comp (pair ((fst.comp equation_fields).comp fst) (pair (equation_typeContext.comp fst)
      (pair (equation_premises.comp fst) (pair (equation_right.comp fst) (pair (equation_left.comp fst)
        (option_map (equation_bindings.comp fst) (exchangeBindings_computable.comp snd)))))))).of_eq fun _ => rfl
  refine (CodeComputable.ite (nat_eq (code_computable.comp snd) (const 0)) forward reverse).of_eq fun x => ?_
  rcases x with ⟨e, orientation⟩
  cases orientation <;> rfl

/-! ## Binder-free sides and nullary declarations -/

/-- Whether a node binds nothing itself, and its parts are binder free. -/
def binderFreeCombine (pattern : Pattern) (values : List Bool) : Bool :=
  @Pattern.casesOn (fun _ => Bool) pattern (fun _ => true) (fun _ => true) (fun _ _ => true) (fun _ _ => false)
    (fun _ _ _ => false) (fun _ _ => false) (fun _ _ _ => true) && values.all fun value => value

theorem binderFreeList_eq : ∀ patterns : List Pattern, binderFreeList patterns = patterns.all binderFree
  | [] => rfl
  | pattern :: patterns => by simp only [binderFreeList, binderFreeList_eq patterns, List.all_cons]

theorem binderFree_node (pattern : Pattern) :
    binderFree pattern = binderFreeCombine pattern ((parts pattern).map binderFree) := by
  cases pattern <;> simp [binderFree, binderFreeCombine, parts, binderFreeList_eq, List.all_map, Function.comp_def]

/-- **Whether a pattern is binder free is computable on codes.** -/
theorem binderFree_computable : CodeComputable binderFree := by
  have combine : CodeComputable fun input : ℕ × Pattern × List Bool => binderFreeCombine input.2.1 input.2.2 :=
    CodeComputable.and (casesOn (pattern := fun input : ℕ × Pattern × List Bool => input.2.1)
      (onBVar := fun _ _ => true) (onFVar := fun _ _ => true) (onApply := fun _ _ _ => true)
      (onLambda := fun _ _ _ => false) (onMultiLambda := fun _ _ _ _ => false) (onSubst := fun _ _ _ => false)
      (onCollection := fun _ _ _ _ => true) (fst.comp snd) (const true) (const true) (const true) (const false)
      (const false) (const false) (const true)) (list_all (snd.comp snd) snd)
  exact ((structural (value := fun (_ : ℕ) (pattern : Pattern) => binderFree pattern)
    (calls := fun _ pattern => (parts pattern).map fun part => (0, part))
    (combine := fun _ pattern values => binderFreeCombine pattern values)
    (fun _ pattern => by simpa only [List.map_map, Function.comp_def] using binderFree_node pattern)
    (fun _ pattern call member => by
      obtain ⟨part, inside, rfl⟩ := List.mem_map.mp member
      exact patternCode_lt_of_mem_parts inside)
    (list_map (parts_computable.comp snd) (pair (const 0) snd)) combine).comp
    (pair (const 0) CodeComputable.id)).of_eq fun _ => rfl

/-- **Whether an equation's declaration is nullary is computable on codes.** -/
theorem nullary_computable : CodeComputable nullary :=
  (option_casesOn (onNone := fun _ => true)
    (onSome := fun (_ : Equation) (b : RuleBindingSpec) =>
      b.dependencies.all (fun d => d.2.isEmpty) && b.occurrences.all fun o => o.arguments.isEmpty)
    equation_bindings (const true)
    (CodeComputable.and (list_all (spec_dependencies.comp snd) (isEmpty_computable'.comp (snd.comp snd)))
      (list_all (spec_occurrences.comp snd) (isEmpty_computable'.comp (occurrence_arguments.comp snd))))).of_eq
    fun e => by unfold nullary; cases e.bindings <;> rfl

/-- **Whether an equation reads its sides raw is computable on codes.** -/
theorem readsRaw_computable : CodeComputable readsRaw :=
  (CodeComputable.or ((option_isSome equation_bindings).not.of_eq fun e => by cases e.bindings <;> rfl)
    (CodeComputable.and (CodeComputable.and (binderFree_computable.comp equation_left)
      (binderFree_computable.comp equation_right)) nullary_computable)).of_eq fun _ => rfl

/-! ## Ground arguments -/

mutual
theorem isGroundAt_eq : ∀ (depth : ℕ) (pattern : Pattern),
    pattern.isGroundAt depth = (pattern.isWellScopedAt depth && pattern.freeFvarNames.isEmpty)
  | depth, .bvar index => by simp [Pattern.isGroundAt, Pattern.isWellScopedAt, Pattern.freeFvarNames]
  | depth, .fvar name => by simp [Pattern.isGroundAt, Pattern.isWellScopedAt, Pattern.freeFvarNames]
  | depth, .apply label arguments => by
      simp only [Pattern.isGroundAt, Pattern.isWellScopedAt, Pattern.freeFvarNames]
      exact isGroundListAt_eq depth arguments
  | depth, .lambda binder body => by
      simp only [Pattern.isGroundAt, Pattern.isWellScopedAt, Pattern.freeFvarNames]
      exact isGroundAt_eq (depth + 1) body
  | depth, .multiLambda arity binders body => by
      simp only [Pattern.isGroundAt, Pattern.isWellScopedAt, Pattern.freeFvarNames]
      exact isGroundAt_eq (depth + arity) body
  | depth, .subst body replacement => by
      simp only [Pattern.isGroundAt, Pattern.isWellScopedAt, Pattern.freeFvarNames,
        isGroundAt_eq (depth + 1) body, isGroundAt_eq depth replacement, List.isEmpty_append]
      cases body.isWellScopedAt (depth + 1) <;> cases replacement.isWellScopedAt depth <;>
        cases body.freeFvarNames.isEmpty <;> cases replacement.freeFvarNames.isEmpty <;> rfl
  | depth, .collection kind elements rest => by
      simp only [Pattern.isGroundAt, Pattern.isWellScopedAt, Pattern.freeFvarNames, isGroundListAt_eq depth elements,
        List.isEmpty_append]
      cases rest <;> simp

theorem isGroundListAt_eq : ∀ (depth : ℕ) (patterns : List Pattern),
    Pattern.isGroundListAt depth patterns =
      (Pattern.isWellScopedListAt depth patterns && (Pattern.freeFvarNamesList patterns).isEmpty)
  | _, [] => rfl
  | depth, pattern :: patterns => by
      simp only [Pattern.isGroundListAt, Pattern.isWellScopedListAt, Pattern.freeFvarNamesList,
        isGroundAt_eq depth pattern, isGroundListAt_eq depth patterns, List.isEmpty_append]
      cases pattern.isWellScopedAt depth <;> cases Pattern.isWellScopedListAt depth patterns <;>
        cases pattern.freeFvarNames.isEmpty <;> cases (Pattern.freeFvarNamesList patterns).isEmpty <;> rfl
end

/-- **Whether a pattern is ground at a depth is computable on codes.** -/
theorem isGroundAt_computable : CodeComputable₂ fun (depth : ℕ) (pattern : Pattern) => pattern.isGroundAt depth :=
  (CodeComputable.and (EngineCoded.isWellScopedAt_computable)
    (isEmpty_computable'.comp (freeFvarNames_computable.comp snd))).of_eq fun x => (isGroundAt_eq x.1 x.2).symm

/-! ## The depth of an occurrence -/

/-- The calls of counting the binders down a child address: every part, with the rest of the address and the binders
above it. -/
def depthCalls (x : List ℕ × ℕ) (pattern : Pattern) : List ((List ℕ × ℕ) × Pattern) :=
  @Pattern.casesOn (fun _ => List ((List ℕ × ℕ) × Pattern)) pattern (fun _ => []) (fun _ => [])
    (fun _ arguments => arguments.map fun argument => ((x.1.tail, x.2), argument))
    (fun _ body => [((x.1.tail, x.2 + 1), body)]) (fun arity _ body => [((x.1.tail, x.2 + arity), body)])
    (fun body replacement => [((x.1.tail, x.2 + 1), body), ((x.1.tail, x.2), replacement)])
    (fun _ elements _ => elements.map fun element => ((x.1.tail, x.2), element))

/-- The depth at a child address, from the depths at the rest of the address in the parts. -/
def depthCombine (x : List ℕ × ℕ) (pattern : Pattern) (values : List (Option ℕ)) : Option ℕ :=
  if x.1.length = 0 then @Pattern.casesOn (fun _ => Option ℕ) pattern (fun _ => none) (fun _ => some x.2)
    (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
  else @Pattern.casesOn (fun _ => Option ℕ) pattern (fun _ => none) (fun _ => none)
    (fun _ _ => values.getD (x.1.headD 0) none) (fun _ _ => values.getD (x.1.headD 0) none)
    (fun _ _ _ => values.getD (x.1.headD 0) none) (fun _ _ => values.getD (x.1.headD 0) none)
    (fun _ elements rest => if x.1.headD 0 < elements.length then values.getD (x.1.headD 0) none
      else if (x.1.headD 0 == elements.length && x.1.tail.isEmpty && rest.isSome) = true then some x.2 else none)

theorem depth_node (x : List ℕ × ℕ) (pattern : Pattern) :
    occurrenceDepthAt? pattern x.1 x.2 = depthCombine x pattern ((depthCalls x pattern).map fun call =>
      occurrenceDepthAt? call.2 call.1.1 call.1.2) := by
  rcases x with ⟨path, depth⟩
  cases path with
  | nil => cases pattern <;> simp [occurrenceDepthAt?, depthCombine]
  | cons index rest =>
      cases pattern with
      | bvar => simp [occurrenceDepthAt?, depthCombine]
      | fvar => simp [occurrenceDepthAt?, depthCombine]
      | apply label arguments =>
          simp only [depthCombine, depthCalls, List.length_cons, Nat.add_one_ne_zero, ↓reduceIte,
            List.headD_cons, List.tail_cons, List.map_map, Function.comp_def]
          rw [getD_map_none (fun part => occurrenceDepthAt? part rest depth)]
          rfl
      | lambda binder body =>
          cases index <;> simp [occurrenceDepthAt?, depthCombine, depthCalls]
      | multiLambda arity binders body =>
          cases index <;> simp [occurrenceDepthAt?, depthCombine, depthCalls]
      | subst body replacement =>
          rcases index with _ | _ | index <;> simp [occurrenceDepthAt?, depthCombine, depthCalls]
      | collection kind elements restName =>
          simp only [depthCombine, depthCalls, List.length_cons, Nat.add_one_ne_zero, ↓reduceIte,
            List.headD_cons, List.tail_cons, List.map_map, Function.comp_def]
          rw [getD_map_none (fun part => occurrenceDepthAt? part rest depth)]
          simp only [occurrenceDepthAt?]
          by_cases inside : index < elements.length
          · simp only [inside, ↓reduceIte]
          · simp only [inside, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff]

theorem depthCalls_parts (x : List ℕ × ℕ) (pattern : Pattern) :
    ∀ call ∈ depthCalls x pattern, call.2 ∈ parts pattern := by
  intro call member
  cases pattern with
  | bvar => simp [depthCalls] at member
  | fvar => simp [depthCalls] at member
  | apply label arguments =>
      obtain ⟨argument, inside, rfl⟩ := List.mem_map.mp member
      exact inside
  | lambda => simp only [depthCalls, List.mem_singleton] at member; subst member; simp [parts]
  | multiLambda => simp only [depthCalls, List.mem_singleton] at member; subst member; simp [parts]
  | subst =>
      simp only [depthCalls, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> simp [parts]
  | collection kind elements rest =>
      obtain ⟨element, inside, rfl⟩ := List.mem_map.mp member
      exact inside

theorem depthCalls_computable : CodeComputable₂ depthCalls := by
  have tail : CodeComputable fun y : (List ℕ × ℕ) × Pattern => y.1.1.tail := list_tail (fst.comp fst)
  have depth : CodeComputable fun y : (List ℕ × ℕ) × Pattern => y.1.2 := snd.comp fst
  exact (casesOn (pattern := fun y : (List ℕ × ℕ) × Pattern => y.2)
    (onBVar := fun _ _ => ([] : List ((List ℕ × ℕ) × Pattern))) (onFVar := fun _ _ => [])
    (onApply := fun y _ arguments => arguments.map fun argument => ((y.1.1.tail, y.1.2), argument))
    (onLambda := fun y _ body => [((y.1.1.tail, y.1.2 + 1), body)])
    (onMultiLambda := fun y arity _ body => [((y.1.1.tail, y.1.2 + arity), body)])
    (onSubst := fun y body replacement => [((y.1.1.tail, y.1.2 + 1), body), ((y.1.1.tail, y.1.2), replacement)])
    (onCollection := fun y _ elements _ => elements.map fun element => ((y.1.1.tail, y.1.2), element))
    snd (const []) (const [])
    (list_map (snd.comp snd) (pair (pair (tail.comp (fst.comp fst)) (depth.comp (fst.comp fst))) snd))
    (list_cons (pair (pair (tail.comp fst) (nat_add (depth.comp fst) (const 1))) (snd.comp snd)) (const []))
    (list_cons (pair (pair (tail.comp fst) (nat_add (depth.comp fst) (fst.comp snd))) (snd.comp (snd.comp snd)))
      (const []))
    (list_cons (pair (pair (tail.comp fst) (nat_add (depth.comp fst) (const 1))) (fst.comp snd))
      (list_cons (pair (pair (tail.comp fst) (depth.comp fst)) (snd.comp snd)) (const [])))
    (list_map (fst.comp (snd.comp snd))
      (pair (pair (tail.comp (fst.comp fst)) (depth.comp (fst.comp fst))) snd))).of_eq fun y => by
    rcases y with ⟨x, pattern⟩
    cases pattern <;> rfl

theorem depthCombine_computable :
    CodeComputable fun x : (List ℕ × ℕ) × Pattern × List (Option ℕ) => depthCombine x.1 x.2.1 x.2.2 := by
  have head : CodeComputable fun x : (List ℕ × ℕ) × Pattern × List (Option ℕ) => x.1.1.headD 0 :=
    (list_headI (fst.comp fst)).of_eq fun x => by cases x.1.1 <;> rfl
  have chosen : CodeComputable fun x : (List ℕ × ℕ) × Pattern × List (Option ℕ) =>
      x.2.2.getD (x.1.1.headD 0) none := list_getD none (snd.comp snd) head
  have restSome : CodeComputable fun y : ((List ℕ × ℕ) × Pattern × List (Option ℕ)) × CollType × List Pattern ×
      Option String => y.2.2.2.isSome :=
    (EngineCoded.optionString_casesOn (onNone := fun _ => false) (onSome := fun _ _ => true)
      (snd.comp (snd.comp snd)) (const false) (const true)).of_eq fun y => by
      rcases y with ⟨_, _, _, rest⟩
      cases rest <;> rfl
  have collectionCase : CodeComputable fun y : ((List ℕ × ℕ) × Pattern × List (Option ℕ)) × CollType ×
      List Pattern × Option String =>
      if y.1.1.1.headD 0 < y.2.2.1.length then y.1.2.2.getD (y.1.1.1.headD 0) none
      else if (y.1.1.1.headD 0 == y.2.2.1.length && y.1.1.1.tail.isEmpty && y.2.2.2.isSome) = true then
        some y.1.1.2 else none :=
    (CodeComputable.ite (nat_lt (head.comp fst) (list_length (fst.comp (snd.comp snd)))) (chosen.comp fst)
      (CodeComputable.ite (CodeComputable.and (CodeComputable.and (EngineCoded.natBEq.comp (pair (head.comp fst)
          (list_length (fst.comp (snd.comp snd))))) (isEmpty_computable'.comp (list_tail (fst.comp (fst.comp fst)))))
          restSome)
        (option_some (snd.comp (fst.comp fst))) (const none))).of_eq fun y => by
      by_cases inside : y.1.1.1.headD 0 < y.2.2.1.length <;>
        simp only [inside, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]
  exact (CodeComputable.ite (nat_eq (list_length (fst.comp fst)) (const 0))
    (casesOn (pattern := fun x : (List ℕ × ℕ) × Pattern × List (Option ℕ) => x.2.1)
      (onBVar := fun _ _ => (none : Option ℕ)) (onFVar := fun x _ => some x.1.2)
      (onApply := fun _ _ _ => none) (onLambda := fun _ _ _ => none) (onMultiLambda := fun _ _ _ _ => none)
      (onSubst := fun _ _ _ => none) (onCollection := fun _ _ _ _ => none)
      (fst.comp snd) (const none) (option_some (snd.comp (fst.comp fst))) (const none) (const none) (const none)
      (const none) (const none))
    (casesOn (pattern := fun x : (List ℕ × ℕ) × Pattern × List (Option ℕ) => x.2.1)
      (onBVar := fun _ _ => (none : Option ℕ)) (onFVar := fun _ _ => none)
      (onApply := fun x _ _ => x.2.2.getD (x.1.1.headD 0) none)
      (onLambda := fun x _ _ => x.2.2.getD (x.1.1.headD 0) none)
      (onMultiLambda := fun x _ _ _ => x.2.2.getD (x.1.1.headD 0) none)
      (onSubst := fun x _ _ => x.2.2.getD (x.1.1.headD 0) none)
      (onCollection := fun x _ elements rest => if x.1.1.headD 0 < elements.length then
          x.2.2.getD (x.1.1.headD 0) none
        else if (x.1.1.headD 0 == elements.length && x.1.1.tail.isEmpty && rest.isSome) = true then some x.1.2
        else none)
      (fst.comp snd) (const none) (const none) (chosen.comp fst) (chosen.comp fst) (chosen.comp fst)
      (chosen.comp fst) collectionCase)).of_eq fun x => by
    unfold depthCombine
    by_cases empty : x.1.1.length = 0 <;> simp only [empty, decide_true, decide_false, ↓reduceIte]
    rfl

/-- **The binders above an occurrence are computable on codes** in the pattern, the address and the depth. -/
theorem occurrenceDepthAt_computable :
    CodeComputable fun x : Pattern × List ℕ × ℕ => occurrenceDepthAt? x.1 x.2.1 x.2.2 :=
  ((structural (value := fun (x : List ℕ × ℕ) pattern => occurrenceDepthAt? pattern x.1 x.2) (calls := depthCalls)
    (combine := depthCombine) depth_node
    (fun x pattern call member => patternCode_lt_of_mem_parts (depthCalls_parts x pattern call member))
    depthCalls_computable depthCombine_computable).comp (pair (snd) fst)).of_eq fun _ => rfl

/-- The binders a premise supplies to the endpoint at an argument position. -/
def premiseDepth (argument : ℕ) (premise : Premise) : Option ℕ :=
  casePremise (fun _ => if argument == 0 then some 0 else none) (fun _ _ => if argument < 2 then some 0 else none)
    (fun step => if argument < 2 then some step.binders.length else none)
    (fun _ arguments => if argument < arguments.length then some 0 else none) (fun _ _ _ => none) premise

theorem premiseDepth_computable : CodeComputable₂ premiseDepth := by
  have isZero : CodeComputable fun x : ℕ × Premise => x.1 == 0 := EngineCoded.natBEq.comp (pair fst (const 0))
  have belowTwo : CodeComputable fun x : ℕ × Premise => decide (x.1 < 2) := nat_lt fst (const 2)
  exact premise_cases (premise := fun x : ℕ × Premise => x.2) snd
    (CodeComputable.ite (isZero.comp fst) (const (some 0)) option_none)
    ((CodeComputable.ite (belowTwo.comp fst) (const (some 0)) option_none).of_eq fun _ => by
      simp only [decide_eq_true_eq])
    ((CodeComputable.ite (belowTwo.comp fst)
      (option_some (list_length (fst.comp (scoped_fields.comp snd)))) option_none).of_eq fun _ => by
      simp only [decide_eq_true_eq])
    ((CodeComputable.ite (nat_lt (fst.comp fst) (list_length (snd.comp snd))) (const (some 0)) option_none).of_eq
      fun _ => by simp only [decide_eq_true_eq])
    (const none)

/-- **The binders a site supplies are computable on codes** in the rule and the site. -/
theorem siteBinderDepth_computable : CodeComputable₂ siteBinderDepth? := by
  have premiseCase : CodeComputable fun x : (RewriteRule × RulePatternSite) × ℕ × ℕ × ℕ =>
      (x.1.1.premises[x.2.1]?).bind fun premise => (quantifiedBody? x.2.2.1 premise).bind fun body =>
        premiseDepth x.2.2.2 body :=
    bindOf (fun (x : (RewriteRule × RulePatternSite) × ℕ × ℕ × ℕ) (premise : Premise) =>
        (quantifiedBody? x.2.2.1 premise).bind fun body => premiseDepth x.2.2.2 body)
      (getElem?_computable (rule_premises.comp (fst.comp fst)) (fst.comp snd))
      (bindOf (fun (y : ((RewriteRule × RulePatternSite) × ℕ × ℕ × ℕ) × Premise) (body : Premise) =>
          premiseDepth y.1.2.2.2 body)
        (quantifiedBody_computable.comp (pair (fst.comp (snd.comp (snd.comp fst))) snd))
        (premiseDepth_computable.comp (pair (snd.comp (snd.comp (snd.comp (fst.comp fst)))) snd)))
  refine (site_cases (site := fun x : RewriteRule × RulePatternSite => x.2)
    (onLeft := fun _ => some 0) (onRight := fun _ => some 0)
    (onPremise := fun x index quantifiers argument => (x.1.premises[index]?).bind fun premise =>
      (quantifiedBody? quantifiers premise).bind fun body => premiseDepth argument body)
    snd (const _) (const _) premiseCase).of_eq fun x => ?_
  rcases x with ⟨rule, site⟩
  cases site with
  | left => rfl
  | right => rfl
  | premise index quantifiers argument =>
      simp only [caseSite, siteBinderDepth?, Option.bind_eq_bind]
      cases rule.premises[index]? with
      | none => rfl
      | some premise =>
          simp only [Option.bind_some]
          cases quantifiedBody? quantifiers premise with
          | none => rfl
          | some body => cases body <;> rfl

/-- **The depth of an occurrence at a site is computable on codes** in the rule, the site and the address. -/
theorem occurrenceDepthAtSite_computable :
    CodeComputable fun x : RewriteRule × RulePatternSite × List ℕ => occurrenceDepthAtSite? x.1 x.2.1 x.2.2 :=
  (bindOf (fun (x : RewriteRule × RulePatternSite × List ℕ) (pattern : Pattern) =>
      (siteBinderDepth? x.1 x.2.1).bind fun localDepth => occurrenceDepthAt? pattern x.2.2 localDepth)
    (sitePattern_computable.comp (pair fst (fst.comp snd)))
    (bindOf (fun (y : (RewriteRule × RulePatternSite × List ℕ) × Pattern) (localDepth : ℕ) =>
        occurrenceDepthAt? y.2 y.1.2.2 localDepth)
      (siteBinderDepth_computable.comp (pair (fst.comp fst) (fst.comp (snd.comp fst))))
      (occurrenceDepthAt_computable.comp (pair (snd.comp fst) (pair (snd.comp (snd.comp (fst.comp fst))) snd))))).of_eq
    fun _ => rfl

/-! ## Admission of a declaration -/

/-- Whether a list has no repetition is computable on codes when its members are coded injectively. -/
theorem nodup_of_injective {β : Type} [Coded β] [DecidableEq β] (injective : Function.Injective (code : β → ℕ))
    {members : α → List β} (hMembers : CodeComputable members) :
    CodeComputable fun a => decide (members a).Nodup :=
  (nodup_computable.comp (list_map (image := fun _ member => Coded.code member) hMembers
    (code_computable.comp snd))).of_eq fun a => by
    simp only [List.nodup_map_iff injective]

theorem names_injective : Function.Injective (code : String → ℕ) := stringCode_injective'

theorem places_injective : Function.Injective (code : String × RulePatternSite × List ℕ → ℕ) :=
  (Decoder.pair Schematic.string (Decoder.pair Decode.site (Decoder.list Decoder.nat))).injective

/-- Whether one occurrence of a declaration is admitted at its site. -/
def occurrenceAdmitted (rule : RewriteRule) (spec : RuleBindingSpec) (occurrence : MetavariableOccurrence) : Bool :=
  occurrenceDeclared rule occurrence &&
    Option.casesOn (motive := fun _ => Bool) (dependencies? spec occurrence.name) false fun dependencies =>
      Option.casesOn (motive := fun _ => Bool) (occurrenceDepthAtSite? rule occurrence.site occurrence.path) false
        fun depth => occurrence.arguments.length == dependencies.length &&
          occurrence.arguments.all fun argument => argument.isGroundAt depth

theorem occurrenceAdmitted_computable :
    CodeComputable fun x : RewriteRule × RuleBindingSpec × MetavariableOccurrence => occurrenceAdmitted x.1 x.2.1 x.2.2 :=
  CodeComputable.and (occurrenceDeclared_computable.comp (pair fst (snd.comp snd)))
    (option_casesOn (dependencies_computable.comp (pair (fst.comp snd) (occurrence_name.comp (snd.comp snd))))
      (const false)
      (option_casesOn (occurrenceDepthAtSite_computable.comp (pair (fst.comp fst) (pair
          (occurrence_site.comp (snd.comp (snd.comp fst))) (occurrence_path.comp (snd.comp (snd.comp fst))))))
        (const false)
        (CodeComputable.and (EngineCoded.natBEq.comp (pair (list_length (occurrence_arguments.comp
            (snd.comp (snd.comp (fst.comp fst))))) (list_length (snd.comp fst))))
          (list_all (occurrence_arguments.comp (snd.comp (snd.comp (fst.comp fst))))
            (isGroundAt_computable.comp (pair (snd.comp fst) snd))))))

theorem admittedFor_eq (rule : RewriteRule) (spec : RuleBindingSpec) :
    admittedFor rule spec = (decide (rule.typeContext.map Prod.fst).Nodup &&
      decide (spec.dependencies.map Prod.fst).Nodup &&
      decide ((spec.occurrences.map fun occurrence => (occurrence.name, occurrence.site, occurrence.path)).Nodup) &&
      (rule.typeContext.length == spec.dependencies.length) &&
      rule.typeContext.all (fun entry => spec.dependencies.any fun declared => declared.1 == entry.1) &&
      spec.occurrences.all (occurrenceAdmitted rule spec)) := by
  unfold admittedFor
  congr 1
  apply congrArg
  funext occurrence
  unfold occurrenceAdmitted
  cases dependencies? spec occurrence.name <;> cases occurrenceDepthAtSite? rule occurrence.site occurrence.path <;> rfl

/-- **Whether a declaration is admitted for a rule is computable on codes.** -/
theorem admittedFor_computable : CodeComputable₂ admittedFor := by
  have context : CodeComputable fun x : RewriteRule × RuleBindingSpec => x.1.typeContext := rule_typeContext.comp fst
  have declared : CodeComputable fun x : RewriteRule × RuleBindingSpec => x.2.dependencies :=
    spec_dependencies.comp snd
  have occurrences : CodeComputable fun x : RewriteRule × RuleBindingSpec => x.2.occurrences :=
    spec_occurrences.comp snd
  refine (CodeComputable.and (CodeComputable.and (CodeComputable.and (CodeComputable.and (CodeComputable.and
    (nodup_of_injective names_injective (list_map context (fst.comp snd)))
    (nodup_of_injective names_injective (list_map declared (fst.comp snd))))
    (nodup_of_injective places_injective (list_map occurrences (pair (occurrence_name.comp snd)
      (pair (occurrence_site.comp snd) (occurrence_path.comp snd))))))
    (EngineCoded.natBEq.comp (pair (list_length context) (list_length declared))))
    (list_all context (list_any (declared.comp fst) (stringBEq.comp (pair (fst.comp snd) (fst.comp (snd.comp fst)))))))
    (list_all (test := fun x occurrence => occurrenceAdmitted x.1 x.2 occurrence) occurrences
      (occurrenceAdmitted_computable.comp (pair (fst.comp fst) (pair (snd.comp fst) snd))))).of_eq
    fun x => (admittedFor_eq x.1 x.2).symm

/-! ## Values supplied by premises -/

/-- **The names a premise supplies are computable on codes.** -/
theorem premiseSupplied_computable : CodeComputable supplied :=
  (premise_cases (premise := fun premise : Premise => premise) (onFresh := fun _ _ => ([] : List String))
    (onCongruence := fun _ source target => source.freeFvarNames ++ target.freeFvarNames)
    (onScoped := fun _ step => step.source.freeFvarNames ++ step.target.freeFvarNames)
    (onQuery := fun _ _ arguments => arguments.flatMap Pattern.freeFvarNames) (onForAll := fun _ _ _ _ => [])
    CodeComputable.id (const [])
    (list_append (freeFvarNames_computable.comp (fst.comp snd)) (freeFvarNames_computable.comp (snd.comp snd)))
    (list_append (freeFvarNames_computable.comp (fst.comp (snd.comp (snd.comp (scoped_fields.comp snd)))))
      (freeFvarNames_computable.comp (snd.comp (snd.comp (snd.comp (scoped_fields.comp snd))))))
    (list_flatMap (snd.comp snd) (freeFvarNames_computable.comp snd)) (const [])).of_eq fun premise => by
    cases premise <;> rfl

/-- The parameter a quantified premise introduces, as a list of at most one name. -/
def forAllParameter (premise : Premise) : List String :=
  casePremise (fun _ => []) (fun _ _ => []) (fun _ => []) (fun _ _ => []) (fun _ parameter _ => [parameter]) premise

/-- The parameter introduced at a level of quantification, if any. -/
def levelParameter (premise : Premise) (level : ℕ) : List String :=
  Option.casesOn (motive := fun _ => List String) (quantifiedBody? level premise) [] forAllParameter

theorem forAllParams_take (count : ℕ) : ∀ premise : Premise,
    (LanguageDef.Source.premiseForAllParams premise).take count = (List.range count).flatMap (levelParameter premise) := by
  induction count with
  | zero => intro _; rfl
  | succ count recurse =>
      intro premise
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      cases premise with
      | forAll collection parameter body =>
          simp only [LanguageDef.Source.premiseForAllParams, List.take_succ_cons, levelParameter, quantifiedBody?,
            forAllParameter, casePremise, List.singleton_append]
          rw [recurse body]
          rfl
      | _ =>
          simp only [LanguageDef.Source.premiseForAllParams, List.take_nil, levelParameter, quantifiedBody?, forAllParameter,
            casePremise, List.nil_append]
          symm
          exact List.flatMap_eq_nil_iff.mpr fun _ _ => rfl

theorem forAllParameter_computable : CodeComputable forAllParameter :=
  premise_cases (premise := fun premise : Premise => premise) CodeComputable.id (const []) (const []) (const [])
    (const []) (list_cons (fst.comp (snd.comp snd)) (const []))

theorem levelParameter_computable : CodeComputable₂ levelParameter :=
  option_casesOn (quantifiedBody_computable.comp (pair snd fst)) (const []) (forAllParameter_computable.comp snd)

/-- The fields matched before an argument of a relation query. -/
def queryFields (count : ℕ) (body : Option Premise) : List String :=
  Option.casesOn (motive := fun _ => List String) body [] fun body =>
    casePremise (fun _ => []) (fun _ _ => []) (fun _ => [])
      (fun _ arguments => (arguments.take count).flatMap Pattern.freeFvarNames) (fun _ _ _ => []) body

theorem queryFields_computable : CodeComputable₂ queryFields :=
  option_casesOn snd (const [])
    (premise_cases (premise := fun y : (ℕ × Option Premise) × Premise => y.2) snd (const []) (const []) (const [])
      (list_flatMap (list_take (fst.comp (fst.comp fst)) (snd.comp snd)) (freeFvarNames_computable.comp snd))
      (const []))

theorem earlier_eq (r : RewriteRule) (i q n : ℕ) :
    earlier r i q n = Option.casesOn (motive := fun _ => List String) r.premises[i]?
      (r.left.freeFvarNames ++ (r.premises.take i).flatMap supplied) fun p =>
        (List.range q).flatMap (levelParameter p) ++
          (r.left.freeFvarNames ++ (r.premises.take i).flatMap supplied) ++ queryFields n (quantifiedBody? q p) := by
  unfold earlier
  cases r.premises[i]? with
  | none => rfl
  | some p =>
      simp only [← forAllParams_take q p]
      congr 1
      unfold queryFields
      cases quantifiedBody? q p with
      | none => rfl
      | some body => cases body <;> rfl

/-- **The names matched before a field of a premise are computable on codes.** -/
theorem earlier_computable :
    CodeComputable fun x : RewriteRule × ℕ × ℕ × ℕ => earlier x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have outer : CodeComputable fun x : RewriteRule × ℕ × ℕ × ℕ =>
      x.1.left.freeFvarNames ++ (x.1.premises.take x.2.1).flatMap supplied :=
    list_append (freeFvarNames_computable.comp (rule_left.comp fst))
      (list_flatMap (image := fun _ premise => supplied premise) (list_take (fst.comp snd) (rule_premises.comp fst))
        (premiseSupplied_computable.comp snd))
  exact (option_casesOn (getElem?_computable (rule_premises.comp fst) (fst.comp snd)) outer
    (list_append (list_append
      (list_flatMap (image := fun (y : (RewriteRule × ℕ × ℕ × ℕ) × Premise) level => levelParameter y.2 level)
        (list_range (fst.comp (snd.comp (snd.comp fst)))) (levelParameter_computable.comp (pair (snd.comp fst) snd)))
      (outer.comp fst))
      (queryFields_computable.comp (pair (snd.comp (snd.comp (snd.comp fst)))
        (quantifiedBody_computable.comp (pair (fst.comp (snd.comp (snd.comp fst))) snd)))))).of_eq
    fun x => (earlier_eq x.1 x.2.1 x.2.2.1 x.2.2.2).symm

/-- Whether an argument may read names matched before it. -/
def argumentAvailable (seen : List String) (name : String) (depth : ℕ) (argument : Pattern) : Bool :=
  argument.isGroundAt depth || (seen.contains name && argument.isWellScopedAt depth &&
    argument.freeFvarNames.all seen.contains)

theorem contains_computable {members : α → List String} {element : α → String} (hMembers : CodeComputable members)
    (hElement : CodeComputable element) : CodeComputable fun a => (members a).contains (element a) :=
  list_contains names_injective hMembers hElement

theorem argumentAvailable_computable :
    CodeComputable fun x : List String × String × ℕ × Pattern => argumentAvailable x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  CodeComputable.or (isGroundAt_computable.comp (pair (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))))
    (CodeComputable.and (CodeComputable.and (contains_computable fst (fst.comp snd))
      (EngineCoded.isWellScopedAt_computable.comp (pair (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd)))))
      (list_all (freeFvarNames_computable.comp (snd.comp (snd.comp snd))) (contains_computable (fst.comp fst) snd)))

/-- Whether a value supplied at the right side may read names matched before it. -/
def resultAvailable (seen : List String) (name : String) (depth : ℕ) (arguments : List Pattern) : Bool :=
  seen.contains name && arguments.all fun a => a.isWellScopedAt depth && a.freeFvarNames.all seen.contains

theorem available_eq (r : RewriteRule) (o : MetavariableOccurrence) :
    available r o = caseSite false
      (Option.casesOn (motive := fun _ => Bool) (occurrenceDepthAtSite? r o.site o.path) false fun d =>
        resultAvailable (earlier r r.premises.length 0 0) o.name d o.arguments)
      (fun i q n => Option.casesOn (motive := fun _ => Bool) (occurrenceDepthAtSite? r o.site o.path) false fun d =>
        o.arguments.all (argumentAvailable (earlier r i q n) o.name d)) o.site := by
  unfold available
  cases o.site with
  | left => rfl
  | right => cases occurrenceDepthAtSite? r .right o.path <;> rfl
  | premise i q n => cases occurrenceDepthAtSite? r (.premise i q n) o.path <;> rfl

/-- **Whether an occurrence reads names matched before it is computable on codes.** -/
theorem available_computable : CodeComputable₂ available := by
  have depth : CodeComputable fun x : RewriteRule × MetavariableOccurrence =>
      occurrenceDepthAtSite? x.1 x.2.site x.2.path :=
    occurrenceDepthAtSite_computable.comp (pair fst (pair (occurrence_site.comp snd) (occurrence_path.comp snd)))
  have rightCase : CodeComputable fun x : RewriteRule × MetavariableOccurrence =>
      Option.casesOn (motive := fun _ => Bool) (occurrenceDepthAtSite? x.1 x.2.site x.2.path) false fun d =>
        resultAvailable (earlier x.1 x.1.premises.length 0 0) x.2.name d x.2.arguments :=
    option_casesOn depth (const false)
      (CodeComputable.and (contains_computable
          (earlier_computable.comp (pair (fst.comp fst) (pair (list_length (rule_premises.comp (fst.comp fst)))
            (pair (const 0) (const 0))))) (occurrence_name.comp (snd.comp fst)))
        (list_all (occurrence_arguments.comp (snd.comp fst))
          (CodeComputable.and (EngineCoded.isWellScopedAt_computable.comp (pair (snd.comp fst) snd))
            (list_all (freeFvarNames_computable.comp snd) (contains_computable
              (earlier_computable.comp (pair (fst.comp (fst.comp (fst.comp fst))) (pair (list_length (rule_premises.comp
                (fst.comp (fst.comp (fst.comp fst))))) (pair (const 0) (const 0))))) snd)))))
  have premiseCase : CodeComputable fun x : (RewriteRule × MetavariableOccurrence) × ℕ × ℕ × ℕ =>
      Option.casesOn (motive := fun _ => Bool) (occurrenceDepthAtSite? x.1.1 x.1.2.site x.1.2.path) false fun d =>
        x.1.2.arguments.all (argumentAvailable (earlier x.1.1 x.2.1 x.2.2.1 x.2.2.2) x.1.2.name d) :=
    option_casesOn (depth.comp fst) (const false)
      (list_all (occurrence_arguments.comp (snd.comp (fst.comp fst)))
        (argumentAvailable_computable.comp (pair (earlier_computable.comp (pair (fst.comp (fst.comp (fst.comp fst)))
          (snd.comp (fst.comp fst)))) (pair (occurrence_name.comp (snd.comp (fst.comp (fst.comp fst))))
            (pair (snd.comp fst) snd)))))
  exact (site_cases (site := fun x : RewriteRule × MetavariableOccurrence => x.2.site) (occurrence_site.comp snd)
    (const false) rightCase premiseCase).of_eq fun x => (available_eq x.1 x.2).symm

/-- **The explicit part of a rule is computable on codes.** -/
theorem explicitPart_computable : CodeComputable₂ explicitPart :=
  (rule_mk.comp (pair (rule_name.comp fst) (pair (list_filter (rule_typeContext.comp fst)
      (list_any (spec_dependencies.comp (snd.comp fst)) (stringBEq.comp (pair (fst.comp snd) (fst.comp (snd.comp fst))))))
    (pair (rule_premises.comp fst) (pair (rule_left.comp fst) (pair (rule_right.comp fst)
      (rule_bindings.comp fst))))))).of_eq fun _ => rfl

/-- **Whether a declaration's applications read only values supplied before them is computable on codes.** -/
theorem admittedCalls_computable : CodeComputable₂ admittedCalls := by
  have occurrences : CodeComputable fun x : RewriteRule × RuleBindingSpec => x.2.occurrences :=
    spec_occurrences.comp snd
  have staticSites : CodeComputable fun x : RewriteRule × RuleBindingSpec =>
      x.2.occurrences.filter fun o => !available x.1 o :=
    list_filter occurrences (CodeComputable.not (available_computable.comp (pair (fst.comp fst) snd)))
  exact (CodeComputable.and (CodeComputable.and (CodeComputable.and
    (nodup_of_injective names_injective (list_map (rule_typeContext.comp fst) (fst.comp snd)))
    (admittedFor_computable.comp (pair explicitPart_computable
      (spec_mk.comp (pair (spec_dependencies.comp snd) staticSites)))))
    (nodup_of_injective places_injective (list_map occurrences (pair (occurrence_name.comp snd)
      (pair (occurrence_site.comp snd) (occurrence_path.comp snd))))))
    (list_all (test := fun (x : RewriteRule × RuleBindingSpec) (o : MetavariableOccurrence) => !available x.1 o ||
        (occurrenceDeclared x.1 o && Option.casesOn (motive := fun _ => Bool) (dependencies? x.2 o.name) false
          fun ds => o.arguments.length == ds.length)) occurrences
      (CodeComputable.or (CodeComputable.not (available_computable.comp (pair (fst.comp fst) snd)))
      (CodeComputable.and (occurrenceDeclared_computable.comp (pair (fst.comp fst) snd))
        (option_casesOn (dependencies_computable.comp (pair (snd.comp fst) (occurrence_name.comp snd))) (const false)
          (EngineCoded.natBEq.comp (pair (list_length (occurrence_arguments.comp (snd.comp fst)))
            (list_length snd)))))))).of_eq fun x => by
    unfold admittedCalls
    congr 1
    apply congrArg
    funext o
    congr 1
    cases dependencies? x.2 o.name <;> rfl

/-- **Whether an oriented equation reads through a local assignment is computable on codes.** -/
theorem needsAssignment_computable :
    CodeComputable fun r : RewriteRule => ReferenceStep.EquationClosure.needsAssignment .schematic r :=
  (option_casesOn (onNone := fun _ => false)
    (onSome := fun (r : RewriteRule) (spec : RuleBindingSpec) => !admittedFor r spec && admittedCalls r spec)
    rule_bindings (const false)
    (CodeComputable.and (CodeComputable.not admittedFor_computable) admittedCalls_computable)).of_eq fun r => by
    simp only [ReferenceStep.EquationClosure.needsAssignment]
    cases r.bindings <;> rfl

#print axioms orientedRule_computable
#print axioms readsRaw_computable
#print axioms admittedFor_computable
#print axioms admittedCalls_computable
#print axioms needsAssignment_computable

end Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform
