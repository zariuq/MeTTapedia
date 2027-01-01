module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.BareCollectionSpelling
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.BareCollectionSpelling
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import all Batteries.Data.Except

/-!
# Controls: the sorts of relation arguments, read off their positions

A module declares no relation signatures. Elaboration infers the argument sorts of every relation the module's
premises query, with the sorts of the variables, and reads every query at them
(`LanguageSortInference.inferLanguageSignatures`, `ModuleSource.inferSorts`); the module's logic layer declares them
(`X.relations`).

* **Positive: a query rule now typed with its premise.** `CollectionNestedOutputPetri` writes
  `ChooseA : if choose((View rest (B)), (View {picked, ...remaining} (B))) then … ~> …`. Elaborated, `choose` has the
  signature `[Marking, Marking]` its arguments' roots give (`outputPetri_relations`), and the rule is typed with its
  premise (`chooseA_typed`); with no signature, its premise has no typing (`chooseA_untyped_without_signatures`).
* **Positive: a variable sorted only through a relation.** In `SharedQuery`, `Use : if ready(y) then (Go) ~> (Done)`
  has `y` in the query alone; `Fix : if ready((MkA)) then …` gives `ready` the argument sort `A`, and `y` is read at it
  (`shared_relations`, `shared_inferred`). **Negative:** without `Fix`, no query determines the argument, and the
  module is refused (`lonely_refused`).
* **Negative: one argument at two sorts.** In `TwoSorts`, `ready` is queried at `(MkA)` and at `(MkB)`: refused
  (`twoSorts_refused`), and as written the language has no typing whose signatures keep the declared ones
  (`twoSorts_untyped`).
* **A declared signature, checked against usage.** Declared at `A`, `ready` is kept and every rule read at it
  (`declaredA_kept`, `declaredA_use`); declared at `B`, it is kept, `Use` reads `y` at `B`, and `Fix`, whose argument
  `(MkA)` stands at `A`, is refused (`declaredB_fix_refused`) and has no typing under that signature
  (`declaredB_fix_untyped`).
* **The evaluator side.** A module supplies no rows: its own relation environment is the empty one with the built-in
  `eq`, a sorted evaluator for its inferred signatures whenever they do not declare `eq` at arity two
  (`moduleEnvironment_sorted`). Rows supplied for `choose` at its inferred signature make one
  (`chooseEnv_sorted`), and with the typing of `ChooseA` (`outputPetri_typesRedexes`) the typed step theorem
  `step_iff_sortedStep` reaches the query rule: the reference step through the row is a sorted step at `Workflow`
  (`chooseA_step_sorted`). A row with a place where a marking is declared is not sorted (`junkChoose_row_unsorted`). The
  built-in `eq` answers with the asked arguments themselves, so a signature declaring `eq` makes the empty
  environment unsorted (`eqDeclared_not_sorted`).
-/


@[expose] public section

set_option autoImplicit false

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open Mettapedia.OSLF.MeTTaIL.LanguageDefDSL

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.RelationSortControls

#module_file "../../../../../../metta/gslt/module/CollectionNestedOutputPetri.module"

Module SharedQuery {
  Theory Machine() {
    Types { A; B; Out; }
    Terms {
      MkA . |- "a" : A;
      MkB . |- "b" : B;
      Go . |- "go" : Out;
      Done . |- "done" : Out;
    }
    Rewrites {
      Fix : if ready((MkA)) then (Go) ~> (Done);
      Use : if ready(y) then (Go) ~> (Done);
    }
  }
  theory Machine()
}

Module LonelyQuery {
  Theory Machine() {
    Types { A; Out; }
    Terms {
      MkA . |- "a" : A;
      Go . |- "go" : Out;
      Done . |- "done" : Out;
    }
    Rewrites {
      Use : if ready(y) then (Go) ~> (Done);
    }
  }
  theory Machine()
}

Module TwoSorts {
  Theory Machine() {
    Types { A; B; Out; }
    Terms {
      MkA . |- "a" : A;
      MkB . |- "b" : B;
      Go . |- "go" : Out;
      Done . |- "done" : Out;
    }
    Rewrites {
      Fix : if ready((MkA)) then (Go) ~> (Done);
      Other : if ready((MkB)) then (Go) ~> (Done);
    }
  }
  theory Machine()
}


open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match (Bindings)
open Mettapedia.OSLF.MeTTaIL.MatchSpec (MatchRel)
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope)
open Mettapedia.GSLT.LanguageDef.EquationSortInference (SortInferenceError RelationArgument)
open Mettapedia.GSLT.LanguageDef.SchemaSortInference
open Mettapedia.GSLT.LanguageDef.LanguageSortInference
open Mettapedia.GSLT.LanguageDef.ModuleSource.BareCollectionSpelling (writtenLanguage)
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

def aSort : TypeExpr := .base "A"
def bSort : TypeExpr := .base "B"
def outSort : TypeExpr := .base "Out"
def markingSort : TypeExpr := .base "Marking"
def workflowSort : TypeExpr := .base "Workflow"

/-- The refusal of an elaboration by the sorts of a relation argument, if it is one. -/
def relationRefusal : Except Error LanguageDef.Source → Option SortInferenceError
  | .error (.relationSort reason) => some reason
  | _ => none

/-- No signature gives a relation argument a sort. -/
theorem keepsRelations_nil (typing : List LogicRelationDecl) : KeepsRelations (signatureSorts []) typing :=
  fun _ _ known => by simp [signatureSorts, relationArgTypes?] at known

/-! ## A query rule of the corpus, typed with its premise -/

/-- `CollectionNestedOutputPetri`, elaborated. -/
def outputPetri : LanguageDef.Source := module_language_view% CollectionNestedOutputPetri.language.toOption

theorem outputPetri_loaded : CollectionNestedOutputPetri.language.toOption = some outputPetri := by decide +kernel

theorem outputPetri_valid : outputPetri.validate = [] := by decide_cbv

theorem outputPetri_choice : CollectionChoiceDeterministic outputPetri :=
  collectionChoiceDeterministic_of_check (by decide +kernel)

/-- The signature of `choose` its arguments' roots give: two markings. -/
def outputPetriSignatures : List LogicRelationDecl := [⟨"choose", [markingSort, markingSort]⟩]

/-- **Positive: the inferred signature.** -/
theorem outputPetri_relations :
    CollectionNestedOutputPetri.relations.toOption = some outputPetriSignatures := by decide +kernel

/-- `ChooseA`, elaborated. -/
def chooseA : RewriteRule := outputPetri.rewrites.head (by decide +kernel)

/-- **Positive: `ChooseA` is typed with its premise** at `Workflow`, the query read at the inferred signature. -/
theorem chooseA_typed :
    RuleTyping outputPetri chooseA BinderScope.empty workflowSort ∧
      ∀ premise ∈ chooseA.premises,
        PremiseTyping outputPetri outputPetriSignatures BinderScope.empty (instanceContext chooseA) [] premise :=
  ⟨ruleTyping_of_check (by decide +kernel), fun premise member =>
    premiseTyping_of_check (type := markingSort) (List.all_eq_true.mp (by decide +kernel) premise member)⟩

/-- **Negative, before: with no signature, the premise of `ChooseA` has no typing**, at any scope, context and
binders. -/
theorem chooseA_untyped_without_signatures :
    ∀ premise ∈ chooseA.premises, ∀ scope context binders,
      ¬ PremiseTyping outputPetri [] scope context binders premise := by
  intro premise member scope context binders typed
  have queries : premise.relationCalls = [("choose", 2)] :=
    (List.all_eq_true.mp (by decide +kernel : chooseA.premises.all (·.relationCalls == [("choose", 2)])) premise
      member |> beq_iff_eq.mp)
  obtain ⟨_, found⟩ := relationCalls_declared typed ("choose", 2) (by rw [queries]; exact List.mem_singleton_self _)
  simp [relationArgTypes?] at found

/-! ## A variable sorted only through a relation -/

/-- `SharedQuery`, elaborated. -/
def shared : LanguageDef.Source := module_language_view% SharedQuery.language.toOption

theorem shared_loaded : SharedQuery.language.toOption = some shared := by decide +kernel

def readyAt (sort : TypeExpr) : LogicRelationDecl := ⟨"ready", [sort]⟩

/-- **Positive: `ready` at `A`**, which `(MkA)` in `Fix` gives it. -/
theorem shared_relations : SharedQuery.relations.toOption = some [readyAt aSort] := by decide +kernel

/-- **Positive: `y`, in the query of `Use` alone, at `A`.** -/
theorem shared_inferred : shared.rewrites.map (·.typeContext) = [[], [("y", aSort)]] := by decide +kernel

/-- `Use` reads `y` at the relation's argument sort, and is typed with its premise. -/
theorem shared_use_typed :
    RuleTyping shared (shared.rewrites[1]'(by decide +kernel)) BinderScope.empty outSort ∧
      ∀ premise ∈ (shared.rewrites[1]'(by decide +kernel)).premises,
        PremiseTyping shared [readyAt aSort] BinderScope.empty
          (instanceContext (shared.rewrites[1]'(by decide +kernel))) [] premise :=
  ⟨ruleTyping_of_check (by decide +kernel), fun premise member =>
    premiseTyping_of_check (type := aSort) (List.all_eq_true.mp (by decide +kernel) premise member)⟩

/-- **Negative: no query determines the argument of `ready`**, and the module is refused. -/
theorem lonely_refused : relationRefusal LonelyQuery.language = some (.relationUndetermined ⟨"ready", 1, 0⟩) := by
  decide +kernel

/-! ## One argument at two sorts -/

/-- **Negative: `ready` queried at `(MkA)` and `(MkB)`**, refused. -/
theorem twoSorts_refused :
    relationRefusal TwoSorts.language = some (.relationIllSorted ⟨"ready", 1, 0⟩ aSort bSort) := by
  decide +kernel

/-- `TwoSorts` as written. -/
def twoSorts : LanguageDef.Source := module_language_view% (writtenLanguage TwoSorts.library TwoSorts.module)

theorem twoSorts_loaded : writtenLanguage TwoSorts.library TwoSorts.module = some twoSorts := by decide +kernel

/-- **Negative: the refused language has no typing** over any signatures, every rule typed with its premise at a
candidate (`inferLanguageSignatures_untyped`). -/
theorem twoSorts_untyped (typing : List LogicRelationDecl) : ¬ LanguageTyping twoSorts typing :=
  inferLanguageSignatures_untyped (by decide_cbv) (collectionChoiceDeterministic_of_check (by decide +kernel))
    (signatures := []) (argument := ⟨"ready", 1, 0⟩) (first := aSort) (second := bSort) (by decide +kernel)
    (keepsRelations_nil typing) (by decide +kernel)

/-! ## A declared signature, checked against usage -/

/-- `SharedQuery` as written. -/
def sharedWritten : LanguageDef.Source := module_language_view% (writtenLanguage SharedQuery.library SharedQuery.module)

theorem sharedWritten_loaded :
    writtenLanguage SharedQuery.library SharedQuery.module = some sharedWritten := by decide +kernel

/-- `Fix` and `Use` as written. -/
def fix : RewriteRule := sharedWritten.rewrites[0]'(by decide +kernel)
def use : RewriteRule := sharedWritten.rewrites[1]'(by decide +kernel)

/-- **Positive: a declared signature that the uses agree with is kept**, and nothing is learned beside it. -/
theorem declaredA_kept : inferLanguageSignatures sharedWritten [readyAt aSort] = .ok [readyAt aSort] := by
  decide +kernel

/-- Under it, both rules are read: `Fix` declares nothing, `Use` reads `y` at `A`. -/
theorem declaredA_use :
    inferRuleTypeContext sharedWritten [readyAt aSort] fix = .ok [] ∧
      inferRuleTypeContext sharedWritten [readyAt aSort] use = .ok [("y", aSort)] := by
  decide +kernel

/-- **A declared signature takes precedence**: declared at `B`, `ready` is kept and `y` read at `B`. -/
theorem declaredB_use :
    inferLanguageSignatures sharedWritten [readyAt bSort] = .ok [readyAt bSort] ∧
      inferRuleTypeContext sharedWritten [readyAt bSort] use = .ok [("y", bSort)] := by
  decide +kernel

/-- **Negative: a use against the declared signature is refused**: `(MkA)` stands at `A`, where `B` is declared. -/
theorem declaredB_fix_refused :
    inferRuleTypeContext sharedWritten [readyAt bSort] fix = .error (.relationIllSorted ⟨"ready", 1, 0⟩ bSort aSort) := by
  decide +kernel

/-- **Negative: the refused rule has no typing under the declared signature**, at its candidate sort with any scope
and context (`inferRuleTypeContext_untyped`). -/
theorem declaredB_fix_untyped (context : List (String × TypeExpr)) (scope : BinderScope) :
    ¬ (RuleTyping sharedWritten { fix with typeContext := context } scope outSort ∧
      ∀ premise ∈ fix.premises, ∃ binders,
        PremiseTyping sharedWritten [readyAt bSort] scope (instanceContext { fix with typeContext := context })
          binders premise) :=
  inferRuleTypeContext_untyped (rule := fix) (signatures := [readyAt bSort]) (by decide +kernel) (by decide +kernel)
    (by decide_cbv) (collectionChoiceDeterministic_of_check (by decide +kernel)) declaredB_fix_refused
    (fun _ _ ambiguous => nomatch ambiguous) (context := context)
    (fun _ _ lookup => by simp [fix, sharedWritten, FreeTypeContext.empty] at lookup)
    (by decide +kernel)

/-! ## The evaluator side -/

/-- **A module's own relation environment is sorted.** A module supplies no rows: its queries are answered by the
empty environment and the built-in rows, which answer only `eq` at arity two. For signatures that do not declare
`eq` there, that is a sorted evaluator. -/
theorem moduleEnvironment_sorted {signatures : List LogicRelationDecl} (language : LanguageDef.Source)
    (free : FreeTypeContext) (undeclared : relationArgTypes? signatures "eq" 2 = none) :
    SortedEvaluator signatures (engineBasePremises RelationEnv.empty) language free :=
  engineBasePremises_sorted (fun _ member => by simp [RelationEnv.empty] at member)
    (builtinRows_sorted_of_eq_undeclared undeclared)

/-- The inferred signatures of `CollectionNestedOutputPetri` leave `eq` undeclared, so its own environment is a
sorted evaluator for them. -/
theorem outputPetri_environment_sorted :
    SortedEvaluator outputPetriSignatures (engineBasePremises RelationEnv.empty) outputPetri FreeTypeContext.empty :=
  moduleEnvironment_sorted outputPetri FreeTypeContext.empty (by decide +kernel)

/-- The view of a bag of places at `B`. -/
def view (places : List Pattern) : Pattern := .apply "View" [.collection .hashBag places none, .apply "B" []]

/-- One row of `choose`: from the empty view, the view of `{B}`. -/
def chooseEnv : RelationEnv where
  tuples := fun relation _ => if relation = "choose" then [[view [], view [.apply "B" []]]] else []

/-- The declared signature of `choose` is read at arity two only. -/
private theorem choose_declared {relation : String} {arity : Nat} {argTypes : List TypeExpr}
    (declared : relationArgTypes? outputPetriSignatures relation arity = some argTypes) :
    relation = "choose" ∧ argTypes = [markingSort, markingSort] := by
  unfold relationArgTypes? at declared
  by_cases hit : ("choose" == relation && [markingSort, markingSort].length == arity) = true
  · simp only [outputPetriSignatures, List.filter_cons, hit, ite_true, List.filter_nil, Option.some.injEq]
      at declared
    simp only [Bool.and_eq_true, beq_iff_eq] at hit
    exact ⟨hit.1.symm, declared.symm⟩
  · simp only [outputPetriSignatures, List.filter_cons, hit, List.filter_nil] at declared
    cases declared

/-- **Positive: rows supplied at the inferred signature make a sorted evaluator** for `CollectionNestedOutputPetri`.
-/
theorem chooseEnv_sorted :
    SortedEvaluator outputPetriSignatures (engineBasePremises chooseEnv) outputPetri FreeTypeContext.empty := by
  refine engineBasePremises_sorted ?_ (builtinRows_sorted_of_eq_undeclared (by decide +kernel))
  intro relation asked row argTypes declared member
  obtain ⟨rfl, rfl⟩ := choose_declared declared
  simp only [chooseEnv, ite_true, List.mem_singleton] at member
  subst member
  exact .cons (checkOpenPatternWellSorted_sound (by decide +kernel))
    (.cons (checkOpenPatternWellSorted_sound (by decide +kernel)) .nil)

/-- **`ChooseA` types its redexes**, its query at the inferred signature, its left side headed by `Flow`. -/
theorem outputPetri_typesRedexes :
    TypesRedexes outputPetriSignatures outputPetri FreeTypeContext.empty Set.univ := by
  intro rule member
  have single : outputPetri.rewrites = [chooseA] := rfl
  rw [single, List.mem_singleton] at member
  subst member
  have noRests : restNames chooseA.right = [] := by decide +kernel
  have depths : chooseA.premises.all (fun premise =>
      (Mettapedia.OSLF.MeTTaIL.ReferenceStep.premiseStepDepth?
        (Mettapedia.OSLF.MeTTaIL.ReferenceStep.captureSites chooseA) premise).all
        (([] : List TypeExpr).length == ·)) = true := by decide +kernel
  have sorted : MatchSorted outputPetriSignatures outputPetri FreeTypeContext.empty Set.univ chooseA
      BinderScope.empty workflowSort :=
    ⟨chooseA_typed.1, fun premise inside => ⟨[], chooseA_typed.2 premise inside, fun _ inContext => inContext,
        atStepDepth_of_check (List.all_eq_true.mp depths premise inside)⟩,
      by decide +kernel, by decide_cbv, by decide_cbv,
      fun _ inside => (by rw [noRests] at inside; cases inside)⟩
  exact @ruleTypesRedexes_of_headed outputPetriSignatures outputPetri outputPetri_valid FreeTypeContext.empty
    Set.univ chooseA BinderScope.empty workflowSort sorted ⟨_, _, rfl⟩

/-- A workflow over a bag of places. -/
def flow (places : List Pattern) : Pattern := .apply "Flow" [.collection .hashBag places none]

/-- The reference step through the row of `choose`: `ChooseA` takes `{A}` to `{B}`. -/
theorem chooseA_raw_step :
    Mettapedia.OSLF.MeTTaIL.ContextualStep.Step (engineBasePremises chooseEnv) outputPetri
      (flow [.apply "A" []]) (flow [.apply "B" []]) :=
  ⟨1, .rule (rule := chooseA) (initialBindings := [("rest", .collection .hashBag [] none)])
    (finalBindings := [("remaining", .collection .hashBag [] none), ("picked", .apply "B" []),
      ("rest", .collection .hashBag [] none)])
    (List.mem_singleton_self _) (by decide +kernel) (.cons (.relationQuery (by decide +kernel)) (.nil _))
    (by decide +kernel)⟩

/-- **Positive: the typed step theorem reaches the query rule.** With the inferred signature, the rows of
`chooseEnv` and the typing of `ChooseA`, the reference step through the query is a sorted step at `Workflow`
(`step_iff_sortedStep`), to an object term of `Workflow`. -/
theorem chooseA_step_sorted :
    SortedStep (engineBasePremises chooseEnv) outputPetri FreeTypeContext.empty [] workflowSort
        (flow [.apply "A" []]) (flow [.apply "B" []]) ∧
      OpenPatternWellSorted outputPetri FreeTypeContext.empty [] workflowSort (flow [.apply "B" []]) := by
  have source : OpenPatternWellSorted outputPetri FreeTypeContext.empty [] workflowSort (flow [.apply "A" []]) :=
    checkOpenPatternWellSorted_sound (by decide +kernel)
  have sorted := (step_iff_sortedStep outputPetri_valid outputPetri_choice chooseEnv_sorted
    outputPetri_typesRedexes (Set.mem_univ _) source).mp chooseA_raw_step
  exact ⟨sorted, sortedStep_preserves sorted⟩

/-- **Negative: a place where a marking is declared.** The row `[view {}, A]` is no row of the inferred signature. -/
theorem junkChoose_row_unsorted :
    ¬ RowSorted outputPetri FreeTypeContext.empty [markingSort, markingSort] [view [], .apply "A" []] := by
  intro sorted
  cases sorted with
  | cons _ rest =>
      cases rest with
      | cons second _ =>
          exact absurd (checkOpenPatternWellSorted_complete second) (by decide +kernel)

/-- A signature declaring `eq` at two markings. -/
def eqSignature : LogicRelationDecl := ⟨"eq", [markingSort, markingSort]⟩

/-- **Negative: the built-in `eq` answers with the asked arguments.** Asked `eq(x, y)` with `x` bound to the place
`A`, it answers `y := A`, a row holding no marking, so a signature declaring `eq` makes a module's own environment
unsorted. -/
theorem eqDeclared_not_sorted :
    ¬ SortedEvaluator [eqSignature] (engineBasePremises RelationEnv.empty) outputPetri FreeTypeContext.empty := by
  intro sorted
  have answered : [("y", Pattern.apply "A" []), ("x", .apply "A" [])] ∈
      engineBasePremises RelationEnv.empty outputPetri [("x", .apply "A" [])]
        (.relationQuery "eq" [.fvar "x", .fvar "y"]) := by
    decide +kernel
  obtain ⟨row, rowSorted, answer⟩ := sorted.relationQuery (argTypes := [markingSort, markingSort])
    (by decide +kernel) answered
  obtain ⟨first, rest, rfl⟩ : ∃ first rest, row = first :: rest := by
    cases rowSorted
    exact ⟨_, _, rfl⟩
  have firstSorted := (List.forall₂_cons.mp rowSorted).1
  obtain ⟨captures, matched, kept⟩ := (List.forall₂_cons.mp answer.matched).1
  cases matched
  have found := kept "x" first (by simp)
  simp at found
  subst found
  exact absurd (checkOpenPatternWellSorted_complete firstSorted) (by decide +kernel)

end Mettapedia.GSLT.LanguageDef.ModuleSource.RelationSortControls

#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.RelationSortControls.outputPetri_relations
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.RelationSortControls.chooseA_typed
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.RelationSortControls.chooseA_untyped_without_signatures
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.RelationSortControls.shared_relations
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.RelationSortControls.shared_inferred
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.RelationSortControls.shared_use_typed
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.RelationSortControls.lonely_refused
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.RelationSortControls.twoSorts_refused
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.RelationSortControls.twoSorts_untyped
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.RelationSortControls.declaredA_kept
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.RelationSortControls.declaredA_use
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.RelationSortControls.declaredB_use
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.RelationSortControls.declaredB_fix_refused
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.RelationSortControls.declaredB_fix_untyped
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.RelationSortControls.moduleEnvironment_sorted
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.RelationSortControls.chooseEnv_sorted
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.RelationSortControls.outputPetri_typesRedexes
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.RelationSortControls.chooseA_step_sorted
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.RelationSortControls.junkChoose_row_unsorted
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.RelationSortControls.eqDeclared_not_sorted
