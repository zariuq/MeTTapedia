module

public import Mettapedia.GSLT.Compilation.Uniform.WellFormedCheck

/-!
# Controls: variables only premises hold

* **A witness local to a quantified body.** `Witnessed` steps `Check(h, L)` to `Done(h)` when every element `x` of
  the bag `L` has a successor `w`, `next(x, w)`. A universal premise passes its bindings on, so `w` is bound inside the
  body, once per element: it is a variable of the rule's premises and of none of its instances (`witnessed_local`).
  The presentation is well-formed (`witnessing_wellFormed`); the reference step `Check(a, {a, b}) ~> Done(a)`, whose
  body binds `w` to `b` at `a` and to `a` at `b`, is a sorted step (`witnessed_sorted`), and the compiled program
  derives it (`witnessed_compiled`).
* **The witness read outside the body.** `Leaking` steps to `Done(w)`: the right side reads `w`, so `w` is a variable
  of the instances, and only the quantified body binds it. No instance binds it, and the rule is well-formed against
  no relation signatures (`leaking_refused`); the reference step leaves the name `w` in its target
  (`leaking_raw_step`).
* **A query on a variable only a premise holds.** `Linked` equates `Tag(x)` with `Seen(x)` when `next(x, y)`. The
  sides do not hold `y`, so a typing of an orientation may place `y` under any binders, and at a scope placing it under
  one the query is untyped (`linked_bound_scope_not_matchSorted`). At the scope the sides determine `y` has no
  binders, and the equation is well-formed (`linking_wellFormed`); its compiled run moves `Tag(a)` to `Seen(a)` and
  back, as the sorted equation step does (`linked_compiled`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.PremiseVariableControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises mem_rewriteAt_iff_stepAt)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (ReferenceProfile contextualStep_iff_step)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (Orientation orientedRule)
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope SortedEquationContextStep)
open Mettapedia.GSLT.LanguageDef.EquationSortInference (orientationScope)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep (encode)
open DemandTransformation (Derives Moves)
open DemandRules (premiseRelations stepRelation)
open EquationRules (clausesOf moves placeRow)
open TypedEquations (EquationsOnObjects ObjectMove compiledMove_iff suppliesChoices_of_labels bindersClosed_univ)
open WellFormedCheck (checkWellFormed wellFormed_of_check compilable_iff_check matchSorted_of_check refutesRule
  not_ruleWellFormed_of_refutes)
open Totality (WellFormed RuleWellFormed wellFormed_step_iff_typed)

/-! ## The grammar and the rows -/

def pSort : TypeExpr := .base "P"

def bagSort : TypeExpr := .collection .hashBag pSort

def atomA : Pattern := .apply "a" []
def atomB : Pattern := .apply "b" []

def bag (items : List Pattern) : Pattern := .collection .hashBag items none

/-- `next : P × P`. -/
def nextSignature : LogicRelationDecl := { name := "next", argTypes := [pSort, pSort] }

def signatures : List LogicRelationDecl := [nextSignature]

/-- The rows `next(a, b)` and `next(b, a)`. -/
def nextEnv : RelationEnv where
  tuples := fun relation _ => if relation = "next" then [[atomA, atomB], [atomB, atomA]] else []

/-- Two constants and four constructors, all of the sort `P`. -/
def grammar : List GrammarRule := [
  { label := "a", category := "P", params := [], syntaxPattern := [.terminal "a"] },
  { label := "b", category := "P", params := [], syntaxPattern := [.terminal "b"] },
  { label := "Check", category := "P", params := [.simple "head" pSort, .simple "items" bagSort],
    syntaxPattern := [.terminal "Check", .nonTerminal "head", .nonTerminal "items"] },
  { label := "Done", category := "P", params := [.simple "head" pSort],
    syntaxPattern := [.terminal "Done", .nonTerminal "head"] },
  { label := "Tag", category := "P", params := [.simple "head" pSort],
    syntaxPattern := [.terminal "Tag", .nonTerminal "head"] },
  { label := "Seen", category := "P", params := [.simple "head" pSort],
    syntaxPattern := [.terminal "Seen", .nonTerminal "head"] }]

/-- The declared signature of `next` is read at arity two only. -/
theorem next_declared {relation : String} {arity : Nat} {argTypes : List TypeExpr}
    (declared : relationArgTypes? signatures relation arity = some argTypes) :
    relation = "next" ∧ arity = 2 ∧ argTypes = [pSort, pSort] := by
  unfold relationArgTypes? at declared
  by_cases hit : (nextSignature.name == relation && nextSignature.argTypes.length == arity) = true
  · simp only [signatures, List.filter_cons, hit, ite_true, List.filter_nil, Option.some.injEq] at declared
    simp only [nextSignature, Bool.and_eq_true, beq_iff_eq, List.length_cons, List.length_nil] at hit
    exact ⟨hit.1.symm, by omega, declared.symm⟩
  · simp only [signatures, List.filter_cons, hit, List.filter_nil] at declared
    cases declared

/-- The grammar alone. -/
def grammarLanguage : LanguageDef.Source :=
  { name := "PremiseVariables", types := [{ name := "P" }], terms := grammar, equations := [], rewrites := [] }

/-- The rows of `next` are object terms of its declared argument sorts, in every presentation with the grammar. -/
theorem nextEnv_rows {language : LanguageDef.Source} (included : grammarLanguage.terms ⊆ language.terms) :
    ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ nextEnv.tuples relation asked → RowSorted language FreeTypeContext.empty argTypes row := by
  intro relation asked row argTypes declared member
  obtain ⟨rfl, _, rfl⟩ := next_declared declared
  have object : ∀ {pattern : Pattern},
      OpenPatternWellSorted grammarLanguage FreeTypeContext.empty [] pSort pattern →
        OpenPatternWellSorted language FreeTypeContext.empty [] pSort pattern :=
    fun carrier => ⟨carrier.1.of_terms_subset included, carrier.2⟩
  have objectA := object (pattern := atomA) (checkOpenPatternWellSorted_sound (by decide +kernel))
  have objectB := object (pattern := atomB) (checkOpenPatternWellSorted_sound (by decide +kernel))
  simp only [nextEnv, ite_true, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact .cons objectA (.cons objectB .nil)
  · exact .cons objectB (.cons objectA .nil)

/-- The rows of `next` and of the built-in equality are data. -/
theorem nextEnv_dataRows (language : LanguageDef.Source) : QueryPremises.DataRows nextEnv language := by
  intro relation asked row offered askedData
  rcases List.mem_append.mp offered with builtin | own
  · exact EquationRules.Controls.empty_dataRows language relation asked row
      (List.mem_append_left _ builtin) askedData
  · simp only [nextEnv] at own
    split at own
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at own
      rcases own with rfl | rfl <;> rfl
    · cases own

/-! ## A witness local to a quantified body -/

/-- `Check(h, L) ~> Done(h)` when `next(x, w)` for every element `x` of `L`. -/
def witnessed : RewriteRule where
  name := "Witnessed"
  typeContext := [("h", pSort), ("L", bagSort), ("w", pSort)]
  premises := [.forAll "L" "x" (.relationQuery "next" [.fvar "x", .fvar "w"])]
  left := .apply "Check" [.fvar "h", .fvar "L"]
  right := .apply "Done" [.fvar "h"]

def witnessing : LanguageDef.Source :=
  { name := "Witnessing", types := [{ name := "P" }], terms := grammar, equations := [], rewrites := [witnessed] }

/-- **`w` is local to the quantified body**: the rule's premises are typed over it, its instances bind `h` and `L`
alone. -/
theorem witnessed_local :
    bodyLocalNames witnessed = ["x", "w"] ∧
      premiseContext witnessed = [("h", pSort), ("L", bagSort), ("w", pSort)] ∧
      instanceContext witnessed = [("h", pSort), ("L", bagSort)] := by
  decide +kernel

theorem witnessing_valid : witnessing.validate = [] := by decide_cbv

theorem witnessing_choice : CollectionChoiceDeterministic witnessing :=
  collectionChoiceDeterministic_of_check (by decide +kernel)

theorem witnessing_aligned : ReferenceProfile witnessing := by
  unfold ReferenceProfile
  decide +kernel

/-- **Positive: the presentation is well-formed**, decided by the checker. -/
theorem witnessing_wellFormed : WellFormed signatures witnessing := wellFormed_of_check (by decide_cbv)

theorem witnessing_typesRedexes :
    TypesRedexes signatures witnessing FreeTypeContext.empty (collectionFreeContexts FreeTypeContext.empty) := by
  intro rule member
  simp only [witnessing, List.mem_singleton] at member
  subst member
  exact ruleTypesRedexes_of_headed witnessing_valid
    (matchSorted_of_check (scope := BinderScope.empty) (type := pSort) (by decide_cbv)) ⟨_, _, rfl⟩

theorem witnessing_evaluator :
    SortedEvaluator signatures (engineBasePremises nextEnv) witnessing FreeTypeContext.empty :=
  engineBasePremises_sorted (nextEnv_rows (language := witnessing) fun _ inside => inside)
    (builtinRows_sorted_of_eq_undeclared (by decide +kernel))

def checkSource : Pattern := .apply "Check" [atomA, bag [atomA, atomB]]

def doneTarget : Pattern := .apply "Done" [atomA]

theorem checkSource_object : OpenPatternWellSorted witnessing FreeTypeContext.empty [] pSort checkSource :=
  checkOpenPatternWellSorted_sound (by decide +kernel)

theorem doneTarget_object : OpenPatternWellSorted witnessing FreeTypeContext.empty [] pSort doneTarget :=
  checkOpenPatternWellSorted_sound (by decide +kernel)

/-- The reference step `Check(a, {a, b}) ~> Done(a)`: at `a` the body binds `w` to `b`, at `b` to `a`. -/
theorem witnessed_raw_step :
    Mettapedia.OSLF.MeTTaIL.ContextualStep.Step (engineBasePremises nextEnv) witnessing checkSource doneTarget :=
  ⟨1, mem_rewriteAt_iff_stepAt.mp (by decide +kernel)⟩

/-- **Positive: the reference step is a sorted step.** Its instance binds `h` and `L`; `w` takes a value in each body
and in no instance. -/
theorem witnessed_sorted :
    SortedStep (engineBasePremises nextEnv) witnessing FreeTypeContext.empty [] pSort checkSource doneTarget :=
  (step_iff_sortedStep witnessing_valid witnessing_choice witnessing_evaluator witnessing_typesRedexes
    nil_mem_collectionFreeContexts_empty checkSource_object).mp witnessed_raw_step

/-- **Positive: the compiled program derives the reference step.** -/
theorem witnessed_compiled : ∃ program, clausesOf witnessing [] = .ok program ∧
    Derives (premiseRelations nextEnv witnessing) program stepRelation (encode checkSource) (encode doneTarget) := by
  obtain ⟨program, computed, agree⟩ := wellFormed_step_iff_typed witnessing_wellFormed
    (compilable_iff_check.mpr (by decide_cbv)) witnessing_choice witnessing_aligned
    (nextEnv_rows (language := witnessing) fun _ inside => inside)
    (builtinRows_sorted_of_eq_undeclared (by decide +kernel)) (nextEnv_dataRows witnessing)
    (witnessing_typesRedexes.typesRedexesAt pSort) []
  exact ⟨program, computed, (agree nil_mem_collectionFreeContexts_empty checkSource_object).mpr
    ⟨doneTarget, rfl, (contextualStep_iff_step nextEnv witnessing witnessing_aligned).mp witnessed_raw_step,
      doneTarget_object⟩⟩

/-! ## The witness read outside the body -/

/-- `Check(h, L) ~> Done(w)` when `next(x, w)` for every element `x` of `L`. -/
def leaking : RewriteRule := { witnessed with name := "Leaking", right := .apply "Done" [.fvar "w"] }

def leakingLanguage : LanguageDef.Source := { witnessing with rewrites := [leaking] }

/-- **Negative: a variable the right side reads is a variable of the instances**, and only the quantified body binds
it: no instance binds `w`, so the rule is well-formed against no relation signatures. -/
theorem leaking_refused :
    ("w", pSort) ∈ instanceContext leaking ∧ EquationSorts.bindsDeclared leaking = false ∧
      ∀ signatures, ¬ RuleWellFormed signatures leakingLanguage leaking :=
  ⟨by decide +kernel, by decide +kernel,
    fun _ => not_ruleWellFormed_of_refutes (by decide +kernel)⟩

/-- The reference step through `Leaking` leaves the name `w` in its target. -/
theorem leaking_raw_step :
    Mettapedia.OSLF.MeTTaIL.ContextualStep.Step (engineBasePremises nextEnv) leakingLanguage checkSource
      (.apply "Done" [.fvar "w"]) :=
  ⟨1, mem_rewriteAt_iff_stepAt.mp (by decide +kernel)⟩

/-! ## A query on a variable only a premise holds -/

/-- `Tag(x) = Seen(x)` when `next(x, y)`. -/
def linked : Equation where
  name := "Linked"
  typeContext := [("x", pSort), ("y", pSort)]
  premises := [.relationQuery "next" [.fvar "x", .fvar "y"]]
  left := .apply "Tag" [.fvar "x"]
  right := .apply "Seen" [.fvar "x"]

def linking : LanguageDef.Source :=
  { name := "Linking", types := [{ name := "P" }], terms := grammar, equations := [linked], rewrites := [] }

/-- The scope that places `y` under a binder of `P`. -/
def boundScope : BinderScope := fun name => if name = "y" then [pSort] else []

/-- **Negative: at a scope placing `y` under a binder, the orientation is typed and not match-sorted**: its sides do
not hold `y`, and its query reads `y` outside every binder. -/
theorem linked_bound_scope_not_matchSorted (contexts : Set (List TypeExpr)) :
    RuleTyping linking (orientedRule linked .forward) boundScope pSort ∧
      ¬ MatchSorted signatures linking FreeTypeContext.empty contexts (orientedRule linked .forward) boundScope
        pSort := by
  refine ⟨ruleTyping_of_check (by decide +kernel), fun sorted => ?_⟩
  obtain ⟨_, typed, -⟩ := sorted.premisesTyped _ List.mem_cons_self
  cases typed with
  | relationQuery _ argumentsTyped =>
      cases argumentsTyped with
      | cons _ rest =>
          cases rest with
          | cons second _ =>
              cases second with
              | fvar lookup =>
                  have placed := (captureContext_eq_some lookup).1
                  simp [boundScope, pSort] at placed

/-- At the scope its sides determine, `y` has no binders. -/
theorem linked_scope : orientationScope linking linked .forward pSort "y" = [] := by decide +kernel

/-- **Positive: the equation is well-formed**, decided by the checker. -/
theorem linking_wellFormed : WellFormed signatures linking := wellFormed_of_check (by decide_cbv)

theorem linking_valid : linking.validate = [] := by decide_cbv

theorem linking_choice : CollectionChoiceDeterministic linking :=
  collectionChoiceDeterministic_of_check (by decide +kernel)

theorem linking_aligned : ReferenceProfile linking := by
  unfold ReferenceProfile
  decide +kernel

theorem linking_typesRedexes (contexts : Set (List TypeExpr)) (sorts : Set TypeExpr) :
    TypesRedexesOn signatures linking FreeTypeContext.empty contexts sorts := by
  intro rule member
  cases member

/-- Both orientations of `Linked` are typed at `P` alone. -/
theorem linked_sorts (orientation : Orientation) :
    EquationSorts.orientationSorts linking linked orientation = [pSort] := by
  cases orientation <;> decide +kernel

theorem linking_onObjects : EquationsOnObjects signatures linking Set.univ Set.univ where
  aligned := by
    intro equation member _ orientation
    simp only [linking, List.mem_singleton] at member
    subst member
    cases orientation <;> decide +kernel
  matchSorted := by
    intro equation member _ orientation binds type inSorts
    simp only [linking, List.mem_singleton] at member
    subst member
    rw [linked_sorts, List.mem_singleton] at inSorts
    subst inSorts
    refine ⟨EquationSorts.orientationSorts_sound (by rw [linked_sorts]; exact List.mem_singleton_self _),
      fun premise inside => ⟨[], ?_, fun _ _ => Set.mem_univ _, ?_⟩, ?_, ?_,
      EquationSorts.bindsDeclared_iff.mp binds, fun name inside => ?_⟩
    · cases orientation <;>
        exact premiseTyping_of_check (type := pSort) (List.all_eq_true.mp (by decide +kernel) premise inside)
    · cases orientation <;> (refine atStepDepth_of_check ?_; revert premise; decide +kernel)
    · cases orientation <;> decide +kernel
    · cases orientation <;> decide_cbv
    · cases orientation <;> simp [orientedRule, linked, restNames, restNamesList] at inside
  steps := fun _ _ _ _ _ _ _ _ => stepSortsIn_univ
  plain := by decide +kernel
  distinct := by
    intro equation member _
    simp only [linking, List.mem_singleton] at member
    subst member
    decide +kernel

def tagA : Pattern := .apply "Tag" [atomA]
def seenA : Pattern := .apply "Seen" [atomA]

def tagObject : ObjectTerm linking [] pSort := ⟨tagA, checkOpenPatternWellSorted_sound (by decide +kernel)⟩
def seenObject : ObjectTerm linking [] pSort := ⟨seenA, checkOpenPatternWellSorted_sound (by decide +kernel)⟩

/-- The sorted equation step `Tag(a) = Seen(a)` at the root: the query binds `y` to `b`. -/
theorem linked_step :
    SortedEquationContextStep (engineBasePremises nextEnv) linking [] pSort tagA seenA :=
  .inContext .hole (.here tagObject.2.1) (representationCompatible_apply "Tag" "Seen" [atomA] [atomA])
    (.inl ⟨1, .oriented (equation := linked) (orientation := .forward)
      (scope := orientationScope linking linked .forward pSort)
      (initialBindings := [("x", atomA)]) (finalBindings := [("y", atomB), ("x", atomA)]) (List.Mem.head _) rfl
      tagObject.2 (by decide +kernel) (.cons (.relationQuery (by decide +kernel)) (.nil _))
      (EquationSorts.orientationSorts_sound (by rw [linked_sorts]; exact List.mem_singleton_self _))
      (sortedBindings_of_check (by decide +kernel)) (restsSpliced_of_check (by decide +kernel))
      (by decide +kernel)⟩)

/-- **Positive: the equation compiles, and its compiled run moves `Tag(a)` to `Seen(a)`** at the place of `P`, exactly
as the sorted equation step does. -/
theorem linked_compiled : ∃ program, clausesOf linking ["a", "b", "Check", "Done", "Tag", "Seen"] = .ok program ∧
    Moves (premiseRelations nextEnv linking) program moves (placeRow [] pSort tagA) (placeRow [] pSort seenA) := by
  obtain ⟨program, computed⟩ :
      ∃ program, clausesOf linking ["a", "b", "Check", "Done", "Tag", "Seen"] = .ok program := ⟨_, rfl⟩
  have supplied : ∀ rule ∈ linking.terms, rule.label ∈ ["a", "b", "Check", "Done", "Tag", "Seen"] := by
    decide +kernel
  exact ⟨program, computed,
    (compiledMove_iff (signatures := signatures) linking_valid linking_choice linking_aligned
      (nextEnv_rows (language := linking) fun _ inside => inside)
      (builtinRows_sorted_of_eq_undeclared (by decide +kernel)) (nextEnv_dataRows linking)
      (linking_typesRedexes Set.univ Set.univ) linking_onObjects (suppliesChoices_of_labels supplied) computed
      (Set.mem_univ []) (Set.mem_univ pSort) (bindersClosed_univ _ _) (s := tagObject)
      (w := placeRow [] pSort seenA)).mpr
      ⟨seenObject, rfl, (.inr (.inl linked_step) : ObjectMove nextEnv linking [] pSort tagObject seenObject)⟩⟩

end Mettapedia.GSLT.Compilation.Uniform.PremiseVariableControls

#print axioms Mettapedia.GSLT.Compilation.Uniform.PremiseVariableControls.witnessed_local
#print axioms Mettapedia.GSLT.Compilation.Uniform.PremiseVariableControls.witnessing_wellFormed
#print axioms Mettapedia.GSLT.Compilation.Uniform.PremiseVariableControls.witnessed_sorted
#print axioms Mettapedia.GSLT.Compilation.Uniform.PremiseVariableControls.witnessed_compiled
#print axioms Mettapedia.GSLT.Compilation.Uniform.PremiseVariableControls.leaking_refused
#print axioms Mettapedia.GSLT.Compilation.Uniform.PremiseVariableControls.leaking_raw_step
#print axioms Mettapedia.GSLT.Compilation.Uniform.PremiseVariableControls.linked_bound_scope_not_matchSorted
#print axioms Mettapedia.GSLT.Compilation.Uniform.PremiseVariableControls.linking_wellFormed
#print axioms Mettapedia.GSLT.Compilation.Uniform.PremiseVariableControls.linked_compiled
