import Mettapedia.GSLT.Compilation.FiniteInference.RegularSupportSemantics

/-! # A retry process with two absorbing outcomes

Five authored rewrite rows present the support of a three-state kernel.
The type checker, compiler, physical commit monitor and exact probability
calculation all use the same presentation. A probability is assigned to
each existing successor, including the retry self-loop.
-/
namespace Mettapedia.GSLT.Compilation.FiniteInference.RetryProcess

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises)
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical (matchPatternForRule)
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution (applyBindingsForRule)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope SortedEquationContextStep)
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.Compilation.Uniform
open Mettapedia.InformationTheory

private def label (i : Fin 3) := if i = 0 then "Retry" else if i = 1 then "Arrived" else "Trap"
private def term (i : Fin 3) : Pattern := .apply (label i) []
private def state : TypeExpr := .base "State"
private def links : List (Fin 3 × Fin 3) := [(0,0),(0,1),(0,2),(1,1),(2,2)]

private def rewrite (edge : Fin 3 × Fin 3) : RewriteRule where
  name := label edge.1 ++ "To" ++ label edge.2
  typeContext := []
  premises := []
  left := term edge.1
  right := term edge.2

def language : LanguageDef where
  name := "RetryProcess"
  types := [TypeDecl.plain "State"]
  terms := [0,1,2].map fun (i : Fin 3) => {label := label i, category := "State", params := [], syntaxPattern := []}
  equations := []
  rewrites := links.map rewrite

theorem verified : CompiledGSLT.RunsAsSortedGSLT RelationEnv.empty language language state [] :=
  CompiledGSLT.compile_correct rfl (signatures := []) (by decide +kernel)
    (fun _ mem => absurd mem List.not_mem_nil) (EquationRules.Controls.empty_dataRows _)

def object (i : Fin 3) : ObjectTerm language [] state := by
  have check : ∀ k : Fin 3, Mettapedia.GSLT.LanguageDef.RestAwareTyping.checkSchemaHasType
      language FreeTypeContext.empty [] (term k) state = true := by decide +kernel
  have typed := (Mettapedia.GSLT.LanguageDef.RestAwareTyping.checkSchemaHasType_sound (check i)).forget
  exact ⟨term i, typed,by rfl,by rfl,typed.isWellScopedAt⟩

private theorem matcher (i j k : Fin 3) :
    matchPatternForRule language (rewrite (i,j)) (term k) = if i = k then [[]] else [] := by
  revert k j i
  decide +kernel

private theorem rule_result (i j : Fin 3) :
    applyBindingsForRule language (rewrite (i,j)) [] = term j := by
  revert j i
  decide +kernel

private theorem fires (x y : Fin 3) (edge : (x,y) ∈ links) :
    SortedStep (engineBasePremises RelationEnv.empty) language FreeTypeContext.empty [] state (term x) (term y) := by
  refine ⟨1,.rule (rule := rewrite (x,y)) (scope := BinderScope.empty) (initialBindings := []) (finalBindings := [])
    (List.mem_map.mpr ⟨_,edge,rfl⟩) (by rw [matcher,ite_eq_left rfl]; simp) (.nil []) (ruleTyping_of_check ?_)
    (sortedBindings_of_check rfl) (restsSpliced_of_check rfl) (rule_result _ _)⟩
  have all : ∀ i j : Fin 3, checkRuleTyping language (rewrite (i,j)) BinderScope.empty state = true := by decide +kernel
  exact all x y

private theorem no_equation {s t : Pattern} :
    ¬ SortedEquationContextStep (engineBasePremises RelationEnv.empty) language [] state s t := by
  intro placed
  cases placed with
  | inContext _ _ _ generator =>
    have bad := TypedEquations.notFree_of_sortedGenerator generator
    exact Bool.noConfusion (show true = false from bad)

theorem support (x : Fin 3) (v : ObjectTerm language [] state) :
    TypedEquations.ObjectMove RelationEnv.empty language [] state (object x) v ↔
      ∃ y, 0 < ExactFirstPassage.Controls.retry x y ∧ object y = v := by
  have weights (i j : Fin 3) : (i,j) ∈ links ↔ 0 < ExactFirstPassage.Controls.retry i j := by
    fin_cases i <;> fin_cases j <;> decide +kernel
  constructor
  · rintro (⟨_,h⟩ | eq | eq)
    · cases h with
      | rule mem matched prems _ _ _ result =>
        obtain ⟨⟨i,j⟩,edge,rfl⟩ := List.mem_map.mp mem
        change _ ∈ matchPatternForRule language (rewrite (i,j)) (term x) at matched
        rw [matcher] at matched
        split at matched
        · rename_i source
          subst i
          obtain rfl := List.mem_singleton.mp matched
          cases prems
          exact ⟨j,(weights x j).mp edge,Subtype.ext ((rule_result _ _).symm.trans result)⟩
        · contradiction
    · exact (no_equation eq).elim
    · exact (no_equation eq).elim
  · rintro ⟨y,positive,rfl⟩
    exact .inl (fires x y ((weights x y).mpr positive))

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic (SState)
open RuleSyntax.Machines (ReadsBag)
open DemandTransformation (current runRules)
open RegularFirstPassage.Controls (ordered accepted)
open ExactFirstPassage.Controls (retry valid)

private def row (i : Fin 3) := CompiledMoveObservations.Language.row language [] state (object i)
private def letter (x : Expr) : Fin 3 := if x = row 0 then 0 else if x = row 1 then 1 else 2

private theorem letter_row : ∀ i : Fin 3, letter (row i) = i := by decide +kernel

private def observe (first second : Fin 3) : DFA (Fin 3) (Fin 3) where
  step := ordered first second
  start := 0
  accept := {q | q = 2}

private instance (first second : Fin 3) : DecidablePred (· ∈ (observe first second).accept) :=
  fun q => inferInstanceAs (Decidable (q = 2))

def CanObserve (first second : Fin 3) : Prop :=
  ∃ p, EquationRules.compile language [] = .ok (runRules p EquationRules.moves) ∧
    ∀ (physical : SState Nat), ReadsBag physical {current (row 0)} →
      CommittedStopping.physicalAccepts (DemandRules.premiseRelations RelationEnv.empty language)
        p EquationRules.moves physical (row 0) letter (observe first second)

/-- The installed program can publish Retry and subsequently Arrived.
From any physical representation of Retry, the reverse observation is
impossible for the program supplied by the same public compiler. -/
theorem physical_order :
    CanObserve 0 1 ∧ ∃ p, EquationRules.compile language [] = .ok (runRules p EquationRules.moves) ∧
      ∀ physical : SState Nat, ReadsBag physical {current (row 0)} →
        ¬ CommittedStopping.physicalAccepts (DemandRules.premiseRelations RelationEnv.empty language)
          p EquationRules.moves physical (row 0) letter (observe 1 0) := by
  let K := ExactFirstPassage.realRows retry valid
  have rep : ExactFirstPassage.Represents retry K := fun _ _ => rfl
  have audit (first second : Fin 3) (v : ℚ)
      (fired : Relation.ReflTransGen Transform.Firing
        {Transform.Fact.running (Instruction.compile (ExactFirstPassage.request
          (RegularFirstPassage.table retry (ordered first second)) (RegularFirstPassage.goal accepted)
          (RegularFirstPassage.start (ordered first second) 0 0))) []} {.answer (.value v)}) :
      ∃ p, EquationRules.compile language [] = .ok (runRules p EquationRules.moves) ∧
        ∀ physical : SState Nat, ReadsBag physical {current (row 0)} →
          (0 < v ↔ CommittedStopping.physicalAccepts (DemandRules.premiseRelations RelationEnv.empty language)
            p EquationRules.moves physical (row 0) letter (observe first second)) := by
    obtain ⟨p,ar,hp,ha,exactRun⟩ := RegularSupportSemantics.compiled verified [] nil_mem_collectionFreeContexts_empty
      object retry K rep support letter (observe first second) 0
    have deltas : (fun q x => (observe first second).step q (letter
        (CompiledMoveObservations.Language.row language [] state (object x)))) = ordered first second := by
      funext q x
      change ordered first second q (letter (row x)) = _
      rw [letter_row]
    rw [deltas] at ha
    have formed := RegularFirstPassage.stochastic retry (ordered first second) valid
    change ExactFirstPassage.compile? (RegularFirstPassage.table retry (ordered first second))
      (RegularFirstPassage.goal accepted) (RegularFirstPassage.start (ordered first second) 0 0) = some ar at ha
    obtain rfl := Option.some.inj (by simpa only [ExactFirstPassage.compile?,ite_eq_left formed] using ha)
    exact ⟨p,hp,fun physical represented => exactRun Nat physical represented v fired⟩
  obtain ⟨p,hp,pos⟩ := audit 0 1 (2/3) RegularFirstPassage.Controls.ordered_firings.1
  obtain ⟨q,hq,neg⟩ := audit 1 0 0 RegularFirstPassage.Controls.ordered_firings.2
  exact ⟨⟨p,hp,fun physical h => (pos physical h).mp (by norm_num)⟩,
    q,hq,fun physical h possible => (lt_irrefl _) ((neg physical h).mpr possible)⟩

end Mettapedia.GSLT.Compilation.FiniteInference.RetryProcess
