module

/-
Module: Mettapedia.Languages.MeTTa.PLeaTTa.Proofs.OpenOrderedStep
Purpose: First concrete source-to-observation witness connecting the
  independent ordered open-substitution semantics to the sealed machine.
Trusted boundary: none
Main exports: aliasIf_translates, aliasIf_compiles, aliasIf_finalizes,
  aliasIf_compiles_fresh,
  aliasIf_reference_runs, aliasIf_executable_steps,
  aliasIf_source_to_observation
-/
public import Mettapedia.Languages.MeTTa.PLeaTTa.PeTTaSpec.OpenOrdered
public import Mettapedia.Languages.MeTTa.PLeaTTa.Proofs.PrologCoreAdequacy
public import Mettapedia.Languages.MeTTa.PLeaTTa.Proofs.CompilerFreshness
public import Mettapedia.Languages.MeTTa.PLeaTTa.Proofs.CompilerTypedSharedResultAdequacy

public meta import Mettapedia.Languages.MeTTa.PLeaTTa.PeTTaSpec.OpenOrdered
import all Mettapedia.Languages.MeTTa.PLeaTTa.PeTTaSpec.OpenOrdered
public meta import Mettapedia.Languages.MeTTa.PLeaTTa.Proofs.PrologCoreAdequacy
import all Mettapedia.Languages.MeTTa.PLeaTTa.Proofs.PrologCoreAdequacy
public meta import Mettapedia.Languages.MeTTa.PLeaTTa.Proofs.CompilerFreshness
import all Mettapedia.Languages.MeTTa.PLeaTTa.Proofs.CompilerFreshness
public meta import Mettapedia.Languages.MeTTa.PLeaTTa.Proofs.CompilerTypedSharedResultAdequacy
import all Mettapedia.Languages.MeTTa.PLeaTTa.Proofs.CompilerTypedSharedResultAdequacy
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
public section

namespace Mettapedia.Languages.MeTTa.PLeaTTa.OpenOrderedStep

open Mettapedia.Languages.MeTTa.PLeaTTa.Source (Atom Subst GroundingTable)
open Mettapedia.Languages.MeTTa.PLeaTTa.CompilerAdequacy
open Mettapedia.Languages.MeTTa.PLeaTTa.ObservationAgreement
open Mettapedia.Languages.MeTTa.PLeaTTa.OpenBindingAgreement
open Mettapedia.Languages.MeTTa.PLeaTTa.CompilerFreshness
open Mettapedia.Languages.MeTTa.PLeaTTa.PrologCoreAdequacy
open Mettapedia.Languages.MeTTa.PLeaTTa.PeTTaSpec.PrologCore
open Mettapedia.Languages.MeTTa.PLeaTTa.PeTTaSpec.PrologCore.OpenSubstitution
open Mettapedia.Languages.MeTTa.PLeaTTa.PeTTaSpec.PrologCore.OpenOrdered

/-- The independent translator state with no source-defined translator
hooks. -/
def emptyTranslatorState : TranslatorState := ⟨fun _ => False⟩

/-- The executable compiler environment corresponding to an empty source
world. -/
def emptyCompilerEnv : CEnv := mkEnv (fun _ => false) [] [] []

/-- A two-argument `if` whose selected branch returns a locally bound
variable.  Pinned `build_branch/4` shares that variable with the surrounding
result before condition execution. -/
def aliasIfSource (value : Int) : Atom :=
  .expr [.sym "if", .gnd (.bool true),
    .expr [.sym "let", .var "x", .gnd (.int value), .var "x"]]

/-- Independent result identity allocated for `aliasIfSource`. -/
def aliasIfReferenceQuery : Term := .variable (.generated 0)

/-- Independent normalized target emitted for `aliasIfSource`. -/
def aliasIfReferenceGoals (value : Int) :
    List PeTTaSpec.PrologCore.Goal :=
  [.unify (.variable (.source "x")) aliasIfReferenceQuery,
   .ifThenElse (.identical (.atom "true") (.atom "true"))
     (.conjunction
       [.unify (.variable (.source "x")) (.integer value)])
     .fail]

/-- The ordered open substitution returned by the independent execution. -/
def aliasIfReferenceAnswer (value : Int) : Substitution :=
  [(.generated 0, .integer value),
   (.source "x", .variable (.generated 0))]

/-- Executable result variable allocated for `aliasIfSource`. -/
def aliasIfExecutableQuery : Atom := .var "_q0"

private def aliasIfRawThenGoals (value : Int) : List Mettapedia.Languages.MeTTa.PLeaTTa.Goal :=
  [Mettapedia.Languages.MeTTa.PLeaTTa.Goal.eq (.var "x") (.gnd (.int value))]

private def aliasIfThenGoals (value : Int) : List Mettapedia.Languages.MeTTa.PLeaTTa.Goal :=
  [Mettapedia.Languages.MeTTa.PLeaTTa.Goal.eq aliasIfExecutableQuery (.gnd (.int value))]

private def aliasIfElseGoals : List Mettapedia.Languages.MeTTa.PLeaTTa.Goal :=
  [Mettapedia.Languages.MeTTa.PLeaTTa.Goal.eq (.sym "True") (.sym "False")]

private def aliasIfRawConditional (value : Int) : Mettapedia.Languages.MeTTa.PLeaTTa.Goal :=
  Mettapedia.Languages.MeTTa.PLeaTTa.Goal.ite (.sym "True")
    (aliasIfExecutableQuery, aliasIfRawThenGoals value)
    (aliasIfExecutableQuery, aliasIfElseGoals)
    aliasIfExecutableQuery

private def aliasIfConditional (value : Int) : Mettapedia.Languages.MeTTa.PLeaTTa.Goal :=
  Mettapedia.Languages.MeTTa.PLeaTTa.Goal.ite (.sym "True")
    (aliasIfExecutableQuery, aliasIfThenGoals value)
    (aliasIfExecutableQuery, aliasIfElseGoals)
    aliasIfExecutableQuery

private def aliasIfTail (value : Int) : List Mettapedia.Languages.MeTTa.PLeaTTa.Goal :=
  [aliasIfConditional value]

/-- Exact executable goal stream produced by the public compiler. -/
def aliasIfExecutableGoals (value : Int) : List Mettapedia.Languages.MeTTa.PLeaTTa.Goal :=
  aliasIfTail value

/-- Raw proof-surface goals before source-facing alias finalization. -/
def aliasIfRawExecutableGoals (value : Int) : List Mettapedia.Languages.MeTTa.PLeaTTa.Goal :=
  Mettapedia.Languages.MeTTa.PLeaTTa.Goal.compileAlias (.var "x") aliasIfExecutableQuery ::
    [aliasIfRawConditional value]

/-- The independent pinned translator relation derives the normalized alias
prefix and ordered conditional body. -/
theorem aliasIf_translates (value : Int) :
    TranslatesExpr emptyTranslatorState 0 (aliasIfSource value)
      aliasIfReferenceQuery (aliasIfReferenceGoals value) 1 := by
  simpa [emptyTranslatorState, aliasIfSource, aliasIfReferenceQuery,
    aliasIfReferenceGoals] using
    (translates_ifThen_variable_alias emptyTranslatorState 0 "x" value
      (by simp [emptyTranslatorState])
      (by simp [emptyTranslatorState]))

/-- The raw executable compiler proof surface produces the exact pre-finalizer
goal stream related by `aliasIf_translates`; this is not a proof-only
compiler. -/
theorem aliasIf_compiles (value : Int) :
    compileExpr emptyCompilerEnv 0 (aliasIfSource value) =
      .ok (aliasIfExecutableQuery, aliasIfRawExecutableGoals value, 1) := by
  unfold compileExpr
  have fuelEq : compilerFuel (aliasIfSource value) + 64 = 640 := by
    simp [compilerFuel, aliasIfSource, Atom.size]
  rw [fuelEq]
  have conditionCompiled :
      compileExprFuel 637 emptyCompilerEnv 0 (.gnd (.bool true)) =
        .ok (.sym "True", [], 0) := by
    rw [show 637 = 636 + 1 by omega, compileExprFuel.eq_4]
    rfl
  have patternCompiled :
      compileExprFuel 634 emptyCompilerEnv 0 (.var "x") =
        .ok (.var "x", [], 0) := by
    rw [show 634 = 633 + 1 by omega, compileExprFuel.eq_2]
  have valueCompiled :
      compileExprFuel 634 emptyCompilerEnv 0 (.gnd (.int value)) =
        .ok (.gnd (.int value), [], 0) := by
    rw [show 634 = 633 + 1 by omega, compileExprFuel.eq_4]
    rfl
  have bodyCompiled :
      compileExprFuel 634 emptyCompilerEnv 0 (.var "x") =
        .ok (.var "x", [], 0) := patternCompiled
  have letCompiled :
      compileExprFuel 637 emptyCompilerEnv 0
          (.expr [.sym "let", .var "x", .gnd (.int value), .var "x"]) =
        .ok (.var "x", aliasIfRawThenGoals value, 0) := by
    exact compileExprFuel_let_eq 634 emptyCompilerEnv 0
      (.var "x") (.gnd (.int value)) (.var "x")
      (.var "x") (.gnd (.int value)) (.var "x")
      [] [] [] 0 0 0 (by rfl) patternCompiled valueCompiled bodyCompiled
  have branchCompiled :
      compileBranch aliasIfExecutableQuery
          (.var "x", aliasIfRawThenGoals value) =
        ([Mettapedia.Languages.MeTTa.PLeaTTa.Goal.compileAlias (.var "x") aliasIfExecutableQuery],
         (aliasIfExecutableQuery, aliasIfRawThenGoals value)) := by
    rfl
  have compiled := compileExprFuel_ifThen_eq 637 emptyCompilerEnv 0
    (.gnd (.bool true))
    (.expr [.sym "let", .var "x", .gnd (.int value), .var "x"])
    (.sym "True") (.var "x") [] (aliasIfRawThenGoals value)
    [Mettapedia.Languages.MeTTa.PLeaTTa.Goal.compileAlias (.var "x") aliasIfExecutableQuery]
    0 0 (aliasIfExecutableQuery, aliasIfRawThenGoals value)
    (by rfl) conditionCompiled letCompiled branchCompiled
  change compileExprFuel 640 emptyCompilerEnv 0 (aliasIfSource value) =
    .ok (aliasIfExecutableQuery, aliasIfRawExecutableGoals value, 1) at compiled
  exact compiled

/-- Translation-time sharing is solved globally and its marker is erased
before the source-facing compiler exposes executable goals. -/
theorem aliasIf_finalizes (value : Int) :
    finalizeCompiledExpression aliasIfExecutableQuery
        (aliasIfRawExecutableGoals value) 1 =
      .ok (aliasIfExecutableQuery, aliasIfExecutableGoals value, 1) := by
  have aliasExact :
      unifyTopExact (.var "x") aliasIfExecutableQuery =
        some [("x", aliasIfExecutableQuery)] :=
    Mettapedia.Languages.MeTTa.PLeaTTa.CompilerTypedSharedResultAdequacy.unifyTopExact_fresh_variable
      "x" aliasIfExecutableQuery
      (by simp [aliasIfExecutableQuery, Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.occurs])
  unfold finalizeCompiledExpression
  simp only [aliasIfRawExecutableGoals, collectCompileAliasesGoals,
    collectCompileAliasesGoal]
  rw [show collectCompileAliasesGoal (aliasIfRawConditional value) = [] by
    rfl]
  simp only [List.append_nil]
  unfold resolveCompileAliases
  simp only [List.foldlM_cons, subst_nil]
  rw [aliasExact]
  change Except.ok
    (subst [("x", aliasIfExecutableQuery)] aliasIfExecutableQuery,
      substCompiledGoals [("x", aliasIfExecutableQuery)]
        (eraseCompileAliasesGoals
          [.compileAlias (.var "x") aliasIfExecutableQuery,
            aliasIfRawConditional value]),
      1) =
        .ok (aliasIfExecutableQuery, aliasIfExecutableGoals value, 1)
  simp [eraseCompileAliasesGoals, eraseCompileAliasesGoal,
    aliasIfRawConditional, aliasIfRawThenGoals, aliasIfExecutableGoals,
    aliasIfTail, aliasIfConditional, aliasIfThenGoals, aliasIfExecutableQuery,
    aliasIfElseGoals, substCompiledGoals, substCompiledGoal,
    Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.lookup, subst, substN]

/-- The source-facing compiler wrapper used by executable loaders produces
the finalized alias-free stream for this non-colliding family. -/
theorem aliasIf_compiles_fresh (value : Int) :
    compileExprFresh emptyCompilerEnv 0 (aliasIfSource value) =
      .ok (aliasIfExecutableQuery, aliasIfExecutableGoals value, 1) := by
  unfold compileExprFresh
  rw [show compilerFreshCounterForAtom 0 (aliasIfSource value) = 0 by
    simp [compilerFreshCounterForAtom, compilerSeedHighWaterAtom,
      compilerSeedHighWaterNames, compilerSeedHighWaterName,
      compilerGeneratedIndex?, aliasIfSource, Atom.vars]]
  rw [aliasIf_compiles value]
  change finalizeCompiledExpression aliasIfExecutableQuery
      (aliasIfRawExecutableGoals value) 1 =
    .ok (aliasIfExecutableQuery, aliasIfExecutableGoals value, 1)
  exact aliasIf_finalizes value

/-- The independent result and ordered goal stream are related to the exact
raw compiler output by the general adequacy relations.  `aliasIf_finalizes`
separately connects that raw stream to the public source-facing output. -/
theorem aliasIf_compiler_agrees (value : Int) :
    TermAgrees aliasIfReferenceQuery aliasIfExecutableQuery ∧
    GoalsAgree (aliasIfReferenceGoals value)
      (aliasIfRawExecutableGoals value) := by
  have environmentAgreement :
      EnvAgrees emptyTranslatorState emptyCompilerEnv := by
    refine ⟨?_⟩
    intro name
    simp [emptyTranslatorState, emptyCompilerEnv, mkEnv]
  obtain ⟨internal, executableGoals, compiled, termAgreement,
      goalsAgreement⟩ :=
    compileExpr_initial_sound emptyCompilerEnv environmentAgreement
      (aliasIf_translates value)
  have resultEquality :
      (internal, executableGoals, 1) =
        (aliasIfExecutableQuery, aliasIfRawExecutableGoals value, 1) :=
    Except.ok.inj (compiled.symm.trans (aliasIf_compiles value))
  cases resultEquality
  exact ⟨termAgreement, goalsAgreement⟩

/-- The source variable used by this composition witness is genuinely fresh
from the generated result identity under the executable naming projection. -/
theorem aliasIf_variable_encoding_injective :
    EncodingInjectiveOn [.source "x", .generated 0] := by
  exact source_generated_encoding_injective_of_seed
    (aliasIfSource 0) 0 0 "x"
    (by simp [aliasIfSource, Atom.vars])
    (by
      simp [compilerFreshCounterForAtom, compilerSeedHighWaterAtom,
        compilerSeedHighWaterNames, compilerSeedHighWaterName,
        compilerGeneratedIndex?, aliasIfSource, Atom.vars])

/-- Ordered call-free execution of the independent normalized target.  The
answer bag retains the explicit alias and its later value binding. -/
theorem aliasIf_reference_runs (value : Int) :
    RunsAll NoCalls [] (aliasIfReferenceGoals value)
      [aliasIfReferenceAnswer value] := by
  let aliasState : Substitution :=
    [(.source "x", .variable (.generated 0))]
  let resultState : Substitution :=
    [(.generated 0, .integer value),
      (.source "x", .variable (.generated 0))]
  have aliasUnifies : Unifies []
      (.variable (.source "x")) (.variable (.generated 0)) aliasState :=
    unifies_empty_distinct_alias _ _
      (LogicVar.source_ne_generated "x" 0)
  have valueUnifies : Unifies aliasState
      (.variable (.source "x")) (.integer value) resultState :=
    unifies_alias_source_with_integer _ _ value
  have conditionRun : Runs NoCalls aliasState
      (.identical (.atom "true") (.atom "true")) [aliasState] :=
    .identicalSuccess aliasState _ _ (by rfl)
  have bodyAll : RunsAll NoCalls aliasState
      [.unify (.variable (.source "x")) (.integer value)] [resultState] := by
    exact .cons aliasState _ [] [resultState] [resultState]
      (.unifySuccess aliasState resultState _ _ valueUnifies)
      (.cons resultState [] [] [resultState] []
        (.nil resultState) (.nil []))
  have bodyRun : Runs NoCalls aliasState
      (.conjunction
        [.unify (.variable (.source "x")) (.integer value)])
      [resultState] :=
    .conjunction aliasState _ _ bodyAll
  have conditionalRun : Runs NoCalls aliasState
      (.ifThenElse (.identical (.atom "true") (.atom "true"))
        (.conjunction
          [.unify (.variable (.source "x")) (.integer value)])
        .fail)
      [resultState] :=
    .ifThenElseSuccess aliasState aliasState [] _ _ _ _ conditionRun bodyRun
  have complete : RunsAll NoCalls []
      [.unify (.variable (.source "x")) (.variable (.generated 0)),
       .ifThenElse (.identical (.atom "true") (.atom "true"))
         (.conjunction
           [.unify (.variable (.source "x")) (.integer value)])
         .fail]
      [resultState] := by
    exact .cons [] _ _ [aliasState] [resultState]
      (.unifySuccess [] aliasState _ _ aliasUnifies)
      (.cons aliasState [] _ [resultState] []
        (.cons aliasState _ [] [resultState] [resultState] conditionalRun
          (.cons resultState [] [] [resultState] []
            (.nil resultState) (.nil [])))
        (.nil _))
  simpa [aliasIfReferenceGoals, aliasIfReferenceQuery,
    aliasIfReferenceAnswer, resultState] using complete

/-- The independent answer instantiates the translated result to the branch
integer. -/
theorem aliasIf_reference_query_value (value : Int) :
    (aliasIfReferenceAnswer value).applyTerm aliasIfReferenceQuery =
      .integer value := by
  simp [aliasIfReferenceAnswer, aliasIfReferenceQuery,
    Substitution.applyTerm, Term.instantiateOne]

/-- Executable configuration initialized directly from the public compiler's
result term, goals, and next counter. -/
def aliasIfExecutableInitial (world : PWorld) (value : Int) : Conf :=
  { cur := some (aliasIfExecutableGoals value, [])
    alts := []
    world := world
    counter := 1
    qterm := aliasIfExecutableQuery }

private def resolvedBinding (value : Int) : Subst :=
  [("_q0", .gnd (.int value))]

/-- The independent answer substitution and executable resolved binding agree
on both variables used by the translated source. -/
theorem aliasIf_resolved_bindings_agree (value : Int) :
    BindingsAgreeOn (aliasIfReferenceAnswer value)
      (resolvedExecutableBinding "x" 0 value)
      (sourceGeneratedPairs "x" 0) := by
  simpa [aliasIfReferenceAnswer, resolvedReferenceBinding] using
    resolved_bindings_agree_on_pair "x" 0 value

private def finalBinding (value : Int) : Subst :=
  trimFor [] aliasIfExecutableQuery (resolvedBinding value)

private def afterChoice (world : PWorld) (value : Int) : Conf :=
  { aliasIfExecutableInitial world value with
    cur := some (aliasIfThenGoals value, []) }

private def beforeAnswer (world : PWorld) (value : Int) : Conf :=
  { afterChoice world value with
    cur := some ([], finalBinding value) }

private def answered (world : PWorld) (value : Int) : Conf :=
  { beforeAnswer world value with
      cur := none
      answers := subst (finalBinding value) aliasIfExecutableQuery ::
        (beforeAnswer world value).answers
      answerKeys := PersistentSubst.atomExactKey
          (subst (finalBinding value) aliasIfExecutableQuery) ::
        (beforeAnswer world value).answerKeys
      answerKeys_sound := by
        simp only [List.map_cons]
        rw [(beforeAnswer world value).answerKeys_sound] }

private def terminal (world : PWorld) (value : Int) : Conf :=
  pull (answered world value)

private theorem chosen_branch (value : Int) :
    iteBranchGoals aliasIfExecutableQuery
        (aliasIfExecutableQuery, aliasIfThenGoals value) =
      aliasIfThenGoals value := by
  unfold iteBranchGoals
  change (if (Atom.var "_q0" == Atom.var "_q0") = true then
      aliasIfThenGoals value
    else Mettapedia.Languages.MeTTa.PLeaTTa.Goal.eq (.var "_q0") (.var "_q0") ::
      aliasIfThenGoals value) = aliasIfThenGoals value
  rw [ite_eq_left (by decide)]

private theorem unify_result_value (value : Int) :
    unifyB [] aliasIfExecutableQuery (.gnd (.int value)) =
      some (resolvedBinding value) := by
  change unifyB [] (.var "_q0") (.gnd (.int value)) =
    some [("_q0", .gnd (.int value))]
  have resultLookup : Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.lookup [] "_q0" = none := by
    simp [Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.lookup]
  have resultFresh :
      "_q0" ∉ (subst [] (.gnd (.int value))).vars := by
    simp [Atom.vars]
  have capture := unifyB_fresh_capture [] "_q0"
    (.gnd (.int value)) resultLookup resultFresh
  simpa [resolvedBinding, Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.compose] using capture

private def resolvedTopological (value : Int) :
    SubstTopological (resolvedBinding value) :=
  unifyB_topological [] aliasIfExecutableQuery (.gnd (.int value))
    (resolvedBinding value) emptySubstTopological (unify_result_value value)

private theorem final_query_value (value : Int) :
    subst (finalBinding value) aliasIfExecutableQuery =
      .gnd (.int value) := by
  have preserved := subst_trimFor_eq_of_topological []
    aliasIfExecutableQuery (resolvedBinding value)
    (resolvedTopological value) aliasIfExecutableQuery
    (by
      intro name hmem
      simp only [aliasIfExecutableQuery, Atom.vars,
        List.mem_singleton] at hmem
      subst name
      exact isTrimRoot_qterm_var [] "_q0")
  have resolved : subst (resolvedBinding value) aliasIfExecutableQuery =
      .gnd (.int value) := by
    apply subst_var_of_lookup_closed
    · simp [resolvedBinding, Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.lookup]
    · simp [Atom.vars]
  exact preserved.trans resolved

private theorem choice_step (program : Prog) (grounding : GroundingTable)
    (world : PWorld) (value : Int) :
    Step program grounding (aliasIfExecutableInitial world value)
      (afterChoice world value) := by
  have step := Step.ite_true (prog := program) (gt := grounding)
    (aliasIfExecutableInitial world value) (.sym "True")
    (aliasIfExecutableQuery, aliasIfThenGoals value)
    (aliasIfExecutableQuery, aliasIfElseGoals)
    aliasIfExecutableQuery [] [] (by rfl) (by simp)
  rw [chosen_branch] at step
  simpa [afterChoice, aliasIfExecutableInitial, aliasIfExecutableGoals,
    aliasIfTail,
    aliasIfConditional] using step

private theorem value_step (program : Prog) (grounding : GroundingTable)
    (world : PWorld) (value : Int) :
    Step program grounding (afterChoice world value)
      (beforeAnswer world value) := by
  have step := Step.eq_ok (prog := program) (gt := grounding)
    (afterChoice world value) aliasIfExecutableQuery (.gnd (.int value)) []
    [] (resolvedBinding value) (by rfl) (unify_result_value value)
  simpa [beforeAnswer, afterChoice, aliasIfExecutableInitial,
    finalBinding] using step

private theorem answer_step (program : Prog) (grounding : GroundingTable)
    (world : PWorld) (value : Int) :
    Step program grounding (beforeAnswer world value)
      (terminal world value) := by
  have step := Step.answer (prog := program) (gt := grounding)
    (beforeAnswer world value) (finalBinding value) (by rfl)
  simpa [terminal, answered, beforeAnswer, afterChoice,
    aliasIfExecutableInitial] using step

private theorem terminal_is_terminal (world : PWorld) (value : Int) :
    Terminal (terminal world value) := by
  simp [Terminal, terminal, answered, beforeAnswer, afterChoice,
    aliasIfExecutableInitial, pull, pullAuxTracked, pullAux]

private theorem terminal_answer_values (world : PWorld) (value : Int) :
    (terminal world value).answerValues = [.gnd (.int value)] := by
  rw [terminal, pull_answerValues]
  simp [answered, beforeAnswer, afterChoice,
    aliasIfExecutableInitial, Conf.answerValues, final_query_value]

/-- The sealed executable machine follows the alias-finalized conditional,
takes the true branch, and publishes exactly the selected integer.  Program
and grounding parameters are arbitrary because this call-free trace cannot
consult either oracle. -/
theorem aliasIf_executable_steps (program : Prog)
    (grounding : GroundingTable) (world : PWorld) (value : Int) :
    ∃ final,
      StepStar program grounding (aliasIfExecutableInitial world value)
          final ∧
      Terminal final ∧
      final.answerValues = [.gnd (.int value)] := by
  refine ⟨terminal world value, ?_, terminal_is_terminal world value,
    terminal_answer_values world value⟩
  exact .tail _ _ _ (choice_step program grounding world value)
    (.tail _ _ _ (value_step program grounding world value)
      (.tail _ _ _ (answer_step program grounding world value)
        (.refl _)))

/-- First concrete composition witness across the independent translator,
the public executable compiler, ordered open-substitution execution, and the
sealed small-step machine.  This theorem is deliberately one parametric
source family, not a universal `if` adequacy claim. -/
theorem aliasIf_source_to_observation (program : Prog)
    (grounding : GroundingTable) (world : PWorld) (value : Int) :
    TranslatesExpr emptyTranslatorState 0 (aliasIfSource value)
        aliasIfReferenceQuery (aliasIfReferenceGoals value) 1 ∧
    compileExprFresh emptyCompilerEnv 0 (aliasIfSource value) =
        .ok (aliasIfExecutableQuery, aliasIfExecutableGoals value, 1) ∧
    TermAgrees aliasIfReferenceQuery aliasIfExecutableQuery ∧
    GoalsAgree (aliasIfReferenceGoals value)
        (aliasIfRawExecutableGoals value) ∧
    finalizeCompiledExpression aliasIfExecutableQuery
        (aliasIfRawExecutableGoals value) 1 =
      .ok (aliasIfExecutableQuery, aliasIfExecutableGoals value, 1) ∧
    EncodingInjectiveOn [.source "x", .generated 0] ∧
    BindingsAgreeOn (aliasIfReferenceAnswer value)
        (resolvedExecutableBinding "x" 0 value)
        (sourceGeneratedPairs "x" 0) ∧
    RunsAll NoCalls [] (aliasIfReferenceGoals value)
        [aliasIfReferenceAnswer value] ∧
    TermAgrees
        ((aliasIfReferenceAnswer value).applyTerm aliasIfReferenceQuery)
        (.gnd (.int value)) ∧
    ∃ final,
      StepStar program grounding (aliasIfExecutableInitial world value)
          final ∧
      Terminal final ∧
      final.answerValues = [.gnd (.int value)] := by
  refine ⟨aliasIf_translates value, aliasIf_compiles_fresh value,
    (aliasIf_compiler_agrees value).1,
    (aliasIf_compiler_agrees value).2,
    aliasIf_finalizes value,
    aliasIf_variable_encoding_injective,
    aliasIf_resolved_bindings_agree value,
    aliasIf_reference_runs value, ?_,
    aliasIf_executable_steps program grounding world value⟩
  rw [aliasIf_reference_query_value]
  exact .integer value

end Mettapedia.Languages.MeTTa.PLeaTTa.OpenOrderedStep

end
