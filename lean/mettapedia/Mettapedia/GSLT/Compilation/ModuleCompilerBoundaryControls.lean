module

public import Mettapedia.GSLT.Compilation.ModuleCompilerBoundary
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.Compilation.DeterministicSegments

import all Mettapedia.GSLT.Compilation.ModuleCompilerBoundary
import all Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import all Mettapedia.OSLF.MeTTaIL.ReferenceStepExecution
import all Batteries.Data.List.Basic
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
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-!
# Authored presentations outside the ordinary compiler fragment

Three readings share the same binder permutation. The premise-free equation
compiles. The directed rewrite and the conditional equation both elaborate
with declarations, and fail different inspections of those declarations.
A second control exhibits a collection-typed binder in an unrelated sort.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 3000000
set_option maxRecDepth 8192

namespace Mettapedia.GSLT.Compilation.ModuleCompilerBoundaryControls

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open ReferenceStep (Step readsByCapture)
open DeterministicSegments (successors successors_exact)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.EquationSemantics (readsRaw SortedEquationInstance)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (SortedStep)
open ContextualStep (BasePremiseEvaluator)
open ReflectiveCanonical (matchPatternForRule)
open ReflectiveSubstitution (applyBindingsForRule)
open ScopedEquationExecution (orientedRule)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.Compilation.Uniform
open CompiledGSLT
open WellFormedCheck
open scoped Commands
open scoped ComputedViews

open Mettapedia.OSLF.MeTTaIL.LanguageDefDSL in
Module CompilerBoundary {
  Theory Grammar() {
    Types { Proc; Name; }
    Terms {
      "Nil" . |- "nil" : Proc;
      "Out" . c:Name, v:Name |- c "!" v : Proc;
      "Nu" . ^p:[Name -> Proc] |- "nu" p : Proc;
    }
  }
  Theory Equation() { Grammar()
    Equations { Exchange . P:Proc |- "Nu"(^x."Nu"(^y.P)) = "Nu"(^y."Nu"(^x.P)); }
  }
  Theory Rewrite() { Grammar()
    Rewrites { Exchange . P:Proc |- "Nu"(^x."Nu"(^y.P)) ~> "Nu"(^y."Nu"(^x.P)); }
  }
  Theory Conditional() { Grammar()
    Equations { Exchange . P:Proc | "Ready"("Nil") |-
      "Nu"(^x."Nu"(^y.P)) = "Nu"(^y."Nu"(^x.P)); }
  }
  Theory Plain() { Grammar()
    Terms { "Start" . |- "start" : Proc; }
    Rewrites { Finish : "Start" ~> "Nil"; }
  }
  Theory UnrelatedBinder() { Plain()
    Types { Other; }
    Terms { "Hide" . ^p:[HashBag(Proc) -> Other] |- "hide" p : Other; }
  }
  theory Equation()
}

def atEntry (name : String) : ModuleData :=
  { CompilerBoundary.module with entry := some ([name], []) }

def procSort : TypeExpr := .base "Proc"

def prepare (name : String) := ModuleProgram.compileAt [] (atEntry name) procSort []

private def inventory (name : String) : Option (List LogicRelationDecl × LanguageDef.Source) :=
  (ModuleProgram.read [] (atEntry name)).toOption.map fun entry => (entry.signatures, entry.language)

private def plainLanguage : LanguageDef.Source :=
  module_language_view% (elaborate [] (atEntry "Plain")).toOption

private def equationLanguage : LanguageDef.Source :=
  module_language_view% (elaborate [] (atEntry "Equation")).toOption

private theorem emitted {name : String} {language : LanguageDef.Source}
    (read : inventory name = some ([], language))
    (checked : checks [] language.eraseBinderMetadata procSort [] = true) :
    ∃ out, prepare name = .ok out := by
  cases found : ModuleProgram.read [] (atEntry name) with
  | error reason => simp [inventory, found, Except.toOption] at read
  | ok entry =>
      have fields : entry.signatures = [] ∧ entry.language = language := by
        simpa [inventory, found, Except.toOption] using read
      apply (ModuleProgram.accepted_iff [] (atEntry name) procSort []).mpr
      exact ⟨entry, found, by simpa only [fields.1, fields.2] using checked⟩

theorem plain_and_equation_admitted :
    (∃ out, prepare "Plain" = .ok out) ∧ (∃ out, prepare "Equation" = .ok out) :=
  ⟨emitted (language := plainLanguage) (by decide +kernel) (by decide_cbv),
    emitted (language := equationLanguage) (by decide +kernel) (by decide_cbv)⟩

def rewriteLanguage : LanguageDef.Source :=
  module_language_view% (elaborate [] (atEntry "Rewrite")).toOption

def conditionalLanguage : LanguageDef.Source :=
  module_language_view% (elaborate [] (atEntry "Conditional")).toOption

private theorem refused {name : String} {language : LanguageDef.Source}
    (read : (ModuleProgram.read [] (atEntry name)).toOption.map (·.language) = some language)
    (check : checkCompilable language.eraseBinderMetadata = false) :
    prepare name = .error .presentation := by
  cases found : ModuleProgram.read [] (atEntry name) with
  | error reason => simp [found, Except.toOption] at read
  | ok entry =>
      have same : entry.language = language := by simpa [found, Except.toOption] using read
      simp [prepare, ModuleProgram.compileAt, ModuleProgram.Entry.compileAt, found, presentationChecks, same, check]

theorem declared_forms_refused :
    prepare "Rewrite" = .error .presentation ∧ prepare "Conditional" = .error .presentation :=
  ⟨refused (language := rewriteLanguage) (by decide +kernel) (by decide_cbv),
    refused (language := conditionalLanguage) (by decide +kernel) (by decide_cbv)⟩

def nu (p : Pattern) : Pattern := .apply "Nu" [.lambda none p]

def before : Pattern := nu (nu (.apply "Out" [.bvar 0, .bvar 1]))
def after : Pattern := nu (nu (.apply "Out" [.bvar 1, .bvar 0]))

theorem rewrite_reads :
    (elaborate [] (atEntry "Rewrite")).toOption = some rewriteLanguage ∧ rewriteLanguage.validate = [] := by
  decide +kernel

theorem rewrite_has_real_exchange :
    OpenPatternWellSorted rewriteLanguage FreeTypeContext.empty [] procSort before ∧
      OpenPatternWellSorted rewriteLanguage FreeTypeContext.empty [] procSort after ∧
      before ≠ after ∧ Step RelationEnv.empty rewriteLanguage.eraseBinderMetadata before after := by
  refine ⟨checkOpenPatternWellSorted_sound (by decide_cbv),
    checkOpenPatternWellSorted_sound (by decide_cbv), by decide_cbv, ?_⟩
  have listed : successors RelationEnv.empty rewriteLanguage.eraseBinderMetadata 1 before = some [after] :=
    by decide +kernel
  exact (successors_exact listed _).mpr (List.mem_singleton_self _)

theorem rewrite_fails_capture :
    ∃ rule ∈ rewriteLanguage.eraseBinderMetadata.rewrites,
      readsByCapture rule = false ∧ checkRuleCompilable rule = false := by
  refine ⟨rewriteLanguage.eraseBinderMetadata.rewrites[0]'(by decide_cbv), List.getElem_mem _, ?_⟩
  decide_cbv

/-- The capture-based sorted step lacks the reference permutation. Extending
the emitter alone would still leave these source semantics different. -/
theorem sorted_rewrite_drops_permutation (base : BasePremiseEvaluator) :
    ¬ SortedStep base rewriteLanguage.eraseBinderMetadata FreeTypeContext.empty [] procSort before after := by
  let language := rewriteLanguage.eraseBinderMetadata
  let row := language.rewrites[0]'(by decide_cbv)
  let bindings : Match.Bindings := [("P", .apply "Out" [.bvar 0, .bvar 1])]
  have allRules : language.rewrites = [row] := by decide_cbv
  have premiseFree : row.premises = [] := by decide_cbv
  have matchedExactly : matchPatternForRule language row before = [bindings] := by decide_cbv
  have captureResult : applyBindingsForRule language row bindings = before := by decide_cbv
  rintro ⟨_, step⟩
  cases step with
  | rule member matched premises _ _ _ result =>
      have isRow := List.mem_singleton.mp (allRules ▸ member)
      simp only [isRow, premiseFree] at premises
      cases premises
      simp only [isRow] at matched result
      change _ ∈ matchPatternForRule language row before at matched
      rw [matchedExactly] at matched
      rw [List.mem_singleton.mp matched] at result
      have same : before = after := captureResult.symm.trans result
      exact rewrite_has_real_exchange.2.2.1 same

theorem conditional_reads :
    (elaborate [] (atEntry "Conditional")).toOption = some conditionalLanguage ∧ conditionalLanguage.validate = [] := by
  decide +kernel

theorem conditional_equation_fails_declared_premises :
    ∃ equation ∈ conditionalLanguage.eraseBinderMetadata.equations,
      readsRaw equation = false ∧ equation.premises ≠ [] ∧
      EquationRules.orientationEmitted conditionalLanguage.eraseBinderMetadata equation .forward = true ∧
      EquationRules.orientationDeclaredReads equation .forward = false := by
  refine ⟨conditionalLanguage.eraseBinderMetadata.equations[0]'(by decide_cbv), List.getElem_mem _, ?_⟩
  decide_cbv

/-- In the current sorted semantics even an evaluator that satisfies the
guard cannot produce a declared instance of this equation. -/
theorem conditional_has_no_sorted_instance (base : BasePremiseEvaluator)
    (bound : List TypeExpr) (type : TypeExpr) (source target : Pattern) :
    ¬ SortedEquationInstance base conditionalLanguage.eraseBinderMetadata bound type source target := by
  let language := conditionalLanguage.eraseBinderMetadata
  let row := language.equations[0]'(by decide_cbv)
  have inventory : language.equations = [row] := by decide_cbv
  have declaration : readsRaw row = false := by decide_cbv
  have guarded : row.premises ≠ [] := by decide_cbv
  rintro ⟨_, instance'⟩
  cases instance' with
  | oriented member raw _ _ _ _ _ _ _ =>
      have isRow := List.mem_singleton.mp (inventory ▸ member)
      simp [isRow, declaration] at raw
  | declared member _ premiseFree _ _ _ _ _ _ _ =>
      have isRow := List.mem_singleton.mp (inventory ▸ member)
      exact guarded (isRow ▸ premiseFree)

def guardedOrientation : LanguageDef.Source :=
  let language := conditionalLanguage.eraseBinderMetadata
  let row := language.equations[0]'(by decide_cbv)
  { language with equations := [], rewrites := [orientedRule row .forward] }

def ready : RelationEnv :=
  ⟨fun name _ => if name = "Ready" then [[.apply "Nil" []]] else []⟩

/-- In the reference rule relation, the guarded orientation exchanges the
binders when the guard has its stated answer. An empty provider gives no result. -/
theorem guarded_orientation_checks_its_premise :
    Step ready guardedOrientation before after ∧ ¬ Step RelationEnv.empty guardedOrientation before after := by
  have listed : successors ready guardedOrientation 1 before = some [after] := by decide +kernel
  have empty : successors RelationEnv.empty guardedOrientation 1 before = some [] := by decide +kernel
  exact ⟨(successors_exact listed _).mpr (List.mem_singleton_self _),
    fun h => List.not_mem_nil ((successors_exact empty _).mp h)⟩

theorem binder_at_unrelated_sort_refused :
    (match prepare "UnrelatedBinder" with | .error (.sort _) => true | _ => false) = true := by
  decide_cbv

theorem binder_at_unrelated_sort_is_only_failed_gate :
    ((ModuleProgram.read [] (atEntry "UnrelatedBinder")).toOption.map fun entry =>
      let language := entry.language.eraseBinderMetadata
      presentationChecks entry.signatures language [] &&
        TypesRedexesCheck.checkTypesRedexesOn entry.signatures language
          (TypesRedexesCheck.stepSorts language procSort) &&
        language.equations.all (checkEquationOnObjects language (TypesRedexesCheck.stepSorts language procSort)) &&
        !checkBindersClosed language procSort).getD false = true := by decide_cbv

end Mettapedia.GSLT.Compilation.ModuleCompilerBoundaryControls

end
