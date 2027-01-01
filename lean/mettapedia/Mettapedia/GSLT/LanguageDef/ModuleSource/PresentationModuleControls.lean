module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import all Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.WellSortedChecker
import all Mettapedia.GSLT.LanguageDef.WellSortedChecker
public import Mettapedia.GSLT.Parsing.LanguageDefSyntaxCompiler
import all Mettapedia.GSLT.Parsing.LanguageDefSyntaxCompiler
public import Mettapedia.GSLT.Compilation.LangDefStaticPart
import all Mettapedia.GSLT.Compilation.LangDefStaticPart
import Std.Data.String.ToNat
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char

/-! # The MeTTa presentations and the FeatureScene context rules

The ordinary projection concerns the constructors' sorts and arguments.
It retains a separate lexical interface. The basic structural parser
compiler accepts a token-valued field through its supplied lexical binding.
A vector-valued production needs the corresponding list grammar. The
companion presentation actions and executable lexers remain inputs of
the complete concrete text interpreter.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.PresentationModuleControls
open scoped Commands
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.Parsing
open Mettapedia.GSLT.Compilation
open Mettapedia.GSLT.IndexedOperational

namespace CCurrent
#module_file "../../../../../../metta/gslt/module/MeTTaCStylePresentation.module"
#module_roundtrip MeTTaCStylePresentation
end CCurrent
namespace CPrevious
#module_file "../../../../../../metta/gslt/module/MeTTaCStylePresentation-1.0.module"
#module_roundtrip MeTTaCStylePresentation
end CPrevious
namespace RhoCurrent
#module_file "../../../../../../metta/gslt/module/MeTTaRhoStylePresentation.module"
#module_roundtrip MeTTaRhoStylePresentation
end RhoCurrent
namespace RhoPrevious
#module_file "../../../../../../metta/gslt/module/MeTTaRhoStylePresentation-1.0.module"
#module_roundtrip MeTTaRhoStylePresentation
end RhoPrevious
namespace Indent
#module_file "../../../../../../metta/gslt/module/MeTTaIndentPresentation.module"
#module_roundtrip MeTTaIndentPresentation
end Indent
namespace SExpr
#module_tree "../../../../../../metta/gslt/module/MeTTaSExpressionPresentation.module" as View
example : View.lexical = MeTTaSExpressionPresentation.lexical := rfl
#module_roundtrip MeTTaSExpressionPresentation
end SExpr

#module_file "../../../../../../metta/gslt/module/FeatureScene.module"
#module_roundtrip FeatureScene

private def counts (m : ModuleData) : Option (Nat × Nat × Nat) := do
  let lang ← (elaborate [] m).toOption
  let ds ← (elaborateLexical [] m).toOption
  return (lang.terms.length,ds.length,lang.rewrites.length)

#guard counts CCurrent.MeTTaCStylePresentation.module == some (67,13,0)
#guard counts CPrevious.MeTTaCStylePresentation.module == some (66,13,0)
#guard counts RhoCurrent.MeTTaRhoStylePresentation.module == some (94,13,0)
#guard counts RhoPrevious.MeTTaRhoStylePresentation.module == some (89,13,0)
#guard counts SExpr.MeTTaSExpressionPresentation.module == some (6,5,0)
#guard counts FeatureScene.module == some (14,0,16)

def profile (language : Except Error LanguageDef.Source) (label : String) : Option (String × List TypeExpr) := do
  let lang ← language.toOption
  let r ← lang.terms.find? (·.label == label)
  return (r.category,r.params.map TermParam.typeExpr)

/-- Named blocks use two nonempty lists. The theorem syntax extends
this grammar with two constructors and a comma-separated parameter
list. Check the three additions together, including the field sorts. -/
private def indentInventory : Bool := Id.run do
  let some ds := (elaborateLexical [] Indent.MeTTaIndentPresentation.module).toOption
    | return false
  let fields := profile Indent.MeTTaIndentPresentation.language
  let separators := ds.filterMap fun d => match d with
    | .separator required cat delim => some (required,cat,delim)
    | _ => none
  let paramLists := separators.filter fun s => s.2.1 == "Parameter"
  let size := counts Indent.MeTTaIndentPresentation.module
  let exp := TypeExpr.base "Exp"
  unless fields "SBlock" == some ("Stmt",[exp,.vec (.base "Row")]) &&
      fields "OneRow" == some ("Row",[.vec (.base "Part")]) &&
      separators.contains (true,"Row",";") && separators.contains (true,"Part","") do
    return false
  match fields "STheorem", fields "ParameterType" with
  | none, none => return paramLists.isEmpty && size == some (72,17,0)
  | some headShape, some paramShape =>
    return headShape == ("Stmt",[exp,.vec (.base "Parameter"),exp]) &&
      paramShape == ("Parameter",[exp,exp]) && paramLists == [(false,"Parameter",",")] &&
      size == some (74,18,0)
  | _, _ => return false

#guard indentInventory

Module ReplacingList {
  Theory Start() { Empty Terms { Old . Program ::= [Statement]; } }
  Theory Finish() { Start() Replacements { Old => New . Program ::= [Statement]; } }
  theory Finish()
}
#module_roundtrip ReplacingList

theorem replaced_list : profile ReplacingList.language "New" = some ("Program",[.vec (.base "Statement")]) := by decide +kernel

theorem sexpr_program :
    profile SExpr.MeTTaSExpressionPresentation.language "SProgram" = some ("SProg",[.vec (.base "STop")]) := by decide +kernel

set_option cbv.maxSteps 2000000 in
theorem scalar_and_list_levels :
    profile CCurrent.MeTTaCStylePresentation.language "TplsMany" = some ("Tpls",[.base "Exp",.vec (.base "Exp")]) := by decide_cbv

theorem level_boundary :
    ["Exp", "Exp1", "Exp8", "Exp9", "Exp01", "Nine8"].map (PresentationRows.baseCategory [.coercions "Exp" 8]) =
      ["Exp","Exp","Exp","Exp9","Exp01","Nine8"] := by decide_cbv

theorem declared_token :
    (SExpr.MeTTaSExpressionPresentation.language.toOption.bind fun l => l.types.find? (·.name == "SWord")).map (·.carrier) =
      some .tokenRaw := by decide +kernel

/-- The selected file alias exposes every regex item. Both copies of
the exclusion set retain the form feed, quote and semicolon. -/
theorem escaped_token :
    let excluded := String.ofList [' ', '\t', '\n', '\r', Char.ofNat 12, '(', ')', '"', ';']
    let group := [PresentationRows.RegexItem.punctuation "(", .name "char", .punctuation "-", .punctuation "[",
      .stringLit excluded, .punctuation "]", .punctuation ")"]
    (SExpr.View.lexical.toOption.bind fun ds => ds.findSome? fun d =>
      match d with | .token "SWord" exp => some exp | _ => none) = some (group ++ group ++ [.punctuation "*"]) := by decide +kernel

set_option cbv.maxSteps 2000000 in
/-- The two variable forms in the indented grammar have distinct
token sorts even after the precedence levels are folded into Exp. -/
theorem indent_variable_sorts :
    ["EVar", "EQVar"].map (profile Indent.MeTTaIndentPresentation.language) =
      [some ("Exp", [.base "PVar"]), some ("Exp", [.base "PQuotedVar"])] := by
  decide_cbv

theorem indent_variable_tokens :
    ((elaborateLexical [] Indent.MeTTaIndentPresentation.module).toOption.map
      (List.filterMap (fun d => match d with
        | .token "PVar" expr => some (expr.take 2)
        | .token "PQuotedVar" expr => some (expr.take 2)
        | _ => none))) =
      some [[.character '$', .punctuation "("], [.character '$', .character '`']] := by
  decide +kernel

theorem indent_layout :
    ((elaborateLexical [] Indent.MeTTaIndentPresentation.module).toOption.map
      (List.filter (fun d => match d with | .layout _ | .layoutStop _ | .layoutToplevel => true | _ => false))) =
      some [.layoutToplevel,.layout [":"],.layoutStop ["else","yield"]] := by decide +kernel

def checksProgram (kind : CollType) := SExpr.MeTTaSExpressionPresentation.language.toOption.any fun l =>
  checkOpenPatternWellSorted l FreeTypeContext.empty [] (.base "SProg") (.apply "SProgram" [.collection kind [] none])

theorem formed_empty_list : checksProgram .vec = true ∧ checksProgram .hashBag = false := by decide +kernel

def parserBinding : LanguageDefSyntaxCompiler.Binding where
  literalRef text := some ("literal/" ++ text)
  lexicalSortRef c := if c = "SWord" then some "lexer/SWord" else none
  categoryRef c := "parser/" ++ c
  ruleRef label := "rule/" ++ label

def structural (label : String) : Option LanguageDefSyntaxCompiler.CompiledRule := do
  let lang ← SExpr.MeTTaSExpressionPresentation.language.toOption
  let r ← lang.terms.find? (·.label == label)
  LanguageDefSyntaxCompiler.compileRule? parserBinding r

theorem token_parser_and_list_boundary :
    (structural "SLeaf").map (·.atoms) = some [.nonterminal "argument:0" "SWord" "lexer/SWord"] ∧
    structural "SProgram" = none := by decide +kernel

/-- Without rewrite rows the ordinary object step of the static grammar
is empty. Concrete lexical/layout directives govern its text reader. -/
theorem stepFree {language : LanguageDef.Source} (relations : Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv)
    (noRewrites : language.rewrites = []) :
    StaticPart.StepFree (LangDefStaticPart.semantics relations language) := by
  have eq : LangDefStaticPart.withoutRewrites language = language := by
    cases language
    simp_all [LangDefStaticPart.withoutRewrites]
  simpa only [eq] using LangDefStaticPart.no_step relations language

def sExpressionLanguage := SExpr.View.language.toOption.get (by decide +kernel)

theorem sexpr_step_free (env : Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv) :
    StaticPart.StepFree (LangDefStaticPart.semantics env sExpressionLanguage) :=
  stepFree (language := sExpressionLanguage) env (by decide +kernel)

theorem sexpr_typed_program : OpenPatternWellSorted sExpressionLanguage FreeTypeContext.empty [] (.base "SProg")
    (.apply "SProgram" [.collection .vec [] none]) :=
  checkOpenPatternWellSorted_sound (by decide +kernel)

theorem eight_typed_step_premises :
    FeatureScene.language.toOption.map (fun l => (l.rewrites.filter (fun r => !r.premises.isEmpty)).map (·.premises)) =
      some (List.replicate 8 [.congruence (.fvar "source") (.fvar "target")]) := by decide +kernel

open Mettapedia.OSLF.MeTTaIL.ContextualStep (Step engineBasePremises mem_rewriteAt_iff_stepAt)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)

open scoped ComputedViews

def features : LanguageDef.Source := module_language_view% FeatureScene.language.toOption

theorem features_loaded : FeatureScene.language.toOption = some features := by decide +kernel

def sceneBefore : Pattern := .apply "Object" [
  .apply "ShapeOf" [.apply "Object" [.apply "Circle" [], .apply "Black" []]], .apply "White" []]
def sceneAfter : Pattern := .apply "Object" [.apply "Circle" [], .apply "White" []]

/-- The selected source rule actually projects a nested shape by its
step premise; the shape and the outer colour survive at the result. -/
theorem nested_projection : Step (engineBasePremises RelationEnv.empty) features sceneBefore sceneAfter :=
  ⟨2,mem_rewriteAt_iff_stepAt.mp (by decide_cbv)⟩

open Lean Elab Command in
run_cmd
  activateScoped `Mettapedia.OSLF.MeTTaIL.LanguageDefDSL
  activateScoped `Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
  let env ← getEnv
  for body in ["token Empty ;", "layout stop ;", "coercions Exp -1 ;", "separator nonempty Exp ;"] do
    if (Commands.readFormat env `moduleBlock ("Terms { " ++ body ++ " }") "<presentation>").isOk then
      throwError "accepted malformed presentation declaration: {body}"

end Mettapedia.GSLT.LanguageDef.ModuleSource.PresentationModuleControls
