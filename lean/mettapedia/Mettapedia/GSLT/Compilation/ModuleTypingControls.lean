module

public import Mettapedia.GSLT.Compilation.ModuleTyping
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

/-! # Formation queries from the MeTTa S-expression presentation

An empty vector is a legal list of children in an S-expression. Changing
that vector to a bag makes this constructor ill-typed. Both conclusions
concern the Transform program obtained from the presentation file.
-/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.ModuleTyping.Controls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

section
#module_file "../../../../../metta/gslt/module/MeTTaSExpressionPresentation.module"
end

def parsed := ModuleProgram.read MeTTaSExpressionPresentation.library MeTTaSExpressionPresentation.module

set_option maxRecDepth 8192
set_option cbv.maxSteps 2000000
theorem loaded : parsed.toOption.isSome = true := by decide_cbv

def entry := parsed.toOption.get loaded

def sexpr (kind : CollType) : Pattern := .apply "SExpr" [.collection kind [] none]

theorem no_rewrites : entry.language.rewrites = [] := by decide_cbv

private theorem controls :
    SortCheckingPolicies.directAnswer? .checkWhenScoped entry.language FreeTypeContext.empty []
      (sexpr .vec) (.base "SAtom") = some true ∧
    SortCheckingPolicies.directAnswer? .checkWhenScoped entry.language FreeTypeContext.empty []
      (sexpr .hashBag) (.base "SAtom") = some false := by decide_cbv

theorem vector_accepted : ∃ fuel, Expr.sym 0 ∈ answers entry [] (sexpr .vec) (.base "SAtom") fuel :=
  (direct_iff controls.1).mp rfl

theorem bag_excluded : ¬ ∃ fuel, Expr.sym 0 ∈ answers entry [] (sexpr .hashBag) (.base "SAtom") fuel := by
  intro hit
  cases (direct_iff controls.2).mpr hit

end Mettapedia.GSLT.Compilation.ModuleTyping.Controls
