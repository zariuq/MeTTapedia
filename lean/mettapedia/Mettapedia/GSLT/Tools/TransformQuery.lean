module

public import Mettapedia.GSLT.Compilation.ModuleMoveQuery
public import Mettapedia.GSLT.Compilation.ModuleReachability
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
public import Lean.Elab.Term.TermElabM
public meta import Mettapedia.GSLT.Compilation.ModuleMoveQuery
public meta import Mettapedia.GSLT.Compilation.ModuleReachability
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
public meta import Lean.Elab.Term.TermElabM

public meta section

/-! # Closed queries on the Transform program compiled from a module

The sort and both endpoints use the same grammar as an authored rule.
The object terms are checked in the empty context. The query uses the empty
external relation environment. Callers may prefix their supply with the
constructor labels of the elaborated entry.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Tools.TransformQuery
open Compilation
open LanguageDef.ModuleSource (ApplicationPolicy)
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source TypeExpr Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Lean Elab Term
open Mettapedia.OSLF.MeTTaIL.LanguageDefDSL

scoped syntax (name := endpoints) "module_endpoints% " str str str : term

@[term_elab endpoints] def elabEndpoints : TermElab := fun stx expected => do
  let `(module_endpoints% $sort:str $start:str $goal:str) := stx | throwUnsupportedSyntax
  let read (category : Name) (text : String) : TermElabM (TSyntax category) := withoutModifyingEnv do
    activateScoped `Mettapedia.OSLF.MeTTaIL.LanguageDefDSL
    activateScoped `Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
    Lean.ofExcept (LanguageDef.ModuleSource.Commands.readFormat (← getEnv) category text "<query>")
  let t ← liftMacroM (expandTypeExpr (← read `langDefTypeExpr sort.getString))
  let p ← liftMacroM (expandPattern (← read `langDefPattern start.getString))
  let q ← liftMacroM (expandPattern (← read `langDefPattern goal.getString))
  elabTerm (← `(($t, $p, $q))) expected

def reason : ModuleProgram.Error → String
  | .source e => s!"module elaboration failed: {reprStr e}"
  | .presentation => "the presentation checks failed for this supply"
  | .sort t => s!"the sort checks failed for {reprStr t}"
  | .lowering e => s!"rule compilation failed: {reprStr e}"

def endpoint (language : LanguageDef.Source) (type : TypeExpr) (term : Pattern) (side : String) :
    Except String (LanguageDef.SortedRewriting.ObjectTerm language [] type) := do
  if let some (arity,names) := (LanguageDef.ModuleSource.BinderArity.groups term).find? (fun g => g.1 != g.2) then
    throw s!"{side} supplies {names} names for a binder of arity {arity}"
  let object := term.eraseBinderMetadata
  if h : LanguageDef.WellSorted.checkOpenPatternWellSorted language
      LanguageDef.WellSorted.FreeTypeContext.empty [] type object then
    return ⟨object,LanguageDef.WellSorted.checkOpenPatternWellSorted_sound h⟩
  else throw s!"{side} is outside {reprStr type} in the empty context"

/-- Evaluate a single move or a reachability query on the compiled clauses.
For reachability, the two budgets govern demand inference and path depth. -/
def answer (lib : ModuleProgram.Library) (m : LanguageDef.ModuleSource.Module) (policy : ApplicationPolicy)
    (endpoints : TypeExpr × Pattern × Pattern) (fuel : Nat) (depth : Option Nat)
    (supply : List String) (useConstructors : Bool := false) : Except String PrefixVerdicts.Verdict := do
  let (t, fromTerm, toTerm) := endpoints
  let entry ← (ModuleProgram.read lib m policy).mapError (fun e => reason (.source e))
  let labels := if useConstructors then entry.language.terms.map (·.label) ++ supply else supply
  let out ← (entry.compileAt t labels).mapError reason
  let language := out.entry.language.eraseBinderMetadata
  let start ← endpoint language t fromTerm "source"
  let goal ← endpoint language t toTerm "target"
  return match depth with
    | none => out.askMove RelationEnv.empty [] start.val goal.val fuel
    | some n => out.reach RelationEnv.empty [] start.val goal.val fuel n

end Mettapedia.GSLT.Tools.TransformQuery

end
