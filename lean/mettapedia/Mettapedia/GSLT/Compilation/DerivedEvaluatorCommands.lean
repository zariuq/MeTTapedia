module

public import Mettapedia.GSLT.Compilation.EvaluatorRoundTrip
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public import Lean.Elab.Command
public meta import Mettapedia.GSLT.Compilation.EvaluatorRoundTrip
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public meta import Lean.Elab.Command

public meta section

/-! # Emitting a derived evaluator as a checked module file

After `#module_file`, the command `#derive_evaluator X "declaration"`
compiles the selected entry and rereads the printed machine. The optional
`to "file.module"` saves it after the comparison succeeds. The paths in
these two commands are relative to the enclosing Lean source.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DerivedEvaluator.Commands
open Lean Elab Command Meta

def compileError : ModuleProgram.Error → String
  | .source e => reprStr e
  | .presentation => "generated presentation fails the Transform presentation checks"
  | .sort ty => s!"generated control state fails the sort checks at {reprStr ty}"
  | .lowering why => s!"Transform rule lowering: {reprStr why}"

def frameError : EvaluationMachineLowering.Refusal → String
  | .source failure => reprStr failure
  | .focusSlot head i => s!"strict operand {i} of {head} has no base sort"
  | .unlocatedRule rule => s!"no base result sort on rule {rule}"
  | .compiler failure => compileError failure

def message : DerivedEvaluator.Error → String
  | .syntax msg => msg
  | .guestHead rule => "recursive premise installation requires a declared constructor at the head of " ++ rule
  | .evaluation failure => frameError failure
  | .dispatch (.syntax msg) => msg
  | .dispatch (.presentation e) => reprStr e
  | .dispatch .entry => "dispatch requires a selected module entry"
  | .dispatch (.operation name sort args) => s!"expected constructor {name} with inputs {args} and result {sort}"
  | .dispatch .indistinctGuards => "guard verdict constructors must be distinct"
  | .dispatch (.machine e) => frameError e

scoped syntax (name := deriveEvaluatorCommand)
  "#derive_evaluator " ident str (" using " "[" str,* "]")? (" to " str)? : command

@[command_elab deriveEvaluatorCommand] unsafe def deriveEvaluatorCommandImpl : CommandElab := fun stx => do
  let `(command| #derive_evaluator $base:ident $text:str $[using [$atoms:str,*]]? $[to $dest:str]?) := stx | throwUnsupportedSyntax
  let modName ← liftCoreM (realizeGlobalConstNoOverload (mkIdent (base.getId ++ `module)))
  let libName ← liftCoreM (realizeGlobalConstNoOverload (mkIdent (base.getId ++ `library)))
  -- `evalExpr` evaluates through a `meta` auxiliary, so modules defined earlier in the same
  -- Lean module (by `#module_file`) can be read; `evalConst` would require them to be `meta`.
  let mod ← liftTermElabM (Meta.evalExpr LanguageDef.ModuleSource.ModuleData
    (mkConst ``LanguageDef.ModuleSource.ModuleData) (mkConst modName))
  let lib ← liftTermElabM (Meta.evalExpr ModuleProgram.Library
    (mkConst ``ModuleProgram.Library) (mkConst libName))
  let names := atoms.toList.flatMap fun xs => xs.getElems.toList.map (·.getString)
  let out ← match DerivedEvaluator.compile lib mod text.getString names with
    | .error reason => throwError (message reason)
    | .ok value => pure value
  let rendered := out.moduleText
  let reread ← LanguageDef.ModuleSource.Commands.readModuleText rendered "generated evaluation machine"
  let entry ← match ModuleProgram.read [] reread with
    | .error e => throwError "generated machine round trip: {reprStr e}"
    | .ok result => pure result
  unless samePresentation entry out.entry do
    throwError "printed machine has a different binding declaration, presentation or relation signature"
  if let some path := dest then
    let here := (System.FilePath.mk (← getFileName)).parent.getD "."
    IO.FS.writeFile (here / path.getString) rendered
  logInfo m!"{base.getId}: {out.target.entry.language.rewrites.length} machine rules, {out.target.clauses.length} Transform clauses"

end Mettapedia.GSLT.Compilation.DerivedEvaluator.Commands

end
