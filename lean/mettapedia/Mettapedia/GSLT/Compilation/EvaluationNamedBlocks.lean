module

public import Mettapedia.GSLT.Compilation.EvaluationAddressedExecution
public import Mettapedia.GSLT.Control.NamedEvaluationStrategy

/-! # Named Strategy blocks on the public addressed evaluator -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAddressedClauses
open Control.AuthoredEvaluation (DerivationError Spec)
open LanguageDef.ModuleSource (Module ApplicationPolicy elaborate)
open EvaluationAuthoredScopedRule (BuildError)
open Control.AuthoredEvaluation.Named (Block StrategyBlock)

/-- A named block and a positional strategy use the same validated machine
and clause compiler once their declarations have been resolved. -/
def compileAtLanguage (l : Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef.Source) (target : String) (block : StrategyBlock) :
    Except BuildError Compiled := do
  let spec ← (Control.AuthoredEvaluation.Named.resolveStrategy target l block).mapError (BuildError.source ∘ DerivationError.syntax)
  let m ← (Control.AuthoredEvaluation.RecursiveSearch.derive l spec).mapError .source
  compileSearch m

def entryName (src : Module) := (src.entry.map (fun p => String.intercalate "." p.1)).getD ""

def compileBlock (lib : ModuleProgram.Library) (src : Module) (block : StrategyBlock)
    (policy : ApplicationPolicy := .nominal) : Except BuildError Compiled := do
  let l ← (elaborate lib src policy).mapError (BuildError.source ∘ DerivationError.source)
  compileAtLanguage l (entryName src) block

def compileNamed (lib : ModuleProgram.Library) (src : Module) (block : Block)
    (policy : ApplicationPolicy := .nominal) := compileBlock lib src (.named block) policy

def compileStrategyTree (lib : ModuleProgram.Library) (src : Module) (tree : Mettapedia.Languages.MeTTa.OSLFCore.Atom)
    (policy : ApplicationPolicy := .nominal) : Except BuildError Compiled := do
  let block ← (Control.AuthoredEvaluation.Named.decodeStrategy tree).mapError (BuildError.source ∘ DerivationError.syntax)
  compileBlock lib src block policy

/-- Agreement of the two readers implies identical compiler output, including
the refusal of an unsupported machine or an unsupported row. -/
theorem named_eq_positional {lib : ModuleProgram.Library} {src : Module} {block : Block}
    {text : String} {policy : ApplicationPolicy} {l} {spec : Spec}
    (source : elaborate lib src policy = .ok l)
    (named : Control.AuthoredEvaluation.Named.resolve ((src.entry.map (fun p => String.intercalate "." p.1)).getD "") l block = .ok spec)
    (positional : Control.AuthoredEvaluation.read text = .ok spec) :
    compileNamed lib src block policy = compile lib src text policy := by
  simp [compileNamed,compileBlock,compileAtLanguage,entryName,Control.AuthoredEvaluation.Named.resolveStrategy,compile,Control.AuthoredEvaluation.RecursiveSearch.readModule,source,named,positional,
    Except.mapError,bind,Except.bind]

end Mettapedia.GSLT.Compilation.EvaluationAddressedClauses
