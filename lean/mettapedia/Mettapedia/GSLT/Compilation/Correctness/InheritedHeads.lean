module

public import Mettapedia.GSLT.Compilation.Correctness.DependentModules
public import Mettapedia.GSLT.LanguageDef.ModuleSource.MovementTelescopes
public import Mettapedia.GSLT.LanguageDef.ModuleSource.TheoryArguments

/-!
# A named field must not capture an inherited constructor

The simultaneous block check knows its own family and constructor names.
For a module application it also needs the term heads visible where the
block is declared. A discarded argument has to be well formed but its
names do not bind in the result. A join uses both parents' visible names.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentFormation.Inherited

open Mettapedia.GSLT.LanguageDef
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleSource
open InductiveSyntax (Family)
open DependentSignatures (declarations)
open LbnfDecode (Decode node list operator)

def permittedAt (globals : List String) (fs : List Family) : Bool :=
  permitted fs && (fs.flatMap declarations).all fun d =>
    d.arguments.all fun b => !globals.contains b.name

theorem permittedAt_iff (globals : List String) (fs : List Family) :
    permittedAt globals fs ↔ ScopedBlock fs ∧
      ∀ d ∈ fs.flatMap declarations, ∀ b ∈ d.arguments, b.name ∉ globals := by
  unfold permittedAt
  rw [Bool.and_eq_true,permitted_iff]
  generalize fs.flatMap declarations = rows
  simp

def heads (visible : List String) (row : MovementTelescopes.BlockAt) :
    Decode (List String) := do
  let raw := row.syntaxTree
  match ← node raw with
  | ("BInductives",_) =>
    let .inductives fs ← (LbnfDecode.block raw).run' (row.owner,0)
      | throw "expected an indexed family"
    unless permittedAt visible fs do throw "ill-scoped indexed block or constructor result"
    return blockNames fs ++ visible
  | ("BOperations",_) =>
    let .operations ops ← (LbnfDecode.block raw).run' (row.owner,0)
      | throw "expected operations"
    return ops.map (·.name) ++ visible
  | ("BTerms",[terms]) =>
    let mut names := visible
    for r in ← list terms do
      let (tag,fields) ← node r
      if tag.startsWith "TDecl" || tag.startsWith "TPoly" then
        let some label := fields.head? | throw "expected a constructor name"
        names := (← operator label) :: names
    return names
  | ("BReplacements",_) =>
    let .replacements rs ← (LbnfDecode.block raw).run' (row.owner,0)
      | throw "expected replacements"
    return rs.foldl (fun xs r => xs.map (fun x => if x == r.old then r.rule.label else x)) visible
  | _ => return visible

def atEntry (lib : JudgmentTelescopes.Library) :
    Nat → ParametricAssembly.Entry MovementTelescopes.BlockAt → Decode (List String)
  | 0,_ => throw "cyclic dependency between theories"
  | fuel+1,entry => do
    let mut seen : List (Nat × List String) := []
    for (link,part) in entry.nodes do
      let parents ← link.parents.mapM fun i => do
        let some names := seen.lookup i | throw "missing parent application"
        pure names
      let names ← match part with
        | .own blocks => blocks.foldlM heads parents.flatten.eraseDups
        | .imported path name => do
          let some file := lib.lookup path | throw s!"missing dependency {path}"
          atEntry lib fuel (← MovementTelescopes.selected file (some name))
      seen := (link.id,names) :: seen
    return (seen.head?.map Prod.snd).getD []

def check (lib : JudgmentTelescopes.Library) (file : Atom) (pick : Option String) :
    Decode Unit := do
  let _ ← atEntry lib (lib.length+1) (← MovementTelescopes.selected file pick)

/-- Recover just the occurrence order and the enclosing scopes. A structural
interface can be satisfied by independently supplied declarations, so the
names alone do not witness or refute that application. The indexed reader
checks the actual interface before requesting this separate scope check. -/
def scopeVisit : ParametricAssembly.Visit := fun key theory required earlier args => do
  unless args.length = required.length do throw s!"wrong number of arguments for {theory.name}"
  ParametricAssembly.enter key
    (ParametricAssembly.resolve earlier ((required.map Param.name).zip args) theory.body)

def checkScopes (lib : JudgmentTelescopes.Library) (file : Atom) (pick : Option String) :
    Decode Unit := do
  let source ← MovementTelescopes.scopedSource file pick
  let some (target,args) := (MovementTelescopes.choosing source.spine pick).entry
    | throw "missing entry theory"
  let imports ← lib.mapM fun (key,tree) => return (key,← ParametricAssembly.decompose tree)
  let scope ← TheoryArguments.bindingsWith scopeVisit imports (imports.length + 1) none source.spine
  let plan ← (ParametricAssembly.resolve (TheoryArguments.calls scope) [] (.apply target args)).run' 0
  let nodes ← plan.parts.mapM (TheoryArguments.node imports source)
  let _ ← atEntry [] 1 ⟨target,nodes,plan.checks⟩

#print axioms permittedAt_iff

end Mettapedia.GSLT.Compilation.Correctness.DependentFormation.Inherited
