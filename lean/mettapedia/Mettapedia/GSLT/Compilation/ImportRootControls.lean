module

public import Mettapedia.GSLT.Compilation.ModuleProgram
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader

public meta import Mettapedia.GSLT.Compilation.ModuleProgram
import all Mettapedia.GSLT.Compilation.ModuleProgram
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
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
public import Lean.Elab.Command
public meta import Lean.Elab.Command
@[expose] public section

/-! # Source-relative imports and explicit external roots

The authored oriented ρ-calculus resolves its universal-algebra dependency
from a supplied directory. The filesystem examples distinguish two
independent syntax modules with the same basename and with the same raw
spelling in different parent modules.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ImportRootControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open LanguageDef.ModuleSource

namespace Oriented
#module_tree "../../../../../metta/gslt/module/OrientedRho.module" as Input using ["../../../artifacts/upstream-authoring-20261008"]

theorem sole_dependency : Input.library = [("UnivAlg.module",UnivAlg.module)] := rfl

def compiled : Option Nat := do
  let entry ← (ModuleProgram.read Input.library Input.module).toOption
  let out ← (ModuleProgram.compileAt Input.library Input.module (.base "Proc") (entry.language.terms.map (·.label))).toOption
  return out.clauses.length

#guard compiled == some 300
#guard Input.language.toOption.any (fun l => l.rewrites.length == 4 && l.equations.length == 14)
end Oriented

open Lean Elab Command

private meta def expectLoadError (file : System.FilePath) (roots : List System.FilePath) (descriptions : List String) :
    CommandElabM Unit := do
  let saved ← get
  let outcome ← try
    let _ ← Loader.loadTree file roots
    pure none
  catch err =>
    pure (some (← err.toMessageData.toString))
  set saved
  let some message := outcome | throwError "expected module load to fail"
  unless descriptions.all (message.contains ·) do throwError "unexpected loader diagnostic: {message}"

private def leaf (m t sort : String) : String :=
  s!"Module {m} \{ Theory {t}() \{ Empty Types \{ {sort}; } } theory {t}() }"

run_cmd
  IO.FS.withTempDir fun folder => do
    let main := folder / "source"
    let one := folder / "first"
    let two := folder / "second"
    for d in [main / "a", main / "b",main / "@module", one, two] do IO.FS.createDirAll d
    IO.FS.writeFile (main/"a"/"Syntax.module") (leaf "AlphaSyntax" "LeftOnly" "LeftSort")
    IO.FS.writeFile (main/"b"/"Syntax.module") (leaf "BetaSyntax" "RightOnly" "RightSort")
    IO.FS.writeFile (main/"a"/"A.module")
      "import \"Syntax.module\" as s\nModule FirstBranch { Theory Read() { s.LeftOnly() } theory Read() }"
    IO.FS.writeFile (main/"b"/"B.module")
      "import \"Syntax.module\" as s\nModule SecondBranch { Theory Read() { s.RightOnly() } theory Read() }"
    IO.FS.writeFile (two/"Base.module") (leaf "ExternalBase" "Data" "ExternalSort")
    IO.FS.writeFile (one/"External.module")
      "import \"Base.module\" as x\nModule External { Theory Read() { x.Data() } theory Read() }"
    IO.FS.writeFile (main/"Syntax.module") (leaf "RootSyntax" "Home" "RootSort")
    IO.FS.writeFile (main/"@module"/"0") (leaf "UserKey" "Data" "UserSort")
    IO.FS.writeFile (main/"Root.module")
      "import \"a/A.module\" as a\nimport \"b/B.module\" as b\nimport \"a/Syntax.module\" as l\nimport \"b/Syntax.module\" as r\nimport \"External.module\" as e\nimport \"Syntax.module\" as h\nimport \"@module/0\" as u\nModule PathGraph { Theory Forward() { a.Read() \\/ b.Read() } Theory Backward() { b.Read() \\/ a.Read() } Theory Direct() { r.RightOnly() \\/ l.LeftOnly() } Theory ViaRoot() { e.Read() } Theory Home() { h.Home() \\/ u.Data() } theory Forward() }"
    let root := quote (main/"Root.module").toString
    elabCommand (← `(command| #module_tree $root:str as $(mkIdent `Graph):ident using [$(quote one.toString):str, $(quote two.toString):str]))

    for (d,which) in [(main,"Local"),(one,"One"),(two,"Two")] do
      IO.FS.writeFile (d/"Conflict.module") (leaf which "T" which)
    let preferred ← Loader.importPath main "Conflict.module" [one,two]
    unless (← IO.FS.realPath preferred) == (← IO.FS.realPath (main/"Conflict.module")) do
      throwError "the sibling must take precedence"
    let repeated ← Loader.importPath main "Base.module" [two,two/"."]
    unless (← IO.FS.realPath repeated) == (← IO.FS.realPath (two/"Base.module")) do
      throwError "equivalent roots should resolve to one file"

    IO.FS.writeFile (main/"a"/"Missing.module")
      "import \"NoSuchSource.module\" as x\nModule Missing { Theory T() { x.T() } theory T() }"
    expectLoadError (main/"a"/"Missing.module") [one,two] ["NoSuchSource.module"]
    IO.FS.writeFile (main/"a"/"Ambiguous.module")
      "import \"Conflict.module\" as x\nModule Ambiguous { Theory T() { x.T() } theory T() }"
    expectLoadError (main/"a"/"Ambiguous.module") [one,two]
      ["ambiguous module import", (one/"Conflict.module").toString, (two/"Conflict.module").toString]
    IO.FS.writeFile (main/"CycleA.module")
      "import \"CycleB.module\" as b\nModule CycleA { Theory T() { b.T() } theory T() }"
    IO.FS.writeFile (one/"CycleB.module")
      "import \"CycleA.module\" as a\nModule CycleB { Theory T() { a.T() } theory T() }"
    expectLoadError (main/"CycleA.module") [one,main] ["cyclic module import","CycleA.module"]
    IO.FS.writeFile (one/"SameName.module") (leaf "Duplicate" "T" "Leaf")
    IO.FS.writeFile (main/"RootSame.module")
      "import \"SameName.module\" as y\nModule Duplicate { Theory T() { y.T() } theory T() }"
    expectLoadError (main/"RootSame.module") [one] ["conflicting module name Duplicate"]

def sortsOf (which : String) := (elaborateTheory Graph.library Graph.module [which]).toOption.map (·.typeNames)

theorem both_orders :
    sortsOf "Forward" = some ["LeftSort","RightSort"] ∧ sortsOf "Backward" = some ["RightSort","LeftSort"] ∧
    sortsOf "Direct" = some ["RightSort","LeftSort"] := by decide +kernel

theorem transitive_roots : sortsOf "ViaRoot" = some ["ExternalSort"] := by decide +kernel

theorem written_key_precedence : sortsOf "Home" = some ["RootSort","UserSort"] := by decide +kernel

theorem original_spellings :
    (Graph.module.imports.map (·.file)) = ["a/A.module","b/B.module","a/Syntax.module","b/Syntax.module","External.module","Syntax.module","@module/0"] ∧
    (FirstBranch.module.imports.map (·.file)) = ["Syntax.module"] ∧
    (SecondBranch.module.imports.map (·.file)) = ["Syntax.module"] := by decide +kernel

end Mettapedia.GSLT.Compilation.ImportRootControls

end
