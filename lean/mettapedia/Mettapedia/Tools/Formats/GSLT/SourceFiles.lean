module

public import Mettapedia.Tools.Formats.GSLT.ModuleTree
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader.Resolution
public import Mettapedia.GSLT.LanguageDef.ModuleSource.SuppliedNotation

/-! # File access and external notation for the module reader -/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Tools.Formats.GSLT.SourceFiles

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (Decode)

def parse (text : String) : Decode (List Atom) := do
  let forms ← Mettapedia.Languages.MeTTa.PLeaTTa.Source.Runtime.parseProgram text
  forms.mapM CheckJudgmentSources.importAtom

def readNotation (value : String) : Decode (Option IndexedSource.Notation) := do
  let [.expression rows] ← parse value | throw "expected a tuple of definitions"
  SuppliedNotation.read rows

/-- Resolve a parsed root after its local selectors have been read.
An unavailable import does not erase the named theories in this file. -/
def resolveWith (file : System.FilePath) (tree : Atom) (roots : List System.FilePath)
    (load : System.FilePath → IO (String × Atom)) :
    IO (ModuleGrammar.Files String × ModuleGrammar.Files Atom) := do
  let mut agenda := [(file,tree)]
  let mut seen : List (String × System.FilePath) := []
  let mut inputs := []
  let mut syntaxTrees := []
  while !agenda.isEmpty do
    let (parent,doc) :: rest := agenda | break
    agenda := rest
    let (_,items :: _) ← IO.ofExcept (LbnfDecode.node doc)
      | throw (IO.userError "module without an import list")
    for item in ← IO.ofExcept (LbnfDecode.list items) do
      let ("MImport",[name,_]) ← IO.ofExcept (LbnfDecode.node item)
        | throw (IO.userError "malformed module dependency")
      let key ← IO.ofExcept (LbnfDecode.token name)
      -- The native compiler searches the importing directory first, then
      -- the ordered library. The chosen file is checked by both readers.
      let candidates := (parent.parent.getD ".") :: roots
      let some dir ← candidates.findM? fun folder => (folder / key).pathExists
        | throw (IO.userError s!"missing dependency {key}")
      let dep ← IO.FS.realPath (dir / key)
      if let some previous := seen.lookup key then
        unless previous == dep do throw (IO.userError s!"ambiguous import key {key}")
      else
        let (source,child) ← load dep
        seen := (key,dep) :: seen
        inputs := (key,source) :: inputs
        syntaxTrees := (key,child) :: syntaxTrees
        agenda := (dep,child) :: agenda
  return (⟨inputs.reverse,← IO.FS.readFile file⟩,⟨syntaxTrees.reverse,tree⟩)

def resolveImports (root file : System.FilePath) (tree : Atom) (roots : List System.FilePath) :
    IO (ModuleGrammar.Files String × ModuleGrammar.Files Atom) :=
  resolveWith file tree roots fun dep => do
    return (← IO.FS.readFile dep,← CheckJudgmentSources.readTree root dep)

def sourceFiles (root file : System.FilePath) (roots : List System.FilePath := []) :
    IO (ModuleGrammar.Files String × ModuleGrammar.Files Atom) := do
  resolveImports root file (← CheckJudgmentSources.readTree root file) roots

end Mettapedia.Tools.Formats.GSLT.SourceFiles
