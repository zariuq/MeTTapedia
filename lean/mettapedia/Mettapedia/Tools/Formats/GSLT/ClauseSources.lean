module

public import Mettapedia.Tools.Formats.GSLT.SourceFiles
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualInputs
public import Mettapedia.GSLT.LanguageDef.ModuleSource.WrittenPage

/-!
# Reading a source file in the notation of its declarations

The syntax service supplies candidate productions. The grammar reads
the declarations before they can be used to read a clause. The second
grammar reading has the same constructor vocabulary, with the clauses
written out using their application and binder forms.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Tools.Formats.GSLT.ClauseSources

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (Decode)

def elaborate (r : ModuleGrammar.Reader) (page : ClauseWords.Page) (raw : Atom)
    (scope : ClauseWords.SyntaxScope := []) :
    Decode ClauseWords.Output := do
  let (_,docs) ← ContextualInputs.Guided.check r ⟨[],page.notation⟩ ⟨[],raw⟩
  page.read docs.main scope

theorem from_declarations {r page raw scope o} (read : elaborate r page raw scope = .ok o) :
    ∃ docs, r.Parses ⟨[],page.notation⟩ docs ∧ page.read docs.main scope = .ok o := by
  unfold elaborate at read
  cases h : ContextualInputs.Guided.check r ⟨[],page.notation⟩ ⟨[],raw⟩ with
  | error err => simp [h,bind,Except.bind] at read
  | ok pair =>
    obtain ⟨p,docs⟩ := pair
    exact ⟨docs,(ContextualInputs.Guided.checked _ _ _ h).1,by simpa [h,bind,Except.bind] using read⟩

/-- The vocabulary of a concrete page comes from the applications
in its import graph. The library stores original text alongside the
grammar-checked declaration trees, before any clauses are read. -/
def imported (input : ModuleGrammar.Files String) (docs : ModuleGrammar.Files Atom) :
    Nat → Atom → Decode ClauseWords.SyntaxScope
  | 0,_ => throw "cyclic notation import"
  | n+1,tree => do
    let (_,items :: _) ← LbnfDecode.node tree | throw "missing imports"
    let mut names := []
    for row in ← LbnfDecode.list items do
      let ("MImport",[source,q]) ← LbnfDecode.node row | throw "malformed import"
      let key ← LbnfDecode.token source
      let qualifier ← LbnfDecode.token q
      let some child := docs.library.lookup key | throw s!"missing notation of {key}"
      let some source := input.library.lookup key | throw s!"missing source of {key}"
      let page ← ClauseWords.page source
      let scope ← page.vocabularies child (← imported input docs n child)
      names := names ++ scope.map fun (name,v) => (qualifier ++ "." ++ name,v)
    return names

def read (r : ModuleGrammar.Reader) (root file : System.FilePath) (roots : List System.FilePath := []) :
    IO (ClauseWords.Output × Atom) := do
  let source ← IO.FS.readFile file
  let ordinary : Option Atom ← try
    pure (some (← CheckJudgmentSources.readTree root file))
  catch _ => pure none
  if let some raw := ordinary then return (⟨source,[],none⟩,raw)
  let page ← IO.ofExcept (ClauseWords.page source)
  let vocabulary ← CheckJudgmentSources.readText root page.notation
  let (input,docs) ← SourceFiles.resolveWith file vocabulary roots fun dep => do
    let original ← IO.FS.readFile dep
    let child ← IO.ofExcept (ClauseWords.page original)
    let raw ← CheckJudgmentSources.readText root child.notation
    let (_,checked) ← IO.ofExcept (ContextualInputs.Guided.check r ⟨[],child.notation⟩ ⟨[],raw⟩)
    return (original,checked.main)
  let scope ← IO.ofExcept (imported input docs (input.library.length + 1) vocabulary)
  let written ← IO.ofExcept (elaborate r page vocabulary scope)
  return (written,← CheckJudgmentSources.readText root written.text)

/-- Imported clauses are read with their own declarations. Always pair
their expanded text with its tree in the input to the grammar. -/
def resolveImports (r : ModuleGrammar.Reader) (root file : System.FilePath)
    (tree : Atom) (roots : List System.FilePath) :
    IO (ModuleGrammar.Files String × ModuleGrammar.Files Atom) :=
  SourceFiles.resolveWith file tree roots fun dep => do
    let (page,raw) ← read r root dep roots
    if let (owner,error) :: _ := page.errors then
      throw (IO.userError s!"{dep.fileName.getD "input"} {owner}: {error}")
    return (page.text,raw)

#print axioms from_declarations

end Mettapedia.Tools.Formats.GSLT.ClauseSources
