module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.LayerOrigins
public import Mettapedia.GSLT.LanguageDef.ModuleSource.HandedArguments

/-!
# Resource layers over inherited declarations

The application plan supplies the order of the inherited declarations.
A shared instance contributes once, and two independent uses contribute
twice. A layer replaces those rewrites, so the resulting theory has a
fresh body and does not inherit the original, freely usable actions.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Layers

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (Decode node list token)
open Judgments.Notation (makeNode makeList)
open Judgments.Notation.Short (span)

open Origins (Declaration)

/-- An operation in a toll has access to the judgment signs of the
theory it charges. Use the same reading as in a movement. -/
def signs (rows : List Atom) : Decode (List Atom) := do
  let mut known := []
  let mut out := #[]
  for entry in rows do
    match ← node entry with
    | ("BJudgments",[js]) =>
      known := (← Judgments.Handed.read (← list js)) ++ known
      out := out.push entry
    | ("BLayer",[word,name,body,tolls]) =>
      let clauses ← (← list tolls).mapM DefinitionSyntax.clauses
      let prices ← clauses.flatten.mapM (Judgments.Handed.movement known)
      out := out.push (makeNode "Block" "BLayer" (span entry)
        [word,name,body,makeList "[RewriteRow]" (span tolls) prices])
    | _ => out := out.push entry
  return out.toList

def priceOwner (prior : List Declaration) (item : Atom) : Decode Atom := do
  let ("MTheory",[name,params,body]) ← node item | throw "expected a theory declaration"
  let visible ← (Origins.expression prior signs [] body).run' 0
  let first :: more := visible.rows | throw "a layer must declare a pair"
  let grouped := makeNode "Expr" "MBlocks" (span body) [first,makeList "[Block]" (span body) more]
  return makeNode "TheoryDecl" "MTheory" (span item) [name,params,grouped]

def selected (items : List Atom) : Decode (List Atom) := do
  unless items.any Origins.contains do return items
  let mut prior := #[]
  let mut out := #[]
  for item in items do
    let body ← if Origins.contains item then priceOwner prior.toList item else pure item
    prior := prior.push (← ParametricAssembly.theory body)
    out := out.push body
  return out.toList

theorem plain {items : List Atom} (no : items.any Origins.contains = false) :
    selected items = .ok items := by
  simp [selected,no,pure,Except.pure]

#print axioms plain

end Mettapedia.GSLT.LanguageDef.ModuleSource.Layers
