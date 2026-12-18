module

public import Mettapedia.GSLT.Compilation.Correctness.MovementExecution
public import Mettapedia.Validation.GSLT.OverlappingVisits

/-!
# Simultaneous readings of two collection rewrites

The first rewrite has two independent bag positions. The second
has one. Each position can use the literal bag or one of its three
declared embeddings. All 64 combinations must be reconstructible.
A selection with a missing, extra or out-of-range index is refused.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.OverlappingDeclarations

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleGrammar (Files)
open LbnfDecode (Decode)
open ModuleGrammar.Movements (Assembly)

def label : Pattern → Option String
  | .collection .hashBag _ _ => some "literal"
  | .apply op _ => some op
  | _ => none

def signatureOf (s : Assembly) : Option (String × String × String) := do
  let [first,second] := s.typed.signature.rules | none
  guard (first.body.label = "Retain" ∧ second.body.label = "Eat")
  guard (first.body.context.isEmpty && second.body.context.isEmpty)
  let .rewriting l r := first.body.goal | none
  let .rewriting k (.apply "Empty" []) := second.body.goal | none
  return (← label l,← label r,← label k)

def carriers := ["literal","Soup","Left","Right"]

def all : List (String × String × String) := do
  return (← carriers,← carriers,← carriers)

def inspect (files : Files Atom) : Decode Nat := do
  let src ← Movements.read files.main ["Open"]
  let p ← ModuleGrammar.Movements.collect ⟨[],src⟩
  let choices := p.menu 0
  unless choices.map List.length == [16,4] do throw "unexpected number of bag positions"
  let indices := (choices.map fun xs => List.range xs.length).sections
  let forms := indices.filterMap fun xs => (p.issue 0 xs).bind signatureOf
  unless forms.length == 64 && forms.eraseDups.length == 64 && all.all forms.contains do
    throw "a collection presentation was lost, duplicated or changed"
  unless [[0],[0,0,0],[16,0],[0,4]].all (fun ix => (p.issue 0 ix).isNone) do
    throw "an invalid declaration address was accepted"
  unless (p.first 0).any (fun s => (signatureOf s).any forms.contains) do
    throw "inspection chose an unavailable reading"
  return forms.length

def verify : Decode Nat := do
  let some reader := ModuleGrammar.Notation.moduleReader | throw "no grammar"
  let some docs := reader.packed ⟨[],OverlappingVisits.first⟩ 4096 some | throw "incomplete packed chart"
  if docs.isEmpty then throw "no syntax reading"
  return (← docs.mapM (fun d => inspect d.2)).sum

end Mettapedia.Validation.GSLT.OverlappingDeclarations
