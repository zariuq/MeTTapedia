module

public import Mettapedia.GSLT.Compilation.Correctness.DependentConstructorOrigins
public import Mettapedia.Validation.GSLT.DependentMovement

/-!
# Reordered constructors in indexed judgments

The source uses the constructor twice, once in the input and again
as the index of its ticket. A second constructor moves a field that
binds a variable. The display name of that variable coincides with
a constant, so the two occurrences of P have different meanings.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.DependentOrder

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleGrammar (Files)
open DependentMovement (chosen goal sourceProof accepted literal selected)

def text := include_str "../../../../../metta/gslt/examples/DependentOrder.module"

def altered := [
  ("absent argument",text.replace "\"Pair\"(\"P\"(),\"Q\"())" "\"Pair\"(\"P\"())"),
  ("extra argument",text.replace "\"Pair\"(\"P\"(),\"Q\"())" "\"Pair\"(\"P\"(),\"Q\"(),\"P\"())"),
  ("field sort",text.replace "x:Point |- \"link\"" "x:Flag |- \"link\""),
  ("unbound name",text.replace "\"Link\"(\"Q\"(),\"P\"())" "\"Pair\"(\"P\"(),\"Q\"())"),
  ("lost binder",text.replace "^b.body:[Point -> Flag]" "body:Point -> Flag")]

def refused (files : Files Atom) :=
  !(selected files "Target").isOk &&
    !(DependentJudgments.read files.library files.main (some "Target")).isOk

variable (T : Theory)

def ordinal (t : Ticket T) : Option Nat :=
  match t.citation with
  | .site i .. => some i.val
  | _ => none

def actual (t : Ticket T) (head : String) (xs : List (DependentJudgments.Term 0)) : Bool :=
  match goal T t with
  | ⟨0,_,[],.judgment q⟩ =>
    (T.judgments.get q.index).header.name == head &&
      decide (DependentJudgments.forward q.values = xs)
  | _ => false

def compare : Decode (List (String × Bool)) := do
  let old ← chosen T "Old" .nil [] []
  let mid ← chosen T "Middle" .nil [] []
  let new ← chosen T "New" .nil [] []
  let other ← chosen T "Other" .nil [] []
  let first ← chosen T "Shadow" .nil [] []
  let opened ← chosen T "Open" .nil [] []
  let closed ← chosen T "Closed" .nil [] []
  let link : DependentJudgments.Term 0 :=
    .app (.app (literal "Link") (literal "Q")) (literal "P")
  let under : DependentJudgments.Term 0 :=
    .app (.app (literal "Bind") (.lam (.app (.app (literal "Link") (literal "P")) (.var 0))))
      (literal "P")
  return [
    ("all lexical positions",T.source.sites.map (·.afterObjects) ==
      [3,3,4,5,5,5,5]),
    ("theories",T.source.sites.map (·.origin.owner) ==
      ["Base","Base","Alias","Target","Target","Target","Target"]),
    ("original applications",T.source.sites.map (·.origin.instanceIndex) == [1,1,2,0,0,0,0]),
    ("repeated answers",[old,mid,new].map (ordinal T) == [some 0,some 2,some 3]),
    ("binder alternatives",[first,opened].map (ordinal T) == [some 1,some 5]),
    ("typed input and ticket",actual T old "mark" [link,.app (literal "Issue") link]),
    ("through the alias",accepted T (goal T new) (sourceProof T old)),
    ("middle spelling",accepted T (goal T new) (sourceProof T mid)),
    ("reversed arguments",!check T (goal T new) (sourceProof T other)),
    ("bound and constant",actual T first "read" [under]),
    ("under a moved binder",accepted T (goal T opened) (sourceProof T first)),
    ("captured by the constant",!check T (goal T closed) (sourceProof T first))]

def reused : Decode (List (String × Bool)) := do
  let old ← chosen T "Old" .nil [] []
  let next ← chosen T "New" .nil [] []
  let again ← chosen T "Reused" .nil [] []
  let app : DependentJudgments.Term 0 :=
    .app (.app (literal "Pair") (literal "P")) (literal "Q")
  return [
    ("applications after extension",T.source.sites.map (·.origin.instanceIndex) == [2,2,3,1,1,1,1,0]),
    ("new Pair",actual T again "mark" [app,.app (literal "Issue") app]),
    ("new declaration",accepted T (goal T again) (sourceProof T again)),
    ("exported sorts",accepted T (goal T next) (sourceProof T old)),
    ("name reuse",!check T (goal T again) (sourceProof T old)),
    ("original head",!check T (goal T old) (sourceProof T again))]

def inspect (files : Files Atom) : Decode Nat := do
  let target ← selected files "Target"
  let reuse ← selected files "Reuse"
  let checks ← compare target
  let exported ← reused reuse
  let ordinary ← DependentJudgments.read files.library files.main (some "Reuse")
  let tests := checks ++ exported ++ [
    ("ordinary declarations",ordinary.instructions.map (·.label) ==
      reuse.source.sites.map (·.statement.name)),
    ("ordinary formation",(DependentJudgments.propose ordinary.entry (allowance ordinary.entry)
      ordinary.declarations).isSome)]
  let failures := tests.filter (!·.2)
  unless failures.isEmpty do throw s!"failed {failures.map Prod.fst}"
  return tests.length

def chart : Decode Nat := do
  let some r := ModuleGrammar.Notation.moduleReader | throw "no grammar"
  let some choices := r.packed ⟨[],text⟩ 4096 some | throw "incomplete chart"
  if choices.isEmpty then throw "missing syntax choices"
  return (← choices.mapM (inspect ·.2)).sum

end Mettapedia.Validation.GSLT.DependentOrder
