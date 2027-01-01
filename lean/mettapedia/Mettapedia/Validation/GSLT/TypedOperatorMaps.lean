module

public import Mettapedia.Validation.GSLT.OperatorMaps
public import Mettapedia.Validation.GSLT.AuthoredSteps
public import Mettapedia.Validation.GSLT.DependentJudgments
public import Mettapedia.GSLT.Compilation.Correctness.OpenHeadTransfer

/-!
# Typed replay across a change of constructors

At open argument zero, Select returns that argument. Its image is
a selection of the other field of Keep. The unused field can even
be an unknown constructor without preventing raw contraction. That
image fails the signature check.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.TypedOperatorMaps

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.Compilation.Correctness
open AuthoredStages (Stage)
open AuthoredStages.HeadRule (Specification Site)
open Mettapedia.GSLT.Control.OperatorTemplates (Rule)
open OperatorMaps (earlier later a select expand merge cell red blue)
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open Mettapedia.Validation.GSLT.DependentJudgments (report)

def illFormed : Rule :=
  ⟨"Select",2,.apply "Keep" [.apply "Unknown" [.bvar 1],.bvar 0],rfl⟩

def unknown := {expand with images := [illFormed,cell,red,blue "Cool"]}

def simple : TermParam := .simple "arg" (.arrow (.base "T") (.base "T"))

def freeArrow (l : LanguageDef.Source) : LanguageDef.Source :=
  {l with terms := l.terms.map fun r => if r.label = "Cell" then {r with params := [simple]} else r}

def openState : ContextualReduction.Judgment where
  free := .empty
  ambient := [.base "T"]
  input := .base "T"
  output := .base "T"

def run : Decode Nat := do
  let some A := AuthoredStages.Structural.Examples.read earlier | throw "no checked source"
  let some B := AuthoredStages.Structural.Examples.read later | throw "no checked target"
  let x := Pattern.bvar 0
  let before := select x a
  let some d := AuthoredStages.HeadRule.replay A.definition 0 before | throw "no source application"
  let request : A.Visit :=
    ⟨openState,before,d,x,AuthoredSteps.steps openState.input [0] A.entry.installation⟩
  let [o] := AuthoredSteps.steps openState.input [1] B.entry.installation
    | throw "no target formation"
  let [neighbor] := AuthoredSteps.steps openState.input [0] B.entry.installation
    | throw "no other target position"
  let some q := AuthoredStages.HeadRule.apply expand B request o
    | throw "the mapped formation did not accept"
  let stale := {q with sites := [neighbor]}
  let wrongScope := {q with question := {openState with ambient := []}}
  let wrongEnd := {q with after := a}
  report "typed operation interpretation" [
    ("all constructor images", (expand.exactImage A B).isSome),
    ("identification", (merge.exactImage A B).isSome),
    ("raw untyped argument still matches", (unknown.inspect A B).isSome),
    ("unknown ignored argument", (unknown.exactImage A B).isNone),
    ("simple arrow is not a binder", !expand.sorted (freeArrow A.definition) B.definition),
    ("open source proof", request.verify 0),
    ("open target proof", q.verify 0),
    ("translated argument order", decide (q.before = .apply "Keep" [.apply "Wrap" [a],x])),
    ("returned free index", decide (q.after = x)),
    ("stale source position", !stale.verify 0),
    ("other rule with the same sorts",
      (AuthoredStages.HeadRule.apply expand B request neighbor).isNone),
    ("dropped ambient scope", !wrongScope.verify 0),
    ("wrong end", !wrongEnd.verify 0)]

end Mettapedia.Validation.GSLT.TypedOperatorMaps
