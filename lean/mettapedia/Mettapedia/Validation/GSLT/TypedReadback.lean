module

public import Mettapedia.GSLT.Compilation.Correctness.TypedReadback
public import Mettapedia.Validation.GSLT.ContextualReplacement

/-!
# Typed recovery under two changes of signature

An operation is exchanged with its binding argument. The next
interpretation exchanges the fields again, merges two constants,
renames the sort and changes each declaration index. The direct and
successive readings agree at the target. No receiving formation list
or receiving proof is supplied.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.TypedReadback

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open Mettapedia.GSLT.Control.OperatorTemplates (Action term)
open Mettapedia.Validation.GSLT.DependentJudgments (report)
open AuthoredStages.Structural.Examples (read)
open ReplacementInterpretations.Readback (images related)

def common : Action := [
  ⟨"A",0,.apply "C" [],rfl⟩,
  ⟨"B",0,.apply "C" [],rfl⟩,
  ⟨"Same",2,.apply "Test" [.bvar 0,.bvar 1],rfl⟩]

def direct : Action :=
  ⟨"Send",2,.apply "Give" [.bvar 0,.bvar 1],rfl⟩ :: common

def after : Action :=
  ⟨"Offer",2,.apply "Give" [.bvar 1,.bvar 0],rfl⟩ :: common

def run : Decode Nat := do
  let some A := read StructuralVisits.first | throw "no source"
  let some B := read ContextualReplacement.target | throw "no permutation"
  let some C := read StructuralVisits.second | throw "no quotient"
  let some old := A.definition.terms.find? (·.label == "Send") | throw "no Send"
  let some new := B.definition.terms.find? (·.label == "Offer") | throw "no Offer"
  let some rule := ReplacementInterpretations.read old new | throw "no image"
  let xs := [Pattern.bvar 0,.bvar 0,.apply "B" []]
  let p ← StructuralVisits.caller A xs
  let wrong ← StructuralVisits.caller A xs 0
  let q := images B rule.action id p p.question 0
  let some first := q.head? | throw "first transfer failed"
  let v := TypeExpr.base "V"
  let later := ContextualReduction.Judgment.mk .empty [v] v v
  let flip := fun i : Nat => 1-i
  let forwards := images C after flip first later 0
  let some last := forwards.head? | throw "second transfer failed"
  let immediate := images C direct flip p later 0
  let some through := immediate.head? | throw "direct transfer failed"
  let final := Pattern.apply "C" []
  let sites := fun t : C.Visit => t.sites.map (·.position)
  let bad := {p with sites := p.sites.take 3}
  report "typed readback" [
    ("source",p.verify 0),
    ("independent local choices",q.all (fun r => r.sites.map (·.position) == [1,0,0,0])),
    ("nested image",first.before == term rule.action p.before),
    ("capture rejected",(images B rule.action id wrong p.question 0).isEmpty),
    ("wrong ambient binder",(images B rule.action id p {p.question with ambient := []} 0).isEmpty),
    ("dropped premise",(images B rule.action id bad p.question 0).isEmpty),
    ("wrong destination sort",(images C after flip first first.question 0).isEmpty),
    ("wrong declaration",(images C after id first later 0).isEmpty),
    ("verified result",forwards.all fun r => r.verify 0 && sites r == [0,1,1,1]),
    ("received calls",through.before == last.before && through.after == last.after),
    ("distinct member visits",sites through == [0,1,1,1]),
    ("direct image",related direct flip p.proof last.proof),
    ("successive images",related after flip first.proof through.proof),
    ("merged conclusion",through.after == final),
    ("merged assignment",through.before == .apply "Give"
      [.collection .hashBag [.bvar 0,.bvar 0,final] none,
       .lambda (some "z") (.lambda (some "w") (.bvar 0))])]

end Mettapedia.Validation.GSLT.TypedReadback
