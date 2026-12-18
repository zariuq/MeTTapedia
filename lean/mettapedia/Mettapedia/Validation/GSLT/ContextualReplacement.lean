module

public import Mettapedia.Validation.GSLT.StructuralVisits
public import Mettapedia.GSLT.Compilation.Correctness.ReplacementCheck

/-!
# An applied contextual variable in a permuted binder field

The receiving constructor takes the binding field before its bag.
The child uses the recovered operation at two indices in the reverse
order. Identical members still have separate subtrees.

This checks the image of the supplied proof. It makes no claim that
every occurrence of an explicitly applied variable has an image.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ContextualReplacement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open Mettapedia.GSLT.Control.OperatorTemplates (term)
open Mettapedia.Validation.GSLT.DependentJudgments (report)
open ReplacementInterpretations

def target := StructuralVisits.first.replace "theory Calls()" "
     Theory Changed(b:Calls) {
       b Replacements {
         Send => Offer . ^x.p:[T -> T -> T], xs:HashBag(T) |- \"offer\" p xs : T;
       }
     }
     theory Changed(Calls())"

def run : Decode Nat := do
  let some A := AuthoredStages.Structural.Examples.read StructuralVisits.first
    | throw "the sender did not elaborate"
  let some B := AuthoredStages.Structural.Examples.read target
    | throw "the reordered sender did not elaborate"
  let some old := A.definition.terms.find? (·.label == "Send") | throw "no Send"
  let some new := B.definition.terms.find? (·.label == "Offer") | throw "no Offer"
  let some r := ReplacementInterpretations.read old new | throw "ill-typed replacement"
  let xs := [Pattern.bvar 0,.bvar 0,.apply "B" []]
  let p ← StructuralVisits.caller A xs
  let bad ← StructuralVisits.caller A xs 0
  let transfer := Readback.transfer r.action id B.definition B.provider A.definition A.provider
  let some (proof,out) := transfer p.before p.proof | throw "the mapped derivation was refused"
  let t := TypeExpr.base "T"
  let sites := AuthoredSteps.steps t [1,0,0,0] B.entry.installation
  let q : B.Visit := ⟨p.question,term r.action p.before,proof,out,sites⟩
  let swap := Readback.transfer r.action (fun i => 1-i) B.definition B.provider A.definition A.provider
  let held := Pattern.lambda (some "z") (.lambda (some "w") (.bvar 0))
  let wrong := {q with before := .apply "Offer" [.collection .hashBag xs none,held]}
  report "applied binder field" [
    ("source",p.verify 0),
    ("explicit application",A.definition.rewrites.any (·.bindings.isSome)),
    ("target",q.verify 0),
    ("moved field",q.before == .apply "Offer" [held,.collection .hashBag xs none]),
    ("retained term",q.after == .apply "A" []),
    ("independent checks",checkStep .empty B.definition q.before q.proof == some q.after),
    ("all calls",q.sites.map (·.position) == [1,0,0,0]),
    ("exact proof",Readback.related r.action id p.proof q.proof),
    ("changed binder", (transfer bad.before bad.proof).isNone),
    ("wrong destination",(swap p.before p.proof).isNone),
    ("wrong field order",!wrong.verify 0),
    ("missing visit",!({q with sites := sites.take 3} : B.Visit).verify 0),
    ("missing ambient scope",!({q with question := {q.question with ambient := []}} : B.Visit).verify 0)]

end Mettapedia.Validation.GSLT.ContextualReplacement
