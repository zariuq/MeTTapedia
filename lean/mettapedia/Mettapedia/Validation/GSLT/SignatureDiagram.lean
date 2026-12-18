module

public import Mettapedia.GSLT.Compilation.Correctness.SignatureNetworks
public import Mettapedia.Validation.GSLT.InterpretedDiagram

/-!
# Four changing signatures with an intermediate operation

View is introduced by an intermediate theory. Thus an interpretation
of the source only has to specify Pair. Both routes agree at every
source expression, even though their representatives differ at View
and their proofs use different target declarations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.SignatureDiagram

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open Mettapedia.GSLT.Control.OperatorTemplates (Rule)
open Mettapedia.GSLT.IndexedOperational.OperationalColimits (Test)
open AuthoredStages.Signature (Object equality)
open AuthoredStages.RuleObservations (File)
open PresentedRoutes (Scheme Words)
open DependentJudgments (report)
open InterpretedDiagram (document diagram direct changed a b c source target finalTerm event)

def D := diagram [direct]
def cone : Words D.graph.Index D.edges where
  path i := match (D.graph.name i).val with
    | 0 => [0,1,3]
    | 1 => [1,3]
    | 2 => [3]
    | _ => []
  proof i := if i.val = 2 then [(0,[],[3])] else []

def cached := AuthoredStages.Signature.reader (fun p : AuthoredStages.Stage => fun _ => some p)

def ask (objects : Fin 4 → Object) (x y : Pattern) (what : Test) (n : Nat) : Bool :=
  let s : D.graph.Selection cached := ⟨objects,fun _ => 0,fun _ => 0⟩
  let origin : Bool → D.graph.Index := fun z => D.graph.point (if z then 3 else 0)
  (AuthoredStages.Signature.submit s D.objects D.nonempty D.edges origin (fun _ => D.member _)
    (fun z => if z then y else x) (fun _ : Fin 1 => false)
    (fun _ => true) (fun _ => what) cone n).isSome

def unknown : Rule :=
  ⟨"Pair",2,.apply "Keep" [.apply "Foreign" [.bvar 1],.bvar 0],rfl⟩

def run : Decode Nat := do
  let some q := D.inspectCone (AuthoredStages.Signature.files Nat) document
    (fun _ => File.direct 4096,fun _ => 0) cone | throw "the declared diagram did not check"
  let p := (q.arrows ⟨0,by decide +kernel⟩).2
  let v := (q.arrows ⟨1,by decide +kernel⟩).2
  let immediate := (q.arrows ⟨2,by decide +kernel⟩).2
  let collapse := (q.arrows ⟨3,by decide +kernel⟩).2
  let through := p.compose v
  let some e := through.proof.val.event event | throw "no composite proof"
  let some f := immediate.proof.val.event event | throw "no direct proof"
  let different := diagram [changed]
  let some altered := different.connections cached q.objects (fun _ => 0)
    | throw "the modified template is itself a legal interpretation"
  let wrong : different.Reading equality := ⟨q.objects,altered⟩
  let forged := diagram [unknown]
  let dormant := Pattern.apply "View" [a,b]
  report "changing signatures" [
    ("same operation on the source",through.compare immediate),
    ("raw representatives differ",through.proof.val.term dormant != immediate.proof.val.term dormant),
    ("same typed image",e.before == target && f.before == target),
    ("different target declarations",match e.focus.proof,f.focus.proof with
      | .rule 0 ..,.rule 1 .. => true | _,_ => false),
    ("composite action",(through.compose collapse).compare (immediate.compose collapse)),
    ("a visible operation changed",!different.agrees wrong.interpreted),
    ("undeclared output",(forged.connections cached q.objects (fun _ => 0)).isNone),
    ("early use of later operator",!ask q.objects dormant finalTerm .same 0),
    ("unmerged target",!ask q.objects source target .same 0),
    ("later identification",ask q.objects source finalTerm .same 0),
    ("declared equivalence",ask q.objects source finalTerm .equivalent 0),
    ("one contraction",ask q.objects source c .contraction 2),
    ("finite path",ask q.objects source c .reach 2),
    ("finite path modulo conversion",ask q.objects source c .modulo 2)]

end Mettapedia.Validation.GSLT.SignatureDiagram
