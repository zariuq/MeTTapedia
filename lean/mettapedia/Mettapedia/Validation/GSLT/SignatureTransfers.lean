module

public import Mettapedia.GSLT.Compilation.Correctness.SignatureAnswers
public import Mettapedia.Validation.GSLT.SignatureDiagram

/-!
# Interpreting one source through a different index category

The first reindexing sends one stage to the middle of a four-stage
system. The second merges all four stages, including both letters.
A wrong template still realizes every local rule. Only the comparison
at the face exposes that the family cannot be used as one map.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.SignatureTransfers

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open Mettapedia.GSLT.Control.OperatorTemplates (Rule)
open Mettapedia.GSLT.IndexedOperational.OperationalColimits (Test)
open AuthoredStages.Signature (Object transfer transferAll present request)
open AuthoredStages.Endpoint (Label)
open AuthoredStages.RuleObservations (File)
open PresentedRoutes (Scheme Words)
open PresentedRoutes.NamedGraph.Selection (Translation LocalMaps)
open DependentJudgments (report)
open InterpretedDiagram (document direct expanded changed a b c source target finalTerm event)
open SignatureDiagram (D cone cached)

def single : Scheme 0 Label := ⟨[],[]⟩
def one := single.graph.point 0
def letters (r : Rule) : Label :=
  .expression ⟨[r,⟨"A",0,c,rfl⟩,⟨"B",0,c,rfl⟩],[1],[]⟩

def through (r : Rule) : Translation (Fin 1) (Fin 4) Label where
  destination _ := 2
  declaration _ := .expression ⟨[r],[0],[]⟩
  choice _ := 0

def merge (r : Rule) : Translation (Fin 4) (Fin 1) Label where
  destination _ := 0
  declaration i := match i.val with
    | 0 => letters r
    | 1 => letters expanded
    | 2 => .symbols {constructors := [("A","C"),("B","C")]}
    | _ => .expression ⟨[],[0,1],[]⟩
  choice _ := 0

def directMap (r : Rule) : Translation (Fin 1) (Fin 1) Label where
  destination _ := 0
  declaration _ := letters r
  choice _ := 0

def questions : Fin 3 → Test := fun i =>
  match i.val with
  | 0 => .contraction
  | 1 => .reach
  | _ => .modulo

def run : Decode Nat := do
  let some q := D.inspectCone (AuthoredStages.Signature.files Nat) document
    (fun _ => File.direct 4096,fun _ => 0) cone | throw "the four modules did not check"
  let s : single.graph.Selection cached := ⟨fun _ => q.objects 0,fun _ => 0,fun _ => 0⟩
  let t : D.graph.Selection cached := ⟨q.objects,fun _ => 0,fun _ => 0⟩
  let z : single.graph.Selection cached := ⟨fun _ => q.objects 3,fun _ => 0,fun _ => 0⟩
  let p := LocalMaps.read s t (through direct) cached
  let later := LocalMaps.read t z (merge direct) cached
  let route := p.comp later
  let immediate := LocalMaps.read s z (directMap direct) cached
  let bad := LocalMaps.read s z (directMap changed) cached
  let agree := fun r => D.edges.all fun k => (merge r).square cached t z k 0 == some true
  let some l := route.inspect one | throw "the composite did not check"
  let some v := immediate.inspect one | throw "the single map did not check"
  let some left := l.arrow.2.proof.val.event event | throw "composite proof"
  let some right := v.arrow.2.proof.val.event event | throw "direct proof"
  let input := Pattern.lambda (some "keep") (.apply "Pair" [.bvar 0,a])
  let expected := Pattern.lambda (some "keep") (.apply "Keep" [.apply "Wrap" [c],.bvar 0])
  let initial : Bool → single.graph.Index := fun _ => one
  let pair := fun x y (i : Bool) => if i then y else x
  let joint := fun terms tests => present route single.objects single.nonempty single.edges initial
    (fun _ => single.member _) terms (fun _ : Fin 3 => false) (fun _ => true) tests
    ⟨fun _ => [],fun _ => []⟩ 2
  let alt := fun goal => (request route single.objects single.nonempty single.edges initial
    (fun _ => single.member _) (pair a b) (fun _ : Fin 1 => false)
    (fun _ => true) (fun _ => goal) 0).isSome
  report "transfer of signatures" [
    ("before merging",transfer p one source == some target),
    ("after merging",transfer route one source == some finalTerm),
    ("unbound at source", (transfer route one target).isNone),
    ("inside binder",transfer route one input == some expected),
    ("identity",transfer (LocalMaps.identity s) one input == some input),
    ("every square",agree direct),
    ("modified local rule still admitted",(merge changed).offered cached t z (D.graph.point 0)),
    ("one wrong square",!agree changed),
    ("equal result functions",l.arrow.2.compare v.arrow.2),
    ("distinct declarations",match left.focus.proof,right.focus.proof with
      | .rule 0 ..,.rule 1 .. => true | _,_ => false),
    ("wrong expression",(transfer bad one source).any fun x => x != finalTerm),
    ("known letters coincide",alt .same),
    ("coincidence alone gives no step at this depth",!alt .contraction),
    ("joint computation",(joint (pair source a) questions).isSome),
    ("unknown term outside an observed pair",
      (transferAll route initial (pair source expected)).isNone),
    ("lost direction",(joint (pair a source) questions).isNone)]

end Mettapedia.Validation.GSLT.SignatureTransfers
