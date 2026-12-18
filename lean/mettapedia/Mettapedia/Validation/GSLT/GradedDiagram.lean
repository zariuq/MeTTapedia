module

public import Mettapedia.Validation.GSLT.StructuralVisits
public import Mettapedia.GSLT.Compilation.Correctness.GradedHistories

/-!
# An issued diagram with graded scoped calls

A vertex reads a module and a table by occurrence. The receiving
module names the same rule twice, at different positions.
Two arrows can agree on the terms and on each price but differ on
the evidence. Equating those paths therefore fails.

The successful interpretation reverses the order of the caller and
callee. A zero charge on each child survives all three invocations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.GradedDiagram

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.Compilation.Correctness
open AuthoredStages.RuleObservations (File edge direct readings chargesAt)
open PresentedRoutes (Scheme)
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open Mettapedia.Validation.GSLT.DependentJudgments (report)
open StructuralVisits (change first second caller)

def doubled :=
  let copy := "Agree . t:V |- (Test t t) ~> t;"
  second.replace copy (copy ++ "\n         Alternate . t:V |- (Test t t) ~> t;")

def files (i : Fin 2) : File Nat :=
  if i = 0 then ⟨⟨[],first⟩,.positions [some 0,some 7],ModuleGrammar.Notation.source,.nominal⟩
  else ⟨⟨[],doubled⟩,.positions [some 7,some 0,some 0],ModuleGrammar.Notation.source,.nominal⟩

def parallel (l r : AuthoredStages.Structural.Table) : Scheme 1 AuthoredStages.Structural.Table :=
  ⟨[⟨0,1,l⟩,⟨0,1,r⟩],[⟨0,1,[0],[1]⟩]⟩

def D := parallel change change

def inspect (X : Scheme 1 AuthoredStages.Structural.Table) (objects : Fin 2 → AuthoredStages.RuleObservations.Language Nat) : Bool :=
  let read := AuthoredStages.RuleObservations.reader Nat
  match X.connections read objects (fun _ => 0) with
  | none => false
  | some edges => X.agrees (Scheme.Reading.interpreted (D := X) ⟨objects,edges⟩)

def run : Decode Nat := do
  let some q := direct D files 4096 8 | throw "the two vertices and their arrows did not issue"
  let early := q.data.objects 0
  let later := q.data.objects 1
  let f : AuthoredStages.SymbolMap early.stage later.stage := (q.data.arrows ⟨0,by decide⟩).1.val
  let p ← caller early.stage [.bvar 0,.bvar 0,.apply "B" []]
  let ys :: _ := f.choices p.sites 0 | throw "no receiving certificate"
  let after := f.send p ys
  let moved := {change with positions := [2,0],rewrites := ("Agree","Alternate") :: change.rewrites}
  let absent : AuthoredStages.RuleObservations.Language Nat := ⟨later.entry,.positions [],by simp [AuthoredStages.RuleObservations.Table.wellPlaced]⟩
  let badLaw := {D with equations := [⟨0,0,[0],[1]⟩]}
  let nonequated := {D with equations := []}
  let source := readings early.table early.stage p.sites
  let receipt := readings later.table later.stage ys
  report "issued diagram" [
    ("two object files", early.stage.definition.rewrites.length == 2),
    ("distinct receiving occurrences",later.stage.definition.rewrites.length == 3),
    ("source receipt",p.verify 0),
    ("receiver receipt",after.verify 0),
    ("source charge",source == [some 7,some 0,some 0,some 0]),
    ("mapped charges",receipt == source),
    ("compiled order",chargesAt later.table later.stage after.proof == receipt),
    ("typed transfer",f.sends p.sites ys),
    ("missing charge", (edge early absent change 0).isNone),
    ("other map is legal", (edge early later moved 0).isSome),
    ("same positions",inspect D q.data.objects),
    ("distinct proof positions",!inspect (parallel change moved) q.data.objects),
    ("wrong target vertex",!inspect badLaw q.data.objects),
    ("unrelated arrows",!nonequated.cone 8)]

end Mettapedia.Validation.GSLT.GradedDiagram
