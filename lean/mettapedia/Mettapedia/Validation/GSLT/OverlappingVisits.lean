module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMapExamples
public import Mettapedia.GSLT.Compilation.Correctness.VisitPolicies
public import Mettapedia.GSLT.Compilation.Correctness.VisitTransport
public import Mettapedia.Validation.GSLT.DependentJudgments

/-!
# Four typed proofs at one address, one raw proof

Two carriers can type the same inner bag on each side of a step.
All four source and target pairs are valid at one outer sort and
one address. Identifying the inner carrier names leaves one pair.
A binder and a unit provide independent checks on the frame reader.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.OverlappingVisits

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.Compilation.Correctness
open AuthoredStages (Stage SymbolMap)
open AuthoredStages.Structural (Table)
open AuthoredStages.Structural.Examples (read)
open AuthoredStages.Typed (installed Selection Event)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Take Cut)
open ContextualReduction (Judgment)
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open Mettapedia.Validation.GSLT.DependentJudgments (report)

def first :=
  "Module Carriers {
     Theory Open() {
       Types { Item; Envelope; X; Y; }
       Terms {
         Seed . |- \"seed\" : Item;
         Empty . |- \"unit\" : Item;
         Soup . xs:HashBag(Item) |- \"{\" xs sep(\",\") \"}\" : Item ![bare, flatten, unit \"Empty\"];
         Left . xs:HashBag(Item) |- \"small\" xs : X ![bare];
         Right . xs:HashBag(Item) |- \"small\" xs : Y ![bare];
         OuterX . xs:HashBag(X) |- \"large\" xs : Envelope ![bare];
         OuterY . xs:HashBag(Y) |- \"large\" xs : Envelope ![bare];
         Keep . t:Item |- \"keep\" t : Envelope;
         Bind . ^x.p:[X -> Item] |- \"bind\" p : Envelope;
       }
       Rewrites {
         Retain : {Seed} ~> {Seed};
         Eat . |- {Seed,Seed} ~> Empty;
       }
     }
     theory Open()
   }"

def second :=
  "Module Merged {
     Theory Later() {
       Types { Item; Envelope; V; }
       Terms {
         Seed . |- \"seed\" : Item;
         Empty . |- \"unit\" : Item;
         Soup . xs:HashBag(Item) |- \"{\" xs sep(\",\") \"}\" : Item ![bare, flatten, unit \"Empty\"];
         Both . xs:HashBag(Item) |- \"small\" xs : V ![bare];
         Outer . xs:HashBag(V) |- \"large\" xs : Envelope ![bare];
         Keep . t:Item |- \"keep\" t : Envelope;
         Bind . ^x.p:[V -> Item] |- \"bind\" p : Envelope;
       }
       Rewrites {
         Retain : {Seed} ~> {Seed};
         Eat . |- {Seed,Seed} ~> Empty;
       }
     }
     theory Later()
   }"

def merge : Table where
  sorts := [("X","V"),("Y","V")]
  constructors := [("Left","Both"),("Right","Both"),("OuterX","Outer"),("OuterY","Outer")]

def item := TypeExpr.base "Item"
def container := TypeExpr.base "Envelope"
def seed := Pattern.apply "Seed" []
def inner := Pattern.collection .hashBag [seed] none
def ask (t : TypeExpr) : Judgment := ⟨.empty,[item],t,t⟩

def candidates (A : Stage) (j : Judgment) : List (Selection A j inner [] inner) :=
  let r := SymbolMap.reader A
  if h : 0 < A.definition.rewrites.length then
    (FormationChoices.authored r A.entry.source ⟨0,h⟩ 0).filterMap fun k =>
      Selection.root A j inner (.rule 0 [] []) inner [ModuleReplay.record r k] 0
  else []

def evidence (A : Stage) : List (Event.emitted.obj (installed A)) :=
  (Selection.consume A (ask container) 0 [inner] .hashBag none 0 rfl (candidates A)).map Selection.issue

def sorts {A : Stage} (e : Event.emitted.obj (installed A)) :=
  let i := e.val.focus.proof.question
  (i.input,i.output)

/-- Even a constant filtered presentation distinguishes typed events
with different choices of the hole sorts. -/
theorem separates {A : Stage} (J : Type) [SmallCategory J] [IsFiltered J] (i : J)
    (x y : Event.emitted.obj (installed A)) (different : sorts x ≠ sorts y) :
    let X : IndDiagram AuthoredStages.Typed.System :=
      ⟨J,(Functor.const J).obj (installed A)⟩
    Event.submitted X i x ≠ Event.submitted X i y := by
  intro X same
  obtain ⟨k,p,q,h⟩ := (Event.equal_iff X x y).mp same
  change x.val.act (𝟙 _) = y.val.act (𝟙 _) at h
  rw [Event.act_id,Event.act_id] at h
  exact different (congrArg sorts (Subtype.ext h))

def pair := Pattern.collection .hashBag [seed,seed] none
def empty := Pattern.apply "Empty" []
def part : List Take := [.stay,.consume,.consume]

theorem proper : Cut false part 3 where
  length := rfl
  retain := by simp [part]
  stays := ⟨.stay,by simp [part],by decide⟩
  notOccurrence := by decide

def eat (A : Stage) (j : Judgment) : List (Selection A j pair [] empty) :=
  let r := SymbolMap.reader A
  if h : 1 < A.definition.rewrites.length then
    (FormationChoices.authored r A.entry.source ⟨1,h⟩ 0).filterMap fun k =>
      Selection.root A j pair (.rule 1 [] []) empty [ModuleReplay.record r k] 0
  else []

def eaten (A : Stage) (t : TypeExpr) : List (Event.emitted.obj (installed A)) :=
  (Selection.cut A (ask t) 0 [seed,seed,seed] .hashBag none (y := empty) (unit := some "Empty")
    (codes := part) (by decide) proper (eat A)).map Selection.issue

def run : Decode Nat := do
  let some early := read first | throw "no checked source"
  let some later := read second | throw "no checked receiver"
  let some f := merge.interpret early later | throw "the carrier map failed"
  let A := Table.unrestricted early
  let B := Table.unrestricted later
  let xs := evidence A
  let [y] := evidence B | throw "expected a single receiving formation"
  let inputs : List TypeExpr := [.base "X",.base "Y"]
  let expected := inputs.flatMap fun a => inputs.map (a,·)
  let pairs := xs.map sorts
  let i := ask container
  let emit : List Pattern := [.lambda (some "z") seed]
  let bad : List Pattern := [.lambda (some "z") (.bvar 0)]
  let opened := (AuthoredStages.Typed.ports A i "Bind" emit emit 0).run 0
  let all := [seed,seed,seed]
  let cuts := eaten A item
  let singleton := (AuthoredStages.Typed.groups A (ask item) .hashBag all [seed] none (some "Empty")).run 0
  let declared := (AuthoredStages.Typed.declaredGroups A (ask item) .hashBag all [seed] none
    (some "Empty")).run 0
  let erased := (AuthoredStages.Typed.retainedGroups A (ask item) .hashBag all [seed] none
    (some "Empty")).run 0
  report "overlapping carriers" [
    ("four independent formation choices", pairs.length == 4 && expected.all (pairs.contains ·)),
    ("one target question", sorts y == (.base "V",.base "V")),
    ("single position", xs.all fun e => e.val.place == [.consume 0]),
    ("common raw proof", xs.all fun e =>
      (e.val.focus.proof.proof matches .rule 0 [] []) && e.val.focus.first == inner && e.val.focus.last == inner),
    ("mapped sites", xs.all fun e => f.sends e.val.focus.proof.sites.val y.val.focus.proof.sites.val),
    ("recovered target", xs.all fun e => (f.choices e.val.focus.proof.sites.val 0).length == 1),
    ("source binder", opened.length == 1 && opened.all fun o =>
      let j := o ["fresh"]
      j.free "fresh" == some (.base "X") && j.ambient == [item] && j.output == item),
    ("argument used as a port", ((AuthoredStages.Typed.ports A i "Keep" [seed] [seed] 0).run 0).isEmpty),
    ("wrong codomain", ((AuthoredStages.Typed.ports A i "Bind" emit bad 0).run 0).isEmpty),
    ("typed argument", ((AuthoredStages.Typed.arguments A i "Keep" [seed] [.bvar 0] 0).run 0).length == 1),
    ("compatible cut", cuts.length == 1 && cuts.all fun e =>
      e.val.place == [.group part] && e.val.focus.first == pair &&
        e.val.focus.last == empty && e.val.finish == inner),
    ("wrong carrier", (eaten A (.base "X")).isEmpty),
    ("singleton law", singleton.length == 1),
    ("no declared group", declared.isEmpty),
    ("erased carrier unavailable", erased.isEmpty),
    ("unit preserved", AuthoredStages.Typed.keepsDeclared A merge),
    ("unit confusion", !AuthoredStages.Typed.keepsDeclared A
      {merge with constructors := ("Seed","Empty") :: merge.constructors}),
    ("wrong unit", ((AuthoredStages.Typed.groups A (ask item) .hashBag [seed] [seed] none
      (some "Seed")).run 0).isEmpty)]

#print axioms separates

end Mettapedia.Validation.GSLT.OverlappingVisits
