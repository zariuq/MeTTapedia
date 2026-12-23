module

public import Mettapedia.GSLT.Compilation.Correctness.Families.Refinements
public import Mettapedia.GSLT.Compilation.Correctness.Families.DisplayRoutes

/-!
# Reading a modal question along its declared route

The subject and every point mentioned in its formula start in the
same language. They are read with one environment of rigid names,
including names that occur only under negation. The interpretation
acts on their typed terms. It never substitutes into printed syntax.

Points are compared up to the equations and up to display. A step can
end in every convertible spelling of its sort, so a box has to treat
these ends as one point. Otherwise it fails already in a language whose
only rule removes a member from a bag, as shown at the end.

A local question is evaluated in the receiving theory. Carrying the
truth of a question from the source additionally requires the lifts
selected by the polarity and position of each connective. Displays
are kept by every map that passes the finite tests.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Receiving (Plan Hop positive KeepsDisplays)
open IndCompiler.Contextual DependentJudgments
open LbnfDecode (Decode)
open SortReadback (bind_ok)

open Observations.LocalModal
open Observations.ConservativeGrowth (DisplayPointRelated displayGraph)
open Mettapedia.GSLT.IndexedOperational (generated)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open ProviderTables (Parameters Key)
open Receiving (ActionOf)

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc} {n : Nat}
    {plan : Plan n} {q : Inquiry}

namespace Modal

variable (A : Program) (env : Parameters) (names : List Key)

/-- The type of a point in the shared environment fixes the positions of
all rigid names across the question. -/
abbrev Object := {e : Motion.Endpoint env.size // Valid A.root.entry (e.requirements env.context)}

def state (x : Object A env) : A.State := ⟨⟨_,env.context,[],x.val⟩,x.property⟩

def point (sort x : Atom) : Decode (Object A env) := do
  let v ← ProviderTables.opened A.root names 0 x
  let label ← ProviderTables.opened A.root names 0 sort
  let ty ← SourceOperands.typeOf A.root env.size env.names (← SourceOperands.specialize label v)
  let (_,e) ← SourceOperands.endpoint A.root env.context env.names ty v
  let req := e.requirements env.context
  match ok : ApplicationFormation.issue A.root.entry (Motion.allowanceFor A.root.entry req) req with
  | none => throw "ill-formed modal point"
  | some _ => return ⟨e,ApplicationFormation.issued _ ok⟩

def formula : Atom → Decode (LocalFormula (Object A env))
  | .symbol "top" => return .top
  | .symbol "bot" => return .bot
  | .expression [.symbol "is",.expression [.symbol "point",t,x]] =>
    return .atom (← point A env names t x)
  | .expression [.symbol "not",f] => return .not (← formula f)
  | .expression [.symbol "dia",f] => return .dia (← formula f)
  | .expression [.symbol "box",f] => return .box (← formula f)
  | .expression [.symbol "and",f,g] => return .and (← formula f) (← formula g)
  | .expression [.symbol "or",f,g] => return .or (← formula f) (← formula g)
  | _ => throw "unknown modal connective or malformed point"

structure Question where
  sign : Polarity
  focus : A.State
  body : PointFormula A.sourceGraph

def read (t x sign body : Atom) : Decode (Question A) := do
  let pol ← match sign with
    | .symbol "yes" => pure Polarity.pos
    | .symbol "no" => pure Polarity.neg
    | _ => throw "expected a positive or negative question"
  let keys := ProviderTables.freshNames A.root (.expression [t,x,body])
  let frame ← ProviderTables.parameters A keys
  let subject ← point A frame keys t x
  let test ← formula A frame keys body
  return ⟨pol,state A frame subject,test.map (state A frame)⟩

variable {A} {B : Program} (m : Question A)

/-- The answers to the local calls determine a graph on the points.
Its steps are the answers themselves. Two points are the same when the
equations or their displays connect them. -/
def graph (D : A.Claim → Prop) : GSLT :=
  generated (fun x y => (A.dynamics D).Equiv x y ∨ DisplayPointRelated A x y)
    (PathPremises.Edge A.view D)

def Question.holds : Prop :=
  match m.sign with
  | .pos => satPoint (displayGraph A) m.body m.focus
  | .neg => ¬satPoint (displayGraph A) m.body m.focus

def Question.image (a : ActionOf A B) : Question B :=
  ⟨m.sign,a.state m.focus,m.body.map a.state⟩

theorem Question.transport (a : ActionOf A B) (ok : Positive.Route a) (shown : KeepsDisplays a)
    (reflect : ∀ x t, NeedsEqRefl (displayGraph A) m.body m.sign m.focus x t →
      (displayGraph B).Equiv (a.state x) (a.state t) → (displayGraph A).Equiv x t)
    (step : ∀ x, NeedsStepPres (displayGraph A) m.body m.sign m.focus x →
      PreservesStepsAt (displayGraph A) (displayGraph B) a.state x)
    (lift : ∀ x, NeedsOutCover (displayGraph A) m.body m.sign m.focus x →
      CoversOutgoingAt (displayGraph A) (displayGraph B) a.state x) :
    m.holds → (m.image a).holds := by
  have move := transport_point (S := displayGraph A) (T := displayGraph B) (f := a.state)
    (pol := m.sign) (φ := m.body) (s := m.focus)
    ⟨fun _ _ _ => shown.equation ok.preserves,reflect,step,lift⟩
  cases h : m.sign <;> simp only [Question.holds,Question.image,h,Polarity.implies] at *
  · exact move
  · exact mt move

def Question.executes {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (W : Interface.Frames Tm Hom) (z : Obj) (prior : G) : Prop :=
  match m.sign with
  | .pos => satPoint (graph (RuleExecution.proves A.system W z prior [])) m.body m.focus
  | .neg => ¬satPoint (graph (RuleExecution.proves A.system W z prior [])) m.body m.focus

theorem Question.meaning {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (W : Interface.Frames Tm Hom) (z : Obj) (prior : G) :
    m.executes W z prior ↔ m.holds := by
  unfold executes holds
  rw [A.executed W z prior]
  rfl

end Modal

namespace TypedDiagram

variable (D : TypedDiagram r lookup plan)

/-- Retain the checked source and the whole chosen route, including any
initial change of indexing diagram. -/
structure Observation where
  origin : Atom
  visit : D.Visit
  selected : D.depart origin = .ok visit
  authorized : visit.certified D.rank
  question : Modal.Question visit.input.program

def Observation.ask {D : TypedDiagram r lookup plan} (o : D.Observation) :
    Modal.Question D.receiver.program := o.question.image o.visit.via.action

theorem Observation.route {D : TypedDiagram r lookup plan} (o : D.Observation) :
    Positive.Route o.visit.via.action := o.visit.action o.authorized

/-- The receiving graph can answer independently of any original
observation. These are precisely the extra local tests for transferring
a signed observation along this particular route. -/
theorem Observation.carry {D : TypedDiagram r lookup plan} (o : D.Observation)
    {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (W : Interface.Frames Tm Hom) (z : Obj) (prior : G) :
    let S := displayGraph o.visit.input.program
    let T := displayGraph D.receiver.program
    let f := o.visit.via.action.state
    let m := o.question
    (∀ x t, NeedsEqRefl S m.body m.sign m.focus x t →
      T.Equiv (f x) (f t) → S.Equiv x t) →
    (∀ x, NeedsStepPres S m.body m.sign m.focus x → PreservesStepsAt S T f x) →
    (∀ x, NeedsOutCover S m.body m.sign m.focus x → CoversOutgoingAt S T f x) →
    m.executes W z prior → o.ask.executes W z prior := by
  intro _ _ _ m reflect step cover given
  exact (o.ask.meaning W z prior).mpr
    (m.transport _ o.route (o.visit.displays o.authorized) reflect step cover
      ((m.meaning W z prior).mp given))

def observeAt (origin t x sign body : Atom) : Decode D.Observation := do
  match chosen : D.depart origin with
  | .error msg => throw msg
  | .ok v =>
    if ok : v.certified D.rank then
      return ⟨origin,v,chosen,ok,← Modal.read v.input.program t x sign body⟩
    else throw "an interpretation along the modal route lacks a declaration image"

end TypedDiagram

namespace Problem

variable (p : Problem r lookup q)

def readModal (k : Nat) : Decode p.diagram.Observation := do
  let .expression [.symbol "modal-question",.symbol "declared",
       .expression [.symbol "at",origin,t,x],sign,body] := q.question
    | throw "expected a declared modal question"
  unless p.diagram.commutes && p.verified k do
    throw "the written interpretations do not establish this diagram"
  p.diagram.observeAt origin t x sign body

theorem modal_origin {k : Nat} {o : p.diagram.Observation} (ok : p.readModal k = .ok o) :
    p.diagram.commutes ∧ p.verified k ∧ ∃ t x sign body,
      q.question = .expression [.symbol "modal-question",.symbol "declared",
        .expression [.symbol "at",o.origin,t,x],sign,body] ∧
      Modal.read o.visit.input.program t x sign body = .ok o.question := by
  unfold readModal at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  obtain ⟨commute,checked⟩ := Bool.and_eq_true_iff.mp
    (by assumption : p.diagram.commutes && p.verified k)
  unfold TypedDiagram.observeAt at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  obtain ⟨_,read,same⟩ := bind_ok ok
  cases Except.ok.inj same
  exact ⟨commute,checked,_,_,_,_,by assumption,read⟩

end Problem

section Emptying

open Observations.ConservativeGrowth.Controls.FlatGrowth

/-- One rule removes a member from a bag. After every step from a bag
with one member, the bag is empty. -/
def emptied : Modal.Question baseProgram :=
  ⟨.pos,bagAState .base,.box (.is (bagEmptyState .base))⟩

theorem emptied_holds : emptied.holds := base_display_bagA_box_bagEmpty

/-- The graph of the source derivations keeps the spelling of the sort
at the end of a step. There the same question is false. -/
theorem emptied_apart : ¬satPoint baseProgram.sourceGraph emptied.body emptied.focus :=
  base_raw_sourceGraph_box_fails

end Emptying

#print axioms Modal.Question.meaning
#print axioms Modal.Question.transport
#print axioms TypedDiagram.Observation.route
#print axioms TypedDiagram.Observation.carry
#print axioms Problem.modal_origin
#print axioms emptied_holds
#print axioms emptied_apart

end Mettapedia.GSLT.FamilyInterpretation
