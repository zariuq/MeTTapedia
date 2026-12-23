module

public import Mettapedia.GSLT.Compilation.Correctness.Families.WrittenMaps
public import Mettapedia.GSLT.Compilation.Correctness.Families.StepQuestions
public import Mettapedia.GSLT.Compilation.Correctness.Observations.RegionalBehavior

/-!
# Reading operational questions at a common receiver

An existential visit chooses one map for the entire batch. The same
source assignment transports the endpoints of a path, an observed
step or a behavioral comparison. Modal atoms move on the route of
their subject. A region retains its original points as well as their
images, since it asks for lifts back to the source.

These are local meanings. Passing to every continuation of an open
family requires the corresponding preservation and coverage laws.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Cospan

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Document
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.IndexedOperational.OperationalColimits (Test)
open IndCompiler IndCompiler.Contextual
open Receiving (positive)
open LbnfDecode (Decode)
open SortReadback (bind_ok)

inductive Local (s : Submission) where
  | statement (p : s.Claim)
  | observation (o : Frames.Observation s.program)

def Local.holds {s : Submission} : Local s → Prop
  | .statement q => Positive.Family.answers s.program q
  | .observation o => o.holds Frames.source

def Local.runs {s : Submission} {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
    {G : Type} (X : Interface.Frames Tm Hom) (z : Obj) (prior : G) : Local s → Prop
  | .statement q => positive s.program q ∧
    s.program.executePlans X z prior (fun _ : Fin 1 => q)
  | .observation o => o.holds (Frames.live X z prior)

theorem Local.runs_iff {s : Submission} {Obj : Type*} {Tm : Obj → Type}
    {Hom : Obj → Obj → Type} {G : Type} (X : Interface.Frames Tm Hom) (z : Obj)
    (prior : G) (q : Local s) : q.runs X z prior ↔ q.holds := by
  cases q with
  | observation o => exact o.execution X z prior
  | statement q =>
    simp only [runs,holds,Program.executePlans_iff,Positive.Family.answers,forall_const]

def atEnds {s : Submission} (policy : Frames.Scope) (name : String) (p : StepQuestion s) :
    Decode (Local s) := do
  if name == "behavior" then
    return .observation (.behavior policy p.left p.right)
  let kind ← match name with
    | "same" => pure Test.same
    | "conversion" => pure Test.equivalent
    | "step" => pure Test.contraction
    | "reach" => pure Test.reach
    | "modulo" => pure Test.modulo
    | _ => throw "unknown observation on two points"
  return .observation (.test policy (kind,p.left,p.right))

/-- The order and scope of rigid objects are shared by all points.
For closed regions we also need the points to be distinct. -/
def regionAt (P : Program) (xs : Atom) : Decode (List P.State) := do
  let rows ← fields "points" xs
  let keys := ProviderTables.freshNames P.root xs
  let env ← ProviderTables.parameters P keys
  let points ← rows.mapM fun row => do
    let [t,x] ← fields "point" row | throw "expected a sort and an object"
    return Modal.state P env (← Modal.point P env keys t x)
  unless !points.isEmpty && decide points.Nodup do throw "expected a nonempty region of distinct points"
  return points

/-- This selects the presentations to visit in searching for
premises. A complete answer still has to cover the outgoing edges. -/
def reading : Atom → Bool
  | .symbol "presentation" | .symbol "equational"
  | .expression [.symbol "presented",.expression (.symbol "presentations" :: _)] => true
  | _ => false

variable {r : ModuleGrammar.Reader} {L : Vertex → Decode Submission}
  {b : Part r L} {tip : Place L}

namespace Part.Cone

variable (c : b.Cone tip)

def received (q : Atom) : Decode tip.input.Claim := do
  let w ← b.origins.read q
  let some p := c.ask w | throw "the contexts do not join at the receiver"
  return p

def observe (policy name l t : Atom) : Decode (Local tip.input) := do
  let .symbol mode := name | throw "expected an observation name"
  let p ← c.received (.expression [.symbol "between",l,t])
  if ok : positive tip.input.program p then
    atEnds (← Frames.Scope.read policy) mode (← StepQuestion.ofPath ⟨p,ok⟩)
  else throw "expected two endpoints"

/-- Each modal atom keeps the route of the subject. -/
def modality (policy site sort term sign body : Atom) : Decode (Local tip.input) := do
  let i ← b.origins.find site
  let q ← Modal.read (b.origins.stage i).program sort term sign body
  return .observation (.modal (← Frames.Scope.read policy) (q.image (c.atIndex i).action))

def cover (policy profile site points : Atom) : Decode (Local tip.input) := do
  unless reading profile do throw "unknown reading of the source"
  let i ← b.origins.find site
  let src := (b.origins.stage i).program
  let xs ← regionAt src points
  return .observation (.cover (← Frames.Scope.read policy) src (c.atIndex i).action.state xs)

def visit : Atom → Decode (Local tip.input)
  | .expression [.symbol "observe",policy,name,l,t] => c.observe policy name l t
  | .expression [.symbol "modal-question",policy,.expression [.symbol "at",site,t,x],sign,body] =>
    c.modality policy site t x sign body
  | .expression [.symbol "cover",policy,profile,site,points] => c.cover policy profile site points
  | q => Local.statement <$> c.received q

def visits (q : Atom) : Decode (List (Local tip.input)) :=
  if TypedDiagram.questions q = [] then .error "expected a nonempty batch"
  else (TypedDiagram.questions q).mapM c.visit

theorem ordered_visits {q : Atom} {xs : List (Local tip.input)} (ok : c.visits q = .ok xs) :
    xs ≠ [] ∧ List.Forall₂ (fun x y => c.visit x = .ok y) (TypedDiagram.questions q) xs := by
  unfold visits at ok
  split at ok
  · contradiction
  · rename_i h
    have parts := Mettapedia.Data.List.mapM_success_forall₂ _ _ _ ok
    refine ⟨fun empty => h ?_,parts⟩
    exact List.length_eq_zero_iff.mp (by simpa only [empty,List.length_nil] using parts.length_eq)

theorem modal_route {policy site sort term sign body : Atom} {w : Local tip.input}
    (seen : c.modality policy site sort term sign body = .ok w) :
    ∃ i q m, b.origins.find site = .ok i ∧
      Modal.read (b.origins.stage i).program sort term sign body = .ok q ∧
      Frames.Scope.read policy = .ok m ∧ Positive.Route (c.atIndex i).action ∧
      w = .observation (.modal m (q.image (c.atIndex i).action)) := by
  obtain ⟨i,here,seen⟩ := bind_ok seen
  obtain ⟨q,formed,seen⟩ := bind_ok seen
  obtain ⟨policy,read,seen⟩ := bind_ok seen
  exact ⟨i,q,policy,here,formed,read,(c.atIndex i).justified,(Except.ok.inj seen).symm⟩

end Part.Cone

namespace Request

variable {lookup : String → Option Doc} {file family name : String}
  (p : Request r lookup file family name)

/-- Choose a single typed map. Universal questions have a meaning
at that stage even when their truth cannot be enumerated. -/
def AtSomeVisit : Prop :=
  ∃ i k d xs, p.atRank i k = .ok d ∧ d.images.visits p.asked = .ok xs ∧
    ∀ q ∈ xs, q.holds

theorem one_visit {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (z : Obj) (prior : G) :
    p.AtSomeVisit ↔ ∃ i k d xs, p.atRank i k = .ok d ∧
      d.images.visits p.asked = .ok xs ∧
      d.tip.input.Witnessed ∧ (∃ v, submit r lookup v = .ok d.tip.input) ∧
      xs.length = (TypedDiagram.questions p.asked).length ∧
      ∀ q ∈ xs, q.runs X z prior := by
  constructor
  · rintro ⟨i,k,d,xs,chosen,asked,known⟩
    exact ⟨i,k,d,xs,chosen,asked,d.tip.input.witnessed,⟨d.tip.address.site,d.tip.found⟩,
      (d.images.ordered_visits asked).2.length_eq.symm,
      fun q mem => (q.runs_iff X z prior).mpr (known q mem)⟩
  · rintro ⟨i,k,d,xs,chosen,asked,_,_,_,run⟩
    exact ⟨i,k,d,xs,chosen,asked,fun q mem => (q.runs_iff X z prior).mp (run q mem)⟩

#print axioms Local.runs_iff
#print axioms Part.Cone.ordered_visits
#print axioms Part.Cone.modal_route
#print axioms one_visit

end Request

end Mettapedia.GSLT.FamilyInterpretation.Cospan
