module

public import Mettapedia.GSLT.Compilation.Correctness.Observations.ConstantTargets

/-!
# Questions about one step at the receiving stage

An observation of one step and a question about reachability can
name exactly the same endpoints. They use the same typed transport
of those endpoints. Only the former requires one actual action.
A successful derivation suffices for a positive observation. Refusal
requires a separate exclusion argument.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Receiving (Plan Hop positive)
open IndCompiler.Contextual DependentJudgments
open LbnfDecode (Decode)
open SortReadback (bind_ok)

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Motion (observe)
open TypedDiagram (Request)

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc} {n : Nat}
    {plan : Plan n} {q : Inquiry} {site : Submission}

structure StepQuestion (s : Submission) where
  received : Request s
  left : s.program.State
  right : s.program.State
  ends : observe received.val.val = .path left.val right.val
  action : s.Claim
  step : observe action.val = .step left.val right.val

namespace StepQuestion

def ofPath (p : Request site) : Decode (StepQuestion site) :=
  match p with
  | ⟨⟨⟨n,Γ,hs,.path a b⟩,typed⟩,admitted⟩ =>
    let proof := (Motion.path_points (T := site.program.root)
      (q := ⟨n,Γ,hs,.path a b⟩) rfl).mp typed
    .ok ⟨⟨⟨_,typed⟩,admitted⟩,⟨_,proof.1⟩,⟨_,proof.2⟩,rfl,⟨⟨_,Γ,hs,.step a b⟩,typed⟩,rfl⟩
  | _ => .error "expected two endpoints for the observed step"

theorem original {p : Request site} {s : StepQuestion site} (ok : ofPath p = .ok s) :
    s.received = p := by
  obtain ⟨⟨⟨n,Γ,hs,g⟩,typed⟩,pos⟩ := p
  cases g <;> first | contradiction | (cases ok; rfl)

variable (s : StepQuestion site)

def holds := site.program.sourceGraph.Step s.left s.right

theorem observation {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (W : Interface.Frames Tm Hom) (z : Obj) (prior : G) :
    s.holds ↔ (site.program.executionGraph W z prior).Step s.left s.right :=
  ((site.program.comparison W z prior).steps _ _).symm

theorem exists_action : s.holds ↔
    PathPremises.Edge site.program.edge (fun w => site.program.fires w) s.left s.right :=
  (site.program.fires_iff ..).symm

theorem reachable (one : s.holds) : Program.Reads (.any site.program) s.received.val :=
  (Program.Reads.path_iff s.ends).mpr (Program.Reaches.of_edge one)

def found (k : Nat) :=
  Motion.OpenSearch.search site.program s.action.val.context [] k s.action.val.goal

theorem yes {k : Nat} (ok : s.found k) : s.holds := by
  have proof := Motion.OpenSearch.tree (Motion.OpenSearch.sound ok)
  have premises := List.forall_mem_append.mp s.action.property
  have scope := Embedding.frame (P := site.program) (g := s.action.val.goal) premises.2
  have caller : Motion.Caller site.program.root.entry site.program.root.judgments
      s.action.val.context s.action.val.context s.action.val.assumptions ids :=
    ⟨scope,(Embedding.stay site.program s.action.val.context).typed,premises.1⟩
  have answer := proof.specialize site.stage.formed caller (by intro p hp; cases hp)
  rw [Motion.requirements_at_ids] at answer
  exact ⟨_,_,.refl _,⟨s.action,(site.program.view_step ..).mpr s.step,answer.choose_spec⟩,.refl _⟩

theorem no (ok : Program.ConstantTargets.disallowed site.program s.right) : ¬s.holds :=
  Program.ConstantTargets.no_step ok

def verdict (k : Nat) : Option Bool :=
  if s.found k then some true
  else if Program.ConstantTargets.disallowed site.program s.right then some false
  else none

theorem sound {k : Nat} {b : Bool} (answered : s.verdict k = some b) :
    s.holds ↔ b = true := by
  unfold verdict at answered
  split at answered
  · cases answered; exact iff_of_true (s.yes (by assumption)) rfl
  · split at answered <;> try contradiction
    cases answered; exact iff_of_false (s.no (by assumption)) (by decide)

end StepQuestion

namespace Problem

variable (p : Problem r lookup q)

def readStep (k : Nat) : Decode (StepQuestion p.diagram.receiver) := do
  let .expression [.symbol "observe",.symbol "declared",.symbol "step",l,t] := q.question
    | throw "expected a declared step observation"
  unless p.diagram.commutes && p.verified k do
    throw "the written interpretations do not establish this diagram"
  StepQuestion.ofPath (← p.diagram.receive (.expression [.symbol "between",l,t]))

theorem step_origin {k : Nat} {s : StepQuestion p.diagram.receiver} (read : p.readStep k = .ok s) :
    p.diagram.commutes ∧ p.verified k ∧ ∃ l t,
      q.question = .expression [.symbol "observe",.symbol "declared",.symbol "step",l,t] ∧
      p.diagram.receive (.expression [.symbol "between",l,t]) = .ok s.received := by
  unfold readStep at read
  split at read <;> try contradiction
  split at read <;> try contradiction
  obtain ⟨a,asked,ok⟩ := bind_ok read
  obtain ⟨agree,checked⟩ := Bool.and_eq_true_iff.mp (by assumption : p.diagram.commutes && p.verified k)
  exact ⟨agree,checked,_,_,by assumption,by rwa [StepQuestion.original ok]⟩

#print axioms step_origin
#print axioms StepQuestion.observation
#print axioms StepQuestion.sound

end Problem
end Mettapedia.GSLT.FamilyInterpretation
