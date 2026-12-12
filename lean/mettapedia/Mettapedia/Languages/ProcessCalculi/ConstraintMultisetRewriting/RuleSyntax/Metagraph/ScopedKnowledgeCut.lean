module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedKnowledgeHistory
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStoreStep

/-! # A declared ask cut and joint consistency for live contextual guards
Only selected matching constraints precede the before-tell cut. Full
consistency is required at either timing. A failed trial to make terms
equal is not a tell into the guest. The caller may use a fresh solver
or reuse its cut; their completed permissions agree. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Cut
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open ContextualResidual (Problem Models)
open ContextualFrameWorklist (Result)
open SetStore (AskTiming)
variable {S : Signature} {V : Type} {d : V → MetaArity S}

structure Request (d : V → MetaArity S) where
  matching : Facts d
  tells : Facts d
  timing : AskTiming
  guards : List (Mode × Query d)

def full (K : Facts d) (req : Request d) := (K.add req.matching).add req.tells
def ask (K : Facts d) (req : Request d) := match req.timing with
  | .beforeTells => K.add req.matching
  | .afterTells => full K req
def Licensed (K : Facts d) (req : Request d) :=
  Feasible (full K req) ∧ ∀ g ∈ req.guards, Grants (ask K req) g.2 g.1

def fromFeasible : Feasibility → Gate
  | .feasible => .allow
  | .unknown => .unknown
  | .impossible => .conflict

def andThen : Gate → (Unit → Gate) → Gate
  | .allow,next => next ()
  | other,_ => other

def guardThen (g : Gate) (next : Unit → Gate) : Gate := match g with
  | .unknown => match next () with | .refuse => .refuse | .conflict => .conflict | _ => .unknown
  | other => andThen other next

def Valid (g : Gate) (P : Prop) := (g=.allow → P) ∧ ((g=.refuse ∨ g=.conflict) → ¬ P)

theorem conjunction {p q : Prop} {g : Gate} {next : Unit → Gate} (left : Valid g p)
    (right : Valid (next ()) q) : Valid (andThen g next) (p ∧ q) := by
  cases g <;> simp_all [Valid,andThen]

theorem guard_conjunction {p q : Prop} {g : Gate} {next : Unit → Gate} (left : Valid g p)
    (right : Valid (next ()) q) : Valid (guardThen g next) (p ∧ q) := by
  cases g <;> cases h : next () <;> simp_all [Valid,guardThen,andThen]

variable [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)]

def test (K : Facts d) (r : Result K.equal) (fuel : Nat) (g : Mode × Query d) :=
  (inspect K r g.2 (g.1 == .different) fuel).gate g.1

theorem test_valid (K : Facts d) (r : Result K.equal) (fuel : Nat) (g : Mode × Query d) :
    Valid (test K r fuel g) (Grants K g.2 g.1) := by
  let st := inspect K r g.2 (g.1 == .different) fuel
  have sound := inspect_sound K r g.2 (g.1 == .different) fuel
  refine ⟨gate_allows sound g.1,?_⟩
  rintro (refusal|conflict)
  · exact gate_refuses sound g.1 refusal
  · have only (status : Status) (m : Mode) : status.gate m = .conflict → status = .inconsistent := by
      cases status <;> cases m <;> simp [Status.gate]
    have impossible := only st g.1 conflict
    change Meaning K g.2 st at sound
    rw [impossible] at sound
    cases g.1 <;> simp_all [Meaning,Grants]

def checks (K : Facts d) (r : Result K.equal) (fuel : Nat) : List (Mode × Query d) → Gate
  | [] => .allow
  | g::gs => guardThen (test K r fuel g) (fun _ => checks K r fuel gs)

theorem checks_valid (K : Facts d) (r : Result K.equal) (fuel : Nat) (gs : List (Mode × Query d)) :
    Valid (checks K r fuel gs) (∀ g ∈ gs, Grants K g.2 g.1) := by
  induction gs with
  | nil => simp [Valid,checks]
  | cons g gs ih => simpa only [checks,List.forall_mem_cons] using guard_conjunction (test_valid K r fuel g) ih

def decision (K : Facts d) (req : Request d) (whole : Result (full K req).equal) (cut : Result (ask K req).equal) (fuel : Nat) :=
  match req.timing with
  | .beforeTells => andThen (fromFeasible (feasible (ask K req) cut)) fun _ =>
    andThen (checks (ask K req) cut fuel req.guards) fun _ => fromFeasible (feasible (full K req) whole)
  | .afterTells => andThen (fromFeasible (feasible (full K req) whole)) fun _ =>
    checks (ask K req) cut fuel req.guards

theorem decision_valid (K : Facts d) (req : Request d) (whole : Result (full K req).equal)
    (cut : Result (ask K req).equal) (fuel : Nat) : Valid (decision K req whole cut fuel) (Licensed K req) := by
  have sound (T : Facts d) (s : Result T.equal) : Valid (fromFeasible (feasible T s)) (Feasible T) := by
    have truth := feasible_sound T s
    cases val : feasible T s <;> simp_all [fromFeasible,Valid]
  unfold decision; split
  · rename_i when_
    let after := fromFeasible (feasible (full K req) whole)
    let tests := checks (ask K req) cut fuel req.guards
    have mid := conjunction (next:=fun _ => after) (checks_valid _ cut fuel req.guards) (sound _ whole)
    have before := conjunction (next:=fun _ => andThen tests (fun _ => after)) (sound _ cut) mid
    have refine_ : Feasible (full K req) → Feasible (ask K req) := by
      rintro ⟨Y,t,h,ok⟩
      exact ⟨Y,t,h,by simpa only [ask,when_] using ((holds_add ..).mp ok).1⟩
    exact ⟨fun ok => ⟨(before.1 ok).2.2,(before.1 ok).2.1⟩,
      fun fail a => before.2 fail ⟨refine_ a.1,a.2,a.1⟩⟩
  · exact conjunction (sound _ whole) (checks_valid _ cut fuel req.guards)

theorem exact_of_decided {P : Prop} {g : Gate} (law : Valid g P) (done_ : g≠.unknown) : g=.allow ↔ P := by
  cases g <;> simp_all [Valid]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Cut
