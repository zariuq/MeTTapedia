module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedKnowledgeCut

/-! # Prepare the two original knowledge cuts without publishing a tell
The matching and tell batches are staged privately. The before-tell ask
uses the first saved cut, not the last one. Either cut carries exactly
its own outstanding disequalities. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Cut
open Mettapedia.OSLF.Binding
open ContextualFrameWorklist (Result)
open History (Batch Book facts current push)
variable {S : Signature} {V : Type} {d : V → MetaArity S}

structure Budget where
  matchFuel : Nat
  tellFuel : Nat
  askFuel : Nat
def batch (k : Facts d) (fuel : Nat) : Batch d := ⟨k.equal,fuel,k.apart⟩
def appended (req : Request d) (cost : Budget) (w : List (Batch d)) :=
  batch req.tells cost.tellFuel :: batch req.matching cost.matchFuel :: w

def atCut (K : Facts d) (req : Request d) (before : Result (K.add req.matching).equal)
    (after : Result (full K req).equal) : Result (ask K req).equal := by
  rcases req with ⟨matching,tells,timing,guards⟩
  cases timing with | beforeTells => exact before | afterTells => exact after

variable [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] [DecidableEq V]
def stage {w : List (Batch d)} (b : Book d w) (req : Request d) (cost : Budget) :
    Gate × Book d (appended req cost w) :=
  let m := push b (batch req.matching cost.matchFuel)
  let t := push m (batch req.tells cost.tellFuel)
  let cut := atCut (facts w) req (current m).result (current t).result
  (decision (facts w) req (current t).result cut cost.askFuel,t)

inductive Prepared (A : Type 1) where
  | ready (value : A)
  | stopped (why : Gate)

def onlyIf {A : Type 1} (g : Gate) (next : Unit → Prepared A) : Prepared A :=
  match g with | .allow => next () | other => .stopped other

theorem onlyIf_comp {A : Type 1} (g h : Gate) (next : Unit → Prepared A) :
    onlyIf g (fun _ => onlyIf h next) = onlyIf (andThen g (fun _ => h)) next := by
  cases g <;> rfl

/-- Short-circuit the *solver continuation* too: before-tell refusal never
runs the solver on the firing's own additions. No checkpoint is handed
to the publisher unless every phase authorizes it. -/
def transaction {w : List (Batch d)} (b : Book d w) (req : Request d) (cost : Budget) :
    Prepared (Book d (appended req cost w)) :=
  let m := push b (batch req.matching cost.matchFuel)
  match req.timing with
  | .beforeTells =>
    onlyIf (fromFeasible (feasible ((facts w).add req.matching) (current m).result)) fun _ =>
    onlyIf (checks ((facts w).add req.matching) (current m).result cost.askFuel req.guards) fun _ =>
      let t := push m (batch req.tells cost.tellFuel)
      onlyIf (fromFeasible (feasible (full (facts w) req) (current t).result)) fun _ => .ready t
  | .afterTells =>
    let t := push m (batch req.tells cost.tellFuel)
    onlyIf (fromFeasible (feasible (full (facts w) req) (current t).result)) fun _ =>
    onlyIf (checks (full (facts w) req) (current t).result cost.askFuel req.guards) fun _ => .ready t

theorem transaction_exact {w : List (Batch d)} (b : Book d w) (req : Request d) (cost : Budget) :
    transaction b req cost = onlyIf (stage b req cost).1 (fun _ => .ready (stage b req cost).2) := by
  rcases req with ⟨matching,tells,timing,checks_⟩
  cases timing <;> simp only [transaction,stage,decision,atCut,ask,onlyIf_comp]

theorem stage_valid {w : List (Batch d)} (b : Book d w) (req : Request d) (cost : Budget) :
    Valid (stage b req cost).1 (Licensed (facts w) req) := decision_valid ..

/-- A fresh solver starts from the complete original constraints at each
cut. Different fuel or helper identities need not produce the same residual. -/
def recompute (K : Facts d) (req : Request d) (fullFuel askFuel probeFuel : Nat) :=
  decision K req (ContextualFrameWorklist.run fullFuel d (full K req).equal)
    (ContextualFrameWorklist.run askFuel d (ask K req).equal) probeFuel

theorem agrees_with_fresh {w : List (Batch d)} (b : Book d w) (req : Request d) (cost : Budget)
    (fullFuel askFuel probeFuel : Nat) (inc : (stage b req cost).1 ≠ .unknown)
    (fresh : recompute (facts w) req fullFuel askFuel probeFuel ≠ .unknown) :
    (stage b req cost).1 = .allow ↔ recompute (facts w) req fullFuel askFuel probeFuel = .allow :=
  (exact_of_decided (stage_valid ..) inc).trans (exact_of_decided (decision_valid ..) fresh).symm

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Cut
