module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedPhaseRecords

/-!
# A successful merge of divergent copies through Alias

The first target duplicated a child. The next interpretation uses
the two copies in distinct commitments. The two-step path of the
original child is connected by Alias, independently of Join at the
outer boundary. The composed typed transporter therefore succeeds
and emits exactly three commitments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.ConvertedPhases

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native.Copying (Phase)
open Native.Copying.Converting (Accepted)
open Native.Converted (b obj client server)
open ConvertedJobs (sites request route start stop pending resume before after old new
  path question)
open Native.Receipts (index)
open TypedConversion renaming Tree → Receipt
open AuthoredCompilation (Declaration)
open ModuleGrammar

open ConvertedJobs renaming original → clientJob

open Native.Copying.Converting (Endpoints Preserves Satisfies inside)
open ContextualReduction (segment)
open EvaluationScopedValues (scope)

abbrev merged := applied.expand path

def leaf := Witness.premiseStep (.rule 1 [] [.base []]) token [] []
def left : Call := ⟨0,start,.rule 0 [] [leaf],between⟩
def center : Call := ⟨0,between,.rule 2 [] [leaf],pending⟩
def right : Call := ⟨0,resume,.rule 3 [] [leaf],stop⟩
def use : Call := ⟨0,twin,.rule 1 [] [.base []],token⟩

theorem endpoints : Endpoints (sites old.entry) (sites new.entry) (sites finalStage.entry)
    clientJob question path applied := by
  have observed := continued
  unfold Native.Copying.Converting.Continues ConvertedJobs.path ConvertedJobs.route at observed
  rw [List.forall_mem_cons,List.forall_mem_singleton] at observed
  exact ⟨observed.1.2.2.1,observed.2.2.2.2.1⟩

theorem preserved : Preserves (sites old.entry) (sites new.entry) (sites finalStage.entry)
    theory clientJob path applied := by
  rw [Preserves]
  change Satisfies theory ((Native.Copying.Converting.changes start stop
    (path.erase.steps (clientJob.call before))).map _)
  rw [ConvertedJobs.steps,ConvertedJobs.positions.2.2.2]
  change Satisfies theory [(start,start),(pending,resume),(stop,stop)]
  simp [Satisfies,transition]

theorem steps : merged.erase.steps (clientJob.call before) = [left,center,right] := by
  rw [ConvertedJobs.call]
  rfl

theorem descent :
    (merged.erase.slot 1 0).steps ⟨0,Native.Converted.a,.rule 0 [] [.base []],b⟩ = [use,use] ∧
    (merged.erase.slot 1 1).steps ⟨0,Native.Converted.a,.rule 0 [] [.base []],b⟩ = [use] ∧
    Native.Copying.Converting.Joins theory twin token [use,use] ∧
    ¬ Native.Connects twin token [use,use] := by
  refine ⟨rfl,rfl,?_,by decide +kernel⟩
  refine ⟨by simp,?_⟩
  change Satisfies theory [(twin,twin),(token,twin),(token,token)]
  simp [Satisfies,reply]

def childChecks := [(twin,twin),(token,token),(token,token),(token,twin)]
def connections := [(twin,twin),(token,twin),(token,token)] ++ childChecks ++
  ([(twin,twin),(token,token)] ++ childChecks)

set_option maxHeartbeats 1500000 in
theorem inside_eq :
    (inside before merged.erase clientJob.proof).equalities = connections := by
  simp only [ConvertedJobs.original,ConvertedJobs.request,ConvertedJobs.child,inside,
    Native.Copying.Converting.sequence,ConvertedJobs.ordinal.1,ConvertedJobs.ordinal.2.1]
  rfl

theorem accepted :
    Accepted client (sites old.entry) provider (sites finalStage.entry)
      (equivalentSetoid client old.definition) theory clientJob question merged := by
  refine (continued.compose_iff ConvertedJobs.accepted).mpr ⟨endpoints,preserved,?_⟩
  change Satisfies theory (inside before merged.erase clientJob.proof).equalities
  rw [inside_eq]
  simp [connections,childChecks,Satisfies,reply]

theorem emitted (order : Nat → Bool) (frames : Control.FrameSet) :
    ContextualReduction.Trace
      (segment .equational order frames (finalStage.result provider).program)
      [Native.Route.observation left,Native.Route.observation center,Native.Route.observation right]
      (scope start) (scope stop) := by
  have result := (accepted.emitted (fun _ => rfl) (fun _ => rfl) order frames).2.2
  change ContextualReduction.Trace _ ((merged.erase.steps (clientJob.call before)).map
    Native.Route.observation) _ _ at result
  rw [steps] at result
  exact result

theorem submitted :
    ∃ cert n, Native.Copying.Converting.submit client (sites old.entry) provider
      (sites finalStage.entry) clientJob question merged cert n :=
  Native.Copying.Converting.submit_iff.mpr accepted

#print axioms preserved
#print axioms descent
#print axioms accepted
#print axioms emitted
#print axioms submitted

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.ConvertedPhases
