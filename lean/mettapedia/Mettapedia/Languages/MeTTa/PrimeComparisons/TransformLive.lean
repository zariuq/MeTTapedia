module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.ScopedPremiseAdmission
public import Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.SharedJudgmentEvaluationReferences
public import Mettapedia.GSLT.Core.NonFactorization

/-!
# Pausing across a change of named evaluation context

The premise consumes the original scoped body, then resumes with a native
substitution. Its answer is the existing service runner's complete observation.
A version observes more than its contents. This is a conservative licence
for replay, not an assertion that equal outputs require equal versions.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.TransformLive

open Mettapedia.Machines Mettapedia.TypeTheory.NamedValueContexts
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.ScopedPremiseContinuation
open PrimeCandidates PrimeCandidates.DeclarationBased
open Presentation SharedJudgmentFragment SharedJudgmentServicePrograms SharedJudgmentServices
open SharedJudgmentPublicContext SharedJudgmentNamedContext
open Mettapedia.GSLT.Dynamics.ContextualEffectHandlers

variable {N R : Type} {n k m : Nat}

def selected (rev : RevisionEnvironment N R) : Reference N R → StoreReadToken N R
  | .versioned token => token
  | .live name => ⟨name, rev.current name⟩

def observe (t : Table N R k m) (rev : RevisionEnvironment N R) (ref : Reference N R) :=
  (selected rev ref, resolve t rev ref)

abbrev inputs : Judgments where
  Context := (n : Nat) × Tower.Ctx n
  Claim _ := Option Nat
  Witness {Γ} p := match p with
    | none => {b : Body Γ.1 // b.sourceContext = Γ.2}
    | some i => Sub Tower.Head i Γ.1

noncomputable section
open Classical

variable (op : Assembly) (t : Table N R k m) (rev : RevisionEnvironment N R)
    (b : Body n) (target : Tower.Ctx k) (σ : Sub Tower.Head n k)
    (frame : SharedJudgmentEvaluationReferences.Frame N R)

open Mettapedia.Machines.VersionedValidation.Publication (Owner)

def source (o : Owner) (b : Body n) : Scope inputs.Context := ⟨o, n, b.sourceContext⟩
def destination (o : Owner) (target : Tower.Ctx k) : Scope inputs.Context := ⟨o, k, target⟩

variable (first second : Owner) (old : OpenScopes inputs.Context)
    (live : (source first b).live old = true)

def replay (live : (source first b).live old = true) :=
  Ticket.pair (F := inputs) frame.evaluation (observe t rev) old
    (source first b) (destination second target) (p := none) (q := some n)
    ⟨b, rfl⟩ σ
    (fun read body env => read.2.map fun later =>
      ((body.val.substitute target env).bind later).run op)
    (SharedJudgmentEvaluationReferences.run op (precompose σ t) rev b frame) live

theorem replay_iff (new : Table N R k m) (now : RevisionEnvironment N R)
    (scopes : OpenScopes inputs.Context) :
    (replay op t rev b target σ frame first second old live).Allows scopes (observe new now) ↔
      observe new now frame.evaluation = observe t rev frame.evaluation ∧
        (source first b).live scopes = true ∧ (destination second target).live scopes = true := by
  unfold replay
  erw [Ticket.pair_iff (F := inputs) (p := none) (q := some n)]
  apply and_congr_right
  intro agrees
  rw [agrees, SharedJudgmentEvaluationReferences.run_eq_named,
    ← named_substitution_square op t rev b target σ frame.evaluation]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, by
    simp [SharedJudgmentNamedContext.run, resolveInput, observe, Function.comp_def]
    rfl⟩⟩

theorem pinned_survives [DecidableEq N] [DecidableEq R]
    (new : Table N R k m) (now : RevisionEnvironment N R)
    (scopes : OpenScopes inputs.Context) (pinned fresh : StoreReadToken N R)
    (env added : Sub Tower.Head k m)
    (published : publishVersion? t fresh added = some new) (found : t pinned = some env)
    (usingPinned : frame.evaluation = .versioned pinned) :
    (replay op t rev b target σ frame first second old live).Allows scopes (observe new now) ↔
      (source first b).live scopes = true ∧ (destination second target).live scopes = true := by
  rw [replay_iff, usingPinned]
  have same := versioned_resolution_preserved t new rev now fresh pinned added env published found
  simp [observe, selected, same, show resolve t rev (.versioned pinned) = some env from found]

theorem live_rebinding_refuses (new : Table N R k m) (now : RevisionEnvironment N R)
    (scopes : OpenScopes inputs.Context) (name : N)
    (usingLive : frame.evaluation = .live name) (changed : now.current name ≠ rev.current name) :
    ¬ (replay op t rev b target σ frame first second old live).Allows scopes (observe new now) := by
  rw [replay_iff, usingLive]
  intro allowed
  exact changed (congrArg (fun v => v.1.revision) allowed.1)

end
open Mettapedia.GSLT.Core.NonFactorization
open PrimeCandidates.SharedJudgmentNamedContext.Controls

/-- Stable origin inspection is insufficient even for this one native
service program. Its evaluation is attached to a live, independent name. -/
theorem inspection_does_not_determine_run :
    let tables (changed : Bool) := if changed then newTable else oldTable
    let revisions (changed : Bool) := if changed then after else before
    let f := SharedJudgmentEvaluationReferences.Controls.frame
    ¬ Factors (fun c => SharedJudgmentEvaluationReferences.inspectOrigin
      (tables c) (revisions c) body f [0])
      (fun c => SharedJudgmentEvaluationReferences.run common (tables c) (revisions c) body f) := by
  obtain ⟨stableRead, changedRun⟩ :=
    SharedJudgmentEvaluationReferences.Controls.stable_origin_live_evaluation
  exact NonTrivialFiber.not_factors ⟨false, true, stableRead.symm, changedRun⟩

/-- Conversely even identical evaluation environments need not authorize
a retained version. This is a distinction between observers of one read. -/
theorem equal_content_new_owner (env : Sub Tower.Head k m) :
    let table : Table String Nat k m := fun _ => some env
    resolve table before (.live "C") = resolve table after (.live "C") ∧
      observe table before (.live "C") ≠ observe table after (.live "C") := by
  refine ⟨rfl, fun eq => Nat.zero_ne_one ?_⟩
  exact congrArg (fun v => v.1.revision) eq

end Mettapedia.Languages.MeTTa.PrimeComparisons.TransformLive
