module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.ScopedPremiseContinuation
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.ContextualFiringBeta

/-!
# A dependent premise across a pause

The second premise imports the argument of a checked beta firing under
one more binder. Successful resumption denotes the outer variable, not
the new binder. This example also separates reusing an unchanged opening
from reopening a telescope with the very same sorts and handle.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.ScopedPremiseContinuation.Beta

open Mettapedia.OSLF.Binding
open Mettapedia.Machines.VersionedValidation.Publication (Owner)
open Mettapedia.OSLF.Binding.LambdaContextualRung (Srt sig lamT)
open ContextualFiringFamily.StrongBeta (Beta)

local instance : DecidableEq sig.Srt := inferInstanceAs (DecidableEq Srt)

def argument {Γ : Ctx sig} {s : Srt} {before after : Term sig Γ s} :
    Beta before after → Term sig Γ s
  | .beta _ arg => arg

abbrev BetaContext := Ctx sig
abbrev Equation (Γ : BetaContext) :=
  (s : sig.Srt) × (Term sig Γ s × Term sig Γ s)

abbrev betaJudgments : Judgments where
  Context := BetaContext
  Claim := Equation
  Witness equation := Beta equation.2.1 equation.2.2

def useBeta {Γ : BetaContext} {s : sig.Srt} {before after : Term sig Γ s} {A : Type}
    (owner : Owner) (checked : Beta before after) (next : Beta before after → Agenda betaJudgments A) :
    Agenda betaJudgments A :=
  .use (Γ := Γ) (claim := ⟨s, before, after⟩) owner checked next

def firstScope : Scope BetaContext := (Openings.empty : Openings BetaContext).opened 7 [.term]

def firstWorld : Openings BetaContext := Openings.empty.enter 7 [.term]

def secondScope : Scope BetaContext := firstWorld.opened 8 [.term, .term]

def liveWorld : Openings BetaContext := firstWorld.enter 8 [.term, .term]

abbrev Answer := Term sig [] Srt.term

def result : Answer := lamT (lamT (.var (.succ .zero)))

def nextPremise (arg : Term sig [.term] .term) : Agenda betaJudgments Answer :=
  useBeta secondScope.owner
    (Beta.beta (.var .zero) (weaken (S := sig) (t := Srt.term) arg))
    (fun earlier => .finish (lamT (lamT (argument earlier))))

def start : Pending betaJudgments Answer :=
  ⟨[], useBeta firstScope.owner (Beta.beta (.var .zero) (.var .zero))
    (fun earlier => nextPremise (argument earlier))⟩

def suspended : Pending betaJudgments Answer :=
  ⟨[firstScope], nextPremise (.var .zero)⟩

theorem first_premise_pauses : run liveWorld.read 1 start = .paused suspended := by
  rfl

theorem resume_imports_outer_variable :
    resume liveWorld.read 1 (.paused suspended) = .finished result := by
  rfl

theorem uninterrupted :
    run liveWorld.read 2 start = .finished result := by
  calc
    run liveWorld.read 2 start =
        resume liveWorld.read 1 (run liveWorld.read 1 start) :=
      run_split (F := betaJudgments) (Answer := Answer) liveWorld.read 1 1 start
    _ = resume liveWorld.read 1 (.paused suspended) :=
      congrArg (resume (F := betaJudgments) liveWorld.read 1) first_premise_pauses
    _ = .finished result := resume_imports_outer_variable

theorem unrelated_opening_preserves_resumption :
    resume (liveWorld.enter 9 [.term]).read 1 (.paused suspended) = .finished result := by
  rfl

theorem reopened_same_telescope_refuses_old_pause :
    resume ((liveWorld.exit firstScope.owner).enter 7 [.term]).read 1
      (.paused suspended) = .expired firstScope := by
  rfl

theorem cancelled_first_scope_refuses_old_pause :
    resume (liveWorld.exit firstScope.owner).read 1 (.paused suspended) =
      .expired firstScope := by
  rfl

theorem scope_shape_is_checked :
    resume ({liveWorld with active := Function.update liveWorld.active 8 (some [.term])}).read 1
      (.paused suspended) = .expired secondScope := by
  rfl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.ScopedPremiseContinuation.Beta
