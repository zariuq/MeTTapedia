module

public import Mettapedia.Languages.MeTTa.HE.Spec.Eval
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.ScopedPremiseContinuation

/-!
# A scoped premise for HE's held unify branches

A successful premise retains the resulting frame and the materialized
chosen branch. A negative premise carries the source's no-match judgment.
Exhaustion or a missing witness is neither. The unselected branch is not
evaluated, and the historical and certified readouts of the frame remain
distinguishable.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.ScopedUnifyPremise

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE.Spec.Type.Presentation (TypeSubst)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.ScopedPremiseContinuation
open Spec.Eval (BindingFrame BindingReadout FrameResult GroundedDispatch EvalTypeService storageTypeService)
open Spec.Eval.Minimal (CoreStepRel)
open Spec.Eval.Steps (UnifyCandidateRel UnifyNoMatchRel)

def frameKey (frame : BindingFrame) : Bindings × Option TypeSubst :=
  ⟨frame.bindings, match frame.readout with
    | .historical => none
    | .selected table _ => some table⟩

theorem frameKey_injective : Function.Injective frameKey := by
  intro first second agrees
  rcases first with ⟨one, original⟩
  rcases second with ⟨two, live⟩
  have constraints : one = two := congrArg Prod.fst agrees
  subst two
  have readouts := congrArg Prod.snd agrees
  cases original with
  | historical =>
    cases live with
    | historical => rfl
    | selected table proof => cases readouts
  | selected table proof =>
    cases live with
    | historical => cases readouts
    | selected other certificate =>
      have result : table = other := Option.some.inj readouts
      subst other
      rfl

def frameEq : DecidableEq BindingFrame := fun first second =>
  decidable_of_iff (frameKey first = frameKey second)
    ⟨fun equal => frameKey_injective equal, congrArg frameKey⟩

local instance : DecidableEq BindingFrame := frameEq

inductive Choice where
  | match_
  | noMatch

def Chosen (target pattern yes : Atom) (input : BindingFrame) : Choice → Type
  | .match_ => {result : FrameResult //
      UnifyCandidateRel target pattern input.bindings result.2.bindings ∧
      BindingFrame.Update .renew input result.2 ∧
      BindingFrame.Materialization result.2 yes result.1}
  | .noMatch => PLift (UnifyNoMatchRel target pattern input.bindings)

abbrev judgments (target pattern yes : Atom) : Judgments where
  Context := BindingFrame
  Claim _ := Choice
  Witness {Γ} := Chosen target pattern yes Γ

def answer {target pattern yes : Atom} {input : BindingFrame} (no : Atom)
    (choice : Choice) : Chosen target pattern yes input choice → FrameResult :=
  match choice with
  | .match_ => fun hit => hit.val
  | .noMatch => fun _ => (no, input)

def plan {target pattern yes : Atom} (scope : Scope BindingFrame) (no : Atom)
    (choice : Choice) (witness : Chosen target pattern yes scope.telescope choice) :
    Agenda (judgments target pattern yes) FrameResult :=
  .use (Γ := scope.telescope) (claim := choice) scope.owner witness
    (fun retained => .finish (answer no choice retained))

/-- In both directions, the source unify step is exactly the conclusion
of a supplied checked branch at the same live binding frame. This
preserves the input frame on genuine failure. -/
theorem source_exact (space : Space) (dispatch : Spec.Eval.GroundedDispatch) (visible : List Atom)
    (protectedScope : List String) (typing : EvalTypeService) (caller : Option Atom)
    (scope : Scope BindingFrame) (target pattern yes no : Atom) (result : FrameResult) :
    CoreStepRel space dispatch visible (.expression [.symbol "unify", target, pattern, yes, no])
        scope.telescope result (protectedScope := protectedScope) (typing := typing) (caller := caller) ↔
      ∃ (choice : Choice) (witness : Chosen target pattern yes scope.telescope choice),
        (plan scope no choice witness).conclusion = result := by
  constructor
  · intro native
    generalize shape : (.expression [.symbol "unify", target, pattern, yes, no] : Atom) = expression at native
    cases native <;> simp at shape
    case unifySuccess =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := shape
      exact ⟨.match_, ⟨(_, _), by assumption, by assumption, by assumption⟩, rfl⟩
    case unifyNoMatch =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := shape
      exact ⟨.noMatch, ⟨by assumption⟩, rfl⟩
    case unifyBadArity =>
      subst_vars
      contradiction
  · rintro ⟨choice, witness, rfl⟩
    cases choice with
    | match_ =>
      obtain ⟨⟨value, out⟩, found, extended, borrowed⟩ := witness
      exact .unifySuccess _ _ _ _ _ value _ out found extended borrowed
    | noMatch =>
      exact .unifyNoMatch _ _ _ _ _ _ witness.down

theorem completes_if_live {target pattern yes : Atom} (scope : Scope BindingFrame)
    (world : OpenScopes BindingFrame) (live : scope.live world = true) (no : Atom)
    (choice : Choice) (witness : Chosen target pattern yes scope.telescope choice) :
    run world 1 ⟨[], plan scope no choice witness⟩ = .finished (answer no choice witness) := by
  apply run_completed
  · rfl
  · simp [plan, Agenda.openings, live]

end Mettapedia.Languages.MeTTa.HE.ScopedUnifyPremise
