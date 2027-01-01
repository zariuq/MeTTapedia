module

public import Mettapedia.GSLT.Compilation.Correctness.OpenRuleMatching

import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualFrameWorklist
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualBindingWorklist
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualSolverSelect
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualFrameRefutation
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualFrame
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualBindingCase
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualResidualContext
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualRigidSolver
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualSolverCases
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualShapeRefutation
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.EquationStore
import all Mettapedia.OSLF.Syntax.BindingSignature
import all Init.Core
import all Init.Prelude
import all Init.WF
import all Init.SizeOf
import all Init.WFTactics
import all Init.Data.Nat.Basic
import all Init.Data.Nat.Div.Basic
import all Init.Data.Nat.Lemmas
import all Init.Data.List.Basic
import all Init.Data.List.Impl
import all Init.Data.List.TakeDrop
import all Init.Data.List.Sort.Basic
import all Init.Data.List.Sort.Impl
import all Init.Data.String.Basic
import all Init.Data.String.Legacy
import all Init.Data.String.Decode
import all Init.Data.String.Slice
import all Init.Data.String.Search
import all Init.Data.String.Pattern.String
import all Init.Data.ByteArray.Basic
import all Init.Data.Option.Basic
import all Init.Data.Bool

/-!
# When the visible fields determine a hidden argument

Compare two copies of a residual computation, including its private
unknowns. Only the observations chosen by the author are required to
agree. A completed comparison describes all such pairs under further
substitution. A disagreement in the computed answer gives two actual
solutions and agreement there implies agreement for every pair.

The equality is structural equality of binding terms. This tests
determinacy, not the existence of an expression computing the argument
from arbitrary user input.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.OpenRuleMatching.Arguments

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Interface.Frames (Frame)
open ContextualResidual (Problem Models mapProblem models_mapProblem models_append)
open ContextualFrameUpdate (Update)
open ContextualAnswerRefinement (Recovered)
open RuleSyntax.Contextual (extend weakenNames canonicalOpening copair)

variable {S : Signature} {B E : Frame S} {Γ : Ctx S} {s : S.Srt}
  {p : Problem B.arity} (u : Update p)

abbrev helpers : Frame S := ⟨u.Variables,u.declaration⟩
abbrev twins := extend S (helpers u) (helpers u)

abbrev first := weakenNames S (helpers u) (helpers u)
abbrev second := canonicalOpening S (helpers u) (helpers u)

abbrev left := Assignment.compose (first u) u.answer
abbrev right := Assignment.compose (second u) u.answer

variable (visible : List (Observation S B.arity))

def same (v w : Assignment B.arity E.arity) : Prop :=
  ∀ t ∈ visible, instantiateObservation v t = instantiateObservation w t

def agree : Problem (twins u).arity :=
  visible.map fun t => (instantiateObservation (left u) t, instantiateObservation (right u) t)

def pairs : Problem (twins u).arity :=
  mapProblem (first u) u.remaining ++ mapProblem (second u) u.remaining ++ agree u visible

theorem agree_iff (z : Assignment (twins u).arity E.arity) :
    Models z (agree u visible) ↔
      same visible (Assignment.compose z (left u)) (Assignment.compose z (right u)) := by
  constructor
  · intro ok t mem
    simpa only [instantiateObservation_comp] using ok _ (List.mem_map.mpr ⟨t,mem,rfl⟩)
  · intro ok e mem
    obtain ⟨t,h,rfl⟩ := List.mem_map.mp mem
    simpa only [instantiateObservation_comp] using ok t h

theorem split (z : Assignment (twins u).arity E.arity) (solved : Models z (pairs u visible)) :
    Recovered (.residual u) (Assignment.compose z (left u)) ∧
    Recovered (.residual u) (Assignment.compose z (right u)) ∧
    same visible (Assignment.compose z (left u)) (Assignment.compose z (right u)) := by
  rw [pairs, models_append, models_append, models_mapProblem, models_mapProblem, agree_iff] at solved
  exact ⟨⟨u,rfl,_,solved.1.1,Assignment.compose_associative _ _ _⟩,
    ⟨u,rfl,_,solved.1.2,Assignment.compose_associative _ _ _⟩,solved.2⟩

theorem join {v w : Assignment B.arity E.arity}
    (hv : Recovered (.residual u) v) (hw : Recovered (.residual u) w)
    (equal : same visible v w) :
    ∃ z : Assignment (twins u).arity E.arity, Models z (pairs u visible) ∧
      Assignment.compose z (left u) = v ∧ Assignment.compose z (right u) = w := by
  obtain ⟨_,h,x,hx,rfl⟩ := hv
  cases h
  obtain ⟨_,h,y,hy,rfl⟩ := hw
  cases h
  let z := copair (F := helpers u) (N := helpers u) (B := E) S x y
  have l : Assignment.compose z (first u) = x :=
    HypotheticalJudgments.copair_own (F := helpers u) (N := helpers u) (B := E) x y
  have r : Assignment.compose z (second u) = y :=
    HypotheticalJudgments.copair_opening (F := helpers u) (N := helpers u) (B := E) x y
  refine ⟨z,?_⟩
  rw [pairs, models_append, models_append, models_mapProblem, models_mapProblem, agree_iff,
      left, right, Assignment.compose_associative, Assignment.compose_associative, l, r]
  exact ⟨⟨⟨hx,hy⟩,equal⟩,rfl,rfl⟩

#print axioms split
#print axioms join

variable (hidden : Term (signature S B.arity) Γ s)

/-- Uniform across open and closed instances. -/
def Determined : Prop :=
  ∀ (E : Frame S) (v w : Assignment B.arity E.arity),
    Recovered (.residual u) v → Recovered (.residual u) w →
    same visible v w → instantiate v hidden = instantiate w hidden

/-- After a completed comparison one structural equality settles the
question for every future assignment. -/
theorem determined_iff (answer : Update (pairs u visible)) (done : answer.remaining = []) :
    Determined u visible hidden ↔
      instantiate (Assignment.compose answer.answer (left u)) hidden =
      instantiate (Assignment.compose answer.answer (right u)) hidden := by
  constructor
  · intro all
    obtain ⟨hv,hw,eq⟩ := split (E := helpers answer) u visible answer.answer (answer.completed done)
    exact all (helpers answer) _ _ hv hw eq
  · intro eq E v w hv hw agreeOn
    obtain ⟨z,model,rfl,rfl⟩ := join u visible hv hw agreeOn
    obtain ⟨f,comp⟩ := (answer.completed_models_iff done E.arity z).mp model
    have factors : z = Assignment.compose f answer.answer := funext comp
    rw [factors, ← Assignment.compose_associative, ← Assignment.compose_associative,
      Assignment.instantiate_compose f, Assignment.instantiate_compose f, eq]

/-- An empty collection of solutions cannot justify supplying an argument.
A negative decision about determinacy returns two separating instances. -/
inductive Decision where
  | impossible (noMatch : ∀ (E : Frame S) (v : Assignment B.arity E.arity),
      ¬ Recovered (.residual u) v)
  | determined (E : Frame S) (v : Assignment B.arity E.arity)
      (existsMatch : Recovered (.residual u) v) (unique : Determined u visible hidden)
  | ambiguous (E : Frame S) (v w : Assignment B.arity E.arity)
      (leftMatch : Recovered (.residual u) v) (rightMatch : Recovered (.residual u) w)
      (agreeOn : same visible v w) (apart : instantiate v hidden ≠ instantiate w hidden)
  | pending (work : Update (pairs u visible)) (unfinished : work.remaining ≠ [])

variable [DecidableEq S.Srt] [∀ t, DecidableEq (S.Op t)]

/-- The caller can resume a pending comparison without either original
solver run. A successful answer uses the computed substitution itself. -/
def inspect (result : ContextualFrameWorklist.Result (pairs u visible)) :
    Decision u visible hidden :=
  match result with
  | .refuted no => .impossible fun E v ok => by
      obtain ⟨z,model,_⟩ := join (E := E) u visible ok ok (fun _ _ => rfl)
      exact no E.arity z model
  | .residual update => by
    letI := update.equality
    match h : update.remaining with
    | [] =>
      have valid := split (E := helpers update) u visible update.answer (update.completed h)
      let v := Assignment.compose update.answer (left u)
      let w := Assignment.compose update.answer (right u)
      exact if eq : instantiate v hidden = instantiate w hidden then
        .determined (helpers update) v valid.1 ((determined_iff u visible hidden update h).mpr eq)
      else
        .ambiguous (helpers update) v w valid.1 valid.2.1 valid.2.2 eq
    | _ :: _ => exact .pending update (by simp [h])

def investigate (fuel : Nat) : Decision u visible hidden :=
  letI := u.equality
  inspect u visible hidden (ContextualFrameWorklist.run fuel (twins u).arity (pairs u visible))

def resume (work : Update (pairs u visible)) (fuel : Nat) : Decision u visible hidden :=
  letI := work.equality
  inspect u visible hidden (ContextualFrameWorklist.Result.after work
    (ContextualFrameWorklist.run fuel work.declaration work.remaining))

#print axioms determined_iff
#print axioms investigate
#print axioms resume

namespace Binder

/-! The visible field binds x. It can expose the whole function through
F(x) or a different function G(x). A previous equation can link them. -/

abbrev language : Signature where
  Srt := Unit
  Op _ := Unit
  arity _ := [([()], ())]

abbrev names : Frame language :=
  ⟨Bool, fun _ => ([()], ())⟩

abbrev fnBody (i : Bool) := generator names.arity i

def abstracted (i : Bool) : Term (signature language names.arity) [] () :=
  .op (.inl ()) (.cons (fnBody i) .nil)

def start (p : Problem names.arity) : Update p := ContextualFrameWorklist.identity p

def clash : Problem names.arity :=
  [(observe (Γ := [(),()]) (sort := ()) (.var .zero),
    observe (Γ := [(),()]) (sort := ()) (.var (.succ .zero)))]

inductive Outcome where
  | impossible | determined | ambiguous | pending
  deriving DecidableEq, Repr

def outcome {work : Problem names.arity} {v : Update work}
    {fields : List (Observation language names.arity)} {body : Term (signature language names.arity) [()] ()} :
    Decision v fields body → Outcome
  | .impossible _ => .impossible
  | .determined .. => .determined
  | .ambiguous .. => .ambiguous
  | .pending .. => .pending

def result (p : Problem names.arity) (which : Bool) (fuel : Nat) :=
  outcome (investigate (start p) [observe (abstracted which)] (fnBody false) fuel)

def linked : Problem names.arity :=
  [(observe (fnBody false), observe (fnBody true))]

theorem waiting : result [] false 0 = .pending := by decide +kernel

def projection : Assignment names.arity names.arity := fun _ => .var .zero

local instance (p : Problem names.arity) : DecidableEq (twins (start p)).Names :=
  letI := (start p).equality
  inferInstanceAs (DecidableEq ((start p).Variables ⊕ (start p).Variables))

theorem local_result (p : Problem names.arity) (which : Bool) (fuel : Nat)
    (ok : Models projection p) :
    result p which fuel =
      outcome (inspect (start p) [observe (abstracted which)] (fnBody false)
        (ContextualFrameWorklist.runWithRefuter
          (fun d q => ContextualEquationRefutation.choose (source := d) q)
          fuel (twins (start p)).arity (pairs (start p) [observe (abstracted which)]))) := by
  have valid : Recovered (.residual (start p)) projection :=
    (ContextualAnswerRefinement.recovered_iff _ _).mpr ok
  obtain ⟨z,model,_⟩ := join (E := names) (start p) [observe (abstracted which)] valid valid
    (fun _ _ => rfl)
  unfold result investigate
  exact congrArg (fun r => outcome (inspect (start p) [observe (abstracted which)] (fnBody false) r))
    (ContextualFrameWorklist.run_eq_local_on_model fuel _ names.arity z model)

theorem exposed : result [] false 4 = .determined := by
  rw [local_result _ _ _ (by simp [Models])]
  decide +kernel

theorem independent : result [] true 4 = .ambiguous := by
  rw [local_result _ _ _ (by simp [Models])]
  decide +kernel

theorem constrained : result linked true 6 = .determined := by
  have ok : Models projection linked := by
    refine (ContextualResidual.models_observed_iff projection (fnBody false) (fnBody true)).mpr ?_
    unfold fnBody
    rw [instantiate_generator, instantiate_generator]
    rfl
  rw [local_result _ _ _ ok]
  decide +kernel

theorem inconsistent : result clash true 4 = .impossible := by decide +kernel

#print axioms constrained
#print axioms independent

end Binder
end Mettapedia.GSLT.Compilation.Correctness.OpenRuleMatching.Arguments
