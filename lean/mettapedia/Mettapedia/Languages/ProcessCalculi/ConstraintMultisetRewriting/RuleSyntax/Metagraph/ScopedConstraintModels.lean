module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualFrameWorklist
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.DisequalityFrames

/-! # A live contextual solution with outstanding separation constraints
Use the existing contextual frames and their disequation interpretation.
The solver's principal answer is not a licence to forget a delayed
disequality: after a later binding, test that pair in the new frame. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open ContextualResidual (Problem Models)
open ContextualFrameWorklist (Result)
variable {S : Signature} {V : Type} {d : V → MetaArity S}
abbrev Query (d : V → MetaArity S) := Equation (Observation S d)
structure Facts (d : V → MetaArity S) where
  equal : Problem d
  apart : Problem d
def Facts.add (a b : Facts d) : Facts d := ⟨a.equal++b.equal,a.apart++b.apart⟩
def Fits {Y : Type} {t : Y → MetaArity S} (h : Assignment d t) (q : Query d) :=
  instantiateObservation h q.1 = instantiateObservation h q.2
abbrev Keeps {Y : Type} {t : Y → MetaArity S} (h : Assignment d t) (apart : Problem d) :=
  DisequalityFrames.Separates (Interface.Frames.contextual S) (a:=⟨V,d⟩) (b:=⟨Y,t⟩) h apart
def Holds {Y : Type} {t : Y → MetaArity S} (h : Assignment d t) (K : Facts d) :=
  Models h K.equal ∧ Keeps h K.apart
def Feasible (K : Facts d) := ∃ (Y : Type) (t : Y → MetaArity S) (h : Assignment d t), Holds h K
def Possible (K : Facts d) (q : Query d) (v : Bool) :=
  ∃ (Y : Type) (t : Y → MetaArity S) (h : Assignment d t), Holds h K ∧ (Fits h q ↔ v=true)

theorem holds_add {Y : Type} {t : Y → MetaArity S} (h : Assignment d t) (K Δ : Facts d) :
    Holds h (K.add Δ) ↔ Holds h K ∧ Holds h Δ := by
  simp only [Holds,Facts.add,ContextualResidual.models_append,DisequalityFrames.separates_append]
  tauto

theorem solved_forces {K : Problem d} (u : ContextualFrameUpdate.Update K) (q : Query d)
    (yes : Fits u.answer q) {Y : Type} {next : Y → MetaArity S} (h : Assignment d next)
    (solves : Models h K) : Fits h q := by
  obtain ⟨after,_,components⟩ := u.factors next h solves
  have eq : h = Assignment.compose after u.answer := funext components
  unfold Fits at *
  rw [eq,← instantiateObservation_comp,← instantiateObservation_comp,yes]

/-- The actual completed worklist update is principal on contextual observations,
including all later (possibly different) declaration families. -/
theorem principal {K : Problem d} (u : ContextualFrameUpdate.Update K) (done_ : u.remaining=[]) :
    (Interface.Frames.contextual S).Principal (a:=⟨V,d⟩) (m:=⟨u.Variables,u.declaration⟩) K u.answer := by
  refine ⟨u.completed done_,?_⟩
  rintro ⟨Y,t⟩ h solved
  obtain ⟨res,_,parts⟩ := u.factors t h solved
  exact ⟨res,fun _ => congrArg (fun a => instantiateObservation a _) (funext parts)⟩

/-- At a declared separation frame this is precisely the existing frame
solvability judgement, not a second meaning for a negative tell. -/
theorem framed (K : Facts d) (frameOK : Keeps (generator d) K.apart) :
    (DisequalityFrames.frames (Interface.Frames.contextual S)).Solvable
      (a:=⟨⟨V,d⟩,K.apart,frameOK⟩) K.equal ↔ Feasible K := by
  rw [DisequalityFrames.solvable_iff]
  constructor
  · rintro ⟨⟨Y,t⟩,h,p,n⟩; exact ⟨Y,t,h,p,n⟩
  · rintro ⟨Y,t,h,p,n⟩; exact ⟨⟨Y,t⟩,h,p,n⟩

theorem feasible_iff_separated (K : Facts d) (u : ContextualFrameUpdate.Update K.equal) (done_ : u.remaining=[]) :
    Feasible K ↔ Keeps u.answer K.apart := by
  constructor
  · intro live
    have formed : Keeps (generator d) K.apart := by
      obtain ⟨Y,t,h,_,separated⟩ := live
      intro q mem same
      change instantiateObservation (generator d) q.1 = instantiateObservation (generator d) q.2 at same
      simp only [instantiateObservation_identity] at same
      exact separated q mem (congrArg (instantiateObservation h) same)
    exact (DisequalityFrames.solvable_iff_separates (X:=Interface.Frames.contextual S) (D:=⟨⟨V,d⟩,K.apart,formed⟩)
      (principal u done_)).mp ((framed K formed).mpr live)
  · intro separated; exact ⟨_,_,u.answer,u.completed done_,separated⟩

inductive Feasibility | feasible | impossible | unknown deriving DecidableEq, Repr
variable [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)]

def feasible (K : Facts d) : Result K.equal → Feasibility
  | .refuted _ => .impossible
  | .residual u =>
    if !u.remaining.isEmpty then .unknown else
      letI := u.equality
      if K.apart.all (fun q => decide (instantiateObservation u.answer q.1 ≠ instantiateObservation u.answer q.2))
      then .feasible else .impossible

theorem feasible_sound (K : Facts d) (r : Result K.equal) :
    (feasible K r = .feasible → Feasible K) ∧ (feasible K r = .impossible → ¬ Feasible K) := by
  cases r with
  | refuted no => exact ⟨(by intro h; cases h), fun _ ⟨_,t,h,sol,_⟩ => no t h sol⟩
  | residual u =>
    let _ := u.equality
    by_cases done_ : u.remaining=[]
    · have iff_ := feasible_iff_separated K u done_
      have sep : K.apart.all (fun q => decide (instantiateObservation u.answer q.1 ≠ instantiateObservation u.answer q.2)) =
        true ↔ Keeps u.answer K.apart := by simp only [List.all_eq_true,decide_eq_true_eq]; rfl
      simp only [feasible,done_,List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,ite_false]
      split
      · rename_i yes; exact ⟨fun _ => iff_.mpr (sep.mp yes),by intro h; cases h⟩
      · rename_i no; exact ⟨(by intro h; cases h), fun _ h => no (sep.mpr (iff_.mp h))⟩
    · simp [feasible,done_]

theorem feasible_closed (K : Facts d) (u : ContextualFrameUpdate.Update K.equal)
    (yes : feasible K (.residual u) = .feasible) : Holds u.answer K := by
  by_cases done_ : u.remaining=[]
  · exact ⟨u.completed done_,(feasible_iff_separated K u done_).mp ((feasible_sound ..).1 yes)⟩
  · simp [feasible,done_] at yes

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge
