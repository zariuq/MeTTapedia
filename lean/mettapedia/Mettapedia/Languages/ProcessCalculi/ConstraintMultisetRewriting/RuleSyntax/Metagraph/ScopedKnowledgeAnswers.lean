module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedConstraintModels

/-! # Live equality and impossibility at a contextual solver cut
Inspect the existing solver's most general answer, not the presentation of
a variable or one chosen ground instance. Asking whether equality is possible
may need a second, private solver branch. It never tells into the parent.
A refuted entry problem has no model: it does not authorize either guard. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open ContextualResidual (Problem Models)
open ContextualFrameWorklist (Result)
variable {S : Signature} {V : Type} {d : V → MetaArity S}
inductive Status
  | equal | different | open | notForced | unfinished | inconsistent
  deriving DecidableEq, Repr
inductive Gate | allow | refuse | unknown | conflict deriving DecidableEq, Repr
inductive Mode | equal | different deriving DecidableEq, Repr

def Status.gate : Status → Mode → Gate
  | .inconsistent,_ => .conflict
  | .unfinished,_ | .notForced,.different => .unknown
  | .equal,.equal | .different,.different => .allow
  | _,_ => .refuse

/-- Only the four exact cases have a complete set of possible readings.
The two Booleans record witnesses for equality and for its negation. -/
def Status.mask : Status → Option (Bool × Bool)
  | .equal => some (true,false)
  | .different => some (false,true)
  | .open => some (true,true)
  | .inconsistent => some (false,false)
  | .notForced | .unfinished => none

def assumeEqual (K : Facts d) (q : Query d) : Facts d := ⟨K.equal++[q],K.apart⟩

theorem feasible_equal (K : Facts d) (q : Query d) : Feasible (assumeEqual K q) ↔ Possible K q true := by
  constructor
  · rintro ⟨Y,t,h,full,apart⟩
    obtain ⟨base,last⟩ := (ContextualResidual.models_append h K.equal [q]).mp full
    exact ⟨Y,t,h,⟨base,apart⟩,⟨fun _ => rfl,fun _ => last q (by simp)⟩⟩
  · rintro ⟨Y,t,h,⟨base,apart⟩,val⟩
    exact ⟨Y,t,h,⟨(ContextualResidual.models_append h K.equal [q]).mpr
      ⟨base,fun e m => List.mem_singleton.mp m ▸ (val.mpr rfl)⟩,apart⟩⟩

variable [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)]

/-- Check only equality on the principal model for an equality guard.
For impossibility, try adding equality privately, retaining *all*
stored disequalities. A still-open trial is not a negative answer. -/
def inspect (K : Facts d) (state : Result K.equal) (q : Query d) (probe : Bool) (fuel : Nat) : Status :=
  match state with
  | .refuted _ => .inconsistent
  | .residual u =>
    match feasible K state with
    | .impossible => .inconsistent
    | .unknown => .unfinished
    | .feasible =>
      letI := u.equality
      if instantiateObservation u.answer q.1 = instantiateObservation u.answer q.2 then .equal
      else if !probe then .notForced else
        match feasible (assumeEqual K q) (state.resume fuel [q]) with
        | .feasible => .open
        | .impossible => .different
        | .unknown => .notForced

def Meaning (K : Facts d) (q : Query d) : Status → Prop
  | .equal => Possible K q true ∧ ¬ Possible K q false
  | .different => ¬ Possible K q true ∧ Possible K q false
  | .open => Possible K q true ∧ Possible K q false
  | .inconsistent => ¬ Possible K q true ∧ ¬ Possible K q false
  | .notForced => Possible K q false
  | .unfinished => ∃ u : ContextualFrameUpdate.Update K.equal, u.remaining ≠ []

omit [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] in
private theorem inconsistent {K : Facts d} (q : Query d) (bad : ¬Feasible K) : Meaning K q .inconsistent := by
  have no (b : Bool) : ¬ Possible K q b := by rintro ⟨Y,t,h,sol,_⟩; exact bad ⟨Y,t,h,sol⟩
  exact ⟨no true,no false⟩

set_option backward.isDefEq.respectTransparency false in
theorem inspect_sound (K : Facts d) (state : Result K.equal) (q : Query d) (probe : Bool) (fuel : Nat) :
    Meaning K q (inspect K state q probe fuel) := by
  cases state with
  | refuted impossible =>
    exact inconsistent q (fun ⟨_,t,h,sol,_⟩ => impossible t h sol)
  | residual u =>
    let _ := u.equality
    simp only [inspect]
    cases base : feasible K (.residual u) with
    | impossible => exact inconsistent q ((feasible_sound ..).2 base)
    | unknown =>
      refine ⟨u,?_⟩; intro done_
      simp only [feasible,done_,List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,ite_false] at base
      split at base <;> cases base
    | feasible =>
      have alive := feasible_closed K u base
      by_cases yes : instantiateObservation u.answer q.1 = instantiateObservation u.answer q.2
      · rw [ite_eq_left yes]
        refine ⟨⟨_,_,u.answer,alive,⟨fun _ => rfl,fun _ => yes⟩⟩,?_⟩
        rintro ⟨_,t,h,sol,neq⟩
        exact Bool.noConfusion (neq.mp (solved_forces u q yes h sol.1))
      · rw [ite_eq_right yes]
        have neg : Possible K q false := ⟨_,_,u.answer,alive,by simpa only [Fits,Bool.false_eq_true,iff_false] using yes⟩
        cases probe with
        | false => exact neg
        | true =>
          simp only [Bool.not_true,Bool.false_eq_true,ite_false]
          cases next : feasible (assumeEqual K q) ((Result.residual u).resume fuel [q]) with
          | unknown => exact neg
          | feasible => exact ⟨(feasible_equal ..).mp ((feasible_sound ..).1 next),neg⟩
          | impossible => exact ⟨fun pos => (feasible_sound ..).2 next ((feasible_equal ..).mpr pos),neg⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge
