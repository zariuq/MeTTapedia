module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedKnowledgeAnswers
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualPatternTermination
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedKnowledgeObservations

/-! # When the live guard yields a complete classification
Use the existing structural-pattern termination result on the actual
residual plus the transported equality query. A general contextual use
spine need not remain a pattern after substitution; fuel exhaustion is
never evidence that its terms must stay different. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open ContextualResidual (Problem mapProblem)
open ContextualFrameWorklist (Result)
open ContextualPatternTermination (Finished)
open ContextualPatternFragment (ProblemPattern)
variable {S : Signature} {V : Type} {d : V → MetaArity S}
variable [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)]

theorem finished_feasibility (K : Facts d) {r : Result K.equal} (done_ : Finished r) :
    feasible K r ≠ .unknown := by
  cases done_ with
  | refuted _ => intro bad; cases bad
  | solved u none =>
    simp only [feasible,none,List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,ite_false]
    split <;> intro bad <;> cases bad

set_option backward.isDefEq.respectTransparency false in
theorem unfinished_iff (K : Facts d) (r : Result K.equal) (q : Query d) (probe : Bool) (fuel : Nat) :
    inspect K r q probe fuel=.unfinished ↔ ∃ u, r=Result.residual u ∧ u.remaining≠[] := by
  cases r with
  | refuted _ => simp [inspect]
  | residual u =>
    let _ := u.equality
    constructor
    · intro got
      refine ⟨u,rfl,?_⟩; intro empty
      have decided := finished_feasibility K (.solved u empty)
      simp only [inspect] at got
      cases h : feasible K (.residual u) with
      | unknown => exact decided h
      | impossible => rw [h] at got; cases got
      | feasible =>
        rw [h] at got
        by_cases eq : instantiateObservation u.answer q.1 = instantiateObservation u.answer q.2
        · rw [ite_eq_left eq] at got; cases got
        · rw [ite_eq_right eq] at got
          cases probe with
          | false => cases got
          | true =>
            simp only [Bool.not_true,Bool.false_eq_true,ite_false] at got
            cases trial : feasible (assumeEqual K q) ((Result.residual u).resume fuel [q]) <;> rw [trial] at got <;> cases got
    · rintro ⟨v,identified,nonempty⟩
      cases identified
      have h : feasible K (.residual u)=.unknown := by simp [feasible,nonempty]
      simp only [inspect,h]

set_option backward.isDefEq.respectTransparency false in
theorem finished_mask (K : Facts d) (r : Result K.equal) (q : Query d) (fuel : Nat)
    (base : Finished r) (probe : Finished (r.resume fuel [q])) :
    ∃ bits, (inspect K r q true fuel).mask=some bits ∧
      (bits.1=true ↔ Possible K q true) ∧ (bits.2=true ↔ Possible K q false) := by
  have settled := finished_feasibility K base
  have trial := finished_feasibility (assumeEqual K q) probe
  have closed : (inspect K r q true fuel).mask.isSome := by
    cases r with
    | refuted _ => rfl
    | residual u =>
      let _ := u.equality
      simp only [inspect]
      cases h : feasible K (.residual u) with
      | unknown => exact False.elim (settled h)
      | impossible => rfl
      | feasible =>
        by_cases same : instantiateObservation u.answer q.1 = instantiateObservation u.answer q.2
        · simp only [ite_eq_left same]; rfl
        · simp only [ite_eq_right same,Bool.not_true,Bool.false_eq_true,ite_false]
          cases g : feasible (assumeEqual K q) ((Result.residual u).resume fuel [q]) with
          | unknown => exact False.elim (trial g)
          | feasible => rfl
          | impossible => rfl
  obtain ⟨bits,ok⟩ := Option.isSome_iff_exists.mp closed
  exact ⟨bits,ok,mask_spec (inspect_sound ..) ok⟩

/-- Structural eligibility is checked on the actual next solver problem,
not on the original equation text before opening or applying a match. -/
theorem finite_probe [DecidableEq V] (K : Facts d) (u : ContextualFrameUpdate.Update K.equal)
    (finished : u.remaining=[]) (q : Query d)
    (patterned : ProblemPattern (u.remaining ++ mapProblem u.answer [q])) :
    ∃ fuel bits, (inspect K (.residual u) q true fuel).mask=some bits ∧
      (bits.1=true ↔ Possible K q true) ∧ (bits.2=true ↔ Possible K q false) := by
  obtain ⟨fuel,ended⟩ := ContextualPatternTermination.finishes_resuming u [q] patterned
  exact ⟨fuel,finished_mask K (.residual u) q fuel (.solved u finished) ended⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge
