module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionMaintainedSearch
public import Mettapedia.GSLT.Core.ScheduledReduction

/-!
# What a change of search policy preserves

For checked contractions, a refutation at any time rules out a model.
With regularly protected age or arrival turns the converse holds as
well. No condition on the intervening queue heuristics is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Maintenance

open Mettapedia.Logic.LP
open Mettapedia.GSLT.Core.GivenClauseLoop Generation
open Mettapedia.GSLT.Core.GivenClauseLoop.Maintenance Scheduled

variable {sig : LPSignature} [LinearOrder (GroundTerm sig)] [GroundSimplification sig]
  [DecidableEq sig.vars] [DecidableEq sig.constants] [DecidableEq sig.functionSymbols]
  (ord : GroundedOrder sig) [DecidableRel ord.gt] [DecidableRel ord.litGt]
  (r : Agenda.Renamings sig) (π : Policy (NClause sig)) (roots : List (NClause sig))

local notation "R" => Agenda.rules ord.toStableOrder r
local notation "Red" => NSimplification ord.toStableOrder

def Refutes : Prop := ∃ i, [] ∈ (Scheduled.run R π roots i).total

omit [GroundSimplification sig] in
theorem reached (k : OrderKey) :
    Refutes ord r π roots ↔ ∃ i, [] ∈ (states R π k roots i).total := by
  simp only [Refutes,states,same_total]

theorem policy_sound (ok : Checks Red π.simplify) (witness : Grounding sig)
    (h : Refutes ord r π roots) :
    ¬ ∃ I : Congruence sig, ∀ C ∈ roots, ∀ θ : Grounding sig, Models I.rel (NClause.ground θ C) := by
  have contra := sound ord r (path R π .height roots ok) witness ((reached ord r π roots _).mp h)
  rwa [Scheduled.initial] at contra

variable [WellFoundedLT (GroundTerm sig)]

theorem policy_iff (ok : Checks Red π.simplify) (witness : Grounding sig)
    {k : OrderKey} (regular : Scheduled.Protects π k) :
    Refutes ord r π roots ↔ ¬ ∃ I : Congruence sig, ∀ C ∈ roots, ∀ θ : Grounding sig,
      Models I.rel (NClause.ground θ C) := by
  rw [reached ord r π roots k,refutation_iff ord r (path R π k roots ok) witness rfl
    (visits R π k roots regular),Scheduled.initial]
  rfl

/-- The caller may change its choice at every turn, even after
inspecting the two queues. A common protected subsequence suffices;
different choices may use different notions of age. -/
theorem adaptive_iff (ok : Checks Red π.simplify) (witness : Grounding sig)
    {I : Type*} (clocks : I → ℕ → Fin 2)
    (choose : ℕ → Board (NClause sig) → I)
    (priority : I → Mettapedia.GSLT.Core.WeightedOccurrenceControl.QueueDiscipline
      (Entry (NClause sig))) (common : Clock.Switching.Common clocks)
    (least : ∀ j, Timed.Least Entry.height (priority j) ∨ Timed.Least Entry.batch (priority j)) :
    Refutes ord r (adaptive π clocks choose priority) roots ↔
      ¬ ∃ I : Congruence sig, ∀ C ∈ roots, ∀ θ : Grounding sig,
        Models I.rel (NClause.ground θ C) := by
  obtain ⟨k,duty⟩ := adaptive_visits R π roots clocks choose priority common least
  rw [reached ord r _ roots k,refutation_iff ord r
    (path R (adaptive π clocks choose priority) k roots ok) witness rfl duty,Scheduled.initial]
  rfl

/-- Heuristics, simplification choices and even the meaning of "old"
can differ. This is equivalence for refutation only. -/
theorem policy_agreement (ρ : Policy (NClause sig)) (witness : Grounding sig)
    (ok : Checks Red π.simplify) (ok' : Checks Red ρ.simplify)
    {k k' : OrderKey} (regular : Scheduled.Protects π k) (regular' : Scheduled.Protects ρ k') :
    Refutes ord r π roots ↔ Refutes ord r ρ roots := by
  rw [policy_iff ord r π roots ok witness regular,policy_iff ord r ρ roots ok' witness regular']

/-- A real exhaustion certificate: freeze the run when the passive
set empties. Fairness of this particular finite prefix followed by
idling does not require the policy to be fair on other inputs. -/
theorem exhausted (ok : Checks Red π.simplify) (t : ℕ)
    (done : (Scheduled.run R π roots t).passive = [])
    (never : ∀ i ≤ t, [] ∉ (Scheduled.run R π roots i).total) :
    ∃ I : Congruence sig, ∀ C ∈ roots, ∀ θ : Grounding sig, Models I.rel (NClause.ground θ C) := by
  let h (i : ℕ) := states R π .height roots (min i t)
  let act (i : ℕ) := if i < t then choices R π .height roots i else none
  have wait (i : ℕ) (large : t ≤ i) : (h i).passive = [] := by
    simp [h, min_eq_right large,states,view,done]
  have progress : VisitsOld h act := by
    intro i
    exact ⟨max i t, le_max_left .., by simp [wait _ (le_max_right ..)]⟩
  have moves (i : ℕ) : Move R Red (h i) (act i) (h (i+1)) := by
    by_cases small : i < t
    · simp only [h,act,ite_eq_left small,min_eq_left small.le,min_eq_left (Nat.succ_le_of_lt small)]
      exact path R π .height roots ok i
    have le := Nat.le_of_not_gt small
    have freeze : h (i+1) = h i := by
      simp only [h,min_eq_right le,min_eq_right (le.trans (Nat.le_succ i))]
    simp only [freeze,act,ite_eq_right small]
    exact .idle (wait i le)
  have no : [] ∉ archive h := by
    rintro ⟨i,m⟩
    simp only [h,states,same_total] at m
    exact never _ (min_le_right i t) m
  obtain ⟨I,holds⟩ := model_of_no_empty ord r moves rfl progress no
  refine ⟨I,fun c m => holds c ⟨0,?_⟩⟩
  simp only [h,Nat.zero_min,Scheduled.initial]
  exact m

omit [LinearOrder (GroundTerm sig)] [GroundSimplification sig] [WellFoundedLT (GroundTerm sig)]
  [DecidableEq sig.vars] [DecidableEq sig.constants] [DecidableEq sig.functionSymbols] in
theorem empty_essential {o : StableOrder sig} {ps rs : List (NClause sig)} :
    ¬ NSimplification o [] ps rs := by
  intro h
  generalize he : ([] : NClause sig) = c at h
  cases h <;> simp_all

omit [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem empty_stays (ok : Checks Red π.simplify) {i j : ℕ} (le : i ≤ j)
    (has : [] ∈ (Scheduled.run R π roots i).total) :
    [] ∈ (Scheduled.run R π roots j).total := by
  induction le with
  | refl => exact has
  | @step n _ ih =>
    have step := path R π .height roots ok n
    have mem : [] ∈ (states R π .height roots n).total := by rw [states,same_total]; exact ih
    rw [← same_total .height]
    change [] ∈ (states R π .height roots (n+1)).total
    generalize states R π .height roots (n+1) = t at step ⊢
    generalize choices R π .height roots n = a at step
    cases step with
    | idle => exact mem
    | activate take => rw [after_activation take]; exact Or.inl mem
    | rewrite take _ out _ law =>
      rw [take.decompose] at mem
      rw [after_rewrite]
      rcases mem with e|m
      · rw [← e] at law
        exact (empty_essential law).elim
      exact Or.inl m

theorem finished (ok : Checks Red π.simplify) (t : ℕ)
    (done : (Scheduled.run R π roots t).passive = [])
    (clear : [] ∉ (Scheduled.run R π roots t).total) :
    ∃ I : Congruence sig, ∀ C ∈ roots, ∀ θ : Grounding sig, Models I.rel (NClause.ground θ C) :=
  exhausted ord r π roots ok t done (fun _ le h => clear (empty_stays ord r π roots ok le h))

open Search (Outcome)

/-- The question is "does a refutation exist?" The third branch
is inconclusive; a finite budget is not an exhaustion certificate. -/
def verdict (s : Board (NClause sig)) : Outcome.Verdict :=
  if [] ∈ context s then .commit else if s.passive = [] then .refuted else .suspended

section Observation

omit [GroundSimplification sig] [WellFoundedLT (GroundTerm sig)] [LinearOrder (GroundTerm sig)]

theorem commit_iff (s : Board (NClause sig)) : verdict s = .commit ↔ [] ∈ s.total := by
  rw [← mem_context, verdict]
  split_ifs <;> simp_all

theorem refuted_iff (s : Board (NClause sig)) :
    verdict s = .refuted ↔ [] ∉ s.total ∧ s.passive = [] := by
  rw [← mem_context, verdict]
  split <;> simp_all

theorem suspended_iff (s : Board (NClause sig)) :
    verdict s = .suspended ↔ [] ∉ s.total ∧ s.passive ≠ [] := by
  rw [← mem_context, verdict]
  split <;> simp_all

end Observation

omit [WellFoundedLT (GroundTerm sig)] in
theorem commit_sound (ok : Checks Red π.simplify) (witness : Grounding sig) {t : ℕ}
    (result : verdict (Scheduled.run R π roots t) = .commit) :
    ¬ ∃ I : Congruence sig, ∀ C ∈ roots, ∀ θ : Grounding sig, Models I.rel (NClause.ground θ C) :=
  policy_sound ord r π roots ok witness ⟨t,(commit_iff _).mp result⟩

theorem refuted_sound (ok : Checks Red π.simplify) {t : ℕ}
    (result : verdict (Scheduled.run R π roots t) = .refuted) :
    ∃ I : Congruence sig, ∀ C ∈ roots, ∀ θ : Grounding sig, Models I.rel (NClause.ground θ C) :=
  finished ord r π roots ok t ((refuted_iff _).mp result).2 ((refuted_iff _).mp result).1

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Maintenance
