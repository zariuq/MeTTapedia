module

public import Mettapedia.GSLT.Control.EvaluationTransitionCost
public import Mettapedia.GSLT.Control.LocalStrategyBudget

/-! # What changing an evaluation order preserves at a deadline

The units of an allowance belong to the observer. Instantiations below
count guest events, abstract machine transitions and serial service cost.
A lower cost can be detected by some deadlines, but not necessarily by
the one picked in advance.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.StrategyDeadlines

variable {A : Type*}

def By (atCost : A → ℕ → Prop) (a : A) (limit : ℕ) :=
  ∃ k ≤ limit, atCost a k

/-- This comparison needs neither a uniform finite cutoff nor a decision
procedure for whether an answer will ever be published. -/
theorem dominance_iff (fast slow : A → ℕ → Prop) :
    (∀ a budget, By slow a budget → By fast a budget) ↔
      ∀ a cost, slow a cost → ∃ k ≤ cost, fast a k := by
  constructor
  · exact fun h a cost e => h a cost ⟨cost,le_rfl,e⟩
  · rintro improve a _ ⟨d,hd,e⟩
    obtain ⟨k,hk,h⟩ := improve a d e
    exact ⟨k,hk.trans hd,h⟩

theorem eventual (answers : A → ℕ → Prop) (a : A) :
    (∃ limit, By answers a limit) ↔ ∃ cost, answers a cost :=
  ⟨fun ⟨_,k,_,e⟩ => ⟨k,e⟩,fun ⟨k,e⟩ => ⟨k,k,le_rfl,e⟩⟩

section Events
open LocalStrategy LocalStrategy.Budget

variable {T M F E : Type} {root : M} (l : Language T M F E) (q : Config T M F E root)

theorem by_events (v : T) (limit : ℕ) :
    (∃ w, Run l limit q w (.answer v)) ↔
      By (fun value k => ∃ w, Path l q w (.search (.ret value .nil)) ∧ w.length = k) v limit := by
  simp only [answer_iff,By]
  exact ⟨fun ⟨w,run,le⟩ => ⟨_,le,w,run,rfl⟩,fun ⟨_,le,w,run,eq⟩ => ⟨w,run,eq.symm ▸ le⟩⟩

end Events

section Machine
open AuthoredEvaluation AuthoredEvaluation.TransitionCost
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)

theorem distinguishes (p q : Machine) (ep eq : RelationEnv) (s t : Pattern) (a : Report)
    {i j : ℕ} (pTime : minimum p ep s a = some i) (qTime : minimum q eq t a = some j)
    (limit : ℕ) :
    (byDepth p ep s a limit = true ∧ byDepth q eq t a limit ≠ true) ↔
      i ≤ limit ∧ limit < j := by
  simp only [ne_eq,minimum_iff,pTime,qTime,Option.some.injEq,exists_eq_left',not_le]

end Machine

/-- A serial scheduler pays for each completed job, including jobs
that produce no requested answer. -/
def served (wanted : A → Prop) : List (A × ℕ) → ℕ → Prop
  | [], _ => False
  | (a,cost)::rest, limit =>
    cost ≤ limit ∧ (wanted a ∨ served wanted rest (limit-cost))

theorem full_service (wanted : A → Prop) (jobs : List (A × ℕ)) (budget : ℕ)
    (enough : (jobs.map Prod.snd).sum ≤ budget) :
    served wanted jobs budget ↔ ∃ job ∈ jobs, wanted job.1 := by
  induction jobs generalizing budget with
  | nil => simp [served]
  | cons head rest ih =>
    obtain ⟨a,c⟩ := head
    simp only [List.map_cons,List.sum_cons] at enough
    have le : c ≤ budget := by omega
    rw [served,and_iff_right le,ih _ (by omega)]
    simp

theorem complete_orders (wanted : A → Prop) {xs ys : List (A × ℕ)} (same : xs.Perm ys) :
    (∃ budget, served wanted xs budget) ↔ (∃ budget, served wanted ys budget) := by
  have finished (jobs : List (A × ℕ)) :
      (∃ b, served wanted jobs b) ↔ ∃ job ∈ jobs, wanted job.1 := by
    constructor
    · rintro ⟨b,h⟩
      induction jobs generalizing b with
      | nil => exact False.elim h
      | cons head rest ih =>
        obtain ⟨a,c⟩ := head
        rw [served] at h
        rcases h.2 with found | later
        · exact ⟨_,List.mem_cons_self,found⟩
        · obtain ⟨j,m,f⟩ := ih _ later
          exact ⟨j,List.mem_cons_of_mem _ m,f⟩
    · exact fun h => ⟨_,(full_service wanted jobs _ le_rfl).mpr h⟩
  simp only [finished,same.mem_iff]

/-- At every positive budget there are two exhaustive orders of the
same two jobs that disagree at precisely that cutoff. -/
theorem cutoff (n : ℕ) (positive : 0 < n) :
    let a := [(true,n),(false,1)]
    let b := [(false,1),(true,n)]
    a.Perm b ∧ ∀ k, (served (· = true) a k ∧ ¬ served (· = true) b k) ↔ k = n := by
  refine ⟨List.Perm.swap _ _ _,fun k => ?_⟩
  simp [served]
  omega

end Mettapedia.GSLT.Control.StrategyDeadlines
