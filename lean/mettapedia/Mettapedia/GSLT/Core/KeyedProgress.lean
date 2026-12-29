module

public import Mettapedia.GSLT.Core.ScheduledProgress
public import Mettapedia.Logic.Relation.KeyedCapacity
public import Mettapedia.Logic.Relation.KeyedWaves

/-!
# Scheduling independent transitions under a worker bound

A local result can allow several answers. The time to an acceptable
terminal answer is fixed for each active key. We prove that a scheduler
can select any round that leaves a feasible residual problem and still
meet the deadline on every branch.

The lower bound applies even to a policy which looks at the full state
before choosing its next round. The upper bound counts rounds in which
each worker takes one local step.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.InevitableObservation.Keyed

open Mettapedia.Logic.Relation
open KeyedCapacity
open _root_.Relation

universe u v
variable {Key : Type u} [DecidableEq Key] {Cell : Key → Type v}
  {move : ∀ i, Cell i → Cell i → Prop} {post : ∀ i, Cell i → Prop}
  {s t : ∀ i, Cell i} {jobs : Key → ℕ} {keys chosen : Finset Key} {w k : ℕ}

/-- Distinct keys move once each. Every other component is framed. -/
structure Round (move : ∀ i, Cell i → Cell i → Prop) (s t : ∀ i, Cell i)
    (chosen : Finset Key) : Prop where
  active : chosen.Nonempty
  actions : ∀ i ∈ chosen, move i (s i) (t i)
  frame : ∀ i ∉ chosen, t i = s i

omit [DecidableEq Key] in
theorem Round.wave (r : Round move s t chosen) : KeyedInterleaving.Wave move s t :=
  ⟨chosen,r.active,(fun i h => .single (r.actions i h)),r.frame⟩

def parallel (move : ∀ i, Cell i → Cell i → Prop) (width : ℕ) (s t : ∀ i, Cell i) : Prop :=
  ∃ chosen, chosen.card ≤ width ∧ Round move s t chosen

def Profile (move : ∀ i, Cell i → Cell i → Prop) (post : ∀ i, Cell i → Prop)
    (jobs : Key → ℕ) (s : ∀ i, Cell i) : Prop :=
  ∀ i, FinishesIn (move i) (post i) (jobs i) (s i)

def completed (move : ∀ i, Cell i → Cell i → Prop) (post : ∀ i, Cell i → Prop)
    (s : ∀ i, Cell i) : Prop :=
  ∀ i, finished (move i) (post i) (s i)

namespace Profile

variable (h : Profile move post jobs s)
include h

omit [DecidableEq Key] in
theorem local_live (i : Key) : 0 < jobs i ↔ ∃ z, move i (s i) z := by
  have atKey := h i
  generalize jobs i = cost at atKey ⊢
  cases atKey with
  | stop normal _ =>
    exact ⟨fun pos => (Nat.lt_irrefl _ pos).elim, fun ⟨z,e⟩ => (normal z e).elim⟩
  | move active _ => exact ⟨fun _ => active,fun _ => Nat.succ_pos _⟩

omit [DecidableEq Key] in
theorem done (idle : ∀ i, jobs i = 0) : completed move post s := by
  intro i
  have atKey := h i
  rw [idle i] at atKey
  cases atKey with
  | stop normal ok => exact ⟨normal,ok⟩

omit [DecidableEq Key] in
theorem allowed (r : Round move s t chosen) (width : chosen.card ≤ w) :
    Allowed w jobs chosen :=
  ⟨r.active,width,fun i hi => (h.local_live i).mpr ⟨_,r.actions i hi⟩⟩

theorem next (r : Round move s t chosen) : Profile move post (remaining jobs chosen) t := by
  intro i
  have atKey := h i
  by_cases selected : i ∈ chosen
  · rw [remaining,ite_eq_left selected]
    generalize jobs i = cost at atKey ⊢
    cases atKey with
    | stop normal _ => exact (normal _ (r.actions i selected)).elim
    | move _ all => exact all _ (r.actions i selected)
  · rw [remaining,ite_eq_right selected,r.frame i selected]
    exact atKey

theorem realize (permitted : Allowed w jobs chosen) : ∃ t, Round move s t chosen := by
  have each (i : Key) : ∃ v, (i ∈ chosen → move i (s i) v) ∧ (i ∉ chosen → v = s i) := by
    by_cases inside : i ∈ chosen
    · obtain ⟨v,e⟩ := (h.local_live i).mp (permitted.positive i inside)
      exact ⟨v,fun _ => e,fun no => (no inside).elim⟩
    · exact ⟨s i,fun yes => (inside yes).elim,fun _ => rfl⟩
  obtain ⟨result,fields⟩ := Classical.axiomOfChoice each
  exact ⟨result,permitted.active,fun i => (fields i).1,fun i => (fields i).2⟩

/-- Recover a plan from an arbitrary terminating execution. Its choice
of workers can depend on all preceding local answers. -/
theorem plan_of_execution (positive : 0 < w)
    (path : IndependentNormalization.Normalizes (parallel move w) s k t) :
    ∃ steps, Plan w jobs steps ∧ steps.length = k := by
  induction path generalizing jobs with
  | stop normal =>
    refine ⟨[], .nil ?_, rfl⟩
    intro i
    apply Nat.eq_zero_of_not_pos
    intro live
    have one : Allowed w jobs {i} := by
      exact ⟨Finset.singleton_nonempty _,by simpa,by simpa⟩
    obtain ⟨_,r⟩ := h.realize one
    exact normal _ ⟨_,one.width,r⟩
  | move first _ ih =>
    obtain ⟨cells,width,r⟩ := first
    obtain ⟨tail,plan,eq⟩ := ih (h.next r)
    exact ⟨cells :: tail,.cons (h.allowed r width) plan,congrArg Nat.succ eq⟩

theorem lower (support : Supported keys jobs) (positive : 0 < w)
    (path : IndependentNormalization.Normalizes (parallel move w) s k t) :
    makespan keys w jobs ≤ k := by
  obtain ⟨_,plan,eq⟩ := h.plan_of_execution positive path
  exact (optimal support positive).2 ⟨_,plan,eq⟩

end Profile

/-- The state of an adaptive scheduler. Only the finite support of
the remaining counts needs to be stored. -/
structure State (Cell : Key → Type v) where
  rounds : ℕ
  counts : Key → ℕ
  cells : ∀ i, Cell i

/-- All choices that leave enough rounds for every remaining job. -/
def scheduled (move : ∀ i, Cell i → Cell i → Prop) (keys : Finset Key) (w : ℕ)
    (a b : State Cell) : Prop :=
  a.rounds = b.rounds + 1 ∧ ∃ chosen,
    Allowed w a.counts chosen ∧ b.counts = remaining a.counts chosen ∧
    Fits keys w b.rounds b.counts ∧ Round move a.cells b.cells chosen

omit [DecidableEq Key] in
theorem completed_normal (h : completed move post s) : IsNormal (parallel move w) s := by
  rintro t ⟨chosen,_,r⟩
  obtain ⟨i,hi⟩ := r.active
  exact (h i).1 _ (r.actions i hi)

theorem scheduled_parallel {a b : State Cell} (step : scheduled move keys w a b) :
    parallel move w a.cells b.cells := by
  obtain ⟨_,chosen,legal,_,_,acted⟩ := step
  exact ⟨chosen,legal.width,acted⟩

theorem completed_scheduled {a : State Cell} (valid : completed move post a.cells) :
    finished (scheduled move keys w) (fun u => completed move post u.cells) a :=
  ⟨fun _ step => completed_normal valid _ (scheduled_parallel step), valid⟩

theorem scheduled_bound (support : Supported keys jobs) (h : Profile move post jobs s)
    (fit : Fits keys w k jobs) :
    Within (scheduled move keys w) (finished (scheduled move keys w)
      (fun u => completed move post u.cells)) k ⟨k,jobs,s⟩ := by
  induction k generalizing jobs s with
  | zero =>
    apply Within.hit
    apply completed_scheduled
    apply h.done
    intro i
    by_cases inside : i ∈ keys
    · exact Nat.eq_zero_of_le_zero (fit.1 i inside)
    · exact support i inside
  | succ k ih =>
    by_cases active : ∃ i, 0 < jobs i
    · obtain ⟨chosen,legal,budget⟩ := fit.advance support active
      obtain ⟨t,acts⟩ := h.realize legal
      refine .progress ⟨⟨k,_,t⟩,rfl,chosen,legal,rfl,budget,acts⟩ ?_
      rintro ⟨rounds,next,u⟩ ⟨eq,cells,_,cost,rest,r⟩
      change k+1 = rounds+1 at eq
      cases Nat.succ.inj eq
      change next = remaining jobs cells at cost
      subst next
      exact ih (support.next cells) (h.next r) rest
    · exact .hit (completed_scheduled (h.done (fun i => Nat.eq_zero_of_not_pos fun pos => active ⟨i,pos⟩)))

theorem scheduled_path {a b : State Cell}
    (path : IndependentNormalization.Normalizes (scheduled move keys w) a k b)
    (valid : completed move post b.cells) :
    IndependentNormalization.Normalizes (parallel move w) a.cells k b.cells := by
  induction path with
  | stop => exact .stop (completed_normal valid)
  | move e _ ih => exact .move (scheduled_parallel e) (ih valid)

/-- Every decision permitted by the residual test is optimal at the
minimum feasible horizon. Neither worker assignments nor local answers
have to be unique. -/
theorem scheduled_optimal (support : Supported keys jobs) (h : Profile move post jobs s)
    (positive : 0 < w) :
    FinishesIn (scheduled move keys w) (fun u => completed move post u.cells)
      (makespan keys w jobs) ⟨makespan keys w jobs,jobs,s⟩ := by
  have fits := (makespan_le_iff (keys := keys) (jobs := jobs) positive).mp le_rfl
  apply (scheduled_bound support h fits).exact_of_lower
  exact fun path valid => h.lower support positive (scheduled_path path valid)

/-- The bound is attained by the original transitions with all scheduling
metadata forgotten. Every legal terminating execution obeys the bound. -/
theorem parallel_optimum (support : Supported keys jobs) (h : Profile move post jobs s)
    (positive : 0 < w) :
    IsLeast {k | ∃ t, IndependentNormalization.Normalizes (parallel move w) s k t}
      (makespan keys w jobs) := by
  constructor
  · obtain ⟨t,path,ok⟩ := (scheduled_optimal support h positive).realized
    exact ⟨t.cells,scheduled_path path ok⟩
  · rintro k ⟨_,path⟩
    exact h.lower support positive path

omit [DecidableEq Key] in
/-- The component profile can come from independent diamond proofs and
one terminating path per key. No bound on successor counts is needed. -/
theorem of_diamonds (diamonds : ∀ i, IndependentNormalization.OneStepDiamond (move i))
    (paths : ∀ i, IndependentNormalization.Normalizes (move i) (s i) (jobs i) (t i)) :
    Profile move (fun i y => y = t i) jobs s :=
  fun i => finishesIn_of_normalizes (diamonds i) (paths i)

end Mettapedia.GSLT.InevitableObservation.Keyed
