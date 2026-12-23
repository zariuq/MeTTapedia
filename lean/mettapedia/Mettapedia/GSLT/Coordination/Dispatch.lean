module

public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Arrival, completion and reservation at a dispatch cut

Each ticket has an arrival time, an optional delay until its answer and
a footprint known to the dispatcher. Failure releases the reservation.
An unfinished request has no answer. Work may be concurrent or interleaved
on a single worker. Completion times are given, so comparing the policies
does not silently equate clock ticks with machine instructions.

The dispatcher chooses one attempt. A separate publication condition
determines whether its prepared effect is still valid. The ordering key
uses the ticket number to break time ties.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.Dispatch

universe u

inductive Policy where
  | arrival
  | ready
  | reserve
  deriving DecidableEq, Repr

structure Job (A : Type u) where
  start : ℕ
  response : Option (ℕ × Bool)
  claim : A

variable {A : Type u}

namespace Job

/-- A pending job has no finishing time. This projection is used for
completion ranking only after success, and always bounds the start. -/
def bound (j : Job A) := j.start + (j.response.getD (0,false)).1

def status (j : Job A) (t : ℕ) : Option Bool :=
  if j.bound ≤ t then j.response.map Prod.snd else none

def Active (j : Job A) (t : ℕ) : Prop :=
  j.start ≤ t ∧ j.status t ≠ some false

def Ready (j : Job A) (t : ℕ) : Prop := j.status t = some true

instance (j : Job A) (t : ℕ) : Decidable (j.Active t) := by unfold Active; infer_instance
instance (j : Job A) (t : ℕ) : Decidable (j.Ready t) := by unfold Ready; infer_instance

variable {j : Job A} {t v : ℕ}

theorem released (h : j.status t = some false) (later : t ≤ v) :
    ¬ j.Active v := by
  intro act
  apply act.2
  unfold status at *
  split at h
  · rw [ite_eq_left (le_trans ‹j.bound ≤ t› later)]
    exact h
  · contradiction

theorem Ready.finished (r : j.Ready t) : j.bound ≤ t := by
  unfold Ready status at r
  split at r
  · assumption
  · contradiction

theorem Ready.active (r : j.Ready t) : j.Active t :=
  ⟨le_trans (Nat.le_add_right ..) r.finished,fun h => by unfold Ready at r; rw [h] at r; cases r⟩

theorem Ready.later (r : j.Ready t) (h : t ≤ v) : j.Ready v := by
  have b := r.finished
  unfold Ready status at *
  rw [ite_eq_left b] at r
  rw [ite_eq_left (le_trans b h)]
  exact r

theorem Active.earlier (act : j.Active v) (arrived : j.start ≤ t) (h : t ≤ v) :
    j.Active t := ⟨arrived,fun refused => released refused h act⟩

end Job

variable (plan : Policy) (work : ℕ → Job A) (conflict : A → A → Prop)

def key (i : ℕ) : ℕ ×ₗ ℕ :=
  toLex ((if plan = .ready then (work i).bound else (work i).start),i)

theorem key_injective : Function.Injective (key plan work) := by
  intro i j h
  exact congrArg (fun x => (ofLex x).2) h

def holds (earlier later : A) : Prop :=
  match plan with
  | .arrival => True
  | .ready => False
  | .reserve => conflict earlier later

instance [DecidableRel conflict] (x y : A) : Decidable (holds plan conflict x y) := by
  cases plan <;> simp only [holds] <;> infer_instance

/-- A reservation is an earlier active claim over a conflicting footprint.
A FIFO queue treats every other claim as conflicting. A completion queue
can dispatch any successful ticket. -/
def Can (t : ℕ) (pool : Finset ℕ) (i : ℕ) :=
  i ∈ pool ∧ (work i).Ready t ∧ ∀ j ∈ pool, (work j).Active t →
    key plan work j < key plan work i → ¬ holds plan conflict (work j).claim (work i).claim

def Pick (t : ℕ) (pool : Finset ℕ) (i : ℕ) :=
  Can plan work conflict t pool i ∧
  ∀ j, Can plan work conflict t pool j → key plan work i ≤ key plan work j

instance [DecidableRel conflict] (t : ℕ) (pool : Finset ℕ) (i : ℕ) :
    Decidable (Can plan work conflict t pool i) := by unfold Can; infer_instance

variable {plan work conflict} {t : ℕ} {pool : Finset ℕ} {i j : ℕ}

theorem Pick.unique (hi : Pick plan work conflict t pool i)
    (hj : Pick plan work conflict t pool j) : i = j :=
  key_injective plan work (le_antisymm (hi.2 j hj.1) (hj.2 i hi.1))

theorem ready_iff :
    Can .ready work conflict t pool i ↔ i ∈ pool ∧ (work i).Ready t := by
  simp [Can,holds]

theorem arrival_iff :
    Can .arrival work conflict t pool i ↔
      i ∈ pool ∧ (work i).Ready t ∧
      ∀ j ∈ pool, (work j).Active t → key .arrival work i ≤ key .arrival work j := by
  simp [Can,holds,not_lt]

theorem arrival_pick :
    Pick .arrival work conflict t pool i ↔ Can .arrival work conflict t pool i := by
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  exact fun j g => (arrival_iff.mp h).2.2 _ g.1 g.2.1.active

theorem arrival_reserves (h : Pick .arrival work conflict t pool i) :
    Pick .reserve work conflict t pool i := by
  have old := (arrival_iff.mp h.1).2.2
  refine ⟨⟨h.1.1,h.1.2.1,?_⟩,fun j g => old _ g.1 g.2.1.active⟩
  intro j hj act lt
  exact (not_lt_of_ge (old j hj act) lt).elim

theorem completion_agrees (h : Pick .arrival work conflict t pool i) :
    Pick .ready work conflict t pool i ↔
      ∀ j ∈ pool, (work j).Ready t → key .ready work i ≤ key .ready work j := by
  constructor
  · exact fun ready j mem done => ready.2 j (ready_iff.mpr ⟨mem,done⟩)
  · intro order
    exact ⟨ready_iff.mpr ⟨h.1.1,h.1.2.1⟩,fun j s => order j s.1 s.2.1⟩

section Algorithm
variable (plan work conflict) [DecidableRel conflict]

def priorities (t : ℕ) (pool : Finset ℕ) : Finset (ℕ ×ₗ ℕ) :=
  (pool.filter (Can plan work conflict t pool)).image (key plan work)

def next (t : ℕ) (pool : Finset ℕ) : Option ℕ :=
  let keys := priorities plan work conflict t pool
  if h : keys.Nonempty then some (ofLex (keys.min' h)).2 else none

theorem next_iff (t : ℕ) (pool : Finset ℕ) (i : ℕ) :
    next plan work conflict t pool = some i ↔ Pick plan work conflict t pool i := by
  let keys := priorities plan work conflict t pool
  have membership (j : ℕ) (h : Can plan work conflict t pool j) :
      key plan work j ∈ keys :=
    Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨h.1,h⟩,rfl⟩
  unfold next
  by_cases h : keys.Nonempty
  · obtain ⟨j,m,e⟩ := Finset.mem_image.mp (keys.min'_mem h)
    have chosen : Pick plan work conflict t pool j := by
      exact ⟨(Finset.mem_filter.mp m).2,fun k r => e.symm ▸ keys.min'_le _ (membership k r)⟩
    rw [dite_eq_left h,← e,Option.some.injEq]
    exact ⟨fun eq => eq ▸ chosen, fun g => chosen.unique g⟩
  · rw [dite_eq_right h]
    exact ⟨(fun impossible => nomatch impossible), fun g => (h ⟨_,membership i g.1⟩).elim⟩

theorem pending_iff (t : ℕ) (pool : Finset ℕ) :
    next plan work conflict t pool = none ↔
      ∀ i, ¬ Can plan work conflict t pool i := by
  constructor
  · intro none i h
    have mem : key plan work i ∈ priorities plan work conflict t pool :=
      Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨h.1,h⟩,rfl⟩
    simp [next,show (priorities plan work conflict t pool).Nonempty from ⟨_,mem⟩] at none
  · intro blocked
    cases h : next plan work conflict t pool with
    | none => rfl
    | some i => exact (blocked i ((next_iff ..).mp h).1).elim

end Algorithm

end Mettapedia.GSLT.Coordination.Dispatch
