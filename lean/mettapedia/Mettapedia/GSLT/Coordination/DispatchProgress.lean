module

public import Mettapedia.GSLT.Coordination.Dispatch

/-!
# Bounds after a request becomes dispatchable

A ticket is offered at its recorded arrival, at most once. Each dispatch
opportunity selects the least available key, retires the chosen ticket
whether it validates or fails, then admits the next arrivals. No fairness
of a guard evaluator is assumed. The bound starts at readiness and release
of older blocking claims. It counts dispatch opportunities. A retry is a
new ticket.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.Dispatch

universe u
variable {A : Type u} {work : ℕ → Job A} {plan : Policy} {conflict : A → A → Prop}

/-- A job with an earlier key has already arrived when the candidate
is ready, for either choice of clock. -/
theorem already {t i j : ℕ} (h : (work i).Ready t) (lt : key plan work j < key plan work i) :
    (work j).start ≤ t := by
  have before := Prod.Lex.monotone_fst _ _ lt.le
  by_cases timing : plan = .ready
  · have done : (work j).bound ≤ (work i).bound := by simpa [key,timing] using before
    exact le_trans (Nat.le_add_right ..) (le_trans done h.finished)
  · have cmp : (work j).start ≤ (work i).start := by simpa [key,timing] using before
    exact le_trans cmp h.active.1

structure Stream (work : ℕ → Job A) where
  arrivals : ℕ → Finset ℕ
  onTime : ∀ t i, i ∈ arrivals t → (work i).start = t

namespace Stream

variable (q : Stream work) (plan : Policy) (conflict : A → A → Prop)
  [DecidableRel conflict]

def pool : ℕ → Finset ℕ
  | 0 => q.arrivals 0
  | t+1 =>
    let openJobs := pool t
    let selected := next plan work conflict t openJobs
    (openJobs.filter (fun i => (work i).Active (t+1) ∧ selected ≠ some i)) ∪
      q.arrivals (t+1)

def serve (t : ℕ) := next plan work conflict t (q.pool plan conflict t)

def ahead (t i : ℕ) :=
  (q.pool plan conflict t).filter fun j => key plan work j < key plan work i

variable {plan conflict} {t i j : ℕ}

theorem update (arrived : (work i).start ≤ t) :
    i ∈ q.pool plan conflict (t+1) ↔
      i ∈ q.pool plan conflict t ∧ (work i).Active (t+1) ∧ q.serve plan conflict t ≠ some i := by
  have old : i ∉ q.arrivals (t+1) := by
    intro h
    have := q.onTime _ _ h
    omega
  rw [pool]
  simp [serve,old]

theorem persistent (h : Can plan work conflict t (q.pool plan conflict t) i)
    (waits : q.serve plan conflict t ≠ some i) :
    Can plan work conflict (t+1) (q.pool plan conflict (t+1)) i := by
  have r := h.2.1
  have later := r.later (Nat.le_succ t)
  refine ⟨(q.update r.active.1).mpr ⟨h.1,later.active,waits⟩,later,?_⟩
  intro j hj a lt
  have now := already r lt
  exact h.2.2 _ ((q.update now).mp hj).1 (a.earlier now (Nat.le_succ t)) lt

theorem served_or_earlier (h : Can plan work conflict t (q.pool plan conflict t) i) :
    q.serve plan conflict t = some i ∨
      ∃ j ∈ q.ahead plan conflict t i, q.serve plan conflict t = some j := by
  cases sel : q.serve plan conflict t with
  | none => exact ((pending_iff ..).mp sel i h).elim
  | some j =>
    have pick := (next_iff ..).mp sel
    rcases (pick.2 i h).eq_or_lt with same|earlier
    · exact Or.inl (congrArg some (key_injective _ _ same))
    · exact Or.inr ⟨j,Finset.mem_filter.mpr ⟨pick.1.1,earlier⟩,rfl⟩

theorem decreases (h : Can plan work conflict t (q.pool plan conflict t) i)
    (waits : q.serve plan conflict t ≠ some i) :
    (q.ahead plan conflict (t+1) i).card < (q.ahead plan conflict t i).card := by
  obtain ⟨j,front,used⟩ := (q.served_or_earlier h).resolve_left waits
  have earlier : key plan work j < key plan work i := (Finset.mem_filter.mp front).2
  apply Finset.card_lt_card
  have sub : q.ahead plan conflict (t+1) i ⊆ q.ahead plan conflict t i := by
    intro k hk
    obtain ⟨mem,lt⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨((q.update (already h.2.1 lt)).mp mem).1,lt⟩
  refine (Finset.ssubset_iff_of_subset sub).mpr ⟨j,front,?_⟩
  intro later
  have mem := (Finset.mem_filter.mp later).1
  exact ((q.update (already h.2.1 earlier)).mp mem).2.2 used

/-- A ready, unblocked request cannot be overtaken indefinitely, even
with arrivals at every subsequent tick. -/
theorem bounded (h : Can plan work conflict t (q.pool plan conflict t) i) :
    ∃ k ≤ (q.ahead plan conflict t i).card, q.serve plan conflict (t+k) = some i := by
  suffices aux : ∀ n t, Can plan work conflict t (q.pool plan conflict t) i →
      (q.ahead plan conflict t i).card ≤ n →
      ∃ k ≤ n, q.serve plan conflict (t+k) = some i from aux _ _ h le_rfl
  intro n
  induction n with
  | zero =>
    intro t openNow bound
    refine ⟨0,le_rfl,?_⟩
    by_contra waits
    have lt := q.decreases openNow waits
    omega
  | succ n ih =>
    intro t openNow bound
    by_cases got : q.serve plan conflict t = some i
    · exact ⟨0,Nat.zero_le _,got⟩
    · have lt := q.decreases openNow got
      obtain ⟨k,le,atTime⟩ := ih (t+1) (q.persistent openNow got) (by omega)
      exact ⟨k+1,Nat.succ_le_succ le,by rwa [show t + (k+1) = t + 1 + k by omega]⟩

theorem first_ready (inQueue : i ∈ q.pool .ready conflict t) (done : (work i).Ready t) :
    ∃ k ≤ (q.ahead .ready conflict t i).card, q.serve .ready conflict (t+k) = some i :=
  q.bounded (ready_iff.mpr ⟨inQueue,done⟩)

end Stream
end Mettapedia.GSLT.Coordination.Dispatch
