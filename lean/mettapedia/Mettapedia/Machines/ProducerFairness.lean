module

public import Mettapedia.Machines.TimedProducerSchedule
public import Mettapedia.Machines.Cursor.FairObservation

/-!
# Bounded service for ordered wake passes

Between selections any finite batch of alarms may be delivered.
A continuously runnable producer is put back after each of its turns.
A rank already passed by the cursor cannot overtake the current pass.
The circular distance to a queued rank pays for every other selection.

This is a bound on opportunities for service. A timer that has yet to
fire gives no such opportunity, and an uninterruptible turn can take
unbounded physical time. The nested bound also requires that a turn
of the parent actually supplies a selection to its child scheduler.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ProducerFairness
open ProducerSchedule TimedProducerSchedule

structure Within (n : Nat) (p : Pending) : Prop where
  valid : Valid p
  cursor : p.cursor ≤ n
  bounded : ∀ i ∈ pendingRanks p, i < n

theorem initial_within (n : Nat) : Within n initial :=
  ⟨initial_valid, Nat.zero_le _, by simp [pendingRanks, initial]⟩

theorem Within.notify {n : Nat} {p : Pending} (ok : Within n p)
    (now : Nat) (ts : List Timer) (bounds : ∀ t ∈ ts, t.1 < n) :
    Within n (TimedProducerSchedule.notify now ts p) := by
  obtain ⟨v, e⟩ := notify_valid now ts ok.valid
  refine ⟨v, by rw [e]; exact ok.cursor, ?_⟩
  intro i hi
  rcases (notify_rank now ts p i).mp hi with hi | ⟨d, _, h⟩
  · exact ok.bounded i hi
  · exact bounds _ h

theorem cursor_after_wake (p : Pending) (i : Nat) : (wake p i).cursor = p.cursor := by
  unfold wake
  split <;> rfl

theorem Within.wake {n i : Nat} {p : Pending} (ok : Within n p) (inside : i < n) :
    Within n (ProducerSchedule.wake p i) := by
  refine ⟨wake_valid p i ok.valid, by rw [cursor_after_wake]; exact ok.cursor, ?_⟩
  intro j hj
  rcases (wake_rank _ _ _).mp hj with h | rfl
  · exact ok.bounded _ h
  · exact inside

def distance (n : Nat) (p : Pending) (i : Nat) : Nat :=
  if p.cursor ≤ i then i - p.cursor else n - p.cursor + i

theorem distance_lt {n i : Nat} {p : Pending} (ok : Within n p) (inside : i < n) :
    distance n p i < n := by
  have := ok.cursor
  unfold distance
  split <;> omega

/-- Advance to the next pass only after the current one is empty. -/
def ready (p : Pending) : Pending := if p.current = ∅ then advance p else p

theorem ready_ranks (p : Pending) : pendingRanks (ready p) = pendingRanks p := by
  unfold ready
  split
  · exact advance_preserves_pending p ‹_›
  · rfl

theorem ready_valid {p : Pending} (ok : Valid p) : Valid (ready p) := by
  unfold ready
  split
  · exact advance_valid p
  · exact ok

inductive Select : Pending → Nat → Pending → Prop where
  | least (p : Pending) (available : (ready p).current.Nonempty) :
      Select p ((ready p).current.min' available)
        (removeCurrent (ready p) ((ready p).current.min' available))

/-- The selected rank leaves the frontier. All others retain their place. -/
theorem Select.result {p q : Pending} {n i : Nat} (pick : Select p i q) (ok : Within n p) :
    Within n q ∧ i ∈ pendingRanks p ∧ pendingRanks q = (pendingRanks p).erase i := by
  cases pick with
  | least available =>
    let i := (ready p).current.min' available
    have mem : i ∈ (ready p).current := Finset.min'_mem _ available
    have v := ready_valid ok.valid
    have hit : i ∈ pendingRanks p := by
      rw [← ready_ranks]
      exact Finset.mem_union_left _ mem
    have only : i ∉ (ready p).later := fun h =>
      (Nat.not_lt.mpr (v.1 i mem)) (v.2 i h)
    have gone := remove_current_preserves_other_wakes (ready p) i only
    rw [ready_ranks] at gone
    refine ⟨⟨remove_least_valid _ _ v, ok.bounded i hit, ?_⟩, hit, gone⟩
    intro j hj
    rw [gone] at hj
    exact ok.bounded j (Finset.mem_erase.mp hj).2

theorem Select.progress {p q : Pending} {n i j : Nat} (pick : Select p i q)
    (ok : Within n p) (pending : j ∈ pendingRanks p) (other : j ≠ i) :
    distance n q j + 1 ≤ distance n p j := by
  cases pick with
  | least available =>
    let i := (ready p).current.min' available
    change j ≠ i at other
    have v := ok.valid
    have cap := ok.cursor
    have after : (removeCurrent (ready p) i).cursor = i + 1 := rfl
    change distance n (removeCurrent (ready p) i) j + 1 ≤ distance n p j
    unfold distance
    rw [after]
    have ahead (h : j ∈ (ready p).current) : i ≤ j := Finset.min'_le _ _ h
    have picked : i ∈ (ready p).current := Finset.min'_mem _ available
    by_cases empty : p.current = ∅
    · have h : j ∈ p.later := by simpa [pendingRanks, empty] using pending
      have := v.2 j h
      have := ahead (by simpa [ready, empty, advance] using h)
      split_ifs <;> omega
    · have eq : ready p = p := by simp [ready, empty]
      rw [eq] at picked ahead
      have := v.1 i picked
      have bound := ok.bounded i (Finset.mem_union_left _ picked)
      rcases Finset.mem_union.mp pending with current | later
      · have := v.1 j current
        have := ahead current
        split_ifs <;> omega
      · have := v.2 j later
        split_ifs <;> omega

/-- A producer needing another slice is requeued by the same wake rule as
a newly ready producer. -/
def putBack (keep : Finset Nat) (p : Pending) (i : Nat) : Pending :=
  if i ∈ keep then wake p i else p

theorem Within.putBack {n i : Nat} {p : Pending} (ok : Within n p)
    (keep : Finset Nat) (inside : i < n) :
    Within n (ProducerFairness.putBack keep p i) := by
  unfold ProducerFairness.putBack
  split
  · exact ok.wake inside
  · exact ok

/-- Each selection can be preceded by an arbitrary finite batch of wakes.
The ranks in keep always request another turn. Other ranks may retire
or wake again in a subsequent batch. -/
inductive Turns (n : Nat) (keep : Finset Nat) : Pending → List Nat → Pending → Prop where
  | stop (p : Pending) : Turns n keep p [] p
  | take {p middle q : Pending} {i : Nat} {tail : List Nat}
      (now : Nat) (batch : List Timer) (bounds : ∀ t ∈ batch, t.1 < n)
      (step : Select (notify now batch p) i middle)
      (rest : Turns n keep (putBack keep middle i) tail q) :
      Turns n keep p (i :: tail) q

/-- Circular distance pays for a turn at another rank. A visit to the
watched producer can replenish at most one pass of this potential. -/
theorem Turns.service {n i : Nat} {keep : Finset Nat} {p q : Pending} {xs : List Nat}
    (run : Turns n keep p xs q) (valid : Within n p) (queued : i ∈ pendingRanks p) :
    (i ∉ keep ∧ i ∈ xs) ∨
    (i ∈ pendingRanks q ∧ xs.length + distance n q i ≤ distance n p i + n * xs.count i) := by
  induction run with
  | stop => exact Or.inr ⟨queued, by simp⟩
  | @take p middle q j tail now batch bounds step rest ih =>
    have ok := valid.notify now batch bounds
    have old := (notify_rank now batch p i).mpr (Or.inl queued)
    obtain ⟨next, hit, others⟩ := step.result ok
    have inside := ok.bounded j hit
    have ok' := next.putBack keep inside
    by_cases retired : i = j ∧ i ∉ keep
    · exact Or.inl ⟨retired.2, List.mem_cons.mpr (Or.inl retired.1)⟩
    have remains : i ∈ pendingRanks (putBack keep middle j) := by
      unfold putBack
      split
      · rw [wake_rank, others, Finset.mem_erase]
        tauto
      · rename_i retiredHere
        rw [others, Finset.mem_erase]
        exact ⟨fun e => retired ⟨e, e.symm ▸ retiredHere⟩, old⟩
    rcases ih ok' remains with ⟨free, seen⟩ | ⟨owed, bound⟩
    · exact Or.inl ⟨free, List.mem_cons_of_mem _ seen⟩
    refine Or.inr ⟨owed, ?_⟩
    have same : distance n (notify now batch p) i = distance n p i := by
      simp only [distance, (notify_valid now batch valid.valid).2]
    by_cases eq : i = j
    · subst j
      have := distance_lt ok' inside
      rw [List.length_cons, List.count_cons_self, Nat.mul_succ]
      omega
    · have closer := step.progress ok old eq
      rw [same] at closer
      have moved : distance n (putBack keep middle j) i = distance n middle i := by
        unfold putBack
        split <;> simp only [distance, cursor_after_wake]
      rw [moved] at bound
      rw [List.length_cons, List.count_cons_of_ne (Ne.symm eq)]
      omega

theorem first_service {n i : Nat} {keep : Finset Nat} {p q : Pending} {xs : List Nat}
    (run : Turns n keep p xs q) (valid : Within n p) (queued : i ∈ pendingRanks p)
    (enough : distance n p i < xs.length) : i ∈ xs := by
  rcases run.service valid queued with ⟨_, hit⟩ | ⟨_, potential⟩
  · exact hit
  by_contra absent
  rw [List.count_eq_zero_of_not_mem absent, Nat.mul_zero] at potential
  omega

theorem repeated_service {n i demand : Nat} {keep : Finset Nat} {p q : Pending} {xs : List Nat}
    (run : Turns n keep p xs q) (valid : Within n p) (queued : i ∈ pendingRanks p)
    (continuous : i ∈ keep) (enough : n * demand ≤ xs.length) :
    demand ≤ xs.count i := by
  rcases run.service valid queued with ⟨off, _⟩ | ⟨_, potential⟩
  · exact (off continuous).elim
  have := distance_lt valid (valid.bounded i queued)
  by_contra! h
  have bound := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at bound
  omega

/-- The product bound is in outer turns. The supply premise specifies
what a turn lends. In particular it excludes waiting through a child
selection opportunity while doing unrelated work in the parent. -/
theorem nested_service {n m i j demand : Nat} {keepOuter keepInner : Finset Nat}
    {p q u v : Pending} {xs ys : List Nat}
    (outer : Turns n keepOuter p xs q) (inner : Turns m keepInner u ys v)
    (validOuter : Within n p) (validInner : Within m u)
    (queuedOuter : i ∈ pendingRanks p) (queuedInner : j ∈ pendingRanks u)
    (continuousOuter : i ∈ keepOuter) (continuousInner : j ∈ keepInner)
    (supply : xs.count i ≤ ys.length) (enough : n * m * demand ≤ xs.length) :
    demand ≤ ys.count j := by
  apply repeated_service inner validInner queuedInner continuousInner
  apply le_trans _ supply
  rw [Nat.mul_assoc] at enough
  exact repeated_service outer validOuter queuedOuter continuousOuter enough

/-- A dense current pass with no further arrivals realizes the full
delay. The rank at the right boundary is still pending after n visits. -/
def dense (start width : Nat) : Pending :=
  ⟨Finset.Ico start width, ∅, start⟩

theorem dense_within {start width : Nat} (h : start ≤ width) :
    Within width (dense start width) := by
  refine ⟨⟨?_, ?_⟩, h, ?_⟩
  · intro j hj
    exact (Finset.mem_Ico.mp hj).1
  · simp [dense]
  · intro j hj
    simp [dense, pendingRanks] at hj
    exact hj.2

theorem dense_next {start width : Nat} (h : start < width) :
    Select (dense start width) start (dense (start + 1) width) := by
  have present : start ∈ (dense start width).current :=
    Finset.mem_Ico.mpr ⟨le_rfl, h⟩
  have live : ready (dense start width) = dense start width := by
    simp [ready, Finset.ne_empty_of_mem present]
  have pending : (ready (dense start width)).current.Nonempty := by
    rw [live]
    exact ⟨_, present⟩
  have least : (ready (dense start width)).current.min' pending = start := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (live.symm ▸ present)
    · have bound := (ready_valid (dense_within h.le).valid).1 _ (Finset.min'_mem _ pending)
      exact le_trans (show start ≤ (ready (dense start width)).cursor by rw [live]; exact le_rfl) bound
  have result := Select.least _ pending
  rw [least, live] at result
  have eq : removeCurrent (dense start width) start = dense (start + 1) width := by
    simp only [dense, removeCurrent, Pending.mk.injEq, and_true]
    ext i
    simp only [Finset.mem_erase, Finset.mem_Ico]
    omega
  exact eq ▸ result

theorem dense_prefix (start width count : Nat) (fits : start + count ≤ width) :
    Turns width ∅ (dense start width) (List.range' start count) (dense (start + count) width) := by
  induction count generalizing start with
  | zero => exact Turns.stop _
  | succ k ih =>
    rw [List.range'_succ]
    refine Turns.take 0 [] (by simp) (dense_next (by omega)) ?_
    simpa [putBack, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ih (start + 1) (by omega)

theorem one_less_can_miss (n : Nat) :
    ∃ (p q : Pending) (xs : List Nat), Within (n+1) p ∧ n ∈ pendingRanks p ∧
      Turns (n+1) ∅ p xs q ∧ xs.length = n ∧ n ∉ xs ∧ n ∈ pendingRanks q := by
  refine ⟨_, _, _, dense_within (Nat.zero_le _), ?_, dense_prefix 0 (n+1) n (by omega),
    ?_, ?_, ?_⟩ <;> simp [pendingRanks, dense]

section Observations

open Mettapedia.TypeTheory
open Mettapedia.Machines.Cursor
open Mettapedia.Machines.Cursor.Scheduling

universe u
variable {Base : Type u} {Index : Base → Type u}
variable {P : IndexedPolynomial.{u,u,u,u} Base Index}
variable {Return : (base : Base) → Index base → Type u}
variable (M : Provider P) (C : Client (P := P) (Return := Return))
variable (charge : Charge M)
variable {base : Base}

/-- A finite observation of one retained private cursor finishes with
its original charge, result and provider residual. Other producers need
not terminate. Only turns of the requested child have a quantum bound. -/
theorem nested_observation {n m i j visits minimum : Nat} {keepOuter keepInner : Finset Nat}
    {p q u v : Pending} {xs ys : List Nat}
    (outer : Turns n keepOuter p xs q) (inner : Turns m keepInner u ys v)
    (validOuter : Within n p) (validInner : Within m u)
    (queuedOuter : i ∈ pendingRanks p) (queuedInner : j ∈ pendingRanks u)
    (continuousOuter : i ∈ keepOuter) (continuousInner : j ∈ keepInner)
    (supply : xs.count i ≤ ys.length) (horizon : n * m * visits ≤ xs.length)
    (commands : List (Command Nat))
    (aligned : List.Forall₂ (fun id cmd =>
      cmd.1 = id ∧ (id = j → minimum ≤ cmd.2)) ys commands)
    (pool : Pool M C Nat base) (needed spent : Nat)
    (result : Finished M (Return := Return) base)
    (finished : resume M C charge needed (pool j) = (spent, .done result))
    (enough : needed ≤ visits * minimum) :
    execute M C charge commands pool j = (spent, .done result) := by
  have count := nested_service outer inner validOuter validInner queuedOuter queuedInner
    continuousOuter continuousInner supply horizon
  rw [execute_at]
  apply FairObservation.resume_done_of_le M C charge _ _ _ _ _ finished
  exact enough.trans ((Nat.mul_le_mul_right _ count).trans (allocation_lower_bound _ _ aligned))

end Observations

end Mettapedia.Machines.ProducerFairness
