module

public import Mettapedia.Machines.TIsa.EquationCompiler.Groups.Live
public import Mettapedia.Machines.BackoffRetryCost

/-!
# Rechecking under repeated edits

During one stretch of short gaps the retry distances double up to a
cap. A policy that resets after sufficiently many calls must specify
whether misses count as calls. If they do, the growing gap can itself
trigger the reset. A regularly changing workload then gives a cycle,
even when no true reuse occurs. The model counts stale calls between
rechecks. Successful calls and any retry on the same cut are extras.

Changing the policy changes how frequently a slow check happens.
`Live.delayed` handles soundness for either decision.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Groups

namespace Recheck

open Mettapedia.Machines.BackoffRetryCost

structure Policy where
  cap : Nat
  reset : Nat

def gap (p : Policy) (k : Nat) := 2 ^ min k p.cap

/-- All invocations, including misses, contribute to the reset test. -/
def level (p : Policy) (extra : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let k := level p extra n
    if gap p k + extra n < p.reset then k+1 else 0

def misses (p : Policy) (extra : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => misses p extra n + gap p (level p extra n)

variable {p : Policy} {extra : Nat → Nat} {last base n : Nat}

/-- The first gap large enough to reset, with an allowance for
other calls between two successive rechecks. -/
structure Cycle (p : Policy) (extra : Nat → Nat) (last : Nat) : Prop where
  beforeCap : last ≤ p.cap
  short : ∀ n i, i < last → 2^i + extra n < p.reset
  large : p.reset ≤ 2^last

theorem Cycle.before_reset (cycle : Cycle p extra last)
    (start : level p extra base = 0) (inside : n ≤ last) :
    level p extra (base+n) = n ∧
      misses p extra (base+n) + 1 = misses p extra base + 2^n := by
  induction n with
  | zero => simp [start]
  | succ k ih =>
    obtain ⟨index,prior⟩ := ih (by omega)
    have small := cycle.short (base+k) k inside
    have length : gap p k = 2^k := by
      rw [gap,min_eq_left (Nat.le_trans (by omega) cycle.beforeCap)]
    rw [← Nat.add_assoc,level,misses,index,length,ite_eq_left small,Nat.pow_succ]
    omega

theorem Cycle.next (cycle : Cycle p extra last)
    (start : level p extra base = 0) :
    level p extra (base+(last+1)) = 0 ∧
      misses p extra (base+(last+1)) + 1 = misses p extra base + 2^(last+1) := by
  obtain ⟨index,prior⟩ := cycle.before_reset start le_rfl
  have large := cycle.large
  have length : gap p last = 2^last := by rw [gap,min_eq_left cycle.beforeCap]
  rw [← Nat.add_assoc,level,misses,index,length,ite_eq_right (by omega),Nat.pow_succ]
  omega

theorem Cycle.repeats (cycle : Cycle p extra last) (rounds : Nat) :
    level p extra (rounds * (last+1)) = 0 ∧
      misses p extra (rounds * (last+1)) = rounds * (2^(last+1)-1) := by
  induction rounds with
  | zero => simp [level,misses]
  | succ k ih =>
    obtain ⟨first,endAt⟩ := cycle.next ih.1
    rw [Nat.succ_mul,Nat.succ_mul k (2^(last+1)-1)]
    rw [ih.2] at endAt
    have positive := Nat.two_pow_pos last
    exact ⟨first,by omega⟩

theorem example_policy (bounded : ∀ n, extra n ≤ 1) (rounds : Nat) :
    level ⟨24,1000⟩ extra (rounds*11) = 0 ∧
      misses ⟨24,1000⟩ extra (rounds*11) = rounds*2047 := by
  have cycle : Cycle ⟨24,1000⟩ extra 10 := by
    refine ⟨by decide,?_,by decide⟩
    intro n i hi
    have le : 2^i ≤ 2^9 := Nat.pow_le_pow_right (by decide) (by omega)
    have := bounded n
    change 2^i + extra n < 1000
    omega
  exact cycle.repeats rounds

/-- At each completed recheck record the number of eligible calls
since the last check. Misses waiting for the next check cannot count
towards the reset threshold. -/
structure Counters where
  level : Nat
  stale : Nat
  hits : Nat
  resets : Nat

def record (p : Policy) (c : Counters) (eligible : Nat) : Counters :=
  if eligible < p.reset then
    ⟨c.level + 1, c.stale + gap p c.level, c.hits + eligible, c.resets⟩
  else
    ⟨0, c.stale + gap p c.level, c.hits + eligible, c.resets + 1⟩

def history (p : Policy) (eligible : Nat → Nat) : Nat → Counters
  | 0 => ⟨0,0,0,0⟩
  | n+1 => record p (history p eligible n) (eligible n)

variable {eligible : Nat → Nat}

theorem reset_iff (c : Counters) (e : Nat) :
    (record p c e).level = 0 ↔ p.reset ≤ e := by
  unfold record
  split <;> simp_all

/-- On every interval starting from a fresh counter with no qualifying
burst, the exact positions of the rechecks are the positions of capped
doubling. This includes any number of short, nonzero bursts of reuse. -/
theorem positions (short : ∀ i < n, eligible i < p.reset) :
    (history p eligible n).level = n ∧
    (history p eligible n).stale = pos p.cap n ∧ (history p eligible n).resets = 0 := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨lev,old,r⟩ := ih (fun i hi => short i (by omega))
    simp [history,record,short k (by omega),lev,old,r,gap,pos]

/-- Every completed recheck after warmup accounts for a full gap.
A reset can discard at most one warmup, and needs its own eligible
calls to do so. The estimate holds even as the reset decisions vary. -/
theorem paid (n : Nat) (p : Policy) (eligible : Nat → Nat) :
    let c := history p eligible n
    c.resets * p.reset ≤ c.hits ∧
    n * 2^p.cap ≤ c.stale + (min c.level p.cap + c.resets * p.cap) * 2^p.cap := by
  induction n with
  | zero => simp [history]
  | succ n ih =>
    let c := history p eligible n
    have pay : c.resets * p.reset ≤ c.hits := ih.1
    have credit : n * 2^p.cap ≤ c.stale + (min c.level p.cap + c.resets * p.cap) * 2^p.cap := ih.2
    have spent :
        (n + 1) * 2^p.cap ≤ c.stale + gap p c.level +
          (min (c.level+1) p.cap + c.resets * p.cap) * 2^p.cap := by
      rw [Nat.succ_mul]
      by_cases cold : c.level < p.cap
      · rw [min_eq_left cold.le] at credit
        rw [min_eq_left cold, Nat.succ_add, Nat.succ_mul]
        omega
      · have warm : p.cap ≤ c.level := by omega
        rw [min_eq_right warm] at credit
        rw [gap,min_eq_right warm,min_eq_right (by omega : p.cap ≤ c.level + 1)]
        omega
    rw [history]
    change (record p c (eligible n)).resets * p.reset ≤ _ ∧ _
    unfold record
    split
    · exact ⟨pay.trans (Nat.le_add_right ..),spent⟩
    · rename_i high
      simp only [Nat.succ_mul, Nat.zero_min, Nat.zero_add]
      rw [Nat.succ_mul] at spent
      refine ⟨Nat.add_le_add pay (Nat.le_of_not_gt high),spent.trans (Nat.add_le_add_left ?_ _)⟩
      exact Nat.mul_le_mul_right _ (by dsimp only [c]; omega)

theorem productive_bound (n : Nat) (positive : 0 < p.reset) :
    let c := history p eligible n
    n ≤ c.stale / 2^p.cap + p.cap * (1 + c.hits / p.reset) := by
  let c := history p eligible n
  have enough : c.resets * p.reset ≤ c.hits := (paid n p eligible).1
  have credit : n * 2^p.cap ≤ c.stale + (min c.level p.cap + c.resets * p.cap) * 2^p.cap :=
    (paid n p eligible).2
  have paidResets := (Nat.le_div_iff_mul_le positive).mpr enough
  let warm := min c.level p.cap + c.resets * p.cap
  have upper : warm ≤ p.cap * (1 + c.hits / p.reset) := by
    rw [Nat.mul_comm, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (min_le_right ..) (Nat.mul_le_mul_right _ paidResets)
  have lower : (n - warm) * 2^p.cap ≤ c.stale := by
    rw [Nat.sub_mul]
    unfold warm
    omega
  have enoughStale := (Nat.le_div_iff_mul_le (Nat.two_pow_pos p.cap)).mpr lower
  change n ≤ c.stale / 2^p.cap + p.cap * (1 + c.hits / p.reset)
  omega

/-- Without a qualifying burst, a call can always reach a recheck
within a further capped gap and within twice the current distance. -/
theorem productive_only (short : ∀ i, eligible i < p.reset) (calls : Nat) :
    let atCall := fun n => (history p eligible n).stale
    (((Finset.range calls).image atCall).filter (· < calls)).card ≤
        p.cap + 1 + calls / 2^p.cap ∧
    ∀ t, ∃ k, t ≤ atCall k ∧ atCall k ≤ 2*t ∧ atCall k ≤ t + 2^p.cap := by
  have same : (fun n => (history p eligible n).stale) = pos p.cap :=
    funext fun _ => (positions (fun i _ => short i)).2.1
  dsimp only
  rw [same]
  refine ⟨attempts_le p.cap calls,?_⟩
  intro t
  obtain ⟨k,h⟩ := attempt_by p.cap t
  exact ⟨k,by rw [(positions (p := p) (n := k) (fun i _ => short i)).2.1]; exact h⟩

end Recheck

end Mettapedia.Machines.TIsa.EquationCompiler.Groups
