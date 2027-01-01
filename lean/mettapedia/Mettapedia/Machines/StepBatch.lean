module

public import Mathlib.Data.Nat.Basic

/-!
# Batching charged steps without changing the observation

The host has a finite allowance and polls at positive multiples of a
period. At all other steps it suffices to decrement a local counter.
A period of one polls every step. An empty allowance refuses the next
step, without charging it. A poll that interrupts has already been paid.

The allowance and the distance to the next poll are independent bounds.
Their minimum is the *largest* safe number of silent steps, even if a
client can abandon a computation and observe its cost at any point.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.StepBatch

structure Meter where
  work : Nat
  remaining : Nat
  deriving DecidableEq, Repr

inductive Status
  | go
  | exhausted
  | interrupted
  deriving DecidableEq, Repr

abbrev Poll := Nat → Bool

variable {period n : Nat} {s : Meter}

/-- A poll takes place after the step at the indicated work count. -/
def tick (period : Nat) (stop : Poll) (s : Meter) : Meter × Status :=
  if s.remaining = 0 then (s, .exhausted)
  else
    let t := Meter.mk (s.work + 1) (s.remaining - 1)
    if t.work % period = 0 ∧ stop t.work then (t, .interrupted) else (t, .go)

/-- Number of steps that neither spend beyond the remaining allowance
nor reach the next poll. The last affordable step may be silent. -/
def quiet (period : Nat) (s : Meter) : Nat :=
  min (period - 1 - s.work % period) s.remaining

def Unobserved (period : Nat) (s : Meter) (n : Nat) : Prop :=
  n ≤ s.remaining ∧ ∀ i, 0 < i → i ≤ n → (s.work + i) % period ≠ 0

theorem quiet_iff (pos : 0 < period) :
    n ≤ quiet period s ↔ Unobserved period s n := by
  have bound := Nat.mod_lt s.work pos
  simp only [quiet, le_min_iff, Unobserved]
  constructor
  · rintro ⟨h,lt⟩
    refine ⟨lt, fun i a b => ?_⟩
    have small : s.work % period + i < period := by omega
    rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt small]
    omega
  · rintro ⟨afford, avoids⟩
    refine ⟨?_, afford⟩
    by_contra late
    apply avoids (period - s.work % period) (by omega) (by omega)
    rw [← Nat.mod_add_mod, Nat.add_sub_of_le (Nat.le_of_lt bound), Nat.mod_self]

/-- A sentinel of one takes the slow path on the next step. -/
structure Batch where
  base : Meter
  given : Nat
  left : Nat
  deriving DecidableEq, Repr

def beginBatch (period : Nat) (s : Meter) : Batch :=
  let v := quiet period s + 1
  ⟨s,v,v⟩

namespace Batch

variable {b : Batch}

def Good (period : Nat) (b : Batch) : Prop :=
  0 < b.left ∧ b.left ≤ b.given ∧ b.given ≤ quiet period b.base + 1

def close (b : Batch) : Meter :=
  let spent := b.given - b.left
  ⟨b.base.work + spent, b.base.remaining - spent⟩

/-- Drop the unspent part of the batch while keeping the work already
incurred, even if the caller now retries a different way. -/
def abandon (b : Batch) : Batch := ⟨b.base, b.given - (b.left - 1), 1⟩

theorem open_good (period : Nat) (s : Meter) : (beginBatch period s).Good period := by
  simp [beginBatch, Good]

theorem open_close (period : Nat) (s : Meter) : (beginBatch period s).close = s := by
  simp [beginBatch, close]

theorem abandon_close (ok : b.Good period) : b.abandon.close = b.close := by
  have eq : b.given - (b.left - 1) - 1 = b.given - b.left := by
    obtain ⟨_,_,_⟩ := ok
    omega
  simp only [abandon,close,eq]

theorem abandon_good (ok : b.Good period) : b.abandon.Good period := by
  unfold Good at *
  simp only [abandon]
  omega

def step (period : Nat) (stop : Poll) (b : Batch) : Batch × Status :=
  if b.left = 1 then
    let t := tick period stop b.close
    (beginBatch period t.1, t.2)
  else
    ({ b with left := b.left - 1 }, .go)

theorem step_good (ok : b.Good period) (stop : Poll) :
    (b.step period stop).1.Good period := by
  unfold step
  split
  · exact open_good _ _
  · unfold Good at *
    simp only
    omega

theorem step_exact (pos : 0 < period) (ok : b.Good period) (stop : Poll) :
    Prod.map close id (b.step period stop) = tick period stop b.close := by
  unfold step
  split
  · simp [open_close]
  · have silent : Unobserved period b.base (b.given - b.left + 1) :=
      (quiet_iff pos).mp (by unfold Good at ok; omega)
    have enough : b.close.remaining ≠ 0 := by
      have := silent.1
      simp only [close]
      omega
    have skip : (b.close.work + 1) % period ≠ 0 := by
      simp only [close, Nat.add_assoc]
      exact silent.2 _ (by omega) le_rfl
    have spent : b.given - (b.left - 1) = b.given - b.left + 1 := by
      unfold Good at ok
      omega
    simp only [tick, ite_eq_right enough, skip, false_and, ite_false]
    simp [close, spent, Nat.add_assoc, Nat.sub_sub]

end Batch

end Mettapedia.Machines.StepBatch
