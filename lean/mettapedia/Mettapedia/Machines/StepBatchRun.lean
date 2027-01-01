module

public import Mettapedia.Machines.StepBatch
public import Mettapedia.Machines.ReadOnlyQuery

/-!
# Batched work in nested searches

An optional way of comparing two terms can be cheaper but incomplete.
It gets its own limit. Retrying the comparison must recover unused work,
never the work already spent. An interruption can arrive between any
two operations. The caller observes the reason and both counters.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.StepBatch

open ReadOnlyQuery (Program)

inductive Action
  | charge (stop : Poll)
  | enter (allowance : Nat)
  | leave
  | abandon

/-- Each suspended caller remembers the last step it can afford. -/
abbrev Stack (C : Type) := C × List Nat

def restrict (s : Meter) (n : Nat) : Meter :=
  { s with remaining := min n s.remaining }

def resume (endWork : Nat) (s : Meter) : Meter :=
  { s with remaining := endWork - s.work }

theorem resume_eq (outer inner : Meter) (later : outer.work ≤ inner.work) :
    (resume (outer.work + outer.remaining) inner).remaining =
      outer.remaining - (inner.work - outer.work) := by
  simp only [resume]
  omega

theorem no_refund (outer inner : Meter) (paid : outer.work < inner.work)
    (has : 0 < outer.remaining) :
    (resume (outer.work + outer.remaining) inner).remaining < outer.remaining := by
  simp only [resume]
  omega

/-- A search cut off by a *proper* sublimit leaves the caller room
to continue. Equality of the allowances is a different case. -/
theorem retry_iff (s : Meter) (n : Nat) (after : Meter)
    (spent : after.work = s.work + (restrict s n).remaining) :
    0 < (resume (s.work + s.remaining) after).remaining ↔ n < s.remaining := by
  simp only [resume, spent, restrict]
  omega

def direct (period : Nat) (state : Stack Meter) : Action → Stack Meter × Status
  | .charge stop =>
    let t := tick period stop state.1
    ((t.1, state.2), t.2)
  | .enter n =>
    ((restrict state.1 n, (state.1.work + state.1.remaining) :: state.2), .go)
  | .leave => match state.2 with
    | [] => (state,.go)
    | d :: ds => ((resume d state.1, ds), .go)
  | .abandon => (state,.go)

def view (b : Stack Batch) : Stack Meter := (b.1.close, b.2)

def packed (period : Nat) (state : Stack Batch) : Action → Stack Batch × Status
  | .charge stop =>
    let t := state.1.step period stop
    ((t.1, state.2), t.2)
  | .enter n =>
    let s := state.1.close
    ((beginBatch period (restrict s n), (s.work + s.remaining) :: state.2), .go)
  | .leave => match state.2 with
    | [] => (state,.go)
    | d :: ds => ((beginBatch period (resume d state.1.close), ds), .go)
  | .abandon => ((state.1.abandon, state.2), .go)

variable {period : Nat} {b : Stack Batch}

theorem preserved (ok : b.1.Good period) (op : Action) :
    (packed period b op).1.1.Good period := by
  cases op with
  | charge stop => exact Batch.step_good ok stop
  | enter n => exact Batch.open_good _ _
  | leave =>
    simp only [packed]
    split
    · exact ok
    · exact Batch.open_good _ _
  | abandon => exact Batch.abandon_good ok

theorem observation (pos : 0 < period) (ok : b.1.Good period) (op : Action) :
    Prod.map view id (packed period b op) = direct period (view b) op := by
  cases op with
  | charge stop =>
    have step := Batch.step_exact pos ok stop
    simp only [direct, packed, Prod.map, view, id_eq, ← step]
  | enter n => simp [direct, packed, view, Batch.open_close]
  | leave =>
    cases h : b.2 <;> simp [direct, packed, view, h, Batch.open_close]
  | abandon => simp [direct, packed, view, Batch.abandon_close ok]

variable {A C : Type}

abbrev Client (A : Type) := Program Action (Meter × Status) A

/-- The caller can branch on either the count or the reply. -/
def execute (see : C → Meter) (step : Stack C → Action → Stack C × Status)
    (state : Stack C) : Client A → A × Stack C
  | .pure a => (a,state)
  | .read op next =>
    let t := step state op
    execute see step t.1 (next (see t.1.1, t.2))

theorem exact (pos : 0 < period) (client : Client A) (ok : b.1.Good period) :
    Prod.map id view (execute Batch.close (packed period) b client) =
      execute id (direct period) (view b) client := by
  induction client generalizing b with
  | pure a => rfl
  | read op next ih =>
    rw [execute, execute, ← observation pos ok op]
    exact ih _ (preserved ok op)

theorem interrupted_after_payment :
    let b := beginBatch 64 ⟨63,1⟩
    let t := b.step 64 (fun _ => true)
    (t.1.close, t.2) = (⟨64,0⟩, Status.interrupted) := by decide

theorem unpaid_cannot_poll :
    let b := beginBatch 64 ⟨63,0⟩
    let t := b.step 64 (fun _ => true)
    (t.1.close, t.2) = (⟨63,0⟩, Status.exhausted) := by decide

/-- Treating a 137-link descent as a single step misses a poll. -/
theorem uncharged_chain :
    ¬Unobserved 64 ⟨0,137⟩ 137 ∧ Unobserved 64 ⟨0,137⟩ 1 := by
  rw [← quiet_iff (by decide : 0 < 64), ← quiet_iff (by decide : 0 < 64)]
  decide

end Mettapedia.Machines.StepBatch
