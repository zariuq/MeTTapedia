module

public import Mettapedia.Machines.GuardedDispatch
public import Mettapedia.Machines.VersionedValidation.TaskCredit

/-!
# The lifetime of a pending reply

A pending worker borrows the validity of an outstanding proposal.
Checking that validity does not consume the proposal. Each local
dispatch still requires the live cut. A turn in another role can
invalidate a reply even after the input has been delivered.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.VersionedValidation.GuardedWork

open DeferredStep GuardedDispatch TaskCredit

variable {S X T : Type}

/-- Borrow the conditions of deferred publication without publishing. -/
def live (p : Offer S X) (g : ℕ) (s : State S) : Bool :=
  match valid s g p with
  | .ok _ => true
  | .error _ => false

variable {s t u : State S} {g k : ℕ} {p : Offer S X}

theorem live_iff :
    live p g s = true ↔ p.cut = s.clock ∧ p.grant = g ∧
      g ∉ s.revoked ∧ p.ticket ∉ s.spent := by
  rw [← valid_iff]
  unfold live
  cases valid s g p <;> simp

/-- This is exactly whether the same offer could be committed now;
the guard itself need not look at its answer or target. -/
theorem borrow_iff :
    live p g s = true ↔ ∃ x next, publish s g p = some (x,next) := by
  simp only [live_iff,publish_iff]
  constructor
  · rintro ⟨clock,name,right,fresh⟩
    exact ⟨_,_,clock,name,right,fresh,rfl,rfl⟩
  rintro ⟨_,_,clock,name,right,fresh,_⟩
  exact ⟨clock,name,right,fresh⟩

theorem earlier (began : p.cut ≤ s.clock) (later : Later s t)
    (allowed : live p g t = true) : live p g s = true := by
  obtain ⟨le,_,revoked,spent⟩ := evolution later
  obtain ⟨cut,id,active,free⟩ := live_iff.mp allowed
  exact live_iff.mpr ⟨by omega,id,fun h => active (revoked h),fun h => free (spent h)⟩

/-- No later input can restore the right to make progress after it
is lost. The local worker state may have changed arbitrarily. -/
theorem no_late_effect {pick : S → Option (X × S)}
    (offer : prepare pick s g k = some p)
    (past : Later s t) (denied : live p g t = false)
    (later : Later t u) (M : MachineCore T) (owner : M.State → State S)
    (z : M.State) (entry : owner z = u) (n : ℕ) :
    (guarded M (fun x => live p g (owner x))).runSlice n z = (z,0) := by
  apply refuse
  rw [entry]
  apply Bool.eq_false_iff.mpr
  intro allowed
  have before : p.cut ≤ t.clock := by
    rw [(prepared offer).2.2.1]
    exact (evolution past).1
  exact Bool.false_ne_true (denied.symm.trans (earlier before later allowed))

variable {D Q A : Type} [DecidableEq D] [DecidableEq Q]
    {law : D → Q → A → Prop} {d : D} {a : Action Q A}
    {old now : State (Task Q A)} {watch : Offer (Task Q A) X}

/-- Cancelling, changing plans, asking the identical question again
and publishing all advance the cut, independently of the payload. -/
theorem turn_ends_watch (observed : live watch g old = true)
    (change : Staged law d old a now) :
    Later old now ∧ ∀ future, Later now future → live watch g future = false := by
  obtain ⟨_,_,current,_,_,_,_,start,_,permitted,issued,past,settled⟩ := change
  have later := (delayed permitted issued past settled).2.2.2.2.2.1
  have advanced : old.clock < now.clock := by
    have le := (evolution start).1
    rw [((publish_iff ..).mp (settle_iff.mp settled).2).2.2.2.2.2]
    exact Nat.lt_succ_of_le le
  refine ⟨start.trans later,fun future more => Bool.eq_false_iff.mpr ?_⟩
  intro still
  have first := (live_iff.mp observed).1
  have last := (live_iff.mp still).1
  have le := (evolution more).1
  omega

theorem after_turn (observed : live watch g old = true)
    (change : Staged law d old a now) (M : MachineCore T)
    (owner : M.State → State (Task Q A)) (z : M.State) (later : Later now (owner z)) (n : ℕ) :
    (guarded M (fun x => live watch g (owner x))).runSlice n z = (z,0) :=
  refuse M _ ((turn_ends_watch observed change).2 _ later) n

namespace Controls

/-- The first step revokes its own grant. There is still a possible
write, and neither of these actions is represented by a final value. -/
def start : State ℕ := ⟨7,0,∅,∅⟩
def blocked : State ℕ := {start with revoked := {4}}
def changed : State ℕ := {blocked with data := 8, clock := 1}
def ticket : Offer ℕ ℕ := ⟨4,6,0,7,7⟩

abbrev worker : MachineCore (State ℕ) where
  State := State ℕ
  load := id
  step s :=
    if 4 ∉ s.revoked then some {s with revoked := insert 4 s.revoked}
    else if s.data = 7 then some {s with data := 8,clock := s.clock+1}
    else none

def permit := live ticket 4

theorem two_steps :
    prepare (fun i => some (i,i)) start 4 6 = some ticket ∧ permit start = true ∧
    worker.runSlice 2 start = (changed,2) ∧
    (guarded worker permit).runSlice 2 start = (blocked,1) ∧
    (guarded worker permit).runSlice 2 blocked = (blocked,0) := by
  decide +kernel

end Controls

end Mettapedia.Machines.VersionedValidation.GuardedWork
