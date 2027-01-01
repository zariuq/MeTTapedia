module

public import Mettapedia.Machines.Cursor.Protocol
public import Mettapedia.Machines.MeteredReadReuse

/-!
# An adaptive client of metered reads

A request fixes an interpretation, including the meaning of its key.
The client can choose the next request, local store, access decision and
allowance after seeing any reply. A reply exposes the residual program,
remaining allowance and dependency stamp. A denial exposes no value.
The outer cursor may suspend between requests.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.MeteredRead

open Mettapedia.TypeTheory
open Mettapedia.Machines.ReadOnlyQuery
open Mettapedia.Machines.MeteredReadReuse

variable {K V Q A : Type} (R : Region K V) (cap : Nat)
  (cost : K → Nat) (program : Q → Program K V (Option A))

structure Visit (R : Region K V) (Q : Type) where
  question : Request Q K V
  inside : Inside R question.store
  allowed : Bool

def protocol (Q A : Type) : IndexedPolynomial Unit (fun _ => Unit) where
  Shape _ _ := Visit R Q
  Position _ := Option (State K V (Option A))
  next _ _ := ()

def reference : Provider (protocol R Q A) where
  State _ _ := Unit
  step _ visit :=
    let q := visit.question
    ⟨if visit.allowed then some (execute R cap cost q.store q.budget q.start (program q.key))
      else none, ()⟩

abbrev Saved := {slot : Option (Entry Q A) // ∀ e ∈ slot, Valid R cap cost program e}

variable [DecidableEq Q]

def retained : Provider (protocol R Q A) where
  State _ _ := Saved R cap cost program
  step slot visit :=
    if visit.allowed then
      let q := visit.question
      let reply := reuse R cap cost program q.key q.store q.budget q.start slot.val
      let next := save cap q.key q.budget q.start reply
      ⟨some reply, ⟨next.or slot.val, by
        have fresh := resample R cap cost program visit.inside q.key q.budget q.start slot.property
        change ∀ e ∈ next.or slot.val, Valid R cap cost program e
        cases h : next with
        | none => exact slot.property
        | some e =>
          change ∀ a ∈ next, Valid R cap cost program a at fresh
          rw [h] at fresh
          exact fresh⟩⟩
    else ⟨none, slot⟩

/-- Only the private sample disappears. A short budget exposes precisely
the same unfinished child as the ordinary calculation. -/
def forget : Hom (retained R cap cost program) (reference R cap cost program) where
  map _ := ()
  step slot visit := by
    cases visit with
    | mk q h allowed =>
      cases allowed
      · rfl
      · change (⟨some (reuse R cap cost program q.key q.store q.budget q.start slot.val), ()⟩ :
            Σ _ : Option (State K V (Option A)), Unit) =
          ⟨some (execute R cap cost q.store q.budget q.start (program q.key)), ()⟩
        rw [exact_reuse R cap cost program h _ _ _ slot.property]

/-- Each child owes the allowance it actually consumed, even on a hit. -/
def spent (M : Provider (protocol R Q A)) : Charge M :=
  fun state visit => match (M.step state visit).1 with
    | none => 0
    | some reply => visit.question.budget - reply.left

theorem same_charge {b i}
    (slot : (retained R cap cost program).State b i)
    (visit : (protocol R Q A).Shape b i) :
    spent R (retained R cap cost program) slot visit =
      spent R (reference R cap cost program) ((forget R cap cost program).map slot) visit := by
  unfold spent
  rw [← (forget R cap cost program).step slot visit]

/-- Every later request for the same key can finish exactly when its
allowance covers the recorded debit. With less fuel even a warm slot
must expose an unfinished computation. Neither case evicts the slot. -/
theorem same_key (slot : Saved R cap cost program) (e : Entry Q A)
    (stored : slot.val = some e) (q : Request Q K V)
    (inside : Inside R q.store) (same : q.key = e.key) :
    let reply := reuse R cap cost program q.key q.store q.budget q.start slot.val
    ((∃ a, reply.rest = .pure a) ↔ e.debit ≤ q.budget) ∧
      (save cap q.key q.budget q.start reply).or slot.val = slot.val := by
  have valid := slot.property e stored
  have price := (valid q.store inside).2.1
  dsimp only
  rw [stored, same]
  by_cases paid : e.debit ≤ q.budget
  · have debit : q.budget - (q.budget - e.debit) = e.debit := by omega
    by_cases small : q.start < cap <;> simp [reuse, paid, save, small, debit, Option.or]
  · have stuck : ∀ a, (execute R cap cost q.store q.budget q.start
        (program e.key)).rest ≠ .pure a := by
      intro a complete
      exact paid (price.symm.trans_le (completed R cap complete))
    have miss : save cap e.key q.budget q.start
        (execute R cap cost q.store q.budget q.start (program e.key)) = none := by
      unfold save
      split
      · split
        · rename_i a ha
          exact (stuck _ ha).elim
        · rfl
      · rfl
    simp [reuse, paid, miss, stuck, Option.or]

/-- Any previous result, including one paused at a client-selected cut,
continues with the same charge, reply and continuation. -/
theorem resumed {Return : Unit → Unit → Type}
    (C : Client (P := protocol R Q A) (Return := Return)) (fuel : Nat)
    (previous : Nat × Outcome (retained R cap cost program) C ()) :
    let M := retained R cap cost program
    let N := reference R cap cost program
    let h := forget R cap cost program
    let next := resume M C (spent R M) fuel previous
    (next.1, h.outcome C next.2) =
      resume N C (spent R N) fuel (previous.1, h.outcome C previous.2) :=
  Hom.resume_account C (forget R cap cost program) _ _
    (same_charge R cap cost program) fuel previous

end Mettapedia.Machines.Cursor.MeteredRead
