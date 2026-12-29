module

public import Mettapedia.Machines.SelectiveReceive

/-!
# Ordered withdrawal with a partial receiver

A nonbinding selector decides which messages are offered. The receiver
may refine its own state or refuse a message. Acceptance commits removal
of that occurrence, even if a later offer fails. The remaining queue
still supports selective receives and the observations of other clients.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SelectiveWithdrawal

variable {A S : Type} (offer : A → Bool) (accept : S → A → Option S)

/-- The receiver sees only the subsequence addressed to it. -/
def accepted (accept : S → A → Option S) (s : S) : List A → List A
  | [] => []
  | x :: xs =>
    match accept s x with
    | none => []
    | some t => x :: accepted accept t xs

structure Result (A : Type) where
  sent : List A
  rest : List A

def withdraw (offer : A → Bool) (accept : S → A → Option S) (s : S) : List A → Result A
  | [] => ⟨[], []⟩
  | x :: xs =>
    if offer x then
      match accept s x with
      | none => ⟨[], x :: xs⟩
      | some t =>
        let next := withdraw offer accept t xs
        ⟨x :: next.sent, next.rest⟩
    else
      let next := withdraw offer accept s xs
      ⟨next.sent, x :: next.rest⟩

theorem received (s : S) (xs : List A) :
    (withdraw offer accept s xs).sent = accepted accept s (xs.filter offer) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    cases h : offer x with
    | false => simp [withdraw, h, ih]
    | true => cases e : accept s x <;> simp [withdraw, h, accepted, e, ih]

theorem ordered_remainder (s : S) (xs : List A) :
    (withdraw offer accept s xs).rest.Sublist xs := by
  induction xs generalizing s with
  | nil => exact .slnil
  | cons x xs ih =>
    cases h : offer x with
    | false => simpa [withdraw, h] using (ih s).cons_cons x
    | true =>
      cases e : accept s x with
      | none => simp [withdraw, h, e]
      | some t => simpa [withdraw, h, e] using (ih t).cons x

theorem conservation (s : S) (xs : List A) :
    let r := withdraw offer accept s xs
    r.sent ++ r.rest.filter offer = xs.filter offer := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    cases h : offer x with
    | false => simpa [withdraw, h] using ih s
    | true =>
      cases e : accept s x with
      | none => simp [withdraw, h, e]
      | some t => simp [withdraw, h, e, ih t]

theorem others_unchanged (see : A → Bool) (disjoint : ∀ a, offer a = true → see a = false)
    (s : S) (xs : List A) :
    (withdraw offer accept s xs).rest.filter see = xs.filter see := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    cases h : offer x with
    | false => cases k : see x <;> simp [withdraw, h, ih, k]
    | true => cases e : accept s x <;> simp [withdraw, h, e, disjoint x h, ih]

theorem other_receiver (see : A → Bool) (disjoint : ∀ a, offer a = true → see a = false)
    (s : S) (xs : List A) :
    (withdraw offer accept s xs).rest.find? see = xs.find? see := by
  have P := (SelectiveReceive.prefilter_iff see see).mpr (fun _ h => h)
  rw [← P (withdraw offer accept s xs).rest, others_unchanged offer accept see disjoint, P]

/-- Masked messages cannot be dropped from storage. A change to the
mask may make the first previously invisible occurrence deliverable. -/
def ready (blocked : List (A → Bool)) (x : A) : Bool :=
  !blocked.any (fun p => p x)

theorem strengthened_mask (before extra : List (A → Bool)) (xs : List A) :
    (xs.filter (ready before)).find? (ready (extra ++ before)) =
      xs.find? (ready (extra ++ before)) := by
  apply (SelectiveReceive.prefilter_iff _ _).mpr _ xs
  intro x h
  simp [ready] at h ⊢
  exact h.2

theorem removal_before_refusal :
    let r := withdraw (fun x : Nat => x ≠ 0)
      (fun expected x => if x = expected then some (expected + 1) else none) 1 [0,1,1,0,2]
    r.sent = [1] ∧ r.rest = [0,1,0,2] := by decide

theorem older_message_becomes_visible :
    let xs := [1,2]
    (xs.filter (· == 2)).find? (fun _ => true) ≠ xs.find? (fun _ => true) := by decide

end Mettapedia.Machines.SelectiveWithdrawal
