module

public import Mettapedia.Machines.SharedScalarDelivery

/-!
# Sharing immutable numerical leaves across database clauses

A read can cross a collection of the movable store. A leaf borrowed
from session storage keeps the same address during that read. A handle
whose numerical spelling agrees with a cached leaf still requires its
owner. Positions in a clause are not identified by the leaf address.

The admission decision may vary by page, use count and allocation
success. Only admitted plain leaves occupy shared slots.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SessionNumerals

open SharedScalarDelivery

structure Payload where
  number : Int
  owner : Option Nat
  deriving DecidableEq

structure Request where
  session : Nat
  payload : Payload
  deriving DecidableEq

abbrev Address := Nat × Nat × Nat

def address (x : Request) : Address :=
  (x.session, x.payload.number.toNat / 256, x.payload.number.toNat % 256)

def decode (a : Address) : Request :=
  ⟨a.1, ⟨Int.ofNat (256 * a.2.1 + a.2.2), none⟩⟩

def Eligible (x : Request) : Prop :=
  x.payload.owner = none ∧ 0 ≤ x.payload.number ∧ x.payload.number < 65536

instance (x : Request) : Decidable (Eligible x) := by unfold Eligible; infer_instance

theorem decoded {x : Request} (ok : Eligible x) : decode (address x) = x := by
  obtain ⟨s,n,id⟩ := x
  simp only [Eligible] at ok
  obtain ⟨rfl,lo,_⟩ := ok
  simp [decode, address, Nat.div_add_mod, Int.toNat_of_nonneg lo]

theorem in_range {x : Request} (ok : Eligible x) :
    (address x).2.1 < 256 ∧ (address x).2.2 < 256 := by
  unfold Eligible at ok
  simp only [address]
  omega

theorem separated {x y : Request} (hx : Eligible x) (hy : Eligible y)
    (same : address x = address y) : x = y :=
  (decoded hx).symm.trans ((congrArg decode same).trans (decoded hy))

/-- The issued leaf count on the admitted subsequence is exact.
It counts a payload again if it belongs to another session. -/
theorem counted (xs : List Request) (ok : ∀ x ∈ xs, Eligible x) :
    (build address xs).fresh = xs.toFinset.card := by
  apply collision_free_count
  intro x hx y hy
  exact separated (ok x hx) (ok y hy)

inductive Image where
  | owned (r : Request)
  | shared (a : Address)
  deriving DecidableEq

def store (p : Bool × Request) : Image :=
  if p.1 && decide (Eligible p.2) then .shared (address p.2) else .owned p.2

/-- Only the session owning the page can read a reference. Private
values travel with their full payload. -/
def read (s : Nat) : Image → Option Payload
  | .owned x => some x.payload
  | .shared a => if s = a.1 then some (decode a).payload else none

theorem restore (s : Nat) (p : Bool × Request) (localTo : p.2.session = s) :
    read s (store p) = some p.2.payload := by
  subst s
  by_cases ok : Eligible p.2
  · have same : (address p.2).1 = p.2.session := rfl
    cases decision : p.1 <;> simp [store, decision, ok, read, same, decoded ok]
  · simp [store, ok, read]

theorem ordered (s : Nat) (xs : List (Bool × Request))
    (localTo : ∀ p ∈ xs, p.2.session = s) :
    (xs.map store).map (read s) = xs.map (fun p => some p.2.payload) := by
  rw [List.map_map, List.map_inj_left]
  exact fun p hp => restore s p (localTo p hp)

theorem owner_required (s : Nat) (x : Request) (ok : Eligible x) (other : s ≠ x.session) :
    read s (store (true, x)) = none := by
  have wrong : s ≠ (address x).1 := other
  simp [store, ok, read, wrong]

theorem handle_kept (s id : Nat) (n : Int) (credit : Bool) :
    store (credit, ⟨s,⟨n,some id⟩⟩) = .owned ⟨s,⟨n,some id⟩⟩ := by
  simp [store, Eligible]

/-- Admission is paid from earlier private copies. The copies that
paid for the directory and the copies that paid for individual
pages are disjoint. A refused page does not consume any budget. -/
def overhead (price : Nat) (credit : Nat × Bool) : Nat :=
  if credit.2 && decide (price ≤ credit.1) then price else 0

theorem overhead_bound (directory page : Nat) (root : Nat × Bool)
    (pages : List (Nat × Bool)) :
    overhead directory root + (pages.map (overhead page)).sum ≤
      root.1 + (pages.map Prod.fst).sum := by
  have one : ∀ fee p, overhead fee p ≤ p.1 := by
    intro fee p
    simp only [overhead, Bool.and_eq_true, decide_eq_true_eq]
    split <;> omega
  apply Nat.add_le_add (one _ _)
  induction pages with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (one _ _) ih

theorem same_number_different_loan :
    let plain : Request := ⟨3,⟨7,none⟩⟩
    let token : Request := ⟨3,⟨7,some 11⟩⟩
    address plain = address token ∧ read 3 (.shared (address token)) ≠ some token.payload ∧
      read 3 (store (true,token)) = some token.payload := by decide

theorem negative_is_not_zero :
    let neg : Request := ⟨3,⟨-1,none⟩⟩
    let zero : Request := ⟨3,⟨0,none⟩⟩
    address neg = address zero ∧ store (true,neg) ≠ store (true,zero) := by decide

end Mettapedia.Machines.SessionNumerals
