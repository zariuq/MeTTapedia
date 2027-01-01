module

public import Mettapedia.Machines.RememberedImages
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card

/-!
# Recording an exact type after at most two successful visits

The first comparison can supply an exact stored answer immediately.
If it certifies only conversion or the expected type is itself delayed,
record the visit. The next request for this key computes and retains
the original representative. A key includes the relevant environment.
The cost bound counts entries into the inference procedure, including
those made by subqueries. It does not bound the cost of a conversion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RepeatedInference

open ImageAgreement

variable {V T L State Key Output : Type}

inductive Slot (R : Type) where
  | fresh
  | seen
  | known (value : R)

namespace Slot

variable {R : Type}

/-- Response to a successful visit. The exact inference is delayed
until the second visit if the first supplied no representative. -/
def enter (compute : Unit → R) (proposed : Option R) : Slot R → Slot R
  | .fresh => match proposed with
    | some r => .known r
    | none => .seen
  | .seen => .known (compute ())
  | .known r => .known r

def Accurate (value : R) (state : Slot R) : Prop :=
  ∀ r, state = .known r → r = value

theorem preserves (compute : Unit → R) {s : Slot R} {proposed : Option R}
    (prior : s.Accurate (compute ())) (right : ∀ r, proposed = some r → r = compute ()) :
    (enter compute proposed s).Accurate (compute ()) := by
  intro r stored
  cases s with
  | fresh =>
    cases proposed with
    | some _ => cases stored; exact right _ rfl
    | none => contradiction
  | seen => cases stored; rfl
  | known value => exact prior r stored

def cost : Slot R → Nat
  | .known _ => 0
  | _ => 1

def remaining : Slot R → Nat
  | .fresh => 2
  | .seen => 1
  | .known _ => 0

theorem paid (compute : Unit → R) (hint : Option R) (state : Slot R) :
    state.cost + (state.enter compute hint).remaining ≤ state.remaining := by
  cases state <;> cases hint <;> simp [cost, remaining, enter]

end Slot

/-- An available representative and its actual decoding. -/
structure Access (M : Machine T V L) where
  available : V → Option T
  sound : ∀ v t, available v = some t → t = M.read v

namespace Access

variable {M : Machine T V L} (target : Access M) (memo : History V State)

/-- The completed term is part of the stored result as later requests
may also ask for elaboration. The type may be borrowed only on a
syntactic success and only when its representative is available. -/
def hint (limit : Nat) (actual expected : V) (out : Output) : Option (T × Output) :=
  if M.attempt memo limit limit actual expected then
    (target.available expected).map (fun ty => (ty, out))
  else none

theorem exact (safe : memo.hits ⊆ M.earlyRegion) (limit : Nat) (actual expected : V)
    (out : Output) (answer : T × Output)
    (hit : target.hint memo limit actual expected out = some answer) :
    answer = (M.read actual, out) := by
  rw [hint] at hit
  split at hit
  · rename_i ok
    obtain ⟨ty, key, rfl⟩ := Option.map_eq_some_iff.mp hit
    rw [target.sound _ _ key, M.attempt_sound memo safe ok]
  · contradiction

theorem entered (safe : memo.hits ⊆ M.earlyRegion) (limit : Nat)
    (actual expected : V) (out : Output) {prior : Slot (T × Output)}
    (correct : prior.Accurate (M.read actual, out)) :
    (prior.enter (fun _ => (M.read actual, out))
      (target.hint memo limit actual expected out)).Accurate (M.read actual, out) :=
  Slot.preserves _ correct (target.exact memo safe limit actual expected out)

theorem second (safe : memo.hits ⊆ M.earlyRegion) (limit : Nat)
    (actual first next : V) (out : Output) :
    let infer := fun _ : Unit => (M.read actual, out)
    let opened := Slot.fresh.enter infer (target.hint memo limit actual first out)
    opened.enter infer (target.hint memo limit actual next out) = .known (M.read actual, out) := by
  dsimp only
  cases stored : target.hint memo limit actual first out with
  | none => rfl
  | some value => rw [target.exact memo safe _ _ _ _ _ stored]; rfl

end Access

section Work

variable {R : Type} [DecidableEq Key] (infer : Key → R)

/-- An ordered list of requests may include repeated edges, multiple
roots or requests from different callers. A miss and a seen marker
both enter the computation. -/
def entries (table : Key → Slot R) : List (Key × Option R) → Nat
  | [] => 0
  | (key, hint) :: rest =>
    let saved := (table key).enter (fun _ => infer key) hint
    (table key).cost + entries (Function.update table key saved) rest

theorem remaining_bound (table : Key → Slot R) (requests : List (Key × Option R))
    (keys : Finset Key) (cover : ∀ p ∈ requests, p.1 ∈ keys) :
    entries infer table requests ≤ ∑ k ∈ keys, (table k).remaining := by
  induction requests generalizing table with
  | nil => exact Nat.zero_le _
  | cons p tail ih =>
    obtain ⟨k, hint⟩ := p
    have mem : k ∈ keys := cover _ List.mem_cons_self
    let later := Function.update table k ((table k).enter (fun _ => infer k) hint)
    have bound := ih later (fun q h => cover q (List.mem_cons_of_mem _ h))
    have same : ∑ j ∈ keys.erase k, (later j).remaining =
        ∑ j ∈ keys.erase k, (table j).remaining := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [show later j = table j from Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _]
    rw [← Finset.add_sum_erase _ _ mem, same] at bound
    rw [entries, ← Finset.add_sum_erase _ _ mem]
    have drops := Slot.paid (fun _ => infer k) hint (table k)
    have atKey : later k = (table k).enter (fun _ => infer k) hint := Function.update_self ..
    rw [atKey] at bound
    change (table k).cost + entries infer later tail ≤ _
    omega

/-- The factor two counts at most two spine inspections per distinct
contextual key. The table must remain available across the sequence. -/
theorem at_most_twice (requests : List (Key × Option R)) (keys : Finset Key)
    (cover : ∀ p ∈ requests, p.1 ∈ keys) :
    entries infer (fun _ => .fresh) requests ≤ 2 * keys.card := by
  simpa [Slot.remaining, Nat.mul_comm] using
    remaining_bound infer (fun _ => .fresh) requests keys cover

end Work

end Mettapedia.Machines.RepeatedInference
