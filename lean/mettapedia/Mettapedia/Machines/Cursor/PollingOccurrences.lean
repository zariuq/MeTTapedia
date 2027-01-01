module

public import Mettapedia.Machines.Cursor.PollingBounds

/-!
# A cursor of occurrences from a cursor of counted keys

A successful key poll installs a counter. Subsequent requests emit
one occurrence each, with an ordinal local to that key and snapshot.
No list of copies is allocated when opening a bucket. The extra charge
over the original key trace is exactly one poll per emitted occurrence.
A zero count consumes no answer slot and supplies no evidence of end.

The source of the counts must be the same captured version as the key
cursor. Persistence of identity across edits requires an independent
identity policy.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.Polling.Occurrences

variable {S Key : Type}

inductive State (S Key : Type) where
  | seek (inner : S)
  | send (inner : S) (key : Key) (remaining : Nat)

/-- The next ordinal decreases to zero. A stored zero in the send
state represents one final outstanding occurrence. -/
def enter (s : S) (x : Key) : Nat → State S Key
  | 0 => .seek s
  | n+1 => .send s x n

variable (p : Pull S Key) (count : Key → Nat)

def pull : Pull (State S Key) (Key × Nat)
  | .send s x n => (.item (x,n),enter s x n)
  | .seek s => match p s with
    | (.progress,t) => (.progress,.seek t)
    | (.exhausted,t) => (.exhausted,.seek t)
    | (.failed e,t) => (.failed e,.seek t)
    | (.item x,t) => (.progress,enter t x (count x))

def block (x : Key) : Nat → List (Key × Nat)
  | 0 => []
  | n+1 => (x,n) :: block x n

def expand (keys : List Key) := keys.flatMap fun x => block x (count x)

@[simp] theorem block_length (x : Key) (n : Nat) : (block x n).length = n := by
  induction n <;> simp [block, *]

theorem length (keys : List Key) : (expand count keys).length = (keys.map count).sum := by
  induction keys with
  | nil => rfl
  | cons x xs ih =>
    change (block x (count x) ++ expand count xs).length = _
    rw [List.length_append,block_length,ih,List.map_cons,List.sum_cons]

theorem mem_block (x y : Key) (n i : Nat) :
    (y,i) ∈ block x n ↔ y = x ∧ i < n := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [block,List.mem_cons,ih,Prod.mk.injEq,← and_or_left]
    exact and_congr_right fun _ => by omega

theorem mem (x : Key) (i : Nat) (keys : List Key) :
    (x,i) ∈ expand count keys ↔ x ∈ keys ∧ i < count x := by
  simp [expand,List.mem_flatMap,mem_block]

theorem distinct (keys : List Key) (unique : keys.Nodup) : (expand count keys).Nodup := by
  have within (x : Key) (n : Nat) : (block x n).Nodup := by
    induction n with
    | zero => exact List.nodup_nil
    | succ n ih => simp [block,mem_block,ih]
  induction keys with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have u := List.nodup_cons.mp unique
    change (block x (count x) ++ expand count xs).Nodup
    refine List.nodup_append'.mpr ⟨within ..,ih u.2,?_⟩
    rintro ⟨y,i⟩ a b
    have same := ((mem_block ..).mp a).1
    exact u.1 (same ▸ ((mem ..).mp b).1)

theorem bucket {s t : S} {k : Nat} {xs : List (Key × Nat)} {reason : Stop}
    (tail : Reads (pull p count) .all (.seek s) k xs reason (.seek t)) (x : Key) (n : Nat) :
    Reads (pull p count) .all (enter s x n) (k+n) (block x n ++ xs) reason (.seek t) := by
  induction n with
  | zero => exact tail
  | succ n ih => exact .item rfl ih

/-- All terminal outcomes retain their distinction and charge. In
particular, invalidation after seeing a key remains invalidation. -/
theorem lift {s t : S} {n : Nat} {keys : List Key} {reason : Stop}
    (trace : Reads p .all s n keys reason t) :
    Reads (pull p count) .all (.seek s) (n + (expand count keys).length)
      (expand count keys) reason (.seek t) := by
  generalize which : Demand.all = d at trace
  induction trace with
  | empty step => exact .empty (by simp [pull,step])
  | fault step => exact .fault (by simp [pull,step])
  | first => cases which
  | @progress _ s u t n ks _ step _ ih =>
    rw [show n+1+(expand count ks).length = n+(expand count ks).length+1 by omega]
    exact .progress (by simp [pull,step]) (ih which)
  | @item s u t n ks x r step _ ih =>
    change Reads _ _ _ (n+1+(block x (count x) ++ expand count ks).length)
      (block x (count x) ++ expand count ks) _ _
    rw [List.length_append,block_length,
      show n+1+(count x+(expand count ks).length) =
        n+(expand count ks).length+count x+1 by omega]
    exact .progress (by simp [pull,step]) (bucket p count (ih rfl) x (count x))

/-- If the very next key has a positive count, first demand uses two
polls and retains the rest of the bucket. No later key is touched. -/
theorem first {s t : S} {x : Key} {n : Nat}
    (step : p s = (.item x,t)) (copies : count x = n+1) :
    Reads (pull p count) .first (.seek s) 2 [(x,n)] .cut (enter t x n) :=
  .progress (t := .send t x n) (by simp [pull,step,copies,enter]) (.first rfl)

end Mettapedia.Machines.Cursor.Polling.Occurrences
