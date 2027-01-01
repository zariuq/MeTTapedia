module

public import Mettapedia.Machines.Cursor.PollingOccurrences
public import Mettapedia.Machines.Cursor.PollingSelection

/-!
# An occurrence cursor that returns the first copy on opening a key

A specification can spend one poll opening a counted bucket and number
copies by the remaining count. A consumer of a posting can instead
return copy zero in that same visit and count up. Match occurrences
by a snapshot-local bijection. The number of visits also changes, by
exactly one per positive bucket. The charge starts with a supplied key
cursor. Opening a range and any skipped candidates are separate work.

Raw numeric occurrence identifiers, pause budgets and the first ordinal
must not be transported unchanged. The identity map on the key is enough
for an observer that ignores ordinals.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.Polling.Fused

variable {S K : Type}

inductive State (S K : Type) where
  | seek (inner : S)
  | send (inner : S) (key : K) (offset remaining : Nat)

def enter (s : S) (x : K) (i : Nat) : Nat → State S K
  | 0 => .seek s
  | n+1 => .send s x i n

variable (p : Pull S K) (count : K → Nat)

def pull : Pull (State S K) (K × Nat)
  | .send s x i n => (.item (x,i),enter s x (i+1) n)
  | .seek s =>
    match p s with
    | (.exhausted,t) => (.exhausted,.seek t)
    | (.failed e,t) => (.failed e,.seek t)
    | (.progress,t) => (.progress,.seek t)
    | (.item x,t) =>
      match count x with
      | 0 => (.progress,.seek t)
      | n+1 => (.item (x,0),enter t x 1 n)

def block (x : K) : Nat → Nat → List (K × Nat)
  | _,0 => []
  | i,n+1 => (x,i) :: block x (i+1) n

def label (pair : K × Nat) : K × Nat :=
  (pair.1,count pair.1 - (pair.2 + 1))

theorem inverse {x : K} {i : Nat} (valid : i < count x) :
    (label count (x,i)).2 < count x ∧ label count (label count (x,i)) = (x,i) := by
  simp only [label,Prod.mk.injEq,true_and]
  omega

theorem relabel (x : K) (i n : Nat) (room : n+i = count x) :
    (Occurrences.block x n).map (label count) = block x i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Occurrences.block,List.map_cons,block,ih (i+1) (by omega)]
    simp only [label, List.cons.injEq, Prod.mk.injEq,true_and,and_true]
    omega

def expand (keys : List K) := keys.flatMap fun x => block x 0 (count x)
def saved (keys : List K) := (keys.filter (fun x => 0 < count x)).length
def extra (keys : List K) := (keys.map fun x => count x - 1).sum

theorem rows (keys : List K) :
    (Occurrences.expand count keys).map (label count) = expand count keys := by
  induction keys with
  | nil => rfl
  | cons x xs ih =>
    simp only [Occurrences.expand,expand,List.flatMap_cons,List.map_append] at *
    rw [ih,relabel count x 0 _ (by simp)]

theorem same_keys (keys : List K) :
    (expand count keys).map Prod.fst = (Occurrences.expand count keys).map Prod.fst := by
  rw [← rows,List.map_map]
  rfl

theorem split_price (keys : List K) :
    saved count keys + extra count keys = (Occurrences.expand count keys).length := by
  rw [Occurrences.length]
  induction keys with
  | nil => rfl
  | cons x xs ih =>
    unfold saved extra at *
    by_cases h : 0 < count x
    · simp [h]; omega
    · simp [h]; omega

theorem bucket {s t : S} {k : Nat} {xs : List (K × Nat)} {reason : Stop}
    (tail : Reads (pull p count) .all (.seek s) k xs reason (.seek t)) (x : K) (i n : Nat) :
    Reads (pull p count) .all (enter s x i n) (k+n) (block x i n ++ xs) reason (.seek t) := by
  induction n generalizing i with
  | zero => exact tail
  | succ n ih => exact .item rfl (ih _)

theorem lift {s t : S} {n : Nat} {keys : List K} {reason : Stop}
    (trace : Reads p .all s n keys reason t) :
    Reads (pull p count) .all (.seek s) (n + extra count keys)
      (expand count keys) reason (.seek t) := by
  generalize which : Demand.all = d at trace
  induction trace with
  | empty step => exact .empty (by simp [pull,step])
  | fault step => exact .fault (by simp [pull,step])
  | first => cases which
  | @progress _ s u t n ks _ step _ ih =>
    rw [Nat.succ_add]
    exact .progress (by simp [pull,step]) (ih which)
  | @item s u t n ks x r step _ ih =>
    change Reads _ _ _ (n+1+((count x-1)+extra count ks))
      (block x 0 (count x) ++ expand count ks) _ _
    cases copies : count x with
    | zero =>
      rw [show n+1+(0-1+extra count ks) = n+extra count ks+1 by omega]
      exact .progress (by simp [pull,step,copies]) (ih rfl)
    | succ m =>
      rw [show n+1+(m+1-1+extra count ks) = n+extra count ks+m+1 by omega,
        block,List.cons_append]
      exact .item (by simp [pull,step,copies]) (bucket _ _ (ih rfl) x 1 m)

/-- Filtering an occurrence before its lower bound may emit progress.
The translated guard sees the same ordinal in every occurrence. -/
theorem screened (keep : K × Nat → Bool) {s t : S} {n : Nat} {keys : List K} {reason : Stop}
    (trace : Reads p .all s n keys reason t) :
    Reads (Polling.select keep (pull p count)) .all (.seek s) (n + extra count keys)
      (((Occurrences.expand count keys).filter (keep ∘ label count)).map (label count))
      reason (.seek t) := by
  have observed := (lift p count trace).selected keep
  rw [← rows,List.filter_map] at observed
  exact observed

theorem first {s t : S} {x : K} {n : Nat}
    (step : p s = (.item x,t)) (copies : count x = n+1) :
    Reads (pull p count) .first (.seek s) 1 [(x,0)] .cut (enter t x 1 n) ∧
    Reads (Occurrences.pull p count) .first (.seek s) 2 [(x,n)] .cut
      (Occurrences.enter t x n) ∧
    label count (x,n) = (x,0) := by
  exact ⟨.first (by simp [pull,step,copies]),Occurrences.first p count step copies,
    by simp [label,copies]⟩

end Mettapedia.Machines.Cursor.Polling.Fused
