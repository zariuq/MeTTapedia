module

public import Mettapedia.Machines.VariableIndex
public import Lean.Elab.Tactic.Omega

/-!
# Sparse and dense pages of temporary forwarding information

The frame and the high coordinates select a page. The low coordinate
selects a slot. The first entry of a page lives directly in its header.
A second distinct entry expands it into an array. An exact fallback
index can be preceded by any position hint confirmed by the key list.

The laws apply to variable positions and to the successive states of
a forwarded graph node. The two directories have distinct lifetimes from
the data being moved. Neither supplies the order of the moved records.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.CollectionPages

open VariableIndex

abbrev Key := Nat × Nat

def block (width : Nat) (k : Key) : Key := (k.1, 1 + k.2 / width)
def lane (width : Nat) (k : Key) : Nat := k.2 % width

theorem block_live (n : Nat) (k : Key) : (block n k).2 ≠ 0 := by
  simp [block]

theorem coordinate {n : Nat} (width : 0 < n) (k : Key) :
    lane n k < n ∧ ((block n k).1, ((block n k).2 - 1) * n + lane n k) = k := by
  refine ⟨Nat.mod_lt _ width, ?_⟩
  simp [block, lane, Nat.div_add_mod, Nat.mul_comm]

theorem same_key {n : Nat} (width : 0 < n) {k j : Key} :
    block n k = block n j ∧ lane n k = lane n j ↔ k = j := by
  constructor
  · rintro ⟨a,b⟩
    exact (coordinate width k).2.symm.trans (by rw [a,b]; exact (coordinate width j).2)
  · rintro rfl
    exact ⟨rfl,rfl⟩

inductive Page (V : Type) where
  | empty
  | one (i : Nat) (v : V)
  | many (items : Nat → Option V)

variable {V : Type}

def get : Page V → Nat → Option V
  | .empty, _ => none
  | .one i v, j => if i = j then some v else none
  | .many items, j => items j

def put (i : Nat) (v : V) : Page V → Page V
  | .empty => .one i v
  | .one j u =>
    if i = j then .one j v
    else .many (Function.update (Function.update (fun _ => none) j (some u)) i (some v))
  | .many items => .many (Function.update items i (some v))

theorem get_put (p : Page V) (i j : Nat) (v : V) :
    get (put i v p) j = if i = j then some v else get p j := by
  cases p with
  | empty => rfl
  | one k u =>
    by_cases same : i = k
    · subst k
      simp [put,get]
      split <;> simp_all
    · by_cases eq : i = j
      · subst j
        simp [put,get,same]
      · simp [put,get,same,eq,Function.update_apply,eq_comm]
  | many items =>
    simp [put,get,Function.update_apply,eq_comm]

abbrev Table (V : Type) := Key → Page V

def write (n : Nat) (m : Table V) (k : Key) (v : V) : Table V :=
  Function.update m (block n k) (put (lane n k) v (m (block n k)))

def read (n : Nat) (m : Table V) (k : Key) : Option V := get (m (block n k)) (lane n k)

theorem read_write {n : Nat} (width : 0 < n) (m : Table V) (k j : Key) (v : V) :
    read n (write n m k v) j = if k = j then some v else read n m j := by
  by_cases same : block n k = block n j
  · unfold read write
    rw [same,Function.update_self,get_put]
    simp [(same_key width (k := k) (j := j)).symm,same]
  · have ne : k ≠ j := fun eq => same (congrArg (block n) eq)
    simp [read,write,Function.update_of_ne (Ne.symm same),ne]

theorem fold_exact {n : Nat} (width : 0 < n) (updates : List (Key × V))
    (m : Table V) :
    read n (updates.foldl (fun t x => write n t x.1 x.2) m) =
      updates.foldl (fun (t : Key → Option V) x => Function.update t x.1 (some x.2))
        (read n m) := by
  induction updates generalizing m with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    have step : read n (write n m x.1 x.2) = Function.update (read n m) x.1 (some x.2) := by
      funext j
      rw [read_write width]
      simp [Function.update_apply, eq_comm]
    rw [step]

theorem hint_exact (keys : List Key) (unique : keys.Nodup)
    (index hint : Key → Option Nat) (complete : Complete keys index) (k : Key) :
    (lookup keys hint k).or (lookup keys index k) = lookup keys index k := by
  cases h : lookup keys hint k with
  | none => rfl
  | some i =>
    have atHint := lookup_sound h
    obtain ⟨j,atIndex⟩ := lookup_complete complete (List.mem_of_getElem? atHint)
    have bound : i < keys.length := (List.getElem?_eq_some_iff.mp atHint).choose
    have ij : i = j := (unique.getElem?_inj bound).mp (atHint.trans (lookup_sound atIndex).symm)
    rw [atIndex,ij]
    rfl

theorem aligned_keys {n i j : Nat}
    (a : i % n = 0) (b : j % n = 0) (same : i / n = j / n) : i = j := by
  have x := Nat.div_add_mod i n
  have y := Nat.div_add_mod j n
  rw [same,a] at x
  rw [b] at y
  exact x.symm.trans y

theorem separate_frames :
    read 64 (write 64 (fun _ => .empty) (3,1) 7) (4,1) = none := by decide
theorem expansion_preserves_first :
    get (put 0 7 (put 63 8 .empty)) 63 = some 8 ∧
    get (put 0 7 (put 63 8 .empty)) 1 = none := by decide

end Mettapedia.Machines.CollectionPages
