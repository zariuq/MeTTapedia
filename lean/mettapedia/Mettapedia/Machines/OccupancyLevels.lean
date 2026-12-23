module

public import Mettapedia.Machines.OccupancyWord

/-!
# Updating a hierarchy of occupancy words

Each bit above the leaves means the corresponding child word is
nonzero. A write touches just the word containing the changed bit.
It propagates to the parent exactly when the word crosses zero.

The total word lookup represents initialized storage extended by
zero. A finite logical extent determines which entries may be read.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SparseOccupancy

open ProducerBitmapLayout

abbrev Flags := Nat → Bool
abbrev Row := Nat → Word

namespace Row

def test (r : Row) (i : Nat) := (r (i / 64)).getLsbD (i % 64)
def occupied (r : Row) (j : Nat) := decide (r j ≠ 0)
def write (r : Row) (i : Nat) (b : Bool) : Row :=
  Function.update r (i / 64) ((r (i / 64)).change (i % 64) b)

theorem write_test (r : Row) (i : Nat) (b : Bool) :
    test (write r i b) = Function.update (test r) i b := by
  funext j
  by_cases same : j / 64 = i / 64
  · rw [test,same,write,Function.update_self,Word.test_change _ _ _ _ (by omega)]
    by_cases eq : j = i
    · simp [eq]
    · rw [ite_eq_right (by omega),Function.update_of_ne eq,test,same]
  · have ne : j ≠ i := by omega
    rw [Function.update_of_ne ne,test,write,Function.update_of_ne same]
    rfl

theorem write_other (r : Row) (i j : Nat) (b : Bool) (different : j ≠ i / 64) :
    write r i b j = r j := Function.update_of_ne different _ _

theorem parent_write (r : Row) (i : Nat) (b : Bool) :
    occupied (write r i b) =
      Function.update (occupied r) (i / 64) (occupied (write r i b) (i / 64)) := by
  funext j
  by_cases eq : j = i / 64
  · simp [eq]
  · rw [Function.update_of_ne eq,occupied,write_other _ _ _ _ eq]
    rfl

theorem zero_stable (r : Row) (i : Nat) (b : Bool)
    (same : occupied (write r i b) (i / 64) = occupied r (i / 64)) :
    occupied (write r i b) = occupied r := by
  rw [parent_write,same,Function.update_eq_self]

theorem occupied_iff (r : Row) (j : Nat) :
    occupied r j = true ↔ ∃ i, i / 64 = j ∧ test r i = true := by
  rw [occupied,decide_eq_true_eq]
  constructor
  · intro nonzero
    have low := BitVec.getLsbD_true_ctz_of_ne_zero nonzero
    have size := Word.bound low
    refine ⟨64*j+(r j).ctz.toNat,by omega,?_⟩
    rw [test,show (64*j+(r j).ctz.toNat)/64 = j by omega,
      show (64*j+(r j).ctz.toNat)%64 = (r j).ctz.toNat by omega]
    exact low
  · rintro ⟨i,rfl,yes⟩ empty
    simp [test,empty] at yes

end Row

inductive Index where
  | top (row : Row)
  | layer (row : Row) (above : Index)

namespace Index

def Exact : Index → Flags → Prop
  | .top r, f => r.test = f
  | .layer r more, f => r.test = f ∧ more.Exact r.occupied

def empty : Nat → Index
  | 0 => .top fun _ => 0
  | n+1 => .layer (fun _ => 0) (empty n)

def set (i : Nat) (b : Bool) : Index → Index
  | .top r => .top (r.write i b)
  | .layer r more =>
      let next := r.write i b
      let k := i / 64
      .layer next (if next.occupied k = r.occupied k then more else
        more.set k (next.occupied k))

def height : Index → Nat
  | .top _ => 1
  | .layer _ above => above.height + 1

theorem empty_exact (n : Nat) : (empty n).Exact (fun _ => false) := by
  induction n with
  | zero => rw [empty,Exact]; funext i; simp [Row.test]
  | succ n ih =>
    rw [empty,Exact]
    exact ⟨by funext i; simp [Row.test],ih⟩

theorem set_height (x : Index) (i : Nat) (b : Bool) : (x.set i b).height = x.height := by
  induction x generalizing i b with
  | top => rfl
  | layer _ _ ih => rw [set,height,height]; split <;> simp only [ih]

theorem set_exact {x : Index} {f : Flags} (valid : x.Exact f) (i : Nat) (b : Bool) :
    (x.set i b).Exact (Function.update f i b) := by
  induction x generalizing i b f with
  | top r => rw [set,Exact,Row.write_test,show r.test = f from valid]
  | layer r above ih =>
    obtain ⟨leaf,upper⟩ := valid
    simp only [set,Exact,Row.write_test,leaf,true_and]
    split
    · rename_i same
      rwa [Row.zero_stable r i b same]
    · rw [Row.parent_write,Function.update_self]
      exact ih upper _ _

theorem set_many {x : Index} {f : Flags} (valid : x.Exact f)
    (writes : List (Nat × Bool)) :
    (writes.foldl (fun idx p => idx.set p.1 p.2) x).Exact
      (writes.foldl (fun a p => Function.update a p.1 p.2) f) := by
  induction writes generalizing x f with
  | nil => exact valid
  | cons _ _ ih => exact ih (set_exact valid _ _)

end Index

end Mettapedia.Machines.SparseOccupancy
