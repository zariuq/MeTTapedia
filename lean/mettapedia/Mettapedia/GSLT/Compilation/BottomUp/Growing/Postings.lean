module

public import Mathlib.Data.List.Basic

/-!
# Updating the equation postings of a growing function

An occurrence is a serial number and a row. Storage is newest first.
For a rigid request read one posting for the key and one for the rows
that can match any key. Merge on serials before restoring source
order. Later matching and the work of the row body are separate.

A deletion names its occurrence, including the key under which it
was inserted. Equal rows can stay in both the store and the answer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Growing

abbrev Row (R : Type*) := Nat × R
abbrev Book (R : Type*) := List (Row R)
abbrev Index (K P : Type*) := Option K → Book P

variable {R P K X : Type*}

def Ordered (rs : Book R) := rs.Pairwise (fun a b => b.1 < a.1)

def Before (i : Nat) (rs : Book R) := ∀ e ∈ rs, e.1 < i

theorem Ordered.add {i : Nat} {r : R} {rs : Book R}
    (ordered : Ordered rs) (new : Before i rs) : Ordered ((i,r) :: rs) :=
  List.pairwise_cons.mpr ⟨new,ordered⟩

def dropAt (i : Nat) (rs : Book R) := rs.filter fun e => e.1 != i

theorem Ordered.dropAt {rs : Book R} (ordered : Ordered rs) (i : Nat) :
    Ordered (dropAt i rs) := List.Pairwise.filter _ ordered

/-- An update carries its old key with its serial. The condition also
allows repeated withdrawal of a previously removed occurrence. -/
def Owner (key : R → Option K) (rs : Book R) (i : Nat) (bucket : Option K) :=
  ∀ e ∈ rs, e.1 = i → key e.2 = bucket

theorem Ordered.owns {rs : Book R} (ordered : Ordered rs) (key : R → Option K)
    {row : Row R} (member : row ∈ rs) : Owner key rs row.1 (key row.2) := by
  intro e he same
  have unique : ∀ a ∈ rs, ∀ b ∈ rs, a.1 = b.1 → a = b := by
    clear he member same
    induction rs with
    | nil => simp
    | cons h t ih =>
      obtain ⟨older,tail⟩ := List.pairwise_cons.mp ordered
      intro a ha b hb eq
      rcases List.mem_cons.mp ha with rfl|a
      · rcases List.mem_cons.mp hb with rfl|b
        · rfl
        · exact (Nat.ne_of_lt (older _ b) eq.symm).elim
      · rcases List.mem_cons.mp hb with rfl|b
        · exact (Nat.ne_of_lt (older _ a) eq).elim
        · exact ih tail _ a _ b eq
  exact congrArg (fun x => key x.2) (unique _ he _ member same)

def prepare (build : R → P) (e : Row R) : Row P := (e.1,build e.2)

variable [DecidableEq K] (key : R → Option K) (build : R → P)

/-- The reference construction visits all occurrences. -/
def index (rs : Book R) : Index K P :=
  fun k => rs.filterMap fun e => if key e.2 = k then some (prepare build e) else none

/-- One computation of the local program, one entry and one update.
The old posting is shared as a tail. -/
def insert (e : Row R) (db : Index K P) : Index K P :=
  let b := key e.2
  Function.update db b (prepare build e :: db b)

def retire (i : Nat) (b : Option K) (db : Index K P) : Index K P :=
  Function.update db b (dropAt i (db b))

theorem inserted (e : Row R) (rs : Book R) :
    insert key build e (index key build rs) = index key build (e :: rs) := by
  funext k
  by_cases same : key e.2 = k
  · subst k
    simp [insert,index]
  · simp [insert,index,Function.update_of_ne (Ne.symm same),same]

theorem retired {i : Nat} {b : Option K} {rs : Book R} (owner : Owner key rs i b) :
    retire i b (index key build rs) = index key build (dropAt i rs) := by
  funext k
  by_cases eq : k = b
  · subst k
    simp only [retire,Function.update_self]
    clear owner
    induction rs with
    | nil => rfl
    | cons e rest ih =>
      by_cases same : key e.2 = b <;> by_cases hit : e.1 = i <;>
        simp [index,dropAt,prepare,same,hit] at ih ⊢ <;> exact ih
  · rw [retire,Function.update_of_ne eq]
    induction rs with
    | nil => rfl
    | cons e rest ih =>
      have tail := ih (fun a ha => owner a (List.mem_cons_of_mem _ ha))
      by_cases hit : e.1 = i
      · have diff := (owner e (List.mem_cons_self ..) hit).trans_ne (Ne.symm eq)
        simpa [index,dropAt,hit,diff] using tail
      · by_cases same : key e.2 = k <;> simpa [index,dropAt,hit,same] using tail

end Mettapedia.GSLT.Compilation.BottomUp.Growing
