module

public import Mettapedia.GSLT.Compilation.BottomUp.Growing.Revisions
public import Mettapedia.GSLT.Compilation.BottomUp.Growing.Summaries

/-!
# An erase that fills the gap from the end of the array

The first row of the newest-first book occupies the last slot of a
dense array. Erasing another occurrence can move this row, including
an occurrence of a completely different head. The serial here is a
position in the cut. A stable identity, when used, belongs in the
payload and follows the moved row.

Transport the compiled entry itself to the gap. This operation
touches only the two postings involved. The summary of local row
properties loses only the removed occurrence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Growing

namespace Swap

variable {R P K : Type*}

def place (e : Row P) : Book P → Book P
  | [] => [e]
  | x :: rest => if e.1 < x.1 then x :: place e rest else e :: x :: rest

def Newer (i : Nat) (rs : Book R) := ∀ e ∈ rs, i < e.1

theorem place_in (a b : Book P) (e : Row P)
    (left : Newer e.1 a) (right : Before e.1 b) :
    place e (a ++ b) = a ++ e::b := by
  induction a with
  | nil =>
    cases b with
    | nil => rfl
    | cons h t =>
      have old := right h (List.mem_cons_self ..)
      simp [place, Nat.not_lt_of_ge (Nat.le_of_lt old)]
  | cons h t ih =>
    have new := left h (List.mem_cons_self ..)
    simp only [List.cons_append,place,ite_eq_left new]
    rw [ih (fun u hit => left _ (List.mem_cons_of_mem _ hit))]

variable {a b : Book R} {e m : Row R}

theorem sides (ord : Ordered (a ++ e::b)) : Newer e.1 a ∧ Before e.1 b := by
  obtain ⟨_,right,across⟩ := List.pairwise_append.mp ord
  exact ⟨fun x hx => across _ hx _ (List.mem_cons_self ..), (List.pairwise_cons.mp right).1⟩

theorem dropped (ord : Ordered (a ++ e::b)) : dropAt e.1 (a ++ e::b) = a ++ b := by
  have pair := sides ord
  have u : dropAt e.1 a = a := List.filter_eq_self.mpr fun x hx =>
    bne_iff_ne.mpr (Nat.ne_of_lt (pair.1 _ hx)).symm
  have v : dropAt e.1 b = b := List.filter_eq_self.mpr fun x hx =>
    bne_iff_ne.mpr (Nat.ne_of_lt (pair.2 _ hx))
  simp only [dropAt,List.filter_append,List.filter_cons,bne_self_eq_false,Bool.false_eq_true,
    ite_false] at u v ⊢
  rw [u,v]

theorem moved_order (ord : Ordered (a ++ e::b)) (payload : R) :
    Ordered (a ++ (e.1,payload)::b) := by
  obtain ⟨left,right,across⟩ := List.pairwise_append.mp ord
  obtain ⟨smaller,tail⟩ := List.pairwise_cons.mp right
  refine List.pairwise_append.mpr ⟨left,List.pairwise_cons.mpr ⟨smaller,tail⟩,?_⟩
  intro x hx y hy
  rcases List.mem_cons.mp hy with rfl|inB
  · exact across x hx e (List.mem_cons_self ..)
  · exact across _ hx _ (List.mem_cons_of_mem _ inB)

variable [DecidableEq K] (key : R → Option K) (build : R → P)

/-- If the removed slot is already the last one, use ordinary
retirement. Here it is strictly below the last slot. -/
def close (hole last : Row R) (db : Index K P) : Index K P :=
  let moved := key last.2
  let left := retire hole.1 (key hole.2) (retire last.1 moved db)
  match db moved with
  | [] => left
  | (_,body)::_ => Function.update left moved (place (hole.1,body) (left moved))

private theorem first (r : Row R) (rs : Book R) :
    index key build (r::rs) (key r.2) = prepare build r :: index key build rs (key r.2) := by
  simp [index]

private theorem prefix_newer (i : Nat) (n : Newer i a) (bucket : Option K) :
    Newer i (index key build a bucket) := by
  intro x hx
  obtain ⟨r,inA,equal⟩ := List.mem_filterMap.mp hx
  split at equal
  · obtain rfl := Option.some.inj equal
    exact n _ inA
  · contradiction

private theorem slot (ord : Ordered (a ++ e::b)) (row : R) :
    Function.update (index key build (a ++ b)) (key row)
      (place (e.1,build row) (index key build (a ++ b) (key row))) =
    index key build (a ++ (e.1,row)::b) := by
  have newer := prefix_newer key build e.1 (sides ord).1 (key row)
  have old := Before.posting key build (sides ord).2 (key row)
  funext k
  by_cases hit : k = key row
  · subst k
    rw [Function.update_self]
    have splitIndex : index key build (a ++ b) (key row) =
        index key build a (key row) ++ index key build b (key row) := by simp [index]
    rw [splitIndex, place_in _ _ _ newer old]
    simp [index,prepare]
  · simp [Function.update_of_ne hit,index,Ne.symm hit]

theorem closed (ord : Ordered (m :: (a ++ e::b))) :
    close key e m (index key build (m :: (a ++ e::b))) =
      index key build (a ++ (e.1,m.2)::b) := by
  have rest : Ordered (a ++ e::b) := (List.pairwise_cons.mp ord).2
  have lose : dropAt m.1 (m :: (a ++ e::b)) = a ++ e::b := by
    have same := dropped (a := []) (e := m) (b := a ++ e::b) ord
    exact same
  have rm := retired key build (ord.owns key (List.mem_cons_self ..))
  rw [lose] at rm
  have de := retired key build
    (rest.owns (row := e) key (List.mem_append.mpr (.inr (List.mem_cons_self ..))))
  rw [dropped rest] at de
  simp only [close,first,rm,de,prepare]
  exact slot key build rest m.2

end Swap

end Mettapedia.GSLT.Compilation.BottomUp.Growing
