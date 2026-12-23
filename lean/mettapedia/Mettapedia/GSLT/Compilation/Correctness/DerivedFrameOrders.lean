module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameLocate

/-!
# All orders of a finite family of copied blocks

A schedule selects the next copy by its address. The number of previous
visits to that address determines the next phase. Even when two phases
are indistinguishable as terms, each schedule is generated once.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Mettapedia.GSLT.Control

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Origin

abbrev Order := List Position

/-- An occurrence may be selected again until its entire block has run.
Only positions still present in the multiset of outstanding visits
are expanded. Each branch chooses one distinct next address. -/
def interleave : ℕ → Order → List Order
  | 0,_ => [[]]
  | n+1,pool => pool.dedup.flatMap fun i =>
    (interleave n (pool.erase i)).map (i :: ·)

theorem permutations (pool is : Order) :
    is ∈ interleave pool.length pool ↔ is.Perm pool := by
  induction is generalizing pool with
  | nil => cases pool <;> simp [interleave]
  | cons i is ih =>
    cases pool with
    | nil => simp [interleave]
    | cons j js =>
      let pool := j :: js
      have count (q : Position) (mem : q ∈ pool) : (pool.erase q).length = js.length := by
        rw [List.length_erase_of_mem mem];rfl
      rw [List.length_cons,interleave,List.mem_flatMap]
      constructor
      · rintro ⟨q,h,m⟩
        obtain ⟨zs,ok,eq⟩ := List.mem_map.mp m
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        have present := List.mem_dedup.mp h
        rw [← count _ present] at ok
        exact ((ih _).mp ok).cons _ |>.trans (List.perm_cons_erase present).symm
      · intro same
        have present := same.mem_iff.mp List.mem_cons_self
        refine ⟨i,List.mem_dedup.mpr present,List.mem_map.mpr ⟨is,?_,rfl⟩⟩
        rw [← count i present]
        exact (ih _).mpr (List.Perm.cons_inv (same.trans (List.perm_cons_erase present)))

theorem once (n : ℕ) (pool : Order) : (interleave n pool).Nodup := by
  induction n generalizing pool with
  | zero => exact List.nodup_singleton _
  | succ n ih =>
    rw [interleave]
    refine List.nodup_flatMap.mpr ⟨fun i _ => (ih _).map ?_,(List.nodup_dedup _).imp ?_⟩
    · exact fun _ _ h => (List.cons.inj h).2
    · intro a b ne xs l r
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp l
      obtain ⟨_,_,eq⟩ := List.mem_map.mp r
      exact ne (List.cons.inj eq).1.symm

def tickets (ys : List Position) (n : ℕ) := ys.flatMap (List.replicate n)

def orders (ys : List Position) (n : ℕ) :=
  interleave (tickets ys n).length (tickets ys n)

theorem work (ys : List Position) (n : ℕ) : (tickets ys n).length = ys.length*n := by
  induction ys with
  | nil => simp [tickets]
  | cons p ys ih =>
    change (List.replicate n p ++ tickets ys n).length = _
    rw [List.length_append,List.length_replicate,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem multiplicity (ys : List Position) (n : ℕ) (q : Position) :
    (tickets ys n).count q = ys.count q * n := by
  induction ys with
  | nil => simp [tickets]
  | cons p ys ih =>
    change (List.replicate n p ++ tickets ys n).count q = _
    rw [List.count_append,ih]
    by_cases h : p = q
    · subst p
      simp [Nat.succ_mul,Nat.add_comm]
    simp [List.count_replicate,h]

theorem exact_orders (ys : List Position) (unique : ys.Nodup) (n : ℕ) (is : Order) :
    is ∈ orders ys n ↔ ∀ q, is.count q = if q ∈ ys then n else 0 := by
  rw [orders,permutations,List.perm_iff_count]
  apply forall_congr'
  intro q
  rw [multiplicity]
  by_cases m : q ∈ ys
  · rw [List.count_eq_one_of_mem unique m,one_mul,ite_eq_left m]
  rw [List.count_eq_zero_of_not_mem m,zero_mul,ite_eq_right m]

end Origin

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames
