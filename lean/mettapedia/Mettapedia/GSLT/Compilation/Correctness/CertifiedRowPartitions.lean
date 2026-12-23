module

public import Mathlib.Data.List.Sigma

/-!
# Ordered partitions of rows

Number rows before grouping them. The lookup at a family-local rank
recovers the original global ordinal, even when two rows are equal.
Changing keys preserves the entire selected partition precisely when
no other key occurring in the list is identified with this key.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.RowPartitions

variable {A B K L : Type} [DecidableEq K] [DecidableEq L]

def select (key : A → K) (target : K) (xs : List A) : List A :=
  xs.filter fun x => decide (key x = target)

def indexed (key : A → K) (target : K) (xs : List A) : List (A × Nat) :=
  select (fun x => key x.1) target xs.zipIdx

def positions (key : A → K) (target : K) (xs : List A) :=
  (indexed key target xs).map Prod.snd

def lookup (key : A → K) (target : K) (xs : List A) (rank : Nat) :=
  (indexed key target xs)[rank]?

theorem select_iff (key : A → K) (target : K) (xs : List A) (x : A) :
    x ∈ select key target xs ↔ x ∈ xs ∧ key x = target := by
  simp [select]

theorem indexed_iff (key : A → K) (target : K) (xs : List A) (x : A) (i : Nat) :
    (x,i) ∈ indexed key target xs ↔ xs[i]? = some x ∧ key x = target := by
  rw [indexed,select_iff,List.mk_mem_zipIdx_iff_getElem?]

theorem positions_iff (key : A → K) (target : K) (xs : List A) (i : Nat) :
    i ∈ positions key target xs ↔ ∃ x, xs[i]? = some x ∧ key x = target := by
  simp [positions,List.mem_map,indexed_iff]

theorem select_map (f : A → B) (key : B → K) (target : K) (xs : List A) :
    select key target (xs.map f) = (select (key ∘ f) target xs).map f := by
  rw [select,List.filter_map]
  rfl

theorem indexed_map (f : A → B) (key : B → K) (target : K) (xs : List A) :
    indexed key target (xs.map f) =
      (indexed (key ∘ f) target xs).map (fun p => (f p.1,p.2)) := by
  rw [indexed,List.zipIdx_map,select_map]
  rfl

theorem project (key : A → K) (target : K) (xs : List A) :
    (indexed key target xs).map Prod.fst = select key target xs := by
  have eq := select_map Prod.fst key target xs.zipIdx
  rw [List.zipIdx_map_fst] at eq
  exact eq.symm

theorem ordinal_nodup (key : A → K) (target : K) (xs : List A) :
    (positions key target xs).Nodup :=
  (List.nodup_zipIdx_map_snd xs).sublist ((List.filter_sublist).map _)

theorem indexed_cons (key : A → K) (target : K) (x : A) (xs : List A) :
    indexed key target (x :: xs) =
      if key x = target then
        (x,0) :: (indexed key target xs).map (Prod.map id (· + 1))
      else (indexed key target xs).map (Prod.map id (· + 1)) := by
  simp only [indexed,select,List.zipIdx_cons',List.filter_cons,List.filter_map,decide_eq_true_eq]
  rfl

theorem recover (key : A → K) (xs : List A) {x : A} {i : Nat} (h : xs[i]? = some x) :
    lookup key (key x) xs (select key (key x) (xs.take i)).length = some (x,i) := by
  unfold lookup
  induction xs generalizing i with
  | nil => simp at h
  | cons y ys ih =>
    rw [indexed_cons]
    cases i with
    | zero =>
      obtain rfl := Option.some.inj h
      simp [select]
    | succ i =>
      have hit : ys[i]? = some x := h
      have tail := ih hit
      by_cases eq : key y = key x <;>
        simp only [List.take_succ_cons,select,List.filter_cons,decide_eq_true_eq,eq,
          ↓reduceIte,List.length_cons,List.getElem?_cons_succ,List.getElem?_map] at tail ⊢ <;>
        rw [tail] <;> rfl

theorem lookup_iff (key : A → K) (target : K) (xs : List A) (rank i : Nat) (x : A) :
    lookup key target xs rank = some (x,i) ↔
      xs[i]? = some x ∧ key x = target ∧ (select key target (xs.take i)).length = rank := by
  constructor
  · intro hit
    obtain ⟨old,rfl⟩ := (indexed_iff ..).mp (List.mem_of_getElem? hit)
    have same := recover key xs old
    refine ⟨old,rfl,?_⟩
    have left : (positions key (key x) xs)[(select key (key x) (xs.take i)).length]? = some i :=
      by rw [positions,List.getElem?_map]; unfold lookup at same; rw [same]; rfl
    have right : (positions key (key x) xs)[rank]? = some i :=
      by rw [positions,List.getElem?_map]; unfold lookup at hit; rw [hit]; rfl
    exact (ordinal_nodup ..).eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp left).choose
      (left.trans right.symm)
  · rintro ⟨h,rfl,rfl⟩
    exact recover _ _ h

theorem transport (f : A → B) (key : A → K) (next : B → L) (move : K → L)
    (target : K) (xs : List A) (aligned : ∀ x ∈ xs, next (f x) = move (key x)) :
    indexed next (move target) (xs.map f) =
        (indexed key target xs).map (fun p => (f p.1,p.2)) ↔
      ∀ x ∈ xs, move (key x) = move target → key x = target := by
  constructor
  · intro same x hx eq
    obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp hx
    have mem : (f x,i) ∈ indexed next (move target) (xs.map f) :=
      (indexed_iff ..).mpr ⟨by rw [List.getElem?_map,atIndex]; rfl,(aligned x hx).trans eq⟩
    rw [same] at mem
    obtain ⟨⟨y,j⟩,old,image⟩ := List.mem_map.mp mem
    obtain ⟨_,rfl⟩ := Prod.mk.inj image
    obtain ⟨read,tag⟩ := (indexed_iff ..).mp old
    obtain rfl := Option.some.inj (read.symm.trans atIndex)
    exact tag
  · intro reflect
    rw [indexed_map]
    apply congrArg (List.map _)
    apply List.filter_congr
    rintro ⟨x,i⟩ mem
    have hx : x ∈ xs := List.fst_mem_of_mem_zipIdx mem
    simp only [Function.comp_apply,aligned x hx]
    exact decide_eq_decide.mpr ⟨reflect x hx,fun e => congrArg move e⟩

end Mettapedia.GSLT.Compilation.Correctness.RowPartitions
