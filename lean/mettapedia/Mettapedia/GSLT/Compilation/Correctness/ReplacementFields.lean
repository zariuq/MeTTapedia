module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementOrder
public import Mathlib.Data.List.Forall2

/-!
# Reading a permuted tuple

A field can fail to supply a value. Applying a permutation to the
fields preserves both failure and the positions of every successful
answer. A non-surjective choice of fields would not have this property.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.reorder

variable {α β γ δ : Type}

theorem underMap (xs : List α) (a : α → β) (b : γ → δ)
    (f : α → Option γ) (g : β → Option δ)
    (each : ∀ x ∈ xs, g (a x) = (f x).map b) :
    (xs.map a).mapM g = (xs.mapM f).map (List.map b) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.mapM_cons,List.mapM_cons,each x List.mem_cons_self,
      ih (fun y mem => each y (List.mem_cons_of_mem _ mem))]
    cases f x <;> cases xs.mapM f <;> rfl

theorem fields {xs : List α} {ys : List β} {R : α → β → Prop} (order : List Nat)
    (related : List.Forall₂ R xs ys) :
    List.Forall₂ R (reorder order xs) (reorder order ys) := by
  induction order with
  | nil => exact .nil
  | cons i rest ih =>
    by_cases h : i < xs.length
    · have h' : i < ys.length := related.length_eq ▸ h
      simp only [reorder,List.filterMap_cons,List.getElem?_eq_getElem h,List.getElem?_eq_getElem h']
      exact .cons (related.get h h') ih
    · have l := Nat.le_of_not_gt h
      have l' : ys.length ≤ i := related.length_eq ▸ l
      simpa only [reorder,List.filterMap_cons,List.getElem?_eq_none l,
        List.getElem?_eq_none l'] using ih

theorem allDefined (xs : List α) (f : α → Option β) :
    (xs.mapM f).isSome ↔ ∀ x ∈ xs, (f x).isSome := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    rw [List.mapM_cons]
    cases h : f y <;> cases t : ys.mapM f <;> simp [h,← ih,t]

theorem read (xs : List α) (f : α → Option β) (order : List Nat)
    (complete : order.Perm (List.range xs.length)) :
    (reorder order xs).mapM f = (xs.mapM f).map (reorder order) := by
  cases h : xs.mapM f with
  | none =>
    cases seen : (reorder order xs).mapM f with
    | none => rfl
    | some ys =>
      have each := (allDefined ..).mp (Option.isSome_iff_exists.mpr ⟨ys,seen⟩)
      have good := (allDefined xs f).mpr fun x mem => each x ((perm complete).mem_iff.mpr mem)
      rw [h] at good
      contradiction
  | some ys =>
    exact List.mapM_eq_some_iff_forall₂.mpr
      (fields order (List.mapM_eq_some_iff_forall₂.mp h))

#print axioms read
#print axioms underMap

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.reorder
