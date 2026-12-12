module

public import Mettapedia.GSLT.Control.StructuralTermRelayout
public import Mettapedia.Data.List.OptionMapM

/-! # Constructing the image of a term under a field permutation

Constructor fields move together with their complete subtrees. Opaque
leaves retain their representation. An ill-shaped application can have
no image if its actual slots are not closed under the permutation.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.StructuralValues.Layout
variable {V : TermView}

theorem Args.length {α β} {e : Equiv.Perm Nat} {R : α → β → Prop} {xs ys} (h : Args e R xs ys) :
    xs.length = ys.length := by
  have inside (i : Fin xs.length) : e i.val < ys.length := by
    obtain ⟨_,atSlot,_⟩ := h.child (List.getElem?_eq_getElem i.isLt)
    exact (List.getElem?_eq_some_iff.mp atSlot).choose
  have back (j : Fin ys.length) : e.symm j.val < xs.length := by
    have pair := h (e.symm j.val)
    rw [e.apply_symm_apply,List.getElem?_eq_getElem j.isLt] at pair
    by_contra! no
    rw [List.getElem?_eq_none no] at pair
    cases pair
  let f : Fin xs.length ≃ Fin ys.length :=
    ⟨fun i => ⟨e i.val,inside i⟩,fun j => ⟨e.symm j.val,back j⟩,fun _ => Fin.ext (by simp),fun _ => Fin.ext (by simp)⟩
  simpa using Fintype.card_congr f

def image (p : Slots V) (t : V.Term) : Option V.Term :=
  match _head : V.view t with
  | none => some t
  | some (c,xs) => do
    guard ((List.finRange xs.length).all (fun i => decide (p c i.val < xs.length)))
    let ys ← (List.finRange xs.length).mapM fun j => do
      let i := (p c).symm j.val
      if h : i < xs.length then image p (xs.get ⟨i,h⟩) else none
    return V.build c ys
termination_by V.size t
decreasing_by exact V.size_arg _head (List.get_mem ..)

private theorem list_iff {α β : Type} (f : α → Option β) (xs : List α) (ys : List β) :
    xs.mapM f = some ys ↔ List.Forall₂ (fun x y => f x = some y) xs ys := by
  constructor
  · exact Mettapedia.Data.List.option_mapM_forall₂ f xs ys
  · intro rows
    induction rows with
    | nil => rfl
    | cons h _ ih => simp [List.mapM_cons,h,ih]

theorem image_iff (p : Slots V) (t u : V.Term) : image p t = some u ↔ Related p t u := by
  rw [image]
  cases head : V.view t with
  | none =>
    simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact .leaf head
    · intro rel; cases rel with
      | leaf => rfl
      | node => rw [V.view_build] at head; contradiction
  | some pair =>
    obtain ⟨c,xs⟩ := pair
    let field (j : Fin xs.length) : Option V.Term :=
      if h : (p c).symm j.val < xs.length then image p xs[(p c).symm j.val] else none
    change (do
      guard ((List.finRange xs.length).all (fun i => decide (p c i.val < xs.length)))
      let ys ← (List.finRange xs.length).mapM field
      return V.build c ys) = some u ↔ _
    simp only [guard,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq]
    constructor
    · rintro ⟨_,ok,ys,read,rfl⟩
      have inside (i : Fin xs.length) : p c i.val < xs.length := by
        split at ok
        next h => simpa using List.all_eq_true.mp h i (List.mem_finRange i)
        next => cases ok
      obtain ⟨len,rows⟩ := List.forall₂_iff_get.mp ((list_iff ..).mp read)
      simp only [List.length_finRange] at len
      rw [← V.build_view head]
      apply Related.node
      intro i
      by_cases small : i < xs.length
      · let j : Fin xs.length := ⟨p c i,inside ⟨i,small⟩⟩
        have h := rows j.val (by simpa only [List.length_finRange] using j.isLt) (len ▸ j.isLt)
        simp only [List.get_eq_getElem,List.getElem_finRange,Fin.val_cast,field,j,Equiv.symm_apply_apply,small,↓reduceDIte] at h
        rw [List.getElem?_eq_getElem small,List.getElem?_eq_getElem (len ▸ j.isLt)]
        exact .some ((image_iff p _ _).mp h)
      · have out : ¬ p c i < ys.length := by
          intro h
          have row := rows (p c i) (by simpa [len] using h) h
          simp [field,small] at row
        simp [List.getElem?_eq_none (Nat.le_of_not_gt small),List.getElem?_eq_none (Nat.le_of_not_gt out)]
    · intro rel
      obtain ⟨ys,rfl,args⟩ := atNode (V.build_view head ▸ rel : Related p (V.build c xs) u)
      have len := args.length
      have inside (i : Fin xs.length) : p c i.val < xs.length := by
        obtain ⟨_,read,_⟩ := args.child (List.getElem?_eq_getElem i.isLt)
        exact Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp read).choose len.ge
      refine ⟨(),?_,ys,(list_iff ..).mpr (List.forall₂_iff_get.mpr ⟨by simpa using len,?_⟩),rfl⟩
      · simp [inside]
      · intro j range within
        have pair := args ((p c).symm j)
        rw [Equiv.apply_symm_apply,List.getElem?_eq_getElem within] at pair
        by_cases small : (p c).symm j < xs.length
        · rw [List.getElem?_eq_getElem small,Option.rel_some_some] at pair
          simp only [List.get_eq_getElem,List.getElem_finRange,Fin.val_cast,field,small,↓reduceDIte]
          exact (image_iff p _ _).mpr pair
        · rw [List.getElem?_eq_none (Nat.le_of_not_gt small)] at pair; cases pair
termination_by V.size t
decreasing_by all_goals exact V.size_arg head (List.get_mem ..)

end Mettapedia.GSLT.Control.StructuralValues.Layout
