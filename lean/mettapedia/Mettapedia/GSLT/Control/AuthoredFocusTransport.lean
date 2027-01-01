module

public import Mettapedia.GSLT.Control.AuthoredFocusSemantics
public import Mathlib.Data.List.Perm.Basic

/-! # Transport of visual demand along field and clause permutations -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.AuthoredEvaluation.Focus
open Declaration (FieldContext fieldContexts)

def move (f : Nat → Nat) (r : FieldContext) : FieldContext := ⟨f r.hole,r.prerequisites.map f⟩

private theorem generated_map (f : Nat → Nat) (prev order : List Nat) :
    (fieldContexts prev order).map (move f) = fieldContexts (prev.map f) (order.map f) := by
  induction order generalizing prev with
  | nil => rfl
  | cons h t ih => simp [fieldContexts,move,ih]

theorem Represents.map {rows : List FieldContext} {order : List Nat} (valid : Represents rows order)
    (f : Nat → Nat) (mono : Function.Injective f) : Represents (rows.map (move f)) (order.map f) := by
  refine ⟨valid.1.map mono,?_⟩
  have perm := valid.2.map (fun x : Shape => (f x.1,x.2.map f))
  rw [show fieldContexts [] (order.map f) = (fieldContexts [] order).map (move f) from
    (generated_map f [] order).symm]
  simpa only [List.map_map,Function.comp_def,shape,move,Multiset.map_coe] using perm

theorem Represents.reindex_iff (e : Nat ≃ Nat) (rows : List FieldContext) (order : List Nat) :
    Represents (rows.map (move e)) (order.map e) ↔ Represents rows order := by
  constructor
  · intro h
    simpa [List.map_map,Function.comp_def,move] using h.map e.symm e.symm.injective
  · exact fun h => h.map e e.injective

/-- A permutation of a constructor's actual fields extends by identity
outside its arity. This gives a concrete action on compiled addresses. -/
def extendFields {n : Nat} (e : Fin n ≃ Fin n) : Nat ≃ Nat where
  toFun k := if h : k < n then (e ⟨k,h⟩).val else k
  invFun k := if h : k < n then (e.symm ⟨k,h⟩).val else k
  left_inv k := by by_cases h : k < n <;> simp [h]
  right_inv k := by by_cases h : k < n <;> simp [h]

theorem reindexed_word {rows : List FieldContext} {order : List Nat} (ok : Represents rows order)
    (e : Nat ≃ Nat) (p : Nat → Bool) :
    offers (rows.map (move e)) p = (offers rows (p ∘ e)).map e := by
  rw [offers_exact ((recover_iff ..).mpr (ok.map e e.injective)),offers_exact ((recover_iff ..).mpr ok)]
  simp only [List.find?_map,Function.comp_def]
  cases order.find? (fun x => p (e x)) <;> rfl

end Mettapedia.GSLT.Control.AuthoredEvaluation.Focus

namespace Mettapedia.GSLT.Control.AuthoredEvaluation.Named
open Mettapedia.OSLF.MeTTaIL.Syntax

theorem OrderedContexts.permute {l head xs order} (checked : OrderedContexts l head xs order)
    {ys} (perm : xs.Perm ys) : OrderedContexts l head ys order := by
  obtain ⟨g,found,rows,typed,distinct,word⟩ := checked
  obtain ⟨other,read,shuffled⟩ := List.perm_comp_forall₂ perm.symm typed
  exact ⟨g,found,other,read,distinct,(shuffled.map Focus.shape).trans word⟩

theorem reordered_admission (l : LanguageDef.Source) (head : String) (xs ys : List (List Focus.Mark)) (perm : xs.Perm ys) (o : Order) :
    focusOrder l head xs = .ok o ↔ focusOrder l head ys = .ok o := by
  rw [focusOrder_iff,focusOrder_iff]
  exact and_congr_right (fun _ => ⟨(·.permute perm),(·.permute perm.symm)⟩)

/-- Even when changing the first occurrence of several constructor names
reorders the physical declaration table, every head selects the same slot. -/
theorem reordered_word {l v v' xs ys left right} (a : FocusSpec l v xs left) (b : FocusSpec l v' ys right)
    (reordered : xs.Perm ys) (head : String) (pending : Nat → Bool) :
    ((left.order head).find? pending) = (right.order head).find? pending := by
  have contexts : (atHead head xs).Perm (atHead head ys) := (reordered.filter _).map _
  have word := contexts.flatMap_right (fun ms => activeFields ms pending)
  change (sourceOffers _ pending).Perm (sourceOffers _ pending) at word
  rw [a.word,b.word] at word
  cases lft : (left.order head).find? pending <;> cases rgt : (right.order head).find? pending <;>
    simp [lft,rgt] at word ⊢; exact word

end Mettapedia.GSLT.Control.AuthoredEvaluation.Named
