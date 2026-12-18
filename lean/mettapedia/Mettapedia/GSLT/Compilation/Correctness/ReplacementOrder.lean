module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementPositions

/-!
# One permutation for fields, values and bindings

Take the old position of each argument in the receiving order. This
one list of indices acts on patterns, names and pairs. Consequently
pairing a variable with its value before or after changing the order
gives the same set of binding occurrences. Distinct slots may hold
identical values.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations

open Mettapedia.OSLF.MeTTaIL Syntax
open LanguageDef.ModuleSource
open Control.OperatorTemplates (term build lookup)

universe u v

def reorder {α : Type u} (order : List Nat) (xs : List α) := order.filterMap (xs[·]?)

namespace reorder

variable {α : Type u} {β : Type v}

theorem ordered (xs : List α) : reorder (List.range xs.length) xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [reorder,List.length_cons,List.range_succ_eq_map,List.filterMap_cons,List.getElem?_cons_zero,
      List.filterMap_map,Function.comp_def,List.getElem?_cons_succ]
    exact congrArg (x :: ·) ih

theorem perm {indices : List Nat} {xs : List α} (shape : indices.Perm (List.range xs.length)) :
    (reorder indices xs).Perm xs :=
  (shape.filterMap (xs[·]?)).trans (List.Perm.of_eq (ordered xs))

theorem map (indices : List Nat) (xs : List α) (f : α → β) :
    reorder indices (xs.map f) = (reorder indices xs).map f := by
  simp [reorder,List.map_filterMap]

theorem zip (indices : List Nat) (xs : List α) (ys : List β) (len : xs.length = ys.length) :
    reorder indices (xs.zip ys) = (reorder indices xs).zip (reorder indices ys) := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    by_cases h : i < xs.length
    · have h' : i < ys.length := len ▸ h
      have both : (xs.zip ys)[i]? = some (xs[i],ys[i]) :=
        List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem h,List.getElem?_eq_getElem h'⟩
      simp only [reorder,List.filterMap_cons,both,List.getElem?_eq_getElem h,
        List.getElem?_eq_getElem h',List.zip_cons_cons]
      exact congrArg ((xs[i],ys[i]) :: ·) ih
    · have hi : xs.length ≤ i := Nat.le_of_not_gt h
      have hj : ys.length ≤ i := len ▸ hi
      have bound : (xs.zip ys).length ≤ i := by simp [len,hj]
      simpa only [reorder,List.filterMap_cons,List.getElem?_eq_none hi,
        List.getElem?_eq_none hj,List.getElem?_eq_none bound] using ih

end reorder

variable (old new : GrammarRule)

def indices (c : String) (n : Nat) : List Nat :=
  if c = old.label ∧ n = old.params.length then
    (new.params.map paramName).map fun x => (old.params.map paramName).idxOf x
  else List.range n

def destination (c : String) (n : Nat) : String :=
  if c = old.label ∧ n = old.params.length then new.label else c

variable {old new}

theorem positions (named : namedArguments? old new) (c : String) (n : Nat) :
    (indices old new c n).Perm (List.range n) := by
  unfold indices
  split
  · rename_i h
    have order := namedArguments_parameter_occurrences named
    have valid := named
    simp only [namedArguments?,Bool.and_eq_true,decide_eq_true_eq] at valid
    have distinct := order.nodup valid.2
    refine (order.map (fun x => (old.params.map paramName).idxOf x)).trans (List.Perm.of_eq ?_)
    apply List.ext_getElem (by simp [h.2])
    intro i _ _
    rw [List.getElem_map,distinct.idxOf_getElem,List.getElem_range]
  · exact .refl _

namespace Image

variable (r : Image old new) (named : namedArguments? old new)

include named in
theorem reorder_fields (xs : List Pattern) (len : xs.length = old.params.length) :
    r.assign xs = reorder (indices old new old.label xs.length) xs := by
  rw [assign, planArgAction_named_eq r named xs len Pattern.fvar]
  simp only [reorder,indices,len,and_self,↓reduceIte]
  rw [List.filterMap_map]
  apply Eq.symm
  apply List.filterMap_eq_map_iff_forall_eq_some.mpr
  intro x mem
  have inside := List.idxOf_lt_length_of_mem ((namedArguments_parameter_occurrences named).mem_iff.mp mem)
  rw [List.length_map] at inside
  have h : (old.params.map paramName).idxOf x < xs.length := len.symm ▸ inside
  simp only [Function.comp_apply,List.getElem?_eq_getElem h,Option.getD_some]

include named in
theorem builds (c : String) (xs : List Pattern) :
    build r.action c xs =
      .apply (destination old new c xs.length) (reorder (indices old new c xs.length) xs) := by
  by_cases ok : c = old.label ∧ xs.length = old.params.length
  · obtain ⟨rfl,len⟩ := ok
    rw [r.selects xs len,r.reorder_fields named xs len]
    simp [destination,len]
  · have absent : lookup r.action c xs.length = none := by
      have h : ¬ (old.label = c ∧ old.params.length = xs.length) :=
        fun e => ok ⟨e.1.symm,e.2.symm⟩
      simp [lookup,action,rule,h]
    simp only [build,absent,destination,indices,ite_eq_right ok,reorder.ordered]

include named in
theorem acts (c : String) (xs : List Pattern) :
    term r.action (.apply c xs) =
      .apply (destination old new c xs.length)
        (reorder (indices old new c xs.length) (xs.map (term r.action))) := by
  rw [term,Control.OperatorTemplates.args,r.builds named,List.length_map]

#print axioms builds
#print axioms acts

end Image
end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations
