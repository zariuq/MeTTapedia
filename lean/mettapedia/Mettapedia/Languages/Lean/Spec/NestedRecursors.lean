module

public import Mettapedia.Languages.Lean.Spec.NestedApplications

/-!
# Motives and minor premises after restoration

A copied family retains its own motive and its own minor premises.
In a recursive field the arguments of the induction hypothesis are
inserted above the preceding fields, under the field's own binders.
Restoration commutes with both insertions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open Lean4Lean

open Expr InductDecl

abbrev RecursiveField := Nat × List Expr × Nat × List Expr

def restoreRecursive (p : Expansion) : RecursiveField → RecursiveField
  | (i,xs,j,indices) =>
    (i,restoreTel p i xs,j,indices.map (restoreExpr p (i+xs.length)))

variable (p : Expansion)

theorem recursive_fields (j : Nat) (c : Constructor) :
    recFields (restoreCtor p j c).fields = (recFields c.fields).map (restoreRecursive p) := by
  simp only [restoreCtor,recFields,paired_mapIdx,List.filterMap_map,List.map_filterMap]
  congr 1
  funext pair
  obtain ⟨f,i⟩ := pair
  simp only [Function.comp_def,restoreField]
  cases f.kind <;> rfl

theorem restore_last (k i : Nat) (xs : List Expr) (a : Expr) :
    restoreExpr p k (.app (appN (.bvar i) xs) a) =
      .app (appN (.bvar i) (xs.map (restoreExpr p k))) (restoreExpr p k a) := by
  simpa only [appN_append,List.map_append,List.map_singleton,appN_cons,appN_nil]
    using restore_bvar p k i (xs ++ [a])

theorem insert_fields (m : Nat) (xs : List Expr) :
    restoreTel p m (liftTel m 0 xs) = liftTel m 0 (restoreTel p 0 xs) := by
  simpa only [Nat.zero_add] using restoreTel_lift p 0 m 0 (Nat.zero_le _) xs

theorem insert_independent (m : Nat) (xs : List Expr) :
    restoreTel p m (indepTel 0 xs) = indepTel 0 (xs.map (restoreExpr p m)) :=
  restore_indep p m 0 xs

namespace Layout

variable {p} (h : Layout p)
include h

theorem telescope (k : Nat) (xs : List Expr) :
    restoreTel p k (xs.map p.auxiliary.toRec) =
      (restoreTel p k xs).map (restore p).toRec := by
  unfold InductDecl.toRec
  rw [h.levels]
  exact restoreTel_levels p k _ xs

theorem field_telescope (j k : Nat) (c : Constructor) :
    restoreTel p k (liftTel k 0 (c.fields.map fun f => p.auxiliary.toRec f.type)) =
      liftTel k 0 ((restoreCtor p j c).fields.map fun f => (restore p).toRec f.type) := by
  rw [insert_fields]
  have same := h.telescope 0 (c.fields.map Field.type)
  rw [← fieldTypes p j] at same
  simpa only [List.map_map,Function.comp_def] using congrArg (liftTel k 0) same

theorem motive {j : Nat} (inside : j < p.auxiliary.ntypes) :
    restoreExpr p 0 (p.auxiliary.motiveType j) = (restore p).motiveType j := by
  have sort (k : Nat) : restoreExpr p k p.auxiliary.elimSort = (restore p).elimSort := by
    rw [h.elimSort]
    unfold InductDecl.elimSort
    split <;> rfl
  simp only [InductDecl.motiveType,indices,restore_forallTel,h.telescope,restore_forall,
    List.length_map,length_restoreTel,Nat.zero_add,h.toRec,h.typeApp inside,restore_bvars,sort]

theorem motives :
    restoreTel p 0 p.auxiliary.motives = (restore p).motives := by
  rw [InductDecl.motives,InductDecl.motives,insert_independent,ntypes,List.map_map]
  apply congrArg (indepTel 0)
  exact List.map_congr_left fun j hj => h.motive (List.mem_range.mp hj)

theorem recursive_domains {i nf : Nat} (inside : i ≤ nf) (m : Nat) (xs : List Expr) :
    restoreTel p (m+nf) (liftTel (nf-i) 0 (liftTel m i (xs.map p.auxiliary.toRec))) =
      liftTel (nf-i) 0 (liftTel m i ((restoreTel p i xs).map (restore p).toRec)) := by
  rw [show m + nf = i + m + (nf - i) by omega,
    restoreTel_lift _ _ _ _ (Nat.zero_le _),restoreTel_lift p i m i (Nat.le_refl _),h.telescope]

theorem recursive_indices {i nf : Nat} (inside : i ≤ nf) (m nx : Nat) (v : Expr) :
    restoreExpr p (m+nf+nx) (((p.auxiliary.toRec v).liftN m (nx+i)).liftN (nf-i) nx) =
      (((restore p).toRec (restoreExpr p (i+nx) v)).liftN m (nx+i)).liftN (nf-i) nx := by
  rw [show m + nf + nx = i + nx + m + (nf - i) by omega,
    restore_lift _ _ _ _ (by omega),restore_lift _ _ _ _ (by omega),h.toRec]

theorem ihType {nf : Nat} {r : RecursiveField} (inside : r.1 ≤ nf) :
    restoreExpr p (p.auxiliary.ntypes+nf) (p.auxiliary.ihType nf r) =
      (restore p).ihType nf (restoreRecursive p r) := by
  obtain ⟨i,xs,j,is⟩ := r
  change i ≤ nf at inside
  simp only [InductDecl.ihType,restoreRecursive,ntypes,List.length_map,length_restoreTel,
    restore_forallTel,h.recursive_domains inside,length_liftTel,restore_last,restore_bvar,
    restore_bvars,List.map_map,Function.comp_def,h.recursive_indices inside]

theorem minor {j : Nat} {c : Constructor} (mem : (j,c) ∈ p.auxiliary.ctors) :
    restoreExpr p p.auxiliary.ntypes (p.auxiliary.minorType j c) =
      (restore p).minorType j (restoreCtor p j c) := by
  let nt := p.auxiliary.ntypes
  let nf := c.fields.length
  let nr := (recFields c.fields).length
  have inductionTypes :
      restoreTel p (nt+nf) (indepTel 0 ((recFields c.fields).map (p.auxiliary.ihType nf))) =
      indepTel 0 ((recFields (restoreCtor p j c).fields).map ((restore p).ihType nf)) := by
    rw [insert_independent,recursive_fields,List.map_map,List.map_map]
    apply congrArg (indepTel 0)
    apply List.map_congr_left
    intro r hr
    exact h.ihType (Nat.le_of_lt (mem_recFields hr).choose)
  have terms (e : Expr) :
      restoreExpr p (nt+nf+nr) (((p.auxiliary.toRec e).liftN nt nf).liftN nr) =
        (((restore p).toRec (restoreExpr p nf e)).liftN nt nf).liftN nr := by
    rw [restore_lift p (nt+nf) nr 0 (Nat.zero_le _),Nat.add_comm nt nf,
      restore_lift p nf nt nf (Nat.le_refl _),h.toRec]
  have depth : nt+nf+nr = nr+nf+nt := by omega
  unfold nt nf nr at *
  simp only [InductDecl.minorType,ntypes,field_count,restore_forallTel,h.field_telescope j,
    length_liftTel,List.length_map,inductionTypes,length_indepTel,restore_last,List.map_map,
    Function.comp_def,terms]
  rw [depth,h.toRec,h.ctorApp mem,restore_bvars]
  simp only [recursive_fields,List.length_map]
  simp only [restoreCtor,List.map_map,Function.comp_def]

theorem minors :
    restoreTel p p.auxiliary.ntypes p.auxiliary.minors = (restore p).minors := by
  rw [InductDecl.minors,InductDecl.minors,insert_independent,ctors,List.map_map,List.map_map]
  apply congrArg (indepTel 0)
  apply List.map_congr_left
  rintro ⟨j,c⟩ mem
  exact h.minor mem

end Layout

#print axioms Layout.motives
#print axioms Layout.ihType
#print axioms Layout.minors

end Mettapedia.Languages.Lean.Spec.Nested
