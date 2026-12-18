module

public import Mettapedia.Languages.Lean.Spec.NestedRecovery
public import Mettapedia.Languages.Lean.Spec.NestedSoundness

/-!
# The public signature recovers the submitted declaration

Both the type formers and their constructors are recovered, with all
levels, binders and indices and in source order. The proof uses the
left inverse of the actual expansion traversal, including under local
binders. No comparison of output and input is added to the checker.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open Lean4Lean Expr

variable {E : Env} {eqs : Equation → Prop} {ext : Bool} {pg : ProjGuardPolicy}
  {fuel : Nat} {src : InductDecl} {p : Expansion}

theorem constructor_type {d : InductDecl} {j : Nat} {t : InductiveType}
    (atRow : d.types[j]? = some t) (c : Constructor) :
    d.ctorType j c = forallTel c.params (ctorBody d t.name c) := by
  rw [InductDecl.ctorType,forallTel_append,ctorBody,InductDecl.typeName,atRow]
  rfl

private theorem prefix_rows {α : Type} (xs : List α) (n i : Nat) :
    (xs.zipIdx i).filter (·.2 < n) = (xs.take (n-i)).zipIdx i := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    rw [List.zipIdx_cons,List.filter_cons,ih]
    by_cases small : i < n
    · rw [show n-i = n-(i+1)+1 by omega,List.take_succ_cons,List.zipIdx_cons]
      simp [small]
    · simp [small,show n-i = 0 by omega,show n-(i+1) = 0 by omega]

/-- Constructors of the first `n` type formers, in block order. -/
private theorem prefix_ctors (d : InductDecl) (n : Nat) :
    d.ctors.filter (·.1 < n) =
      (d.types.take n).zipIdx.flatMap fun t => t.1.ctors.map (t.2, ·) := by
  rw [InductDecl.ctors,List.filter_flatMap,← Nat.sub_zero n,
    ← prefix_rows d.types n 0,Nat.sub_zero]
  generalize d.types.zipIdx = rows
  induction rows with
  | nil => rfl
  | cons t ts ih =>
    rw [List.filter_cons,List.flatMap_cons,ih,List.filter_map]
    by_cases earlier : t.2 < n <;> simp [earlier,Function.comp_def]
    rw [List.filter_eq_self.mpr (fun _ _ => rfl)]

/-- Reading constructor constants row by row also permits a uniform
operation on the complete constructor types. -/
private theorem row_signatures (d : InductDecl) (n : Nat) (f : Expr → Expr) :
    ((d.ctors.filter (·.1 < n)).map fun dc =>
      (dc.2.name,d.uvars,f (d.ctorType dc.1 dc.2))) =
    (d.types.take n).flatMap fun t => t.ctors.map fun c =>
      (c.name,d.uvars,f (forallTel c.params (ctorBody d t.name c))) := by
  rw [prefix_ctors,List.map_flatMap,List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  conv => rhs; rw [← List.zipIdx_map_fst 0 (d.types.take n),List.map_map]
  apply List.map_congr_left
  rintro ⟨t,i⟩ atRow
  have pos := List.mk_mem_zipIdx_iff_getElem?.mp atRow
  rw [List.getElem?_take] at pos
  split at pos
  · simp [Function.comp_def,constructor_type (d := d) pos]
  · contradiction

private theorem restored_signatures (layout : Layout p) {J JT : Block.Judgment} {old}
    (wf : Block.WF J old JT p.auxiliary) :
    (restore p).ctorConstants =
    (p.auxiliary.types.take p.originals).flatMap fun t => t.ctors.map fun c =>
      (c.name,p.auxiliary.uvars,restoreForall p (forallTel c.params (ctorBody p.auxiliary t.name c))) := by
  rw [← row_signatures,InductDecl.ctorConstants,ctors,originals,List.filter_map,List.map_map]
  apply List.map_congr_left
  rintro ⟨j,c⟩ mem
  obtain ⟨used,early⟩ := List.mem_filter.mp mem
  have first : j < p.originals := of_decide_eq_true early
  simp only [Function.comp_apply,layout.ctorType wf used first,uvars]
  simp [restoreCtor,Expansion.constructorName,Expansion.copyAt,first]

namespace Checked

variable (h : Checked ext pg E eqs fuel src p)
include h

theorem typeConstants : (restore p).typeConstants = src.typeConstants := by
  have shape := h.shape
  have old := congrArg (List.map fun t => (t.1,src.uvars,t.2.1)) shape.declared
  simp only [List.map_map,Function.comp_def,signature] at old
  rw [InductDecl.typeConstants,InductDecl.typeConstants,originals,
    show p.originals = src.ntypes from shape.originals,shape.source.1,
    uvars,shape.uvars]
  simp only [InductDecl.ntypes,List.take_length] at old ⊢
  rw [← old,List.map_take,List.map_take]
  congr 1
  apply List.ext_getElem?
  intro i
  simp [type_at,restoreType,Function.comp_def]

/-- The inferred field annotations play no role in the source signature.
All original domains and return indices are recovered exactly. -/
theorem ctorConstants : (restore p).ctorConstants = src.ctorConstants := by
  obtain ⟨_, _, hg⟩ := h.generated
  obtain ⟨rs,ds,tr⟩ := expand_trace hg
  rw [restored_signatures h.layout h.mutualWF,tr.originals]
  have source := row_signatures src src.norig id
  change src.ctorConstants = _ at source
  rw [source,tr.source.1,InductDecl.ntypes,List.take_length,List.flatMap_def,List.flatMap_def]
  symm
  apply congrArg List.flatten
  apply aligned_maps tr.split.1.and_mem
  intro t t' link
  obtain ⟨written,declared,_⟩ := link
  obtain ⟨j,atRow⟩ := List.mem_iff_getElem?.mp declared
  apply aligned_maps (List.forall₂_map_left_iff.mp written.constructors).and_mem
  intro c c' pair
  obtain ⟨w,member,_⟩ := pair
  have input := tr.source.2.2.2 (j,c) (InductDecl.mem_ctors.mpr ⟨_,atRow,member⟩)
  have clean : reserved (src.ctorType j c) = false := input.2.2.1
  rw [constructor_type atRow] at clean
  have visited : walk E src (resolve rs) 0 (ctorBody src t.name c) =
      .ok (ctorBody src t.name c') := w.body
  have inverse := tr.recover h.layout (clean_forallTel.mp clean).2 visited
  have count : c'.params.length = p.auxiliary.nparams := by
    rw [show c'.params = c.params from w.params,InductDecl.nparams,tr.params]
    exact input.1
  have name : c'.name = c.name := w.name
  have params : c'.params = c.params := w.params
  have typeName : t'.name = t.name := written.name
  have body : ctorBody p.auxiliary t'.name c' = ctorBody src t.name c' := by
    rw [ctorBody,ctorBody,typeName,tr.uvars,InductDecl.nparams,InductDecl.nparams,tr.params]
  rw [name,tr.uvars,restoreForall_prefix p count,body,inverse,params]
  rfl

theorem signature :
    (restore p).typeConstants ++ (restore p).ctorConstants = src.typeConstants ++ src.ctorConstants := by
  rw [h.typeConstants,h.ctorConstants]

end Checked

#print axioms Checked.typeConstants
#print axioms Checked.ctorConstants
#print axioms Checked.signature

end Mettapedia.Languages.Lean.Spec.Nested
