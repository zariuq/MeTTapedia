module

public import Mettapedia.Languages.Lean.Spec.NestedRecursors

/-!
# Restoring recursor types and computation equations

The equations are transported on both sides and at their result type.
In a recursive call the recursor name is changed at the target family
of that field. In the major premise a copied constructor receives its
container's parameters. The recursive call keeps the block parameters.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open Lean4Lean

open Expr InductDecl

def restoreEquation (p : Expansion) (e : Equation) : Equation :=
  { e with
    lhs := restoreLambda p e.lhs
    rhs := restoreLambda p e.rhs
    type := restoreForall p e.type }

/-- The binders remaining after the parameters have been opened. -/
def locals (d : InductDecl) (c : Constructor) :=
  d.motives ++ d.minors ++ liftTel (d.ntypes + d.nminors) 0 (c.fields.map fun f => d.toRec f.type)

theorem split_binders (d : InductDecl) (c : Constructor) :
    d.ruleBinders c = d.params.map d.toRec ++ locals d c := by
  simp only [ruleBinders,locals,List.append_assoc]

theorem locals_length (d : InductDecl) (c : Constructor) :
    (locals d c).length = d.ntypes + d.nminors + c.fields.length := by
  simp only [locals,List.length_append,motives_length,minors_length,length_liftTel,List.length_map]

private theorem recursive_target {J : Block.Judgment} {d : InductDecl}
    {Γ : List Expr} {fs : List Field} (checked : Block.FieldsWF J d Γ fs)
    {f : Field} (mem : f ∈ fs) {xs j is} (kind : f.kind = .recursive xs j is) :
    j < d.ntypes := by
  induction fs generalizing Γ with
  | nil => cases mem
  | cons field fs ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · have h := checked.1.2.2.2
      rw [kind] at h
      exact h.1
    · exact ih checked.2 later

namespace Layout

variable {p : Expansion} (h : Layout p)
include h

theorem recType {j : Nat} (inside : j < p.auxiliary.ntypes) :
    restoreForall p (p.auxiliary.recType j) = (restore p).recType j := by
  have count : (p.auxiliary.params.map p.auxiliary.toRec).length = p.auxiliary.nparams :=
    List.length_map _
  have order (n : Nat) : p.auxiliary.ntypes + p.auxiliary.nminors + n =
      n + p.auxiliary.nminors + p.auxiliary.ntypes := by omega
  rw [InductDecl.recType,InductDecl.recType]
  rw [restoreForall_prefix p count]
  simp only [restore_forallTel,restore_forall,h.motives,h.minors,motives_length,minors_length,
    Nat.zero_add,length_liftTel,List.length_map,ntypes,nminors,indices,length_restoreTel,
    insert_fields,h.telescope,restore_last,restore_bvars]
  rw [order,h.toRec,h.typeApp inside,restore_bvars]
  unfold InductDecl.toRec
  rw [h.levels]
  rfl

theorem recCall {j : Nat} (inside : j < p.auxiliary.ntypes) (k nf n : Nat)
    (xs : List Expr) (x : Expr) :
    restoreExpr p k (.app (appN (p.auxiliary.recHead nf n j) xs) x) =
      .app (appN ((restore p).recHead nf n j) (xs.map (restoreExpr p k))) (restoreExpr p k x) := by
  let args := bvarsFrom (n + nf + p.auxiliary.nminors + p.auxiliary.ntypes) p.auxiliary.nparams ++
    bvarsFrom (n + nf + p.auxiliary.nminors) p.auxiliary.ntypes ++ bvarsFrom (n + nf) p.auxiliary.nminors
  have same := h.recApp inside k (args ++ xs ++ [x])
  unfold args at same
  simpa only [appN_append,List.map_append,List.map_singleton,appN_cons,appN_nil,restore_bvars,
    recHead,ntypes,nminors,nparams] using same

theorem ihValue {nf : Nat} {r : RecursiveField} (inside : r.1 ≤ nf)
    (target : r.2.2.1 < p.auxiliary.ntypes) :
    restoreExpr p (p.auxiliary.ntypes+p.auxiliary.nminors+nf) (p.auxiliary.ihValue nf r) =
      (restore p).ihValue nf (restoreRecursive p r) := by
  obtain ⟨i,xs,j,is⟩ := r
  change i ≤ nf at inside
  change j < p.auxiliary.ntypes at target
  simp only [InductDecl.ihValue,restoreRecursive,ntypes,nminors,List.length_map,length_restoreTel,
    restore_lamTel,h.recursive_domains inside,length_liftTel,h.recCall target,restore_bvar,
    restore_bvars,List.map_map,Function.comp_def,h.recursive_indices inside]

theorem ruleCtor {j : Nat} {c : Constructor} (mem : (j,c) ∈ p.auxiliary.ctors) :
    restoreExpr p (p.auxiliary.ntypes+p.auxiliary.nminors+c.fields.length)
      (p.auxiliary.ruleCtorApp j c) = (restore p).ruleCtorApp j (restoreCtor p j c) := by
  have order : p.auxiliary.ntypes+p.auxiliary.nminors+c.fields.length =
      c.fields.length+p.auxiliary.nminors+p.auxiliary.ntypes := by omega
  simp only [order,ruleCtorApp,h.toRec,h.ctorApp mem,restore_bvars,ntypes,nminors,field_count]

theorem resultIndices (j : Nat) (c : Constructor) :
    (p.auxiliary.ruleRet c).map
      (restoreExpr p (p.auxiliary.ntypes+p.auxiliary.nminors+c.fields.length)) =
      (restore p).ruleRet (restoreCtor p j c) := by
  simp only [ruleRet,ntypes,nminors,field_count]
  rw [show p.auxiliary.ntypes+p.auxiliary.nminors+c.fields.length =
    c.fields.length+(p.auxiliary.ntypes+p.auxiliary.nminors) by omega]
  simp only [List.map_map,Function.comp_def,restore_lift p c.fields.length _ _ (Nat.le_refl _),
    h.toRec]
  simp only [restoreCtor,List.map_map,Function.comp_def]

theorem ruleLocals (j : Nat) (c : Constructor) :
    restoreTel p 0 (locals p.auxiliary c) = locals (restore p) (restoreCtor p j c) := by
  simp only [locals,restoreTel_append,h.motives,List.length_append,motives_length,minors_length,
    Nat.zero_add,h.minors,h.field_telescope j,ntypes,nminors]

variable {J JT : Block.Judgment} {old}
  (checked : Block.WF J old JT p.auxiliary)
include checked

theorem hypotheses {j : Nat} {c : Constructor} (mem : (j,c) ∈ p.auxiliary.ctors) :
    ((recFields c.fields).map (p.auxiliary.ihValue c.fields.length)).map
      (restoreExpr p (p.auxiliary.ntypes+p.auxiliary.nminors+c.fields.length)) =
      (recFields (restoreCtor p j c).fields).map ((restore p).ihValue c.fields.length) := by
  rw [recursive_fields,List.map_map,List.map_map]
  apply List.map_congr_left
  intro r hr
  obtain ⟨pos,kind⟩ := mem_recFields hr
  exact h.ihValue (Nat.le_of_lt pos)
    (recursive_target (checked.2.2.2.2 (j,c) mem).1 (List.getElem_mem pos) kind)

/-- The constructor index is local to the type former. The minor
ordinal is global to the entire expanded block. -/
theorem iota {j : Nat} {c : Constructor} (mem : (j,c) ∈ p.auxiliary.ctors) (m : Nat) :
    restoreEquation p (p.auxiliary.iotaRule m j c) =
      (restore p).iotaRule m j (restoreCtor p j c) := by
  have count : (p.auxiliary.params.map p.auxiliary.toRec).length = p.auxiliary.nparams :=
    List.length_map _
  have inside := lt_ntypes_of_mem_ctors mem
  have us : p.auxiliary.params.map p.auxiliary.toRec =
      (restore p).params.map (restore p).toRec := by
    unfold InductDecl.toRec
    rw [h.levels]; rfl
  simp only [restoreEquation,iotaRule,split_binders,lamTel_append,forallTel_append,
    restoreLambda_prefix p count,restoreForall_prefix p count,restore_lamTel,restore_forallTel,
    h.ruleLocals j,locals_length,Nat.zero_add,h.recCall inside,restore_bvar,restore_bvars,
    restore_last,List.map_append,h.hypotheses checked mem,h.resultIndices j,h.ruleCtor mem,
    field_count,ntypes,nminors,h.recUvars]
  rw [us]

theorem iotaRules :
    p.auxiliary.iotaRules.map (restoreEquation p) = (restore p).iotaRules := by
  rw [InductDecl.iotaRules,InductDecl.iotaRules,ctors,List.mapIdx_eq_zipIdx_map,
    List.mapIdx_eq_zipIdx_map,List.zipIdx_map,List.map_map,List.map_map]
  apply List.map_congr_left
  rintro ⟨⟨j,c⟩,m⟩ used
  exact h.iota checked (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp used)) m

end Layout

#print axioms Layout.recType
#print axioms Layout.iota
#print axioms Layout.iotaRules

end Mettapedia.Languages.Lean.Spec.Nested
