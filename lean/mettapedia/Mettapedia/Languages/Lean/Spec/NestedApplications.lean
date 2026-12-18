module

public import Mettapedia.Languages.Lean.Spec.NestedLayout
public import Mettapedia.Languages.Lean.Spec.AdmissionIota

/-!
# Restoration on applications and constructor telescopes

A copied head is applied to the current block's parameter variables.
Restoration replaces exactly these variables by the saved argument
prefix and leaves the remaining positions in order. The parameter
counts of the two blocks need not coincide.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open Lean4Lean

open Expr

variable (p : Expansion)

@[simp] theorem field_count (j : Nat) (c : Constructor) :
    (restoreCtor p j c).fields.length = c.fields.length := List.length_mapIdx

theorem restoreTel_map {α : Type} (f : α → Expr) (k : Nat) (xs : List α) :
    restoreTel p k (xs.map f) = xs.mapIdx (fun i a => restoreExpr p (k+i) (f a)) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,restoreTel,List.mapIdx_cons,ih,Nat.add_zero,
      Nat.add_assoc,Nat.add_comm 1]

theorem fields {α : Type} (read : α → Expr) (change : Nat → α → α)
    (action : ∀ i a, read (change i a) = restoreExpr p i (read a)) (xs : List α) :
    (xs.mapIdx change).map read = restoreTel p 0 (xs.map read) := by
  rw [restoreTel_map]
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map,List.getElem?_mapIdx,Option.map_map,Function.comp_def,
    action,Nat.zero_add]

theorem domains (j : Nat) (c : Constructor) :
    (restoreCtor p j c).fields.map Field.dom = restoreTel p 0 (c.fields.map Field.dom) :=
  fields p Field.dom (restoreField p) (fun _ _ => rfl) _

theorem fieldTypes (j : Nat) (c : Constructor) :
    (restoreCtor p j c).fields.map Field.type = restoreTel p 0 (c.fields.map Field.type) :=
  fields p Field.type (restoreField p) (fun _ _ => rfl) _

theorem copy_entry {j : Nat} {C : Container} (hc : p.containerAt j = some C) :
    ∃ c ∈ p.copies, c.container = C := by
  obtain ⟨copy,found,rfl⟩ := Option.map_eq_some_iff.mp hc
  unfold Expansion.copyAt at found
  split at found
  · contradiction
  · exact ⟨copy,List.mem_of_getElem? found,rfl⟩

theorem restoreForall_prefix {xs : List Expr} (n : xs.length = p.auxiliary.nparams) (e : Expr) :
    restoreForall p (forallTel xs e) = forallTel xs (restoreExpr p 0 e) := by
  rw [restoreForall,← n,peelForall_forallTel]

theorem restoreLambda_prefix {xs : List Expr} (n : xs.length = p.auxiliary.nparams) (e : Expr) :
    restoreLambda p (lamTel xs e) = lamTel xs (restoreExpr p 0 e) := by
  rw [restoreLambda,← n,peelLam_lamTel]

namespace Layout

variable {p} (h : Layout p)
include h

theorem specialized {j : Nat} {C : Container} (hc : p.containerAt j = some C)
    {source target : Name} (img : p.image source = some ⟨target,some C⟩)
    (k : Nat) (xs : List Expr) :
    p.replace k source (VLevel.params p.auxiliary.uvars)
      (bvarsFrom k p.auxiliary.nparams ++ xs) =
      appN (.const target C.levels) (C.args.map (·.liftN k) ++ xs) := by
  obtain ⟨copy,mem,rfl⟩ := copy_entry p hc
  have good := h.arguments copy mem
  have levels : copy.container.levels.map (VLevel.inst (VLevel.params p.auxiliary.uvars)) =
      copy.container.levels := List.map_id''' _ fun l ht => VLevel.inst_id (good.levels l ht)
  have terms : copy.container.args.map (fun a =>
      (a.instL (VLevel.params p.auxiliary.uvars)).liftN k) = copy.container.args.map (·.liftN k) :=
    List.map_congr_left fun a ha => by rw [(good.universes a ha).instL_params]
  have enough : ¬ p.auxiliary.nparams + xs.length < p.auxiliary.nparams := by omega
  simp [Expansion.replace,img,levels,terms,enough,List.drop_left' (length_bvarsFrom k p.auxiliary.nparams)]

theorem typeApp {j : Nat} (inside : j < p.auxiliary.ntypes) (k : Nat) (xs : List Expr) :
    restoreExpr p k (p.auxiliary.typeApp j k xs) =
      (restore p).typeApp j k (xs.map (restoreExpr p k)) := by
  have old := InductDecl.containerOf_of_lt_norig (decl := p.auxiliary)
    (d := j) (by rwa [h.ordinary])
  have img := h.type_head inside
  unfold InductDecl.typeApp
  rw [old,container p inside]
  simp only [restore_const,List.map_append,restore_bvars,typeName,uvars,nparams]
  unfold Expansion.typeImage at img
  cases hc : p.containerAt j with
  | none => rw [hc] at img; rw [Expansion.replace,img]
  | some C => rw [hc] at img; exact h.specialized hc img k _

theorem ctorApp {j : Nat} {c : Constructor} (mem : (j,c) ∈ p.auxiliary.ctors)
    (k : Nat) (xs : List Expr) :
    restoreExpr p k (p.auxiliary.ctorApp j c k xs) =
      (restore p).ctorApp j (restoreCtor p j c) k (xs.map (restoreExpr p k)) := by
  have inside := InductDecl.lt_ntypes_of_mem_ctors mem
  have old := InductDecl.containerOf_of_lt_norig (decl := p.auxiliary)
    (d := j) (by rwa [h.ordinary])
  have img := h.ctor_head mem
  unfold InductDecl.ctorApp
  rw [old,container p inside]
  simp only [restore_const,List.map_append,restore_bvars,uvars,nparams]
  unfold Expansion.constructorImage at img
  cases hc : p.containerAt j with
  | none => rw [hc] at img; rw [Expansion.replace,img]; rfl
  | some C => rw [hc] at img; exact h.specialized hc img k _

theorem recApp {j : Nat} (inside : j < p.auxiliary.ntypes) (k : Nat) (xs : List Expr) :
    restoreExpr p k (appN (p.auxiliary.recConst j) xs) =
      appN ((restore p).recConst j) (xs.map (restoreExpr p k)) := by
  simp only [InductDecl.recConst,restore_const,Expansion.replace,h.rec_head inside,h.recUvars,recursor]

theorem toRec (k : Nat) (e : Expr) :
    restoreExpr p k (p.auxiliary.toRec e) = (restore p).toRec (restoreExpr p k e) := by
  rw [InductDecl.toRec,InductDecl.toRec,restore_levels,h.levels]

theorem ctorType {J JT : Block.Judgment} {old}
    (checked : Block.WF J old JT p.auxiliary)
    {j : Nat} {c : Constructor} (mem : (j,c) ∈ p.auxiliary.ctors) (publicType : j < p.originals) :
    restoreForall p (p.auxiliary.ctorType j c) =
      (restore p).ctorType j (restoreCtor p j c) := by
  have length := Iota.ctor_params_length checked h.ordinary mem
  have a := InductDecl.containerOf_of_lt_norig (decl := p.auxiliary)
    (d := j) (by rw [h.ordinary]; exact InductDecl.lt_ntypes_of_mem_ctors mem)
  have b := InductDecl.containerOf_of_lt_norig (decl := restore p)
    (d := j) (by rwa [originals])
  have same := h.typeApp (InductDecl.lt_ntypes_of_mem_ctors mem) c.fields.length c.ret
  unfold InductDecl.typeApp at same
  rw [a,b] at same
  rw [InductDecl.ctorType,InductDecl.ctorType,forallTel_append,restoreForall_prefix p length,
    restore_forallTel,List.length_map,Nat.zero_add,forallTel_append,domains,field_count,same]
  rfl

end Layout

#print axioms Layout.typeApp
#print axioms Layout.ctorApp
#print axioms Layout.ctorType

end Mettapedia.Languages.Lean.Spec.Nested
