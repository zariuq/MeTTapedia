module

public import Mettapedia.Languages.Lean.Spec.NestedNaturality
public import Mettapedia.Languages.Lean.Spec.NestedScope

/-!
# Positions and names in a restored mutual block

The number of copied types determines the cut between public and
temporary declarations. All motives and all minor premises keep
their ordinal. The name lookup used in restoring an expression is
licensed by distinctness of the ordinary mutual block's own records.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open Lean4Lean

open Expr

variable (p : Expansion)

@[simp] theorem types_length : (restore p).types.length = p.auxiliary.types.length :=
  List.length_mapIdx

@[simp] theorem ntypes : (restore p).ntypes = p.auxiliary.ntypes := types_length p
@[simp] theorem nparams : (restore p).nparams = p.auxiliary.nparams := rfl
@[simp] theorem uvars : (restore p).uvars = p.auxiliary.uvars := rfl
@[simp] theorem params : (restore p).params = p.auxiliary.params := rfl

theorem type_at (j : Nat) :
    (restore p).types[j]? = p.auxiliary.types[j]?.map (restoreType p j) :=
  List.getElem?_mapIdx

@[simp] theorem typeName (j : Nat) : (restore p).typeName j = p.auxiliary.typeName j := by
  simp [InductDecl.typeName,type_at,Function.comp_def,restoreType]

theorem indices (j : Nat) :
    (restore p).indicesOf j = restoreTel p 0 (p.auxiliary.indicesOf j) := by
  unfold InductDecl.indicesOf
  rw [type_at]
  cases p.auxiliary.types[j]? <;> rfl

theorem container {j : Nat} (inside : j < p.auxiliary.ntypes) :
    (restore p).containerOf j = p.containerAt j := by
  rw [InductDecl.containerOf,type_at,List.getElem?_eq_getElem inside]
  rfl

theorem paired_mapIdx {α β : Type} (xs : List α) (f : Nat → α → β) :
    (xs.mapIdx f).zipIdx = xs.zipIdx.map (fun (x,i) => (f i x,i)) := by
  apply List.ext_getElem?; intro i
  simp only [List.getElem?_zipIdx,List.getElem?_mapIdx,List.getElem?_map,Nat.zero_add]
  cases xs[i]? <;> rfl

theorem ctors :
    (restore p).ctors = p.auxiliary.ctors.map (fun (j,c) => (j,restoreCtor p j c)) := by
  simp only [InductDecl.ctors,restore,paired_mapIdx,List.flatMap_map,List.map_flatMap,
    Function.comp_def,restoreType,List.map_map]

@[simp] theorem nminors : (restore p).nminors = p.auxiliary.nminors := by
  simp [InductDecl.nminors,ctors]

theorem originals :
    (restore p).norig = p.originals := by
  rw [InductDecl.norig,List.takeWhile_eq_take_findIdx_not,List.length_take,
    Nat.min_eq_left List.findIdx_le_length]
  by_cases inside : p.originals < (restore p).types.length
  · apply (List.findIdx_eq inside).mpr
    have copies : 0 < p.copies.length := by
      rw [types_length,Expansion.originals,InductDecl.ntypes] at inside
      omega
    constructor
    · simp [restore,restoreType,Expansion.containerAt,Expansion.copyAt,
        List.getElem?_eq_getElem copies]
    · intro j before
      simp [restore,restoreType,Expansion.containerAt,Expansion.copyAt,before]
  · have all : p.originals = (restore p).types.length := by
      simp only [types_length,Expansion.originals,InductDecl.ntypes] at inside ⊢
      omega
    rw [all]
    apply List.findIdx_eq_length_of_false
    intro t ht
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem ht
    have earlier : j < p.originals := by rw [all]; exact hj
    simp [restore,restoreType,Expansion.containerAt,Expansion.copyAt,earlier]

theorem recursor (j : Nat) : (restore p).recNameOf j = p.recursorName j := by
  simp only [InductDecl.recNameOf,originals,typeName,Expansion.recursorName]

theorem resultLevel : (restore p).resultLevel = p.auxiliary.resultLevel := by
  simp only [InductDecl.resultLevel,restore]
  cases p.auxiliary.types <;> simp [restoreType]

/-- Conditions pertaining to the original records and specialization
keys. No equality about a restored declaration is required. -/
structure Layout : Prop where
  ordinary : p.auxiliary.norig = p.auxiliary.ntypes
  positive : p.copies.length < p.auxiliary.ntypes
  nested : 0 < p.copies.length
  distinct : ((Block.blockInfos p.auxiliary false).map ConstInfo.name).Nodup
  arguments : ∀ c ∈ p.copies, c.Scoped p.auxiliary.uvars p.auxiliary.nparams

theorem image_order (ordinary : p.auxiliary.norig = p.auxiliary.ntypes) (unsafeFlag : Bool) :
    p.images.map Prod.fst = (Block.blockInfos p.auxiliary unsafeFlag).map ConstInfo.name := by
  have every : p.auxiliary.ctors.filter (·.1 < p.auxiliary.norig) = p.auxiliary.ctors := by
    apply List.filter_eq_self.mpr
    rintro ⟨j,c⟩ used
    exact decide_eq_true (ordinary.symm ▸ InductDecl.lt_ntypes_of_mem_ctors used)
  have names : p.auxiliary.types.zipIdx.map (fun pair => pair.1.name) =
      p.auxiliary.types.map (·.name) := by
    simpa only [List.map_map,Function.comp_def] using
      congrArg (List.map InductiveType.name) (List.zipIdx_map_fst 0 p.auxiliary.types)
  rw [Block.blockInfos,every]
  simp only [Expansion.images,ordinary,InductDecl.ntypes,List.take_length,
    List.map_append,List.map_map,Function.comp_def,Block.typeInfo,Block.ctorInfo,Block.recInfo,
    ConstInfo.name,names]

namespace Layout

variable {p} (h : Layout p)
include h

theorem original_positive : 0 < (restore p).norig := by
  rw [originals]
  exact Nat.sub_pos_of_lt h.positive

theorem large : (restore p).largeElim = p.auxiliary.largeElim := by
  have many : 1 < p.auxiliary.types.length := Nat.lt_of_le_of_lt h.nested h.positive
  rw [InductDecl.largeElim,InductDecl.largeElim,resultLevel]
  unfold restore
  cases eq : p.auxiliary.types with
  | nil => rfl
  | cons t ts =>
    cases ts with
    | nil => simp [eq] at many
    | cons => simp only [List.mapIdx_cons]

theorem recUvars : (restore p).recUvars = p.auxiliary.recUvars := by
  simp only [InductDecl.recUvars,h.large,uvars]

theorem levels : (restore p).blockLevels = p.auxiliary.blockLevels := by
  simp only [InductDecl.blockLevels,h.large,uvars]

theorem elimSort : (restore p).elimSort = p.auxiliary.elimSort := by
  simp only [InductDecl.elimSort,h.large]

theorem head {n : Name} {r : Expansion.Image} (found : (n,r) ∈ p.images) :
    p.image n = some r := by
  have unique := h.distinct
  rw [← image_order p h.ordinary] at unique
  unfold Expansion.image
  generalize p.images = xs at found unique ⊢
  induction xs with
  | nil => cases found
  | cons pair xs ih =>
    obtain ⟨name,item⟩ := pair
    rw [List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp found with eq | later
    · cases eq
      simp [nameEqB_iff]
    · have diff : name ≠ n := fun same =>
        unique.1 (List.mem_map.mpr ⟨_,later,same.symm⟩)
      simpa only [List.find?_cons_of_neg (p := fun pair : Name × Expansion.Image =>
        nameEqB pair.1 n) (a := (name,item)) (fun e => diff (nameEqB_iff.mp e))] using ih later unique.2

theorem type_head {j : Nat} (inside : j < p.auxiliary.ntypes) :
    p.image (p.auxiliary.typeName j) = some (p.typeImage j (p.auxiliary.typeName j)) := by
  apply h.head
  apply List.mem_append_left
  apply List.mem_append_left
  refine List.mem_map.mpr ⟨(p.auxiliary.types[j],j),
    List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem inside),?_⟩
  simp [InductDecl.typeName,List.getElem?_eq_getElem inside]

theorem ctor_head {j : Nat} {c : Constructor} (member : (j,c) ∈ p.auxiliary.ctors) :
    p.image c.name = some (p.constructorImage j c) :=
  h.head (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,member,rfl⟩)))

theorem rec_head {j : Nat} (inside : j < p.auxiliary.ntypes) :
    p.image (p.auxiliary.recNameOf j) = some ⟨p.recursorName j,none⟩ :=
  h.head (List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_range.mpr inside,rfl⟩))

end Layout

#print axioms originals
#print axioms Layout.type_head
#print axioms Layout.ctor_head
#print axioms Layout.rec_head

end Mettapedia.Languages.Lean.Spec.Nested
