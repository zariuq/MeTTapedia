module

public import Mettapedia.GSLT.Poly.CollectionInitial
public import Mettapedia.GSLT.Poly.CollectionIndexedQuotient

/-!
# Collection constructors modulo the existing pattern congruence

Permuting a bag and removing repeated set elements are local operations.
After recursively passing to congruence classes of children, their exact
effect is equality of multisets and finite sets, respectively. In
particular, duplicates can become visible only after a change below them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Poly.CollectionInitial.Patterns

open Mettapedia.OSLF.MeTTaIL.Syntax
open CollectionIndexed CollectionIndexedEquiv CollectionLanguage

def congruence : Setoid Pattern where
  r := PatternCong
  iseqv := ⟨PatternCong.refl, PatternCong.symm, PatternCong.trans⟩

abbrev Class := Quotient congruence
def ofPattern : Pattern → Class := Quotient.mk congruence

theorem same {a b : Pattern} : ofPattern a = ofPattern b ↔ PatternCong a b :=
  ⟨Quotient.exact,@Quotient.sound _ congruence _ _⟩

theorem pointwise {xs ys : List Pattern} :
    xs.map ofPattern = ys.map ofPattern ↔ List.Forall₂ PatternCong xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys => simp only [List.map_cons, List.cons.injEq, same, ih, List.forall₂_cons]

theorem apply_iff {a b : String} {xs ys : List Pattern} :
    PatternCong (.apply a xs) (.apply b ys) ↔ a = b ∧ xs.map ofPattern = ys.map ofPattern := by
  constructor
  · intro rel
    obtain ⟨l,u,v,e,f,h⟩ := patternCong_apply_args rel (.inl ⟨a,xs,rfl⟩)
    cases e
    cases f
    exact ⟨rfl,pointwise.mpr h⟩
  · rintro ⟨rfl,e⟩
    exact apply_prefix_cong [] _ _ (pointwise.mp e)

theorem var_iff {i j : Nat} : PatternCong (.bvar i) (.bvar j) ↔ i = j :=
  ⟨fun h => Option.some.inj (patternCong_bvarIndex h),fun e => e ▸ .refl _⟩

theorem lambda_iff {binder : Option String} {x y : Pattern} :
    PatternCong (.lambda binder x) (.lambda binder y) ↔ PatternCong x y := by
  refine ⟨fun rel => ?_,PatternCong.lambdaAt⟩
  obtain ⟨_,_,_,e,f,h⟩ := patternCong_lambda_body rel (.inl ⟨_,_,rfl⟩)
  cases e
  cases f
  exact h

theorem wrapped_iff (binders : List String) {x y : Pattern} :
    PatternCong (BindingLanguage.wrapBinders binders x) (BindingLanguage.wrapBinders binders y) ↔
      PatternCong x y := by
  induction binders generalizing x y with
  | nil => rfl
  | cons _ _ ih => exact (ih (x := .lambda none x) (y := .lambda none y)).trans lambda_iff

theorem vec_iff {xs ys : List Pattern} :
    PatternCong (.collection .vec xs none) (.collection .vec ys none) ↔
      xs.map ofPattern = ys.map ofPattern := by
  refine ⟨fun rel => ?_,fun h => collection_prefix_cong [] _ _ (pointwise.mp h)⟩
  obtain ⟨_,_,e,f,h⟩ := patternCong_vec_elements rel (.inl ⟨_,rfl⟩)
  cases e
  cases f
  exact pointwise.mpr h

noncomputable section

def showClass (a : Class) : Pattern := a.out

@[simp] theorem showClass_eq (a : Class) : ofPattern (showClass a) = a := Quotient.out_eq _

@[simp] theorem showList (xs : List Class) : (xs.map showClass).map ofPattern = xs := by
  induction xs <;> simp_all

theorem chooseChildren (kind : CollType) (xs : List Pattern) :
    PatternCong (.collection kind xs none)
      (.collection kind ((xs.map ofPattern).map showClass) none) :=
  collection_prefix_cong [] _ _ (pointwise.mp (showList _).symm)

theorem bag_iff {xs ys : List Pattern} :
    PatternCong (.collection .hashBag xs none) (.collection .hashBag ys none) ↔
      (xs.map ofPattern : Multiset Class) = (ys.map ofPattern : Multiset Class) := by
  rw [Multiset.coe_eq_coe]
  constructor
  · intro rel
    obtain ⟨_,_,e,f,h⟩ := patternCong_bag_elements rel (.inl ⟨_,rfl⟩)
    cases e
    cases f
    obtain ⟨aligned,perm,point⟩ := bagElementRel_align h
    rw [pointwise.mpr point]
    exact (perm.map ofPattern).symm
  · intro perm
    exact .trans (chooseChildren _ xs)
      (.trans (.bagPerm (perm.map showClass)) (.symm (chooseChildren _ ys)))

private theorem absorb {x : Pattern} {ys : List Pattern} (h : x ∈ ys) :
    PatternCong (.collection .hashSet (x :: ys) none) (.collection .hashSet ys none) := by
  obtain ⟨left,right,rfl⟩ := List.append_of_mem h
  exact .trans (.setPerm List.perm_middle.symm) .setDup

private theorem absorbAll {xs ys : List Pattern} (h : ∀ x ∈ xs, x ∈ ys) :
    PatternCong (.collection .hashSet (xs ++ ys) none) (.collection .hashSet ys none) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih =>
    rw [List.cons_append]
    exact .trans (absorb (List.mem_append_right _ (h x List.mem_cons_self)))
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem sameMembers {xs ys : List Pattern} (h : ∀ x, x ∈ xs ↔ x ∈ ys) :
    PatternCong (.collection .hashSet xs none) (.collection .hashSet ys none) :=
  .trans (.symm (absorbAll (xs := ys) fun x => (h x).mpr))
    (.trans (.setPerm List.perm_append_comm) (absorbAll fun x => (h x).mp))

theorem set_iff [DecidableEq Class] {xs ys : List Pattern} :
    PatternCong (.collection .hashSet xs none) (.collection .hashSet ys none) ↔
      (xs.map ofPattern).toFinset = (ys.map ofPattern).toFinset := by
  constructor
  · intro rel
    obtain ⟨_,_,e,f,h⟩ := patternCong_set_elements rel (.inl ⟨_,rfl⟩)
    cases e
    cases f
    obtain ⟨left,right⟩ := setElementRel_both h
    ext c
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨q,hq,pq⟩ := left p hp
      exact ⟨q,hq,(same.mpr pq).symm⟩
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨p,hp,pq⟩ := right q hq
      exact ⟨p,hp,same.mpr pq⟩
  · intro h
    refine .trans (chooseChildren _ xs) (.trans (sameMembers ?_) (.symm (chooseChildren _ ys)))
    intro p
    have mem : ∀ z, z ∈ xs.map ofPattern ↔ z ∈ ys.map ofPattern := by
      intro z
      rw [← List.mem_toFinset,← List.mem_toFinset (l := ys.map ofPattern),h]
    simp only [List.mem_map (f := showClass),mem]

variable (M : Type → Type) [q : QPF.{0,0,0} M] (e : q.P = listPolynomial) (kind : CollType)

/-- A test on a single collection of arbitrary patterns. -/
def Represents : Prop :=
  ∀ xs ys : List Pattern,
    PatternCong (.collection kind xs none) (.collection kind ys none) ↔
      collect M e (xs.map ofPattern) = collect M e (ys.map ofPattern)

theorem bags : Represents Multiset rfl .hashBag := by
  intro xs ys
  rw [bag_read,bag_read]
  exact bag_iff

theorem sets : Represents Finset rfl .hashSet := by
  classical
  intro xs ys
  rw [set_read,set_read]
  exact @set_iff (Classical.typeDecidableEq _) xs ys

def print (x : M Class) : Pattern :=
  .collection kind ((collect_onto M e x).choose.map showClass) none

theorem print_eq (rep : Represents M e kind) (xs : List Pattern) :
    ofPattern (print M e kind (collect M e (xs.map ofPattern))) =
      ofPattern (.collection kind xs none) := by
  rw [print,same,rep,showList]
  exact (collect_onto M e _).choose_spec

theorem print_injective (rep : Represents M e kind) :
    Function.Injective (ofPattern ∘ print M e kind) := by
  intro x y h
  simp only [Function.comp_apply,print,same] at h
  rw [rep,showList,showList] at h
  rwa [(collect_onto M e x).choose_spec,(collect_onto M e y).choose_spec] at h

end
end Mettapedia.GSLT.Poly.CollectionInitial.Patterns
