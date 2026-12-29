module

public import Mettapedia.Languages.Lean.Spec.NestedInput
public import Mettapedia.Languages.Lean.Spec.RecursorProducts
public import Mettapedia.Languages.Lean.Spec.Versions.PublishedNames

/-!
# Uniform container arguments and the preceding type binders

An occurrence at exactly the number of parameters is the point where
the source uniformity check stops descending. Precisely then the
whole application can be replaced by a single bound type variable.
The correspondence holds at every depth in a parameter expression.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision
namespace ContainerParameters

open _root_.Lean (Name)
open Lean4Lean (VLevel)
open Expr (bvarsFrom unApp appN liftN)
open Nested (uniform prefixCheck)
open PublishedNames (names)

variable {d : InductDecl} {n : Name} {e : Expr} {i j k : Nat}

def later (d : InductDecl) : List Name :=
  (PublishedNames.publicSlots d).map (fun s => s.ctor.name) ++
  (List.range d.ntypes).map d.recNameOf

theorem names_eq (d : InductDecl) :
    PublishedNames.names d = d.typeNames ++ later d := by
  simp only [PublishedNames.names,PublishedNames.entries,List.map_append,List.map_map,
    Function.comp_def,PublishedNames.family_names,List.append_assoc]
  rfl

theorem contains :
    d.typeNames.any (nameEqB · n) = true ↔ ∃ j, j < d.norig ∧ d.typeName j = n := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨key,member,same⟩
    obtain rfl := nameEqB_iff.mp same
    obtain ⟨ty,seen,rfl⟩ := List.mem_map.mp member
    obtain ⟨j,atTy⟩ := List.mem_iff_getElem?.mp seen
    have bound := (List.getElem?_eq_some_iff.mp atTy).1
    have small : j < d.norig := Nat.lt_of_lt_of_le bound (List.length_take_le _ _)
    rw [List.getElem?_take,ite_eq_left small] at atTy
    exact ⟨j,small,by simp [InductDecl.typeName,atTy]⟩
  · rintro ⟨j,early,rfl⟩
    have bound : j < d.types.length := Nat.lt_of_lt_of_le early d.norig_le_ntypes
    have read := List.getElem?_eq_getElem bound
    have member : d.types[j] ∈ d.types.take d.norig := List.mem_of_getElem? (i := j)
      (by rw [List.getElem?_take,ite_eq_left early,read])
    exact ⟨_,List.mem_map_of_mem member,
      nameEqB_iff.mpr (by simp [InductDecl.typeName,read])⟩

theorem applied (ordinary : j < d.norig) (k : Nat) :
    (d.typeApp j 0 []).liftN k =
      appN (.const (d.typeName j) (VLevel.params d.uvars)) (bvarsFrom k d.nparams) := by
  rw [InductDecl.typeApp,d.containerOf_of_lt_norig ordinary]
  simp only [List.append_nil,Expr.liftN_appN,RecursorProducts.shifted]
  rfl

theorem exact_at : prefixCheck d (d.nparams + k) e = some true ↔
    ∃ j, j < d.norig ∧ e = (d.typeApp j 0 []).liftN k := by
  constructor
  · intro test
    have rebuild := Nested.appN_unApp e
    unfold prefixCheck at test
    generalize e.unApp = p at test rebuild
    obtain ⟨h,args⟩ := p
    cases h <;> try contradiction
    case const n us =>
      simp only [Nat.le_add_right,true_and,Nat.add_sub_cancel_left] at test
      split at test
      · rename_i yes
        obtain ⟨j,early,name⟩ := contains.mp (Bool.and_eq_true_iff.mp yes).1
        obtain ⟨rfl,rfl⟩ := of_decide_eq_true (Option.some.inj test)
        exact ⟨j,early,by rw [applied early,name]; exact rebuild.symm⟩
      · contradiction
  · rintro ⟨j,early,rfl⟩
    have hit := (contains (d := d) (n := d.typeName j)).mpr ⟨j,early,rfl⟩
    rw [applied early]
    simp [prefixCheck,Expr.unApp_appN,unApp,hit]

/-- At the time of the declaration only the public type formers
can be used from this block. -/
def Allowed (d : InductDecl) (k : Nat) (e : Expr) :=
  uniform d (d.nparams + k) e = true ∧ e.mentions (later d) = false

def Available (d : InductDecl) :=
  ∀ j C, d.containerOf j = some C → ∀ e ∈ C.args, Allowed d 0 e

theorem ordinary (plain : d.norig = d.ntypes) : Available d := by
  intro j C origin
  obtain ⟨t,here,_⟩ := Option.bind_eq_some_iff.mp origin
  have early : j < d.norig := by rw [plain]; exact (List.getElem?_eq_some_iff.mp here).1
  rw [d.containerOf_of_lt_norig early] at origin
  contradiction


theorem name {us : List VLevel} (ok : Allowed d k (.const n us)) :
    (∃ j, j < d.norig ∧ Expr.const n us = (d.typeApp j 0 []).liftN k) ∨
    (Expr.const n us).mentions (PublishedNames.names d) = false := by
  obtain ⟨uniformName,hidden⟩ := ok
  rw [uniform] at uniformName
  cases checked : prefixCheck d (d.nparams + k) (.const n us) with
  | none =>
    right
    have old : d.typeNames.any (nameEqB · n) = false := by
      simpa [prefixCheck,unApp] using checked
    rw [names_eq,Expr.mentions,List.any_append,old]
    exact hidden
  | some yes =>
    rw [checked,Option.getD_some] at uniformName
    subst yes
    exact .inl (exact_at.mp checked)

theorem application {f a : Expr} (ok : Allowed d k (.app f a)) :
    (∃ j, j < d.norig ∧ f.app a = (d.typeApp j 0 []).liftN k) ∨
    Allowed d k f ∧ Allowed d k a := by
  obtain ⟨uniformApp,hidden⟩ := ok
  rw [uniform] at uniformApp
  cases checked : prefixCheck d (d.nparams + k) (.app f a) with
  | none =>
    rw [checked,Option.getD_none,Bool.and_eq_true_iff] at uniformApp
    rw [Expr.mentions,Bool.or_eq_false_iff] at hidden
    exact .inr ⟨⟨uniformApp.1,hidden.1⟩,uniformApp.2,hidden.2⟩
  | some yes =>
    rw [checked,Option.getD_some] at uniformApp
    subst yes
    exact .inl (exact_at.mp checked)

open CanonicalRecursion (display)

theorem later_display (d : InductDecl) : later (display d) = later d := by
  rw [later,PublishedNames.displayed_slots,CanonicalRecursion.ntypes,
    CanonicalRecursion.recursor,List.map_map]
  rfl

theorem same_check {a b : InductDecl}
    (names : a.typeNames = b.typeNames) (vars : a.uvars = b.uvars)
    (size : a.nparams = b.nparams) (k : Nat) (e : Expr) :
    prefixCheck a k e = prefixCheck b k e := by
  simp only [prefixCheck,names,vars,size]

theorem same_uniform {a b : InductDecl}
    (names : a.typeNames = b.typeNames) (vars : a.uvars = b.uvars)
    (size : a.nparams = b.nparams) (e : Expr) (k : Nat) :
    uniform a k e = uniform b k e := by
  induction e generalizing k <;> simp only [uniform,same_check names vars size, *]

theorem displayed (ok : Available d) : Available (display d) := by
  have same : (display d).typeNames = d.typeNames := by
    rw [InductDecl.typeNames,CanonicalRecursion.norig,display]
    simp only [← List.map_take,List.map_map]
    rfl
  intro j C hit e mem
  rw [CanonicalRecursion.container] at hit
  rw [Allowed,later_display,same_uniform same rfl rfl]
  exact ok j C hit e mem

end ContainerParameters
end Mettapedia.Languages.Lean.Spec.Revision
