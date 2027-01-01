module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingRecordSeries
import all Init.Meta.Defs
import all Init.Data.Repr

/-!
# Distinguishing discovery from comparison of a public record

Changing the binder name and kind changes the later discovery key.
The public recursors still agree. Inserting a metadata wrapper instead
leaves the number of copies and the whole computational declaration
unchanged. Nevertheless every signature and even the right side for
the empty constructor have changed.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling.Record

theorem edit_signature (r : Public Term) (submitted : Term) :
    check r {r with signature := submitted} ↔ r.signature.alpha = submitted.alpha := by
  simp only [check_parts,true_and,and_true]

def edit (r : Public Term) (i : Nat) (inside : i < r.rules.length) (rhs : Term) :=
  {r with rules := r.rules.set i {r.rules[i] with rhs}}

theorem edit_rhs (r : Public Term) (i : Nat) (inside : i < r.rules.length) (rhs : Term) :
    check r (edit r i inside rhs) ↔ r.rules[i].rhs.alpha = rhs.alpha := by
  let f := Clause.map Term.alpha
  have fits : i < (r.rules.map f).length := by simpa
  rw [check_parts]
  change _ ∧ _ ∧ r.rules.map f =
    (r.rules.set i {r.rules[i] with rhs}).map f ↔ _
  rw [List.map_set]
  constructor
  · rintro ⟨_,_,same⟩
    have h := congrArg (fun xs => xs[i]?) same
    rw [List.getElem?_set_self fits,List.getElem?_eq_getElem fits,List.getElem_map] at h
    exact congrArg Clause.rhs (Option.some.inj h)
  · intro yes
    have replaced : f {r.rules[i] with rhs} = (r.rules.map f)[i] := by
      rw [List.getElem_map]
      simp only [f,Clause.map,yes]
    exact ⟨rfl,rfl,by rw [replaced,List.set_getElem_self]⟩

namespace Series

local instance : DecidableEq _root_.Lean.Name := fun _ _ => decidable_of_iff _ nameEqB_iff

local instance : DecidableEq FieldKind := by
  intro x y
  cases x <;> cases y
  · exact isTrue rfl
  · exact isFalse nofun
  · exact isFalse nofun
  · exact decidable_of_iff _ (iff_of_eq (FieldKind.recursive.injEq ..)).symm

local instance : DecidableEq Field := by
  intro x y
  cases x
  cases y
  exact decidable_of_iff _ (iff_of_eq (Field.mk.injEq ..)).symm

local instance : DecidableEq Constructor := by
  intro x y
  cases x
  cases y
  exact decidable_of_iff _ (iff_of_eq (Constructor.mk.injEq ..)).symm

local instance : DecidableEq Container := by
  intro x y
  cases x
  cases y
  exact decidable_of_iff _ (iff_of_eq (Container.mk.injEq ..)).symm

local instance : DecidableEq InductiveType := by
  intro x y
  cases x
  cases y
  exact decidable_of_iff _ (iff_of_eq (InductiveType.mk.injEq ..)).symm

local instance : DecidableEq InductDecl := by
  intro x y
  cases x
  cases y
  exact decidable_of_iff _ (iff_of_eq (InductDecl.mk.injEq ..)).symm

def saved : Container :=
  ⟨`Series,[.zero],[.forallE (.const `Token []) (.const `Nested [])]⟩

theorem copy (v : Revision) : (model v .plain).block.containerOf 1 = some saved := by
  cases v <;> decide +kernel

theorem same_block (v : Revision) (f : Form) :
    (model v .plain).block = (model v f).block := by
  cases v <;> cases f <;> decide +kernel

theorem same_policy (v : Revision) (f : Form) :
    (model v .plain).policy = (model v f).policy := by
  change policy v (model v .plain).block = policy v (model v f).block
  rw [same_block v f]

/-- All the corresponding kernel records and equations agree after
erasure. The selectors still use their respective release policies. -/
theorem equal_computation (v : Revision) (f : Form) (risk : Bool) :
    ((model v .plain).records risk).map Public.erase =
        ((model v f).records risk).map Public.erase ∧
    ((model v .plain).equations risk).map Law.erase =
        ((model v f).equations risk).map Law.erase := by
  have left := (admitted v .plain).2
  have right := (admitted v f).2
  rw [left.records,right.records,left.equations,right.equations,same_block v f,same_policy v f]
  exact ⟨rfl,rfl⟩

theorem changed_discovery :
    (model .v436 .plain).stored 1 = (model .v436 .binder).stored 1 ∧
    (model .v438 .plain).stored 1 ≠ (model .v438 .binder).stored 1 := by
  decide +kernel

theorem marked (v : Revision) :
    ((model v .plain).stored 1).map Term.alpha ≠
      ((model v .metadata).stored 1).map Term.alpha := by
  cases v <;> decide +kernel

theorem stale (v : Revision) :
    (∀ risk j, check ((model v .plain).publicAt risk j)
      ((model v .metadata).publicAt risk j) = false) ∧
    (∀ m i c, ((model v .plain).rhs m i c).alpha ≠
      ((model v .metadata).rhs m i c).alpha) :=
  Plan.changed_argument (admitted v .plain).2 (admitted v .metadata).2
    (same_block v .metadata) (copy v) (marked v)

private theorem normalize_sites (arg : Term) :
    (sites arg).compareAs .v436 = sites arg.alpha := by
  simp only [sites,Sites.compareAs,Sites.mk.injEq]
  refine ⟨rfl,rfl,?_,rfl,?_,rfl⟩
  · funext j c
    split <;> first | rfl | split <;> rfl
  · funext j c i
    split <;> rfl

theorem rows (v : Revision) (f : Form) :
    (exampleAt v f).1.originals = 1 ∧ (exampleAt v f).2.1.book.entries.length = 1 := by
  cases v <;> cases f <;> decide +kernel

theorem row_change (v : Revision) (j : Nat) :
    ((model v .plain).stored j).map Term.alpha =
      ((model v .binder).stored j).map Term.alpha := by
  by_cases hit : j = 1
  · subst j
    cases v <;> decide +kernel
  · have other (f : Form) : (model v f).stored j = [] := by
      change (exampleAt v f).2.1.book.arguments (exampleAt v f).1.originals j = []
      rw [Book.arguments,(rows v f).1]
      split
      · rfl
      · rw [List.getElem?_eq_none (by rw [(rows v f).2]; omega)]
        rfl
    rw [other,other]

theorem changed_name (v : Revision) :
    (model v .plain).compareAs .v436 = (model v .binder).compareAs .v436 := by
  rw [Plan.compareAs,Plan.compareAs,Plan.mk.injEq]
  refine ⟨same_block v _,same_policy v _,funext (row_change v),?_⟩
  change (sites (exampleAt v .plain).2.2).compareAs .v436 =
    (sites (exampleAt v .binder).2.2).compareAs .v436
  rw [normalize_sites,normalize_sites]
  apply congrArg sites
  cases v <;> decide +kernel

theorem alpha_equivalent (v : Revision) (risk : Bool) :
    readback ((model v .plain).records risk) ((model v .binder).records risk) = true ∧
    ((model v .plain).equations risk).map (Law.map Term.alpha) =
      ((model v .binder).equations risk).map (Law.map Term.alpha) := by
  simp only [readback,decide_eq_true_eq,Term.alpha,Plan.compare_records,Plan.compare_equations,
    changed_name,and_self]

end Series
end Mettapedia.Languages.Lean.Spec.Nested.Spelling.Record
