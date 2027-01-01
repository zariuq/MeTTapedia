module

public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedInventory

/-! # The entire refusal inventory of the addressed clause generator

Compilation can return after its first error. This source inspection visits
every ordinal and every proposed sort in the same order. It retains a
failure at one sort even if another instance of the same row succeeds.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
open Mettapedia.OSLF.MeTTaIL.Syntax
open Uniform.WellFormedCheck (ruleSorts)

inductive AdmissionIssue where
  | noSort (ordinal : Nat)
  | refused (ordinal : Nat) (sort : TypeExpr) (reason : Refusal)
  deriving BEq, Repr

variable {l : LanguageDef.Source} {R : Fin l.rewrites.length → TypeExpr → Type}
  (reader : (j : Fin l.rewrites.length) → (t : TypeExpr) → Except Refusal (R j t))

def reason (j : Fin l.rewrites.length) (t : TypeExpr) : Option AdmissionIssue :=
  match reader j t with
  | .error why => some (.refused j.val t why)
  | .ok _ => none

def inspectSorts (j : Fin l.rewrites.length) : List AdmissionIssue :=
  let sorts := ruleSorts l (l.rewrites.get j)
  if sorts = [] then [.noSort j.val] else sorts.filterMap (reason reader j)

def inspectRows : List AdmissionIssue :=
  (List.finRange l.rewrites.length).flatMap (inspectSorts reader)

theorem inspectSorts_iff (j : Fin l.rewrites.length) (item : AdmissionIssue) :
    item ∈ inspectSorts reader j ↔
      (ruleSorts l (l.rewrites.get j) = [] ∧ item = .noSort j.val) ∨
      ∃ t ∈ ruleSorts l (l.rewrites.get j), ∃ why, reader j t = .error why ∧ item = .refused j.val t why := by
  by_cases empty : ruleSorts l (l.rewrites.get j) = []
  · rw [inspectSorts,ite_eq_left empty,empty]
    simp
  · rw [inspectSorts,ite_eq_right empty,List.mem_filterMap]
    simp only [empty,false_and,false_or]
    constructor
    · rintro ⟨t,member,found⟩
      cases h : reader j t with
      | error why => exact ⟨t,member,why,h,(Option.some.inj (by simpa only [reason,h] using found)).symm⟩
      | ok q => simp [reason,h] at found
    · rintro ⟨t,member,why,failed,rfl⟩; exact ⟨t,member,by simp [reason,failed]⟩

theorem inspectRows_empty : inspectRows reader = [] ↔
    ∀ j, ruleSorts l (l.rewrites.get j) ≠ [] ∧
      ∀ t ∈ ruleSorts l (l.rewrites.get j), ∃ x, reader j t = .ok x := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro empty j
    have clean (item : AdmissionIssue) (used : item ∈ inspectSorts reader j) : False :=
      empty item (List.mem_flatMap.mpr ⟨j,List.mem_finRange j,used⟩)
    constructor
    · exact fun none_ => clean _ ((inspectSorts_iff reader j _).mpr (Or.inl ⟨none_,rfl⟩))
    · intro t member
      cases h : reader j t with
      | ok q => exact ⟨q,rfl⟩
      | error why => exact (clean _ ((inspectSorts_iff reader j _).mpr (Or.inr ⟨t,member,why,h,rfl⟩))).elim
  · intro ready item mem
    obtain ⟨j,_,local_⟩ := List.mem_flatMap.mp mem
    obtain ⟨sorts,each⟩ := ready j
    rcases (inspectSorts_iff reader j item).mp local_ with ⟨no,_⟩ | ⟨t,inside,why,failed,_⟩
    · exact sorts no
    · obtain ⟨_,ok⟩ := each t inside
      cases failed.symm.trans ok

def issuesAt (l : LanguageDef.Source) := inspectSorts (prepare l)
def admissionIssues (l : LanguageDef.Source) := inspectRows (prepare l)

theorem issues_at_iff (l : LanguageDef.Source) (j : Fin l.rewrites.length) (item : AdmissionIssue) :
    item ∈ issuesAt l j ↔
      (ruleSorts l (l.rewrites.get j) = [] ∧ item = .noSort j.val) ∨
      ∃ t ∈ ruleSorts l (l.rewrites.get j), ∃ why, prepare l j t = .error why ∧ item = .refused j.val t why :=
  inspectSorts_iff (prepare l) j item

theorem issues_empty_iff (l : LanguageDef.Source) : admissionIssues l = [] ↔ Covered l := by
  simp only [admissionIssues,inspectRows_empty,prepared_iff,Covered]

theorem issues_detect_refusal (l : LanguageDef.Source) : admissionIssues l ≠ [] ↔ ∃ e,buildRows l = .error e := by
  rw [ne_eq,issues_empty_iff,←buildRows_iff]
  cases buildRows l <;> simp

#print axioms issues_detect_refusal
end Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
