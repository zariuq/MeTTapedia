module

public import Mettapedia.GSLT.Compilation.Correctness.VerifiedAssignmentsDomains

/-!
# Complete domain receipts

Each typed derivation produces a finite preorder of precisely the
required length. Its leaves need no search. A malformed receipt
can never certify a term by ignoring a trailing entry.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.VerifiedAssignments.Domains

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.WellSorted


variable {l : LanguageDef.Source} {F : FreeTypeContext}

mutual
theorem complete {Γ : List TypeExpr} {x : Pattern} {t : TypeExpr} (h : HasType l F Γ x t) :
    ∃ ds, ds.length = width x ∧ read l F Γ x t ds := by
  cases h with
  | bvar atSlot => exact ⟨[],rfl,by rw [read];exact beq_iff_eq.mpr atSlot⟩
  | fvar atName => exact ⟨[],rfl,by rw [read];exact beq_iff_eq.mpr atName⟩
  | @constructor _ rule _ member notBare children =>
    obtain ⟨ds,len,ok⟩ := arguments_complete children
    refine ⟨ds,len,?_⟩
    rw [read]
    have ordinary : usesBareCollection? rule = false :=
      Bool.eq_false_iff.mpr (fun bare => notBare ((usesBareCollection?_eq_true_iff _).mp bare))
    exact List.any_eq_true.mpr ⟨rule,member,by simp [ok,ordinary]⟩
  | lambda body =>
    obtain ⟨ds,len,ok⟩ := complete body
    exact ⟨ds,len,by rw [read];exact ok⟩
  | multiLambda body =>
    obtain ⟨ds,len,ok⟩ := complete body
    exact ⟨ds,len,by rw [read];exact ok⟩
  | @subst _ body value domain _ b v =>
    obtain ⟨left,hl,bl⟩ := complete b
    obtain ⟨right,hr,vr⟩ := complete v
    exact ⟨domain :: (left ++ right),by simp [width,hl,hr],
      by simp [read,←hl,bl,vr]⟩
  | collection children =>
    obtain ⟨ds,len,ok⟩ := elements_complete children
    exact ⟨ds,len,by simp [read,ok]⟩
  | @collectionConstructor _ rule _ _ _ _ ty member shape children =>
    obtain ⟨ds,len,ok⟩ := elements_complete children
    refine ⟨ds,len,?_⟩
    simp only [read,Bool.or_eq_true,List.any_eq_true,Option.any_eq_true]
    exact .inr ⟨rule,member,ty,(bareCollectionElementType?_eq_some_iff _ _ _ _).mpr ⟨rfl,_,shape⟩,ok⟩

theorem arguments_complete {Γ : List TypeExpr} {xs : List Pattern} {ps : List TermParam}
    (h : ArgumentsHaveTypes l F Γ xs ps) :
    ∃ ds, ds.length = widths xs ∧ arguments l F Γ xs ps ds := by
  cases h with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons repr slot head tail =>
    obtain ⟨left,hl,bl⟩ := complete head
    obtain ⟨right,hr,vr⟩ := arguments_complete tail
    exact ⟨left ++ right,by simp [widths,hl,hr],by simp [arguments,slot,repr,←hl,bl,vr]⟩

theorem elements_complete {Γ : List TypeExpr} {xs : List Pattern} {t : TypeExpr}
    (h : ElementsHaveType l F Γ xs t) :
    ∃ ds, ds.length = widths xs ∧ elements l F Γ xs t ds := by
  cases h with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons head tail =>
    obtain ⟨left,hl,bl⟩ := complete head
    obtain ⟨right,hr,vr⟩ := elements_complete tail
    exact ⟨left ++ right,by simp [widths,hl,hr],by simp [elements,←hl,bl,vr]⟩
end

variable {Γ : List TypeExpr} {x : Pattern} {t : TypeExpr} {ds : List TypeExpr}

theorem checked (h : accepts l F Γ x t ds) :
    ds.length = width x ∧ HasType l F Γ x t :=
  let pair := Bool.and_eq_true_iff.mp h
  ⟨beq_iff_eq.mp pair.1,sound pair.2⟩

theorem accepts_iff : (∃ ds, accepts l F Γ x t ds) ↔ HasType l F Γ x t := by
  constructor
  · rintro ⟨_,h⟩;exact (checked h).2
  · intro a
    obtain ⟨ds,len,ok⟩ := complete a
    exact ⟨ds,Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr len,ok⟩⟩

open Substitution (noExplicitSubst allNoExplicitSubst)

mutual
theorem zero_iff (x : Pattern) : width x = 0 ↔ noExplicitSubst x := by
  cases x <;> simp [width,noExplicitSubst,zeros_iff,zero_iff]
termination_by structural x

theorem zeros_iff (xs : List Pattern) : widths xs = 0 ↔ allNoExplicitSubst xs := by
  cases xs <;> simp [widths,allNoExplicitSubst,zero_iff,zeros_iff]
termination_by structural xs
end

theorem empty_iff :
    accepts l F Γ x t [] ↔ noExplicitSubst x ∧ HasType l F Γ x t := by
  constructor
  · intro yes
    obtain ⟨len,typed⟩ := checked yes
    exact ⟨(zero_iff x).mp len.symm,typed⟩
  · rintro ⟨plain,a⟩
    obtain ⟨ds,ok⟩ := accepts_iff.mpr a
    have same := (checked ok).1.trans ((zero_iff x).mpr plain)
    rw [List.eq_nil_of_length_eq_zero same] at ok
    exact ok

#print axioms accepts_iff
#print axioms empty_iff

end Mettapedia.GSLT.Compilation.Correctness.VerifiedAssignments.Domains
