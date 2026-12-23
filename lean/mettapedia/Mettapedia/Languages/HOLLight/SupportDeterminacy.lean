module

public import Mettapedia.Languages.HOLLight.TypeInstantiationSupport

/-!
# Exact outcomes on the disjoint branches

The summary permits one result of the original recursive judgments.
No other term or clash can arise there, including from the cases
that generally require another pass under a fresh binder.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.HOLLight.SubstitutionSupport

open Mettapedia.Machines.SparseOccupancy (Word)
open Mettapedia.Machines.SupportWord
open RuleModulePrimitives RuleModuleComparisonLaws RuleModuleInterning RuleModuleKernelSyntax

variable (termLane : Lane HTerm) (typeLane : Lane Str)
  {pairs env : TmPairs} {s : TyPairs} {e y : HTerm} {result : InstR}

theorem skipped_iff (clear : separated (domain termLane pairs) (term termLane e)) :
    VsubstRec pairs e y ↔ y = e := by
  refine ⟨?_,fun eq => eq.symm ▸ skipped termLane pairs e clear⟩
  intro step
  induction e generalizing pairs y with
  | Var =>
    cases step
    exact lookup_miss termLane _ _ clear
  | Const =>
    cases step
    rfl
  | Comb f a fn arg =>
    cases step with
    | comb l r =>
      rw [term] at clear
      rw [fn (flip (left (flip clear))) l,arg (flip (right (flip clear))) r]
  | Abs v b _ ih =>
    rw [term] at clear
    have allowed := filtered termLane pairs v clear
    cases step with
    | absNil | absSame => rfl
    | absNoCap reduced body diff _ | absCap reduced body diff _ _ _ =>
      rw [reduced] at allowed
      rw [ih allowed body,tmEq_refl] at diff
      contradiction

theorem inst_iff (valid : ValidBinders e)
    (types : separated (typeDomain typeLane s) (typeSupport typeLane e))
    (images : separated (changed termLane env) (term termLane e)) :
    InstRec env s e result ↔ result = .ok e := by
  refine ⟨?_,fun eq => eq.symm ▸ inst_unchanged typeLane termLane env s e valid types images⟩
  intro step
  induction e generalizing env result with
  | Var n ty =>
    have same := unchanged typeLane s ty types
    cases step with
    | varOk => rw [same]
    | varClash bad =>
      rw [same,no_capture termLane _ _ images,tmEq_refl] at bad
      contradiction
  | Const n ty =>
    cases step
    rw [unchanged typeLane s ty types]
  | Comb f x fn arg =>
    rw [typeSupport] at types
    rw [term] at images
    cases step with
    | combClashL bad =>
      cases fn valid.1 (flip (left (flip types))) (flip (left (flip images))) bad
    | combClashR _ bad =>
      cases arg valid.2 (flip (right (flip types))) (flip (right (flip images))) bad
    | combOk a b =>
      cases fn valid.1 (flip (left (flip types))) (flip (left (flip images))) a
      cases arg valid.2 (flip (right (flip types))) (flip (right (flip images))) b
      rfl
  | Abs v b _ ih =>
    cases v with
    | Const | Comb | Abs => contradiction
    | Var n ty =>
      rw [typeSupport,typeSupport] at types
      have same := unchanged typeLane s ty (flip (left (flip types)))
      have unchangedEnv : separated
          (changed termLane (.cons (.Var n ty) (.Var n (typeSubst s ty)) env))
          (term termLane b) := by
        rw [same,changed,tmEq_refl]
        exact images
      cases step with
      | absOk body =>
        cases ih valid (flip (right (flip types))) unchangedEnv body
        rw [same]
      | absClashOther bad _ | absClashRename bad _ _ _ _ _ =>
        cases ih valid (flip (right (flip types))) unchangedEnv bad

end Mettapedia.Languages.HOLLight.SubstitutionSupport
