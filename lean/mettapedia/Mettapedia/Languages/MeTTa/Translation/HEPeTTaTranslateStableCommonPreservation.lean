module

public import Mettapedia.Languages.MeTTa.Translation.HEPeTTaTranslateStableCommonHelpers

/-!
# HE Stable-Common Preservation

HE-side stable-common preservation theorems extracted from
`HEPeTTaTranslate.lean` so they can be checked separately under tighter
resource limits.
-/


@[expose] public section

namespace Mettapedia.Languages.MeTTa.Translation

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

private theorem validatedHESource_of_headSource_aux
    (a : Atom) (h : isValidatedHEHeadSource a = true) :
    isValidatedHESource a = true := by
  cases a with
  | var _ | symbol _ | grounded _ => rfl
  | expression es =>
      cases es with
      | nil => rfl
      | cons hd args =>
          unfold isValidatedHEHeadSource at h
          split at h
          · rename_i heq; cases heq
          · rename_i x heq
            cases heq
            simpa [isValidatedHESource, isValidatedHEExpr] using
              validatedHESource_of_headSource_aux x h
          · rename_i es' heq
            cases heq
            exact h
          · rename_i hne; exact absurd rfl (hne _)

private theorem translateHE_notForbidden_of_headSource_aux
    (a : Atom) (s : Nat) (h : isValidatedHEHeadSource a = true) :
    isForbiddenHeadSymbol (translateHE a s).1 = false := by
  unfold translateHE
  split
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rename_i x
    exact translateHE_notForbidden_of_headSource_aux x s
      (by simpa [isValidatedHEHeadSource] using h)
  · rfl
  · rfl
  · exact isForbiddenHeadSymbol_of_validatedHEHeadSource h

mutual

private theorem translateHE_preserves_stableCommonForm_aux
    (a : Atom) (s : Nat) (h : isValidatedHESource a = true) :
    isStableCommonForm (translateHE a s).1 = true := by
  cases a with
  | var _ | symbol _ | grounded _ => rfl
  | expression es =>
      rw [isValidatedHESource] at h
      unfold isValidatedHEExpr at h
      split at h
      · rename_i e v body
        simp [Bool.and_eq_true] at h
        have he := translateHE_preserves_stableCommonForm_aux e s h.1.1
        have hv := stableCommon_of_heBinderAtom v h.1.2
        have hbody := translateHE_preserves_stableCommonForm_aux body (translateHE e s).2 h.2
        simp [translateHE, isStableCommonForm, isStableCommonExpr,
          isForbiddenHeadSymbol, isStableCommonList, he, hv, hbody]
      · rename_i inner
        have hinner := translateHE_preserves_stableCommonForm_aux inner s h
        simp [translateHE, isStableCommonForm, isStableCommonExpr,
          isForbiddenHeadSymbol, isStableCommonList, hinner]
      · rename_i inner
        have hinner := translateHE_preserves_stableCommonForm_aux inner s h
        simp [translateHE, isStableCommonForm, isStableCommonExpr,
          isForbiddenHeadSymbol, isStableCommonList, hinner]
      · rename_i scrut branches
        simp [Bool.and_eq_true] at h
        have hscrut := translateHE_preserves_stableCommonForm_aux scrut s h.1
        have hbranches :=
          translateHEList_preserves_stableCommonList_aux branches (translateHE scrut s).2 h.2
        simp [translateHE, isStableCommonForm, isStableCommonExpr,
          isForbiddenHeadSymbol, isStableCommonList, hscrut, hbranches]
      · rename_i scrut branches
        simp [Bool.and_eq_true] at h
        have hscrut := translateHE_preserves_stableCommonForm_aux scrut s h.1
        have hbranches :=
          translateHEList_preserves_stableCommonList_aux branches (translateHE scrut s).2 h.2
        simp [translateHE, isStableCommonForm, isStableCommonExpr,
          isForbiddenHeadSymbol, isStableCommonList, hscrut, hbranches]
      · rename_i atom v tmpl
        simp [Bool.and_eq_true] at h
        have hatom := translateHE_preserves_stableCommonForm_aux atom s h.1.1
        have hv := stableCommon_of_heBinderAtom v h.1.2
        have htmpl := translateHE_preserves_stableCommonForm_aux tmpl (translateHE atom s).2 h.2
        simp [translateHE, isStableCommonForm, isStableCommonExpr,
          isForbiddenHeadSymbol, isStableCommonList, hatom, hv, htmpl]
      · rename_i x
        have hx := translateHE_preserves_stableCommonForm_aux x (freshVar "discard" s).2 h
        have hx' : isStableCommonForm (translateHE x (s + 1)).1 = true := by
          simpa [freshVar] using hx
        simp [translateHE, freshVar, isStableCommonForm, isStableCommonExpr,
          isForbiddenHeadSymbol, isStableCommonList, hx']
      · rename_i x
        simpa [translateHE] using translateHE_preserves_stableCommonForm_aux x s h
      · rename_i xs init acc item step
        simp [Bool.and_eq_true] at h
        have hxs := translateHE_preserves_stableCommonForm_aux xs s h.1.1.1.1
        have hinit :=
          translateHE_preserves_stableCommonForm_aux init (translateHE xs s).2 h.1.1.1.2
        have haccEq :=
          translateHE_of_heBinderAtom acc (translateHE init (translateHE xs s).2).2 h.1.1.2
        have hacc := stableCommon_of_heBinderAtom acc h.1.1.2
        have hitemEq :=
          translateHE_of_heBinderAtom item (translateHE init (translateHE xs s).2).2 h.1.2
        have hitem := stableCommon_of_heBinderAtom item h.1.2
        have hstep :=
          translateHE_preserves_stableCommonForm_aux step
            (translateHE init (translateHE xs s).2).2 h.2
        simp [translateHE, translateHE.translateHEList, isStableCommonForm, isStableCommonExpr,
          isStableCommonList, hxs, hinit, haccEq, hacc, hitemEq, hitem, hstep]
      · rfl
      · rename_i hd args _ _ _ _ _ _ _ _ _
        simp [Bool.and_eq_true] at h
        have hnot := isForbiddenHeadSymbol_of_validatedHEHeadSource h.1
        have hhd_src := validatedHESource_of_headSource_aux hd h.1
        have hhd_form := translateHE_preserves_stableCommonForm_aux hd s hhd_src
        have hhd_not := translateHE_notForbidden_of_headSource_aux hd s h.1
        have hhead := stableCommonHead_of_stableCommonForm _ hhd_form hhd_not
        have htail :=
          translateHEList_preserves_stableCommonList_aux args (translateHE hd s).2 h.2
        rw [translateHE_expression_of_notForbiddenHead hd args s hnot]
        simpa [stableCommonForm_cons_of_head _ _ hhead] using htail

private theorem translateHEList_preserves_stableCommonList_aux
    (xs : List Atom) (s : Nat) (h : isValidatedHEList xs = true) :
    isStableCommonList (translateHE.translateHEList xs s).1 = true := by
  cases xs with
  | nil => rfl
  | cons x xs =>
      simp [isValidatedHEList, Bool.and_eq_true] at h
      have hx := translateHE_preserves_stableCommonForm_aux x s h.1
      have hxs := translateHEList_preserves_stableCommonList_aux xs (translateHE x s).2 h.2
      simp [translateHE.translateHEList, isStableCommonList, hx, hxs]
end

theorem translateHE_preserves_stableCommonForm (a : Atom) (s : Nat)
    (h : isValidatedHESource a = true) :
    isStableCommonForm (translateHE a s).1 = true :=
  translateHE_preserves_stableCommonForm_aux a s h

end Mettapedia.Languages.MeTTa.Translation
