module

public import Mettapedia.Languages.MeTTa.Translation.HEPeTTaTranslateStableCommonPreservation
public import Mettapedia.Languages.MeTTa.Translation.HEPeTTaTranslateStableCommon

/-!
# Validated HE↔PeTTa Roundtrip Theorems

Late validated-fragment roundtrip proofs extracted from
`HEPeTTaTranslate.lean` so they can be checked separately under tighter
resource limits.
-/


@[expose] public section

namespace Mettapedia.Languages.MeTTa.Translation

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

private theorem translatePeTTa_notForbidden_of_headSource_aux
    (a : Atom) (s : Nat) (h : isValidatedPeTTaHeadSource a = true) :
    isForbiddenHeadSymbol (translatePeTTa a s).1 = false := by
  unfold translatePeTTa
  split
  · rename_i args
    cases args with
    | nil => rfl
    | cons x xs =>
        cases xs with
        | nil =>
            exact translatePeTTa_notForbidden_of_headSource_aux x s
              (by simpa [isValidatedPeTTaHeadSource, isValidatedPeTTaPrognHeadArgs] using h)
        | cons _ _ => rfl
  · rename_i args
    cases args with
    | nil => rfl
    | cons x xs =>
        cases xs with
        | nil =>
            exact translatePeTTa_notForbidden_of_headSource_aux x s
              (by simpa [isValidatedPeTTaHeadSource, isValidatedPeTTaProg1HeadArgs] using h)
        | cons _ _ => rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact isForbiddenHeadSymbol_of_validatedPeTTaHeadSource h

private theorem stableCommonForm_let_of {v e b : Atom}
    (hv : isStableCommonForm v = true)
    (he : isStableCommonForm e = true)
    (hb : isStableCommonForm b = true) :
    isStableCommonForm (.expression [.symbol "let", v, e, b]) = true := by
  simp [isStableCommonForm, isStableCommonExpr, isForbiddenHeadSymbol, isStableCommonList,
    hv, he, hb]

mutual

private theorem translatePeTTaProgn_preserves_stableCommonForm_aux
    (args : List Atom) (s : Nat) (h : isValidatedPeTTaList args = true) :
    isStableCommonForm (translatePeTTa.translatePeTTaProgn args s).1 = true := by
  cases args with
  | nil => rfl
  | cons x xs =>
      cases xs with
      | nil =>
          simp [isValidatedPeTTaList] at h
          simpa [translatePeTTa.translatePeTTaProgn] using
            translatePeTTa_preserves_stableCommonForm_aux x s h
      | cons y ys =>
          simp [isValidatedPeTTaList, Bool.and_eq_true] at h
          have hx := translatePeTTa_preserves_stableCommonForm_aux x (freshVar "discard" s).2 h.1
          have htail : isValidatedPeTTaList (y :: ys) = true := by
            simp [isValidatedPeTTaList, h.2.1, h.2.2]
          have hrest :=
            translatePeTTaProgn_preserves_stableCommonForm_aux (y :: ys)
              (translatePeTTa x (freshVar "discard" s).2).2 htail
          have hlet := stableCommonForm_let_of
            (v := (freshVar "discard" s).1) (by simp [freshVar, isStableCommonForm]) hx hrest
          simpa [translatePeTTa.translatePeTTaProgn, freshVar] using hlet

private theorem translatePeTTaProg1Rest_preserves_stableCommonForm_aux
    (args : List Atom) (resultVar : Atom) (s : Nat)
    (hresult : isStableCommonForm resultVar = true)
    (h : isValidatedPeTTaList args = true) :
    isStableCommonForm (translatePeTTa.translatePeTTaProg1Rest args resultVar s).1 = true := by
  cases args with
  | nil => exact hresult
  | cons x xs =>
      simp [isValidatedPeTTaList, Bool.and_eq_true] at h
      have hx := translatePeTTa_preserves_stableCommonForm_aux x (freshVar "discard" s).2 h.1
      have hrest :=
        translatePeTTaProg1Rest_preserves_stableCommonForm_aux xs resultVar
          (translatePeTTa x (freshVar "discard" s).2).2 hresult h.2
      have hlet := stableCommonForm_let_of
        (v := (freshVar "discard" s).1) (by simp [freshVar, isStableCommonForm]) hx hrest
      simpa [translatePeTTa.translatePeTTaProg1Rest, freshVar] using hlet

private theorem translatePeTTaProg1_preserves_stableCommonForm_aux
    (args : List Atom) (s : Nat) (h : isValidatedPeTTaList args = true) :
    isStableCommonForm (translatePeTTa.translatePeTTaProg1 args s).1 = true := by
  cases args with
  | nil => rfl
  | cons x xs =>
      cases xs with
      | nil =>
          simp [isValidatedPeTTaList] at h
          simpa [translatePeTTa.translatePeTTaProg1] using
            translatePeTTa_preserves_stableCommonForm_aux x s h
      | cons y ys =>
          simp [isValidatedPeTTaList, Bool.and_eq_true] at h
          have hresult : isStableCommonForm (freshVar "result" s).1 = true := by
            simp [freshVar, isStableCommonForm]
          have hx := translatePeTTa_preserves_stableCommonForm_aux x (freshVar "result" s).2 h.1
          have htail : isValidatedPeTTaList (y :: ys) = true := by
            simp [isValidatedPeTTaList, h.2.1, h.2.2]
          have hrest :=
            translatePeTTaProg1Rest_preserves_stableCommonForm_aux (y :: ys)
              (freshVar "result" s).1 (translatePeTTa x (freshVar "result" s).2).2 hresult htail
          have hlet := stableCommonForm_let_of hresult hx hrest
          simpa [translatePeTTa.translatePeTTaProg1, freshVar] using hlet

private theorem translatePeTTa_preserves_stableCommonForm_aux
    (a : Atom) (s : Nat) (h : isValidatedPeTTaSource a = true) :
    isStableCommonForm (translatePeTTa a s).1 = true := by
  cases a with
  | var _ | symbol _ | grounded _ => rfl
  | expression es =>
      rw [isValidatedPeTTaSource] at h
      unfold isValidatedPeTTaExpr at h
      split at h
      · rename_i args
        simpa [translatePeTTa] using translatePeTTaProgn_preserves_stableCommonForm_aux args s h
      · rename_i args
        simpa [translatePeTTa] using translatePeTTaProg1_preserves_stableCommonForm_aux args s h
      · rename_i xs init acc item step
        simp [Bool.and_eq_true] at h
        have hxs := translatePeTTa_preserves_stableCommonForm_aux xs s h.1.1.1.1
        have hinit :=
          translatePeTTa_preserves_stableCommonForm_aux init (translatePeTTa xs s).2 h.1.1.1.2
        have haccEq :=
          translatePeTTa_of_heBinderAtom acc (translatePeTTa init (translatePeTTa xs s).2).2 h.1.1.2
        have hacc := stableCommon_of_heBinderAtom acc h.1.1.2
        have hitemEq :=
          translatePeTTa_of_heBinderAtom item (translatePeTTa init (translatePeTTa xs s).2).2 h.1.2
        have hitem := stableCommon_of_heBinderAtom item h.1.2
        have hstep :=
          translatePeTTa_preserves_stableCommonForm_aux step
            (translatePeTTa init (translatePeTTa xs s).2).2 h.2
        simp [translatePeTTa, translatePeTTa.translatePeTTaList, isStableCommonForm,
          isStableCommonExpr, isStableCommonList, hxs, hinit, haccEq, hacc, hitemEq, hitem, hstep]
      · rename_i agg goal init
        simp [Bool.and_eq_true] at h
        have hgoal := translatePeTTa_preserves_stableCommonForm_aux goal s h.1.2
        have hinit :=
          translatePeTTa_preserves_stableCommonForm_aux init (translatePeTTa goal s).2 h.2
        exact translatePeTTa_foldall_preserves_stableCommonForm agg goal init s h.1.1 hgoal hinit
      · rename_i xs init agg
        simp [Bool.and_eq_true] at h
        have hxs := translatePeTTa_preserves_stableCommonForm_aux xs s h.1.2
        have hinit :=
          translatePeTTa_preserves_stableCommonForm_aux init (translatePeTTa xs s).2 h.2
        exact translatePeTTa_foldlAtomShort_preserves_stableCommonForm xs init agg s h.1.1 hxs hinit
      · rename_i expr
        have hexpr := translatePeTTa_preserves_stableCommonForm_aux expr s h
        exact translatePeTTa_reduce_preserves_stableCommonForm expr s hexpr
      · rename_i a' b'
        simp [Bool.and_eq_true] at h
        have ha := translatePeTTa_preserves_stableCommonForm_aux a' s h.1
        have hb := translatePeTTa_preserves_stableCommonForm_aux b' (translatePeTTa a' s).2 h.2
        simp [translatePeTTa, isStableCommonForm, isStableCommonExpr,
          isForbiddenHeadSymbol, isStableCommonList, ha, hb]
      · rename_i a' b'
        simp [Bool.and_eq_true] at h
        have ha := translatePeTTa_preserves_stableCommonForm_aux a' s h.1
        have hb := translatePeTTa_preserves_stableCommonForm_aux b' (translatePeTTa a' s).2 h.2
        simp [translatePeTTa, isStableCommonForm, isStableCommonExpr,
          isForbiddenHeadSymbol, isStableCommonList, ha, hb]
      · rfl
      · rename_i hd args _ _ _ _ _ _ _ _
        simp [Bool.and_eq_true] at h
        have hnot := isForbiddenHeadSymbol_of_validatedPeTTaHeadSource h.1
        have hhd_src := validatedPeTTaSource_of_headSource_aux hd h.1
        have hhd_form := translatePeTTa_preserves_stableCommonForm_aux hd s hhd_src
        have hhd_not := translatePeTTa_notForbidden_of_headSource_aux hd s h.1
        have hhead := stableCommonHead_of_stableCommonForm _ hhd_form hhd_not
        have htail :=
          translatePeTTaList_preserves_stableCommonList_aux args (translatePeTTa hd s).2 h.2
        rw [translatePeTTa_expression_of_notForbiddenHead hd args s hnot]
        simpa [stableCommonForm_cons_of_head _ _ hhead] using htail

private theorem translatePeTTaList_preserves_stableCommonList_aux
    (xs : List Atom) (s : Nat) (h : isValidatedPeTTaList xs = true) :
    isStableCommonList (translatePeTTa.translatePeTTaList xs s).1 = true := by
  cases xs with
  | nil => rfl
  | cons x xs =>
      simp [isValidatedPeTTaList, Bool.and_eq_true] at h
      have hx := translatePeTTa_preserves_stableCommonForm_aux x s h.1
      have hxs := translatePeTTaList_preserves_stableCommonList_aux xs (translatePeTTa x s).2 h.2
      simp [translatePeTTa.translatePeTTaList, isStableCommonList, hx, hxs]
end

/-- Validated PeTTa inputs translate into the stable common fragment. -/
theorem translatePeTTa_preserves_stableCommonForm (a : Atom) (s : Nat)
    (h : isValidatedPeTTaSource a = true) :
    isStableCommonForm (translatePeTTa a s).1 = true :=
  translatePeTTa_preserves_stableCommonForm_aux a s h

/-- Corrected PeTTa→HE→PeTTa fixed-point theorem on the validated PeTTa fragment. -/
theorem translatePeTTa_roundtrip_fixedPoint_of_validatedPeTTaSource (a : Atom) (s : Nat)
    (h : isValidatedPeTTaSource a = true) :
    let (he, s1) := translatePeTTa a s
    let (petta2, s2) := translateHE he s1
    let (he2, _) := translatePeTTa petta2 s2
    he2 = he := by
  let res := translatePeTTa a s
  have hs : isStableCommonForm res.1 = true := translatePeTTa_preserves_stableCommonForm a s h
  simpa [res] using translateHE_then_translatePeTTa_id_of_stableCommonForm res.1 res.2 hs

/-- Corrected HE→PeTTa→HE fixed-point theorem on the validated HE fragment. -/
theorem translateHE_roundtrip_fixedPoint_of_validatedHESource (a : Atom) (s : Nat)
    (h : isValidatedHESource a = true) :
    let (petta, s1) := translateHE a s
    let (he2, s2) := translatePeTTa petta s1
    let (petta2, _) := translateHE he2 s2
    petta2 = petta := by
  let res := translateHE a s
  have hs : isStableCommonForm res.1 = true := translateHE_preserves_stableCommonForm a s h
  simpa [res] using translatePeTTa_then_translateHE_id_of_stableCommonForm res.1 res.2 hs

end Mettapedia.Languages.MeTTa.Translation
