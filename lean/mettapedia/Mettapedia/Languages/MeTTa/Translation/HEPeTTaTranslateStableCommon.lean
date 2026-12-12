module

public import Mettapedia.Languages.MeTTa.Translation.HEPeTTaTranslateCore
public import Mettapedia.Languages.MeTTa.Translation.HEPeTTaTranslateStableCommonHelpers
public import Mettapedia.Languages.MeTTa.Translation.HEPeTTaValidatedFragment

/-!
# Stable-Common Fixed-Point Theorems

Fixed-point, shared-fragment, and first-order `foldall` theorems extracted from
`HEPeTTaTranslate.lean` so they can be checked separately under tighter
resource limits.
-/


@[expose] public section

namespace Mettapedia.Languages.MeTTa.Translation

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

mutual

private theorem translateHE_id_of_stableCommonForm_aux
    (a : Atom) (s : Nat) (h : isStableCommonForm a = true) :
    translateHE a s = (a, s) := by
  cases a with
  | var _ | symbol _ | grounded _ => rfl
  | expression es =>
      rw [isStableCommonForm] at h
      unfold isStableCommonExpr at h
      split at h
      · rename_i xs init acc item step
        simp [isStableCommonList, Bool.and_eq_true] at h
        have hxs := translateHE_id_of_stableCommonForm_aux xs s h.1
        have hinit := translateHE_id_of_stableCommonForm_aux init s h.2.1
        have hacc := translateHE_id_of_stableCommonForm_aux acc s h.2.2.1
        have hitem := translateHE_id_of_stableCommonForm_aux item s h.2.2.2.1
        have hstep := translateHE_id_of_stableCommonForm_aux step s h.2.2.2.2
        simp [translateHE, translateHE.translateHEList, hxs, hinit, hacc, hitem, hstep]
      · rfl
      · rename_i hd args _
        simp [Bool.and_eq_true] at h
        have hhd := translateHE_id_of_stableCommonForm_aux hd s h.1.2
        have hargs := translateHEList_id_of_stableCommonList_aux args s h.2
        rw [translateHE_expression_of_notForbiddenHead hd args s h.1.1]
        simp [hhd, hargs]

private theorem translateHEList_id_of_stableCommonList_aux
    (xs : List Atom) (s : Nat) (h : isStableCommonList xs = true) :
    translateHE.translateHEList xs s = (xs, s) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
      simp [isStableCommonList, Bool.and_eq_true] at h
      have hx := translateHE_id_of_stableCommonForm_aux x s h.1
      have hxs := translateHEList_id_of_stableCommonList_aux xs s h.2
      simp [translateHE.translateHEList, hx, hxs]
end

/-- `translateHE` is identity on the stable common fragment. -/
theorem translateHE_id_of_stableCommonForm (a : Atom) (s : Nat)
    (h : isStableCommonForm a = true) :
    translateHE a s = (a, s) :=
  translateHE_id_of_stableCommonForm_aux a s h

mutual

private theorem translatePeTTa_id_of_stableCommonForm_aux
    (a : Atom) (s : Nat) (h : isStableCommonForm a = true) :
    translatePeTTa a s = (a, s) := by
  cases a with
  | var _ | symbol _ | grounded _ => rfl
  | expression es =>
      rw [isStableCommonForm] at h
      unfold isStableCommonExpr at h
      split at h
      · rename_i xs init acc item step
        simp [isStableCommonList, Bool.and_eq_true] at h
        have hxs := translatePeTTa_id_of_stableCommonForm_aux xs s h.1
        have hinit := translatePeTTa_id_of_stableCommonForm_aux init s h.2.1
        have hacc := translatePeTTa_id_of_stableCommonForm_aux acc s h.2.2.1
        have hitem := translatePeTTa_id_of_stableCommonForm_aux item s h.2.2.2.1
        have hstep := translatePeTTa_id_of_stableCommonForm_aux step s h.2.2.2.2
        simp [translatePeTTa, translatePeTTa.translatePeTTaList, hxs, hinit, hacc, hitem, hstep]
      · rfl
      · rename_i hd args _
        simp [Bool.and_eq_true] at h
        have hhd := translatePeTTa_id_of_stableCommonForm_aux hd s h.1.2
        have hargs := translatePeTTaList_id_of_stableCommonList_aux args s h.2
        rw [translatePeTTa_expression_of_notForbiddenHead hd args s h.1.1]
        simp [hhd, hargs]

private theorem translatePeTTaList_id_of_stableCommonList_aux
    (xs : List Atom) (s : Nat) (h : isStableCommonList xs = true) :
    translatePeTTa.translatePeTTaList xs s = (xs, s) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
      simp [isStableCommonList, Bool.and_eq_true] at h
      have hx := translatePeTTa_id_of_stableCommonForm_aux x s h.1
      have hxs := translatePeTTaList_id_of_stableCommonList_aux xs s h.2
      simp [translatePeTTa.translatePeTTaList, hx, hxs]
end

/-- `translatePeTTa` is identity on the stable common fragment. -/
theorem translatePeTTa_id_of_stableCommonForm (a : Atom) (s : Nat)
    (h : isStableCommonForm a = true) :
    translatePeTTa a s = (a, s) :=
  translatePeTTa_id_of_stableCommonForm_aux a s h

/-- HE→PeTTa on a stable-common atom is a direct fixed point. -/
theorem translateHE_then_translatePeTTa_id_of_stableCommonForm (a : Atom) (s : Nat)
    (h : isStableCommonForm a = true) :
    let (petta, s1) := translateHE a s
    let (he2, _) := translatePeTTa petta s1
    he2 = a := by
  simp [translateHE_id_of_stableCommonForm a s h, translatePeTTa_id_of_stableCommonForm a s h]

/-- PeTTa→HE on a stable-common atom is a direct fixed point. -/
theorem translatePeTTa_then_translateHE_id_of_stableCommonForm (a : Atom) (s : Nat)
    (h : isStableCommonForm a = true) :
    let (he, s1) := translatePeTTa a s
    let (petta2, _) := translateHE he s1
    petta2 = a := by
  simp [translatePeTTa_id_of_stableCommonForm a s h, translateHE_id_of_stableCommonForm a s h]

/-- Both translators are identity on the currently formalized shared
    default-atomspace fragment over `&self`. -/
theorem translateHE_id_of_defaultAtomSpaceSharedFragment (a : Atom) (s : Nat)
    (h : isDefaultAtomSpaceSharedFragment a = true) :
    translateHE a s = (a, s) :=
  translateHE_id_of_stableCommonForm a s
    (defaultAtomSpaceSharedFragment_preserves_stableCommonForm a h)

/-- The same fixed-point fact in the PeTTa→HE direction. -/
theorem translatePeTTa_id_of_defaultAtomSpaceSharedFragment (a : Atom) (s : Nat)
    (h : isDefaultAtomSpaceSharedFragment a = true) :
    translatePeTTa a s = (a, s) :=
  translatePeTTa_id_of_stableCommonForm a s
    (defaultAtomSpaceSharedFragment_preserves_stableCommonForm a h)

/-- Both translators are also identity on the broader shared atomspace-handle
    fragment, as soon as the handle itself is already in the stable common
    form. This is the current theorem-backed path toward multi-space support. -/
theorem translateHE_id_of_sharedAtomSpaceFragment (a : Atom) (s : Nat)
    (h : isSharedAtomSpaceFragment a = true) :
    translateHE a s = (a, s) :=
  translateHE_id_of_stableCommonForm a s
    (sharedAtomSpaceFragment_preserves_stableCommonForm a h)

/-- PeTTa→HE direction of the same shared atomspace-handle fixed-point fact. -/
theorem translatePeTTa_id_of_sharedAtomSpaceFragment (a : Atom) (s : Nat)
    (h : isSharedAtomSpaceFragment a = true) :
    translatePeTTa a s = (a, s) :=
  translatePeTTa_id_of_stableCommonForm a s
    (sharedAtomSpaceFragment_preserves_stableCommonForm a h)

/-- HE→PeTTa is identity on the currently admitted state identity fragment.

    The fragment is intentionally empty: PeTTa named state and HE native state
    share spellings, but not an operational contract. -/
theorem translateHE_id_of_sharedStateFragment (a : Atom) (s : Nat)
    (h : isSharedStateFragment a = true) :
    translateHE a s = (a, s) :=
  translateHE_id_of_stableCommonForm a s
    (sharedStateFragment_preserves_stableCommonForm a h)

/-- PeTTa→HE direction of the empty state identity boundary. -/
theorem translatePeTTa_id_of_sharedStateFragment (a : Atom) (s : Nat)
    (h : isSharedStateFragment a = true) :
    translatePeTTa a s = (a, s) :=
  translatePeTTa_id_of_stableCommonForm a s
    (sharedStateFragment_preserves_stableCommonForm a h)

/-- HE→PeTTa roundtrip specialized to the empty state identity boundary. -/
theorem translateHE_then_translatePeTTa_id_of_sharedStateFragment (a : Atom) (s : Nat)
    (h : isSharedStateFragment a = true) :
    let (petta, s1) := translateHE a s
    let (he2, _) := translatePeTTa petta s1
    he2 = a :=
  translateHE_then_translatePeTTa_id_of_stableCommonForm a s
    (sharedStateFragment_preserves_stableCommonForm a h)

/-- PeTTa→HE roundtrip specialized to the empty state identity boundary. -/
theorem translatePeTTa_then_translateHE_id_of_sharedStateFragment (a : Atom) (s : Nat)
    (h : isSharedStateFragment a = true) :
    let (he, s1) := translatePeTTa a s
    let (petta2, _) := translateHE he s1
    petta2 = a :=
  translatePeTTa_then_translateHE_id_of_stableCommonForm a s
    (sharedStateFragment_preserves_stableCommonForm a h)

private theorem stableCommonForm_reducerApp (agg accVar itemVar : Atom)
    (hagg : isFirstOrderReducerAtom agg = true)
    (hacc : isStableCommonForm accVar = true)
    (hitem : isStableCommonForm itemVar = true) :
    isStableCommonForm (.expression [agg, accVar, itemVar]) = true := by
  obtain ⟨name, rfl⟩ := firstOrderReducerAtom_eq_symbol agg hagg
  have hhead : isStableCommonHead (.symbol name) = true := by
    simpa [isStableCommonHead, isStableCommonForm, isFirstOrderReducerAtom] using hagg
  rw [stableCommonForm_cons_of_head (.symbol name) [accVar, itemVar] hhead]
  simp [isStableCommonList, hacc, hitem]

private theorem stableCommonForm_foldlReducer
    (xs init accVar itemVar agg : Atom)
    (hxs : isStableCommonForm xs = true)
    (hinit : isStableCommonForm init = true)
    (hacc : isStableCommonForm accVar = true)
    (hitem : isStableCommonForm itemVar = true)
    (hagg : isFirstOrderReducerAtom agg = true) :
    isStableCommonForm
      (.expression [.symbol "foldl-atom", xs, init, accVar, itemVar,
        .expression [.symbol "eval", .expression [agg, accVar, itemVar]]]) = true := by
  have happ := stableCommonForm_reducerApp agg accVar itemVar hagg hacc hitem
  have heval :
      isStableCommonForm (.expression [.symbol "eval", .expression [agg, accVar, itemVar]]) = true := by
    rw [stableCommonForm_cons_of_head (.symbol "eval") _ (by decide)]
    simpa [isStableCommonList] using happ
  rw [isStableCommonForm, isStableCommonExpr]
  simp [isStableCommonList, hxs, hinit, hacc, hitem, heval]

/-- First-order `foldall` lowering lands in the stable common fragment as soon
    as the recursively translated goal and init pieces do. -/
theorem translatePeTTa_foldall_preserves_stableCommonForm
    (agg goal init : Atom) (s : Nat)
    (hagg : isFirstOrderReducerAtom agg = true)
    (hgoal : isStableCommonForm (translatePeTTa goal s).1 = true)
    (hinit : isStableCommonForm (translatePeTTa init (translatePeTTa goal s).2).1 = true) :
    isStableCommonForm
      (translatePeTTa (.expression [.symbol "foldall", agg, goal, init]) s).1 = true := by
  obtain ⟨name, rfl⟩ := firstOrderReducerAtom_eq_symbol agg hagg
  simp only [translatePeTTa, freshVar]
  rw [stableCommonForm_cons_of_head (.symbol "let") _ (by decide)]
  simp only [isStableCommonList, isStableCommonForm, Bool.and_eq_true, and_true, true_and]
  refine ⟨?_, stableCommonForm_foldlReducer _ _ _ _ (.symbol name) rfl hinit rfl rfl hagg⟩
  simp [isStableCommonExpr, isForbiddenHeadSymbol, isStableCommonForm, isStableCommonList, hgoal]

/-- First-order short `foldl-atom` lowering also lands in the stable common
    fragment once its recursively translated list and init pieces do. -/
theorem translatePeTTa_foldlAtomShort_preserves_stableCommonForm
    (xs init agg : Atom) (s : Nat)
    (hagg : isFirstOrderReducerAtom agg = true)
    (hxs : isStableCommonForm (translatePeTTa xs s).1 = true)
    (hinit : isStableCommonForm (translatePeTTa init (translatePeTTa xs s).2).1 = true) :
    isStableCommonForm
      (translatePeTTa (.expression [.symbol "foldl-atom", xs, init, agg]) s).1 = true := by
  obtain ⟨name, rfl⟩ := firstOrderReducerAtom_eq_symbol agg hagg
  simp only [translatePeTTa, freshVar]
  exact stableCommonForm_foldlReducer _ _ _ _ (.symbol name) hxs hinit rfl rfl hagg

/-- Raw PeTTa one-argument `reduce` lowering also lands in the stable common
    fragment as soon as its recursively translated argument does. -/
theorem translatePeTTa_reduce_preserves_stableCommonForm
    (expr : Atom) (s : Nat)
    (hexpr : isStableCommonForm (translatePeTTa expr s).1 = true) :
    isStableCommonForm
      (translatePeTTa (.expression [.symbol "reduce", expr]) s).1 = true := by
  have hhead : isStableCommonHead (.symbol "eval") = true := by
    simp [isStableCommonHead, isStableCommonForm, isForbiddenHeadSymbol]
  rw [translatePeTTa_reduceEval]
  rw [stableCommonForm_cons_of_head (.symbol "eval") [(translatePeTTa expr s).1] hhead]
  simpa [isStableCommonList] using hexpr

/-- The lowered first-order `foldall` term is already a fixed point for the
    HE↔PeTTa roundtrip. -/
theorem translatePeTTa_foldall_roundtrip_fixedPoint
    (agg goal init : Atom) (s : Nat)
    (hagg : isFirstOrderReducerAtom agg = true)
    (hgoal : isStableCommonForm (translatePeTTa goal s).1 = true)
    (hinit : isStableCommonForm (translatePeTTa init (translatePeTTa goal s).2).1 = true) :
    let (he, s1) := translatePeTTa (.expression [.symbol "foldall", agg, goal, init]) s
    let (petta2, s2) := translateHE he s1
    let (he2, _) := translatePeTTa petta2 s2
    he2 = he := by
  let res := translatePeTTa (.expression [.symbol "foldall", agg, goal, init]) s
  have hs : isStableCommonForm res.1 = true :=
    translatePeTTa_foldall_preserves_stableCommonForm agg goal init s hagg hgoal hinit
  simpa [res] using translateHE_then_translatePeTTa_id_of_stableCommonForm res.1 res.2 hs

end Mettapedia.Languages.MeTTa.Translation
