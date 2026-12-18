module

public import Mettapedia.GSLT.Compilation.Correctness.SharedStage

/-!
# Checking a dependent stage map

These criteria reduce transport to comparisons of declarations, positions
of judgments, equation readings and the sorts reconstructed at each visit.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep Engine
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.SchematicTransport
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.PremiseValues
open Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

section StageMapHelpers

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource

/-! ## Decidable entry-view prefix & judgment shift preservation -/

def decEqProfile (p q : DependentSignatures.Profile Tower.Head) : Decidable (p = q) := by
  rcases p with ⟨a1, g1, r1⟩
  rcases q with ⟨a2, g2, r2⟩
  by_cases ha : a1 = a2
  · subst ha
    by_cases hg : g1 = g2
    · subst hg
      by_cases hr : r1 = r2
      · subst hr; exact isTrue rfl
      · exact isFalse (by intro h; cases h; exact hr rfl)
    · exact isFalse (by intro h; cases h; exact hg rfl)
  · exact isFalse (by intro h; cases h; exact ha rfl)

def decEqPerm {p q : DependentSignatures.Profile Tower.Head}
    (f g : DependentSignatures.TelescopePermutation p q) : Decidable (f = g) := by
  rcases f with ⟨s1, _⟩
  rcases g with ⟨s2, _⟩
  by_cases hs : s1 = s2
  · subst hs; exact isTrue rfl
  · exact isFalse (by intro h; cases h; exact hs rfl)

def decEqInterp (x y : DependentJudgments.ConstructorNames.Interpretation) : Decidable (x = y) := by
  rcases x with ⟨s1, n1, b1, a1, c1⟩
  rcases y with ⟨s2, n2, b2, a2, c2⟩
  by_cases hs : s1 = s2
  · subst hs
    by_cases hn : n1 = n2
    · subst hn
      cases decEqProfile b1 b2 with
      | isFalse hb => exact isFalse (by intro h; cases h; exact hb rfl)
      | isTrue hb =>
        subst hb
        cases decEqProfile a1 a2 with
        | isFalse ha => exact isFalse (by intro h; cases h; exact ha rfl)
        | isTrue ha =>
          subst ha
          cases decEqPerm c1 c2 with
          | isFalse hc => exact isFalse (by intro h; cases h; exact hc rfl)
          | isTrue hc => subst hc; exact isTrue rfl
    · exact isFalse (by intro h; cases h; exact hn rfl)
  · exact isFalse (by intro h; cases h; exact hs rfl)

local instance instDecEqInterp : DecidableEq DependentJudgments.ConstructorNames.Interpretation :=
  decEqInterp

/-- Computable check that `e1.view` prepends a disjoint prefix before `e0.view`
whose labels collide with neither `e0.view`, `collectionGlobal`, nor `defaults.globals`. -/
def viewExtends (e0 e1 : DependentJudgments.Entry) : Bool :=
  e0.view.length ≤ e1.view.length &&
  let pref := e1.view.take (e1.view.length - e0.view.length)
  decide (e1.view = pref ++ e0.view) &&
  pref.all fun x =>
    e0.view.all (fun y => x.source.label != y.source.label && x.name != y.name) &&
    (DependentJudgments.ConstructorNames.collectionGlobal x.source.label).isNone &&
    (DependentFormation.Standard.defaults.globals x.source.label).isNone

private theorem list_find?_append_of_prefix_false {α : Type} {p : α → Bool}
    {pref tail : List α} {x : α}
    (hPref : ∀ y ∈ pref, p y = false) (hTail : tail.find? p = some x) :
    (pref ++ tail).find? p = some x := by
  induction pref with
  | nil => exact hTail
  | cons y ys ih =>
    simp only [List.cons_append, List.find?_cons, hPref y (List.mem_cons_self ..)]
    exact ih (fun z hz => hPref z (List.mem_cons_of_mem _ hz))

private theorem list_find?_append_none {α : Type} {p : α → Bool}
    {pref tail : List α}
    (hPref : ∀ y ∈ pref, p y = false) (hTail : tail.find? p = none) :
    (pref ++ tail).find? p = none := by
  induction pref with
  | nil => exact hTail
  | cons y ys ih =>
    simp only [List.cons_append, List.find?_cons, hPref y (List.mem_cons_self ..)]
    exact ih (fun z hz => hPref z (List.mem_cons_of_mem _ hz))

private theorem viewExtends_spec {e0 e1 : DependentJudgments.Entry}
    (h : viewExtends e0 e1 = true) :
    ∃ pref, e1.view = pref ++ e0.view ∧
      ∀ x ∈ pref,
        (∀ y ∈ e0.view, x.source.label ≠ y.source.label ∧ x.name ≠ y.name) ∧
        DependentJudgments.ConstructorNames.collectionGlobal x.source.label = none ∧
        DependentFormation.Standard.defaults.globals x.source.label = none := by
  unfold viewExtends at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne,
    Option.isNone_iff_eq_none] at h
  obtain ⟨_, hEq, hAll⟩ := h
  refine ⟨e1.view.take (e1.view.length - e0.view.length), hEq, fun x hx => ?_⟩
  have hx' := hAll x hx
  exact ⟨fun y hy => hx'.1.1 y hy, hx'.1.2, hx'.2⟩

theorem viewExtends_family {e0 e1 : DependentJudgments.Entry}
    (hExt : viewExtends e0 e1 = true) (c : DeclName) (k : Nat) {u : TypeExpr}
    (h : DependentJudgments.Objects.family e0 c k = some u) :
    DependentJudgments.Objects.family e1 c k = some u := by
  obtain ⟨pref, hView, hDisj⟩ := viewExtends_spec hExt
  unfold DependentJudgments.Objects.family at h ⊢
  simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h ⊢
  obtain ⟨i, hFind, rfl⟩ := h
  have hiMem : i ∈ e0.view := List.mem_of_find?_eq_some hFind
  have hiPred := List.find?_some hFind
  simp only [Bool.and_eq_true, beq_iff_eq] at hiPred
  refine ⟨i, ?_, rfl⟩
  rw [hView]
  apply list_find?_append_of_prefix_false _ hFind
  intro x hx
  have hNe : x.name ≠ c := by
    rw [← hiPred.1.2]
    exact ((hDisj x hx).1 i hiMem).2
  simp [hNe]

theorem viewExtends_shape {e0 e1 : DependentJudgments.Entry}
    (hExt : viewExtends e0 e1 = true) {m : Nat} (a : DependentJudgments.Term m) {u : TypeExpr}
    (h : DependentJudgments.Objects.shape e0 a = some u) :
    DependentJudgments.Objects.shape e1 a = some u := by
  induction a generalizing u with
  | const c => exact viewExtends_family hExt c 0 h
  | app f x _ ihx =>
    unfold DependentJudgments.Objects.shape at h ⊢
    cases hRig : DependentJudgments.Objects.rigid f with
    | none => simp [hRig] at h
    | some ck =>
      rcases ck with ⟨c, k⟩
      simp only [hRig, bind, Option.bind_some] at h ⊢
      cases hCont : DependentJudgments.Objects.container c with
      | none =>
        simp only [hCont] at h ⊢
        exact viewExtends_family hExt c (k + 1) h
      | some kind =>
        simp only [hCont, guard, pure, Option.bind_eq_some_iff] at h ⊢
        obtain ⟨_, hGuard, t, hShX, hEq⟩ := h
        exact ⟨(), hGuard, t, ihx hShX, hEq⟩
  | pi a b iha ihb =>
    unfold DependentJudgments.Objects.shape at h ⊢
    simp only [bind, pure, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨ta, hTa, tb, hTb, hEq⟩ := h
    exact ⟨ta, iha hTa, tb, ihb hTb, hEq⟩
  | _ => simp [DependentJudgments.Objects.shape] at h

private theorem viewExtends_lookup_some {e0 e1 : DependentJudgments.Entry}
    (hExt : viewExtends e0 e1 = true) (k : DependentJudgments.ConstructorNames.Kind) (f : String)
    {i : DependentJudgments.ConstructorNames.Interpretation}
    (h : DependentJudgments.ConstructorNames.lookup e0.view k f = some i) :
    DependentJudgments.ConstructorNames.lookup e1.view k f = some i := by
  obtain ⟨pref, hView, hDisj⟩ := viewExtends_spec hExt
  have hi := DependentJudgments.ConstructorNames.available h
  unfold DependentJudgments.ConstructorNames.lookup at h ⊢
  rw [hView]
  apply list_find?_append_of_prefix_false _ h
  intro x hx
  have hNe : x.source.label ≠ f := by
    rw [← hi.2.2.2]
    exact ((hDisj x hx).1 i hi.1).1
  simp [hNe]

private theorem viewExtends_lookup_none_of_not_pref {e0 e1 : DependentJudgments.Entry}
    (hExt : viewExtends e0 e1 = true) (k : DependentJudgments.ConstructorNames.Kind) (f : String)
    (hNotPref : ∀ x ∈ e1.view.take (e1.view.length - e0.view.length), x.source.label ≠ f)
    (h : DependentJudgments.ConstructorNames.lookup e0.view k f = none) :
    DependentJudgments.ConstructorNames.lookup e1.view k f = none := by
  unfold viewExtends at hExt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hExt
  unfold DependentJudgments.ConstructorNames.lookup at h ⊢
  rw [hExt.2.1]
  apply list_find?_append_none _ h
  intro x hx
  simp [hNotPref x hx]

private theorem viewExtends_types {e0 e1 : DependentJudgments.Entry}
    (hExt : viewExtends e0 e1 = true) (name : String) {t : DependentJudgments.Term 0}
    (h : DependentJudgments.types e0 name = some t) :
    DependentJudgments.types e1 name = some t := by
  obtain ⟨pref, hView, hDisj⟩ := viewExtends_spec hExt
  have hPrefEq : pref = e1.view.take (e1.view.length - e0.view.length) := by
    have hLen : e1.view.length = pref.length + e0.view.length := by rw [hView, List.length_append]
    rw [hLen, Nat.add_sub_cancel, hView, List.take_left]
  unfold DependentJudgments.types DependentJudgments.ConstructorNames.globals at h ⊢
  cases hF : DependentJudgments.ConstructorNames.lookup e0.view .family name with
  | some i =>
    have hF1 := viewExtends_lookup_some hExt .family name hF
    simpa [hF, hF1, HOrElse.hOrElse, OrElse.orElse] using h
  | none =>
    cases hO : DependentJudgments.ConstructorNames.lookup e0.view .operation name with
    | some i =>
      have hO1 := viewExtends_lookup_some hExt .operation name hO
      have hNotP : ∀ x ∈ e1.view.take (e1.view.length - e0.view.length), x.source.label ≠ name := by
        intro x hx
        have hi := DependentJudgments.ConstructorNames.available hO
        rw [← hi.2.2.2]
        exact ((hDisj x (hPrefEq ▸ hx)).1 i hi.1).1
      have hF1 := viewExtends_lookup_none_of_not_pref hExt .family name hNotP hF
      simpa [hF, hO, hF1, hO1, HOrElse.hOrElse, OrElse.orElse] using h
    | none =>
      cases hC : DependentJudgments.ConstructorNames.collectionGlobal name with
      | some c =>
        have hNotP : ∀ x ∈ e1.view.take (e1.view.length - e0.view.length), x.source.label ≠ name := by
          intro x hx hEq
          have hc := (hDisj x (hPrefEq ▸ hx)).2.1
          rw [hEq, hC] at hc; cases hc
        have hF1 := viewExtends_lookup_none_of_not_pref hExt .family name hNotP hF
        have hO1 := viewExtends_lookup_none_of_not_pref hExt .operation name hNotP hO
        simpa [hF, hO, hC, hF1, hO1, HOrElse.hOrElse, OrElse.orElse] using h
      | none =>
        have hD : DependentFormation.Standard.defaults.globals name = some t := by
          simpa [hF, hO, hC, HOrElse.hOrElse, OrElse.orElse] using h
        have hNotP : ∀ x ∈ e1.view.take (e1.view.length - e0.view.length), x.source.label ≠ name := by
          intro x hx hEq
          have hd := (hDisj x (hPrefEq ▸ hx)).2.2
          rw [hEq, hD] at hd; cases hd
        have hF1 := viewExtends_lookup_none_of_not_pref hExt .family name hNotP hF
        have hO1 := viewExtends_lookup_none_of_not_pref hExt .operation name hNotP hO
        simp [hD, hF1, hO1, HOrElse.hOrElse, OrElse.orElse]

private theorem dependentSignatures_read_mono {Head : Type} {n : Nat}
    (proj : DependentSignatures.Projections Head)
    {s1 s2 : DependentSignatures.Scope Head n}
    (hMono : ∀ x t, s1 x = some t → s2 x = some t)
    (term : InductiveSyntax.Term) {a : Tm Head n}
    (h : DependentSignatures.read proj s1 term = some a) :
    DependentSignatures.read proj s2 term = some a := by
  induction term generalizing n a with
  | name x => exact hMono x a h
  | app f arg ihf iha =>
    unfold DependentSignatures.read at h ⊢
    simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h ⊢
    obtain ⟨vf, hf, va, ha, rfl⟩ := h
    exact ⟨vf, ihf hMono hf, va, iha hMono ha, rfl⟩
  | arrow a b iha ihb =>
    unfold DependentSignatures.read at h ⊢
    simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h ⊢
    obtain ⟨va, ha, vb, hb, rfl⟩ := h
    exact ⟨va, iha hMono ha, vb, ihb hMono hb, rfl⟩
  | pi x a b iha ihb =>
    unfold DependentSignatures.read at h ⊢
    simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h ⊢
    obtain ⟨va, ha, vb, hb, rfl⟩ := h
    refine ⟨va, iha hMono ha, vb, ihb (fun y t hy => ?_) hb, rfl⟩
    unfold DependentSignatures.bind at hy ⊢
    by_cases hEq : y = x
    · simpa [hEq] using hy
    · simp only [hEq, ↓reduceIte] at hy ⊢
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hy
      exact Option.map_eq_some_iff.mpr ⟨v, hMono y v hv, rfl⟩
  | project owner field val ih =>
    unfold DependentSignatures.read at h ⊢
    simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h ⊢
    obtain ⟨f, hf, v, hv, rfl⟩ := h
    exact ⟨f, hf, v, ih hMono hv, rfl⟩

theorem viewExtends_ordinary {e0 e1 : DependentJudgments.Entry}
    (hExt : viewExtends e0 e1 = true) {m : Nat} (Δ : DependentJudgments.Context m)
    (u : TypeExpr) {a : DependentJudgments.Term m}
    (h : DependentJudgments.Objects.ordinary e0 Δ u = some a) :
    DependentJudgments.Objects.ordinary e1 Δ u = some a := by
  unfold DependentJudgments.Objects.ordinary DependentJudgments.Motion.Scope.sort at h ⊢
  simp only [bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨term, hTerm, hRead⟩ := h
  refine ⟨term, hTerm, dependentSignatures_read_mono _ (fun x t hx => ?_) term hRead⟩
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hx
  exact Option.map_eq_some_iff.mpr ⟨v, viewExtends_types hExt x hv, rfl⟩

private theorem viewExtends_constructor_some {e0 e1 : DependentJudgments.Entry}
    (hExt : viewExtends e0 e1 = true) (f : String)
    {i : DependentJudgments.ConstructorNames.Interpretation}
    (h : DependentJudgments.constructor e0 f = some i) :
    DependentJudgments.constructor e1 f = some i := by
  obtain ⟨pref, hView, hDisj⟩ := viewExtends_spec hExt
  have hPrefEq : pref = e1.view.take (e1.view.length - e0.view.length) := by
    have hLen : e1.view.length = pref.length + e0.view.length := by rw [hView, List.length_append]
    rw [hLen, Nat.add_sub_cancel, hView, List.take_left]
  unfold DependentJudgments.constructor at h ⊢
  cases hO : DependentJudgments.ConstructorNames.lookup e0.view .operation f with
  | some j =>
    have hO1 := viewExtends_lookup_some hExt .operation f hO
    simpa [hO, hO1, HOrElse.hOrElse, OrElse.orElse] using h
  | none =>
    have hF : DependentJudgments.ConstructorNames.lookup e0.view .family f = some i := by
      simpa [hO, HOrElse.hOrElse, OrElse.orElse] using h
    have hi := DependentJudgments.ConstructorNames.available hF
    have hNotP : ∀ x ∈ e1.view.take (e1.view.length - e0.view.length), x.source.label ≠ f := by
      intro x hx
      rw [← hi.2.2.2]
      exact ((hDisj x (hPrefEq ▸ hx)).1 i hi.1).1
    have hO1 := viewExtends_lookup_none_of_not_pref hExt .operation f hNotP hO
    have hF1 := viewExtends_lookup_some hExt .family f hF
    simp [hO1, hF1, HOrElse.hOrElse, OrElse.orElse]

private theorem viewExtends_constructor_none_of_default {e0 e1 : DependentJudgments.Entry}
    (hExt : viewExtends e0 e1 = true) (f : String) {hd : DependentJudgments.Term 0}
    (hDef : DependentFormation.Standard.defaults.globals f = some hd)
    (h : DependentJudgments.constructor e0 f = none) :
    DependentJudgments.constructor e1 f = none := by
  obtain ⟨pref, hView, hDisj⟩ := viewExtends_spec hExt
  have hPrefEq : pref = e1.view.take (e1.view.length - e0.view.length) := by
    have hLen : e1.view.length = pref.length + e0.view.length := by rw [hView, List.length_append]
    rw [hLen, Nat.add_sub_cancel, hView, List.take_left]
  have hNotP : ∀ x ∈ e1.view.take (e1.view.length - e0.view.length), x.source.label ≠ f := by
    intro x hx hEq
    have hNone := (hDisj x (hPrefEq ▸ hx)).2.2
    rw [hEq, hDef] at hNone; cases hNone
  unfold DependentJudgments.constructor at h ⊢
  cases hO : DependentJudgments.ConstructorNames.lookup e0.view .operation f with
  | some _ => simp [hO, HOrElse.hOrElse, OrElse.orElse] at h
  | none =>
    have hF : DependentJudgments.ConstructorNames.lookup e0.view .family f = none := by
      simpa [hO, HOrElse.hOrElse, OrElse.orElse] using h
    rw [viewExtends_lookup_none_of_not_pref hExt .operation f hNotP hO,
        viewExtends_lookup_none_of_not_pref hExt .family f hNotP hF]
    rfl

private theorem dependentBinders_under_mono {e0 e1 : DependentJudgments.Entry}
    {p : Pattern}
    (hStep : ∀ {m' : Nat} (env : DependentJudgments.Names m') {t : DependentJudgments.Term m'},
      DependentJudgments.expressionAt e0 none env p = some t →
      DependentJudgments.expressionAt e1 none env p = some t)
    {m : Nat} (scope : DependentJudgments.Names m) (hs : List (Option String))
    {t : DependentJudgments.Term m}
    (h : DependentBinders.under
          (fun env => DependentJudgments.expressionAt e0 none env p) scope hs = some t) :
    DependentBinders.under
      (fun env => DependentJudgments.expressionAt e1 none env p) scope hs = some t := by
  induction hs generalizing m scope t with
  | nil => exact hStep scope h
  | cons hd tl ih =>
    unfold DependentBinders.under at h ⊢
    simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h ⊢
    obtain ⟨v, hv, rfl⟩ := h
    exact ⟨v, ih _ hv, rfl⟩

private theorem dependentBinders_group_mono {e0 e1 : DependentJudgments.Entry}
    {m : Nat} {p : Pattern}
    (hStep : ∀ {m' : Nat} (env : DependentJudgments.Names m') {t : DependentJudgments.Term m'},
      DependentJudgments.expressionAt e0 none env p = some t →
      DependentJudgments.expressionAt e1 none env p = some t)
    (scope : DependentJudgments.Names m) (k : Nat) (names : List String)
    {t : DependentJudgments.Term m}
    (h : DependentBinders.group
          (fun env => DependentJudgments.expressionAt e0 none env p) scope k names = some t) :
    DependentBinders.group
      (fun env => DependentJudgments.expressionAt e1 none env p) scope k names = some t := by
  unfold DependentBinders.group at h ⊢
  by_cases hk : k = 0
  · simp [hk] at h
  · simp only [hk, ↓reduceIte] at h ⊢
    by_cases hEmp : names.isEmpty
    · simp only [hEmp, ↓reduceIte] at h ⊢
      exact dependentBinders_under_mono hStep scope _ h
    · simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hLen : names.length = k
      · simp only [hLen, ↓reduceIte] at h ⊢
        exact dependentBinders_under_mono hStep scope _ h
      · simp [hLen] at h

mutual
theorem viewExtends_expressionAt {e0 e1 : DependentJudgments.Entry}
    (hExt : viewExtends e0 e1 = true) {m : Nat} (exp : Option (DependentJudgments.Term m))
    (scope : DependentJudgments.Names m) (p : Pattern) {t : DependentJudgments.Term m}
    (h : DependentJudgments.expressionAt e0 exp scope p = some t) :
    DependentJudgments.expressionAt e1 exp scope p = some t := by
  cases p with
  | fvar x => exact h
  | bvar i => exact h
  | apply f args =>
    unfold DependentJudgments.expressionAt at h ⊢
    by_cases hEv : f = Pattern.evalHead
    · simp only [hEv, ite_true, bind, pure, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨xs, hXs, hRest⟩ := h
      exact ⟨xs, viewExtends_expressionsAt hExt scope args hXs, hRest⟩
    · simp only [hEv, ite_false] at h ⊢
      cases hC : DependentJudgments.constructor e0 f with
      | some i =>
        rw [hC] at h
        rw [viewExtends_constructor_some hExt f hC]
        simp only [bind, pure, Option.bind_eq_some_iff] at h ⊢
        obtain ⟨xs, hXs, hVec⟩ := h
        exact ⟨xs, viewExtends_readTelescope hExt scope i.before.arguments Fin.elim0 args hXs, hVec⟩
      | none =>
        rw [hC] at h
        simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨xs, hXs, hd, hDef, rfl⟩ := h
        rw [viewExtends_constructor_none_of_default hExt f hDef hC]
        simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq]
        exact ⟨xs, viewExtends_expressionsAt hExt scope args hXs, hd, hDef, rfl⟩
  | lambda hint body =>
    unfold DependentJudgments.expressionAt at h ⊢
    simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h ⊢
    obtain ⟨v, hv, rfl⟩ := h
    exact ⟨v, viewExtends_expressionAt hExt none _ body hv, rfl⟩
  | subst body val =>
    unfold DependentJudgments.expressionAt at h ⊢
    simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h ⊢
    obtain ⟨v1, hv1, v2, hv2, rfl⟩ := h
    exact ⟨v1, viewExtends_expressionAt hExt none _ val hv1,
      v2, viewExtends_expressionAt hExt none _ body hv2, rfl⟩
  | multiLambda k names body =>
    unfold DependentJudgments.expressionAt at h ⊢
    exact dependentBinders_group_mono (fun env _ hv => viewExtends_expressionAt hExt none env body hv)
      scope k names h
  | collection k elems rest =>
    unfold DependentJudgments.expressionAt at h ⊢
    simp only [bind, pure, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨pair, hPair, _, hGuard, xs, hXs, hRest⟩ := h
    exact ⟨pair, hPair, (), hGuard, xs,
      viewExtends_collectionElements hExt pair.2 scope elems hXs, hRest⟩
termination_by sizeOf p

theorem viewExtends_expressionsAt {e0 e1 : DependentJudgments.Entry}
    (hExt : viewExtends e0 e1 = true) {m : Nat} (scope : DependentJudgments.Names m)
    (ps : List Pattern) {ts : List (DependentJudgments.Term m)}
    (h : DependentJudgments.expressionsAt e0 scope ps = some ts) :
    DependentJudgments.expressionsAt e1 scope ps = some ts := by
  cases ps with
  | nil => exact h
  | cons x xs =>
    unfold DependentJudgments.expressionsAt at h ⊢
    simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h ⊢
    obtain ⟨vx, hvx, vxs, hvxs, rfl⟩ := h
    exact ⟨vx, viewExtends_expressionAt hExt none scope x hvx,
      vxs, viewExtends_expressionsAt hExt scope xs hvxs, rfl⟩
termination_by sizeOf ps

theorem viewExtends_collectionElements {e0 e1 : DependentJudgments.Entry}
    (hExt : viewExtends e0 e1 = true) {m : Nat} (elemTy : DependentJudgments.Term m)
    (scope : DependentJudgments.Names m) (ps : List Pattern)
    {ts : List (DependentJudgments.Term m)}
    (h : DependentJudgments.collectionElements e0 elemTy scope ps = some ts) :
    DependentJudgments.collectionElements e1 elemTy scope ps = some ts := by
  cases ps with
  | nil => exact h
  | cons x xs =>
    unfold DependentJudgments.collectionElements at h ⊢
    simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h ⊢
    obtain ⟨vx, hvx, vxs, hvxs, rfl⟩ := h
    exact ⟨vx, viewExtends_expressionAt hExt (some elemTy) scope x hvx,
      vxs, viewExtends_collectionElements hExt elemTy scope xs hvxs, rfl⟩
termination_by sizeOf ps

theorem viewExtends_readTelescope {e0 e1 : DependentJudgments.Entry}
    (hExt : viewExtends e0 e1 = true) {m k j : Nat} (scope : DependentJudgments.Names m)
    (Δ : DependentJudgments.Context k) (σ : DependentJudgments.Assignment j m)
    (ps : List Pattern) {ts : List (DependentJudgments.Term m)}
    (h : DependentJudgments.readTelescope e0 scope Δ σ ps = some ts) :
    DependentJudgments.readTelescope e1 scope Δ σ ps = some ts := by
  cases ps with
  | nil => exact h
  | cons a as =>
    unfold DependentJudgments.readTelescope at h ⊢
    simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h ⊢
    obtain ⟨va, hva, vas, hvas, rfl⟩ := h
    exact ⟨va, viewExtends_expressionAt hExt _ scope a hva,
      vas, viewExtends_readTelescope hExt scope Δ _ as hvas, rfl⟩
termination_by sizeOf ps
end

theorem viewExtends_read {e0 e1 : DependentJudgments.Entry}
    (hExt : viewExtends e0 e1 = true) {m : Nat} (Γ : DependentJudgments.Context m)
    (p : Pattern) (a v : DependentJudgments.Term m) (fs : List DependentJudgments.Check)
    (h : DependentJudgments.Objects.read e0 Γ p a = some (v, fs)) :
    DependentJudgments.Objects.read e1 Γ p a = some (v, fs) := by
  cases p with
  | apply f xs =>
    unfold DependentJudgments.Objects.read DependentJudgments.Objects.head at h ⊢
    by_cases hEv : f = Pattern.evalHead
    · simp only [hEv, ite_true] at h ⊢
      obtain ⟨t, ht, hEq⟩ := Option.map_eq_some_iff.mp h
      exact Option.map_eq_some_iff.mpr ⟨t, viewExtends_expressionAt hExt (some a) _ _ ht, hEq⟩
    · simp only [hEv, ite_false] at h ⊢
      cases hC : DependentJudgments.constructor e0 f with
      | some i =>
        rw [hC] at h
        rw [viewExtends_constructor_some hExt f hC]
        unfold DependentJudgments.Objects.application at h ⊢
        simp only [bind, pure, Option.bind_eq_some_iff] at h ⊢
        obtain ⟨args, hArgs, hRest⟩ := h
        exact ⟨args, viewExtends_readTelescope hExt _ i.before.arguments Fin.elim0 xs hArgs, hRest⟩
      | none =>
        rw [hC] at h
        obtain ⟨t, ht, hEq⟩ := Option.map_eq_some_iff.mp h
        have ht1 := viewExtends_expressionAt hExt (some a) (fun _ => none) (.apply f xs) ht
        -- Since `expressionAt e0` succeeded with `constructor e0 f = none`, `defaults.globals f` is `some`.
        unfold DependentJudgments.expressionAt at ht
        simp only [hEv, ite_false, hC, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at ht
        obtain ⟨_, _, hd, hDef, _⟩ := ht
        rw [viewExtends_constructor_none_of_default hExt f hDef hC]
        exact Option.map_eq_some_iff.mpr ⟨t, ht1, hEq⟩
  | _ =>
    unfold DependentJudgments.Objects.read at h ⊢
    obtain ⟨t, ht, hEq⟩ := Option.map_eq_some_iff.mp h
    exact Option.map_eq_some_iff.mpr ⟨t, viewExtends_expressionAt hExt (some a) _ _ ht, hEq⟩

theorem valid_of_rulesRenaming_id {e0 e1 : DependentJudgments.Entry}
    (hRen : TypedEquality.RulesRenaming (DependentJudgments.rules e0) (DependentJudgments.rules e1) id)
    {fs : List DependentJudgments.Check} (h : DependentJudgments.Valid e0 fs) :
    DependentJudgments.Valid e1 fs := by
  have hCtxId : ∀ {m : Nat} (Γ : DependentJudgments.Context m), Γ.mapConst id = Γ := fun Γ =>
    Ctx.mapConst_id Γ
  have hTmId : ∀ {m : Nat} (t : DependentJudgments.Term m), t.mapConst id = t := fun t =>
    Tm.mapConst_id t
  intro q hq
  have h0 := h q hq
  cases q with
  | scope Γ =>
    rw [DependentFormation.answers_iff] at h0 ⊢
    change FormationSensitive.ContextFormation (DependentJudgments.rules e0) Γ at h0
    change FormationSensitive.ContextFormation (DependentJudgments.rules e1) Γ
    have h1 := FormationSensitive.ContextFormation.mapConst hRen h0
    rwa [hCtxId] at h1
  | field Γ t a =>
    rw [DependentFormation.answers_iff] at h0 ⊢
    change FormationSensitive.Judgment (DependentJudgments.rules e0) Γ t a at h0
    change FormationSensitive.Judgment (DependentJudgments.rules e1) Γ t a
    have h1 := FormationSensitive.ContextFormation.mapConst hRen h0.1
    have h2 := FormationSensitive.Typing.mapConst hRen h0.2
    rw [hCtxId] at h1
    rw [hCtxId, hTmId, hTmId] at h2
    exact ⟨h1, h2⟩

/-- Computable equality of the `readCall`-relevant fields of two judgment declarations. -/
def sameDeclShape (x y : DependentJudgments.Declaration) : Bool :=
  x.header.name == y.header.name &&
  if h : x.count = y.count then decide (h ▸ x.telescope = y.telescope) else false

theorem sameDeclShape_spec {x y : DependentJudgments.Declaration}
    (h : sameDeclShape x y = true) :
    x.header.name = y.header.name ∧
    ∃ hc : x.count = y.count, hc ▸ x.telescope = y.telescope := by
  unfold sameDeclShape at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  split at h2
  · rename_i hc
    exact ⟨h1, hc, of_decide_eq_true h2⟩
  · cases h2

/-- Computable check that `ds1` prepends `k` disjoint judgment declarations before a
shape-identical copy of `ds0`. -/
def judgmentsShifted (k : Nat) (ds0 ds1 : DependentJudgments.Signature) : Bool :=
  ds1.length == k + ds0.length &&
  (ds1.take k).all (fun x => ds0.all (fun y => x.header.name != y.header.name)) &&
  (ds0.zip (ds1.drop k)).all fun (x, y) => sameDeclShape x y

private theorem findIdx_append_of_prefix_false {α : Type} (p : α → Bool)
    (pref tail : List α) (hPref : ∀ x ∈ pref, p x = false) :
    (pref ++ tail).findIdx p = pref.length + tail.findIdx p := by
  induction pref with
  | nil => simp
  | cons x xs ih =>
    have hx : p x = false := hPref x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => hPref y (List.mem_cons_of_mem _ hy))
    simp only [List.cons_append, List.findIdx_cons, hx, Bool.false_eq_true, ↓reduceIte, hxs,
      List.length_cons]
    omega

/-- Shift template mapping `ds0` into `ds1` at offset `k` when `judgmentsShifted k ds0 ds1 = true`. -/
def shiftTemplates (k : Nat) {ds0 ds1 : DependentJudgments.Signature}
    (hShift : judgmentsShifted k ds0 ds1 = true) :
    DependentJudgments.Templates ds0 ds1 where
  names := id
  body i := by
    have hLen : ds1.length = k + ds0.length := by
      unfold judgmentsShifted at hShift
      simp only [Bool.and_eq_true, beq_iff_eq] at hShift
      exact hShift.1.1
    have hShape : sameDeclShape (ds0.get i) (ds1.get ⟨k + i.val, by omega⟩) = true := by
      unfold judgmentsShifted at hShift
      simp only [Bool.and_eq_true, List.all_eq_true] at hShift
      have hMem : (ds0.get i, ds1.get ⟨k + i.val, by omega⟩) ∈ ds0.zip (ds1.drop k) := by
        rw [List.mem_iff_getElem]
        refine ⟨i.val, by simp [hLen], ?_⟩
        simp [List.getElem_zip, List.getElem_drop]
      exact hShift.2 _ hMem
    have hCnt : (ds1.get ⟨k + i.val, by omega⟩).count = (ds0.get i).count :=
      (sameDeclShape_spec hShape).2.1.symm
    exact ⟨⟨k + i.val, by omega⟩, fun j => Tm.var ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hCnt⟩⟩

private theorem readTelescope_cast {e : DependentJudgments.Entry} {m k1 k2 : Nat}
    {scope : DependentJudgments.Names m} {Δ1 : DependentJudgments.Context k1}
    {Δ2 : DependentJudgments.Context k2} {args : List Pattern}
    (hc : k1 = k2) (hΔ : hc ▸ Δ1 = Δ2) :
    DependentJudgments.readTelescope e scope Δ1 Fin.elim0 args =
    DependentJudgments.readTelescope e scope Δ2 Fin.elim0 args := by
  subst hc; subst hΔ; rfl

private theorem vector_cast {m k1 k2 : Nat} {xs : List (DependentJudgments.Term m)}
    {σ : DependentJudgments.Assignment k1 m}
    (hc : k1 = k2) (hVec : DependentJudgments.vector k1 xs = some σ) :
    DependentJudgments.vector k2 xs =
      some (fun j : Fin k2 => σ ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hc.symm⟩) := by
  subst hc; exact hVec

theorem judgmentsShifted_readCall {k : Nat} {e0 e1 : DependentJudgments.Entry}
    {ds0 ds1 : DependentJudgments.Signature}
    (hView : viewExtends e0 e1 = true)
    (hShift : judgmentsShifted k ds0 ds1 = true)
    {m : Nat} (rel : String) (args : List Pattern) (c : DependentJudgments.Call ds0 m)
    (h : DependentJudgments.readCall e0 ds0 (fun _ => none) ⟨rel, args⟩ = some c) :
    DependentJudgments.readCall e1 ds1 (fun _ => none) ⟨rel, args⟩ =
      some ((shiftTemplates k hShift).call c) := by
  have hShift' := hShift
  unfold judgmentsShifted at hShift'
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne] at hShift'
  obtain ⟨⟨hLen, hDisj⟩, hZip⟩ := hShift'
  unfold DependentJudgments.readCall at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i hLt
    simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨xs, hTele, σ, hVec, rfl⟩ := h
    have hRelAt : (ds0.get ⟨ds0.findIdx (fun d => d.header.name == rel), hLt⟩).header.name = rel := by
      have hSat : (fun d : DependentJudgments.Declaration => d.header.name == rel)
          (ds0[ds0.findIdx (fun d => d.header.name == rel)]'hLt) = true :=
        List.findIdx_getElem (w := hLt)
      exact beq_iff_eq.mp hSat
    have hSplit : ds1 = ds1.take k ++ ds1.drop k := (List.take_append_drop k ds1).symm
    have hTakeLen : (ds1.take k).length = k := by simp [hLen]
    have hPrefFalse : ∀ x ∈ ds1.take k, (x.header.name == rel) = false := by
      intro x hx
      rw [beq_eq_false_iff_ne, ← hRelAt]
      exact hDisj x hx _ (List.get_mem ds0 _)
    have hDropNames : (ds1.drop k).map (fun d => d.header.name == rel) =
        ds0.map (fun d => d.header.name == rel) := by
      apply List.ext_getElem (by simp [hLen])
      intro j hj1 hj0
      have hj0' : j < ds0.length := by simpa using hj0
      have hj1' : j < (ds1.drop k).length := by simpa using hj1
      simp only [List.getElem_map]
      have hMem : (ds0[j]'hj0', (ds1.drop k)[j]'hj1') ∈ ds0.zip (ds1.drop k) := by
        rw [List.mem_iff_getElem]
        exact ⟨j, by simp [hLen]; exact hj0', by simp [List.getElem_zip]⟩
      have hNm := (sameDeclShape_spec (hZip _ hMem)).1
      rw [hNm]
    have hDropFind : (ds1.drop k).findIdx (fun d => d.header.name == rel) =
        ds0.findIdx (fun d => d.header.name == rel) := by
      have h1 : ∀ l : List DependentJudgments.Declaration,
          l.findIdx (fun d => d.header.name == rel) =
          (l.map (fun d => d.header.name == rel)).findIdx id := fun l => by
        induction l with
        | nil => rfl
        | cons a as ih =>
          rw [List.map_cons, List.findIdx_cons, List.findIdx_cons, ih]
          rfl
      rw [h1, h1, hDropNames]
    have hFindEq : ds1.findIdx (fun d => d.header.name == rel) =
        k + ds0.findIdx (fun d => d.header.name == rel) := by
      conv_lhs => rw [hSplit]
      rw [findIdx_append_of_prefix_false _ _ _ hPrefFalse, hTakeLen, hDropFind]
    have hLt1 : ds1.findIdx (fun d => d.header.name == rel) < ds1.length := by omega
    rw [dite_eq_left hLt1]
    let idx0 : Fin ds0.length := ⟨ds0.findIdx (fun d => d.header.name == rel), hLt⟩
    let idx1 : Fin ds1.length := ⟨ds1.findIdx (fun d => d.header.name == rel), hLt1⟩
    have hIdx1Val : idx1 = ⟨k + idx0.val, by omega⟩ := Fin.ext hFindEq
    have hMem01 : (ds0.get idx0, ds1.get idx1) ∈ ds0.zip (ds1.drop k) := by
      rw [List.mem_iff_getElem]
      refine ⟨idx0.val, by simp [hLen], ?_⟩
      simp [List.getElem_zip, List.getElem_drop, idx1, hFindEq, idx0]
    obtain ⟨_, hCntEq, hTeleEq⟩ := sameDeclShape_spec (hZip _ hMem01)
    have hTele1 : DependentJudgments.readTelescope e1 (fun _ => none) (ds1.get idx1).telescope
        Fin.elim0 args = some xs := by
      rw [← readTelescope_cast hCntEq hTeleEq]
      exact viewExtends_readTelescope hView (fun _ => none) (ds0.get idx0).telescope Fin.elim0 args hTele
    have hVec1 : DependentJudgments.vector (ds1.get idx1).count xs =
        some (fun j : Fin (ds1.get idx1).count => σ ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hCntEq.symm⟩) :=
      vector_cast hCntEq hVec
    have hCallEq : DependentJudgments.Call.mk idx1
        (fun j : Fin (ds1.get idx1).count => σ ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hCntEq.symm⟩) =
        (shiftTemplates k hShift).call ⟨idx0, σ⟩ := by
      unfold DependentJudgments.Templates.call DependentJudgments.Templates.arguments shiftTemplates
      dsimp only
      generalize hI1 : idx1 = idx1' at hIdx1Val hCntEq ⊢
      subst hIdx1Val
      congr 1
      funext j
      exact (Tm.mapConst_id _).symm
    change (DependentJudgments.readTelescope e1 (fun _ => none) (ds1.get idx1).telescope Fin.elim0 args >>=
      fun xs => DependentJudgments.vector (ds1.get idx1).count xs >>=
      fun τ => some (DependentJudgments.Call.mk idx1 τ)) = some ((shiftTemplates k hShift).call ⟨idx0, σ⟩)
    simp only [hTele1, hVec1, bind, Option.bind_some, hCallEq]
  · cases h

/-! ## Unconditional equation support via `DeterminedReadings.equations` -/

theorem bodyTrace_nil_of_empty {l : LanguageDef} {initial final : Bindings}
    {p : ConversionReads.Ports} (h : ConversionReads.BodyTrace l [] initial final p) :
    final = initial ∧ p = .nil := by
  rcases h with ⟨ev, hRun, hRec, hPairs⟩
  simp only [CallFirings.visit, CallConversion.nested] at hRun
  cases hRun
  cases p
  cases hRec
  cases hPairs
  exact ⟨rfl, rfl⟩

/-- If every equation ordinal of `l0` has determined visits via `DeterminedReadings.equations`,
and every such visit maps to a visit in `l1` with identical compiled `EquationFirings.Reading`
and empty premise tests on both orientations, then `ResolvedEquations.equality` transports
identically across stages. -/
theorem resolvedEquality_of_determined_unconditional
    {lit0 l0 lit1 l1 : LanguageDef}
    {R0 : TypedOccurrenceReader.Reading l0} {R1 : TypedOccurrenceReader.Reading l1}
    {env0 env1 : RelationEnv}
    (hTerms : Terms .id l0 l1)
    (hDetermined : ∀ i : Fin l0.equations.length,
      ∃ rows, DeterminedReadings.equations lit0 R0 i = some rows ∧
        ∀ v ∈ rows, ∃ v' : ResolvedEquations.Visit lit1 R1,
          v'.compiled = v.compiled ∧
          ∀ side : ScopedEquationExecution.Orientation,
            match v.compiled.atSide side with
            | .disabled => True
            | .rule _ code => code.tests = []
            | .scoped _ _ _ tests _ => tests = []) :
    ∀ {x y : Pattern},
      (ResolvedEquations.equality lit0 R0 env0).r x y →
      (ResolvedEquations.equality lit1 R1 env1).r x y := by
  intro x y ⟨D, hD⟩
  rw [← equivalent_fixed] at hD
  change Relation.EqvGen _ x y at hD
  induction hD with
  | refl => exact (ResolvedEquations.equality lit1 R1 env1).iseqv.refl _
  | symm _ _ _ ih => exact (ResolvedEquations.equality lit1 R1 env1).iseqv.symm ih
  | trans _ _ _ _ _ ih1 ih2 => exact (ResolvedEquations.equality lit1 R1 env1).iseqv.trans ih1 ih2
  | rel a b edge =>
    cases edge with
    | apply c arg =>
      apply resolvedEquality_fill (base := lit1) (R := R1) (env := env1) (c := c)
      rcases arg with hStruct | ⟨e, hMemE, side, d, hInst⟩
      · refine ⟨⟨[], []⟩, ?_⟩
        rw [← equivalent_fixed]
        have hTermsD : Terms .id D.language (⟨[], []⟩ : ResolvedEquations.Tables lit1 R1).language := hTerms
        have hS := hTermsD.structural hStruct
        exact Relation.EqvGen.rel _ _
          (EquationClosure.Edge.apply .hole (.inl (by simpa only [mapPattern_id] using hS)))
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hMemE
        obtain ⟨rows, hDet, hMap⟩ := hDetermined v.offer.position
        have hvMem : v ∈ rows := (DeterminedReadings.equation_mem lit0 R0 hDet v).mpr rfl
        obtain ⟨v', hComp, hEmpty⟩ := hMap v hvMem
        obtain ⟨p, ⟨hFire⟩, _⟩ := (v.ports_iff env0 D.language _ side d _ _).mp hInst
        let B1 : ResolvedEquations.Tables lit1 R1 := ⟨[v'], []⟩
        refine ⟨B1, ?_⟩
        rw [← equivalent_fixed]
        refine Relation.EqvGen.rel _ _ (.apply .hole (.inr ⟨v'.law, List.mem_cons_self .., side, d, ?_⟩))
        apply (v'.ports_iff env1 B1.language _ side d _ _).mpr
        have hSideEq : v'.compiled.atSide side = v.compiled.atSide side := by rw [hComp]
        rw [hSideEq]
        have hNoTests := hEmpty side
        generalize hRd : v.compiled.atSide side = rd at hFire hNoTests ⊢
        cases hFire with
        | plain hSrc hTgt hHit hBody hOut =>
          dsimp only at hNoTests
          rw [hNoTests] at hBody
          obtain ⟨rfl, rfl⟩ := bodyTrace_nil_of_empty hBody
          refine ⟨.nil, ⟨.plain hSrc hTgt hHit ?_ hOut⟩, ConversionReads.Ports.empty⟩
          rw [hNoTests]
          exact ⟨[Hosting.Premises.CallReturn.Event.yield (Sum.inr _)], .yield (Sum.inr _), rfl, rfl⟩
        | direct hSrc hTgt hHit hEmp hOut =>
          exact ⟨.nil, ⟨.direct hSrc hTgt hHit hEmp hOut⟩, ConversionReads.Ports.empty⟩
        | «scoped» _ _ _ hCond _ _ _ =>
          dsimp only at hNoTests
          rw [hNoTests] at hCond
          cases hCond

/-! ## Forced `extra` sorts via `ParametricSource.reconstruct` & unique visits -/

theorem sortExpr_toTypeExpr?_ofTypeExpr {V : Type} (t : TypeExpr) :
    (SortExpr.ofTypeExpr (V := V) t).toTypeExpr? = some t := by
  induction t with
  | base c => rfl
  | arrow a b iha ihb => simp [SortExpr.ofTypeExpr, SortExpr.toTypeExpr?, iha, ihb]
  | multiBinder a iha => simp [SortExpr.ofTypeExpr, SortExpr.toTypeExpr?, iha]
  | collection k a iha => simp [SortExpr.ofTypeExpr, SortExpr.toTypeExpr?, iha]

theorem ordinarySort_inj {H : Sorts} {t1 t2 : TypeExpr} {s : Ty H (Parameter [])}
    (h1 : ParametricImports.ordinarySort H t1 = .ok s)
    (h2 : ParametricImports.ordinarySort H t2 = .ok s) : t1 = t2 := by
  unfold ParametricImports.ordinarySort at h1 h2
  dsimp only at h1 h2
  split at h1
  · split at h2
    · have hEq : SortExpr.ofTypeExpr (V := Parameter []) t1 = SortExpr.ofTypeExpr t2 :=
        congrArg Ty.expr ((Except.ok.inj h1).trans (Except.ok.inj h2).symm)
      have hRT := congrArg SortExpr.toTypeExpr? hEq
      rw [sortExpr_toTypeExpr?_ofTypeExpr, sortExpr_toTypeExpr?_ofTypeExpr] at hRT
      exact Option.some.inj hRT
    · cases h2
  · cases h1

theorem ordinarySort_eq_of_toTypeExpr? {H : Sorts} {t : TypeExpr} {s : Ty H (Parameter [])}
    (h : ParametricImports.ordinarySort H t = .ok s) : s.expr.toTypeExpr? = some t := by
  unfold ParametricImports.ordinarySort at h
  dsimp only at h
  split at h
  · cases Except.ok.inj h
    exact sortExpr_toTypeExpr?_ofTypeExpr t
  · cases h

private theorem bind_ok_except {α β : Type} {m : Except String α} {f : α → Except String β} {b : β}
    (h : (m >>= f) = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem reconstruct_rewriting_left {H : Sorts} {V : Type} [DecidableEq V]
    {d : ParametricDecode.Declarations H} {s : ParametricDecode.Rule (Ty H V)}
    {ts : List (Ty H V)} {b : TypedOccurrenceReader.Components (ParametricSource.environment d s)}
    {l r : Pattern} (hGoal : s.goal = .rewriting l r)
    (hRec : TypedOccurrenceReader.reconstruct d s ts = .ok b) :
    ∃ st1 v st2,
      (ParametricSource.body (ParametricSource.environment d s) [] l).run st1 = .ok (v, st2) := by
  unfold TypedOccurrenceReader.reconstruct at hRec
  dsimp only at hRec
  obtain ⟨⟨res, rest⟩, hRun, _⟩ := bind_ok_except hRec
  simp only [StateT.run_bind] at hRun
  obtain ⟨⟨ps, st1⟩, _, hConcBind⟩ := bind_ok_except hRun
  obtain ⟨⟨conc, st3⟩, hConc, _⟩ := bind_ok_except hConcBind
  rw [hGoal] at hConc
  unfold ParametricSource.conclusion at hConc
  simp only [StateT.run_bind] at hConc
  obtain ⟨⟨v, st2⟩, hL, _⟩ := bind_ok_except hConc
  exact ⟨st1, v, st2, hL⟩

private theorem pack_cons_inv {H : Sorts} {V : Type} [DecidableEq V]
    {d : ParametricDecode.Declarations H} {E : ParametricSource.Environment d V}
    {Γ : List (Ty H V)} {s : Ty H V} {ps : List (Mettapedia.OSLF.Binding.MetaArity (ParametricSource.terms E))}
    {v : ParametricSource.Typed E Γ} {vs : List (ParametricSource.Typed E Γ)} {args}
    (h : ParametricSource.pack (E := E) (Γ := Γ) (([], s) :: ps) (v :: vs) = .ok args) :
    v.1 = s ∧ ∃ args', ParametricSource.pack (E := E) (Γ := Γ) ps vs = .ok args' := by
  have hUnb : ParametricSource.unbind E 0 v = .ok ⟨[], v⟩ := rfl
  rw [ParametricSource.pack] at h
  dsimp only [List.length_nil] at h
  rw [hUnb] at h
  dsimp only [bind, Except.bind] at h
  rw [dite_eq_left rfl] at h
  obtain ⟨u, hExp, hRestBind⟩ := bind_ok_except h
  unfold ParametricSource.expect at hExp
  split at hExp
  · rename_i hEq
    obtain ⟨args', hRest, _⟩ := bind_ok_except hRestBind
    exact ⟨hEq, args', hRest⟩
  · cases hExp

private theorem telescope_of_nil {H : Sorts} {V : Type} {n : Nat} {t : Ty H V}
    (h : (ParametricSource.telescope n t).1 = []) :
    (ParametricSource.telescope n t).2 = t := by
  cases n with
  | zero => rfl
  | succ m =>
    rcases t with ⟨e, he⟩
    cases e <;> simp [ParametricSource.telescope] at h ⊢

private theorem pack_nil_inv {H : Sorts} {V : Type} [DecidableEq V]
    {d : ParametricDecode.Declarations H} {E : ParametricSource.Environment d V}
    {Γ : List (Ty H V)} {ps : List (Mettapedia.OSLF.Binding.MetaArity (ParametricSource.terms E))} {args}
    (h : ParametricSource.pack (E := E) (Γ := Γ) ps [] = .ok args) :
    ps = [] := by
  cases ps with
  | nil => rfl
  | cons p ps' => cases h

private theorem formal_zero_type {H : Sorts} {V : Type} [DecidableEq V]
    {d : ParametricDecode.Declarations H} {E : ParametricSource.Environment d V}
    {Γ : List (Ty H V)} {i : Fin E.context.length}
    {vals : List (ParametricSource.Typed E Γ)} {v : ParametricSource.Typed E Γ}
    (hDep : (E.dependencies.lookup (E.context.get i).1).getD 0 = 0)
    (h : ParametricSource.formal (E := E) i vals = .ok v) :
    v.1 = (E.context.get i).2 := by
  unfold ParametricSource.formal at h
  obtain ⟨args, _, hPure⟩ := bind_ok_except h
  dsimp only [pure, Except.pure] at hPure
  cases hPure
  change (ParametricSource.arity E (E.context.get i)).2 = (E.context.get i).2
  simp only [ParametricSource.arity, List.get_eq_getElem] at hDep ⊢
  cases hLk : E.dependencies.lookup E.context[i.val].1 with
  | none => rfl
  | some n =>
    rw [hLk] at hDep
    cases hDep
    rfl

private theorem formal_nil_type {H : Sorts} {V : Type} [DecidableEq V]
    {d : ParametricDecode.Declarations H} {E : ParametricSource.Environment d V}
    {Γ : List (Ty H V)} {i : Fin E.context.length} {v : ParametricSource.Typed E Γ}
    (h : ParametricSource.formal (E := E) i [] = .ok v) :
    v.1 = (E.context.get i).2 := by
  unfold ParametricSource.formal at h
  obtain ⟨args, hPack, hPure⟩ := bind_ok_except h
  dsimp only [pure, Except.pure] at hPure
  cases hPure
  have hPsNil : ((ParametricSource.frame E).arity i).1.map (fun t => ([], t)) = [] := pack_nil_inv hPack
  have hAr1 : (ParametricSource.arity E (E.context.get i)).1 = [] := by
    have := List.map_eq_nil_iff.mp hPsNil
    simpa [ParametricSource.frame] using this
  change (ParametricSource.arity E (E.context.get i)).2 = (E.context.get i).2
  unfold ParametricSource.arity at hAr1 ⊢
  cases hLk : E.dependencies.lookup (E.context.get i).1 with
  | none => rfl
  | some n =>
    rw [hLk] at hAr1
    exact telescope_of_nil hAr1

private theorem occurrence_zero_type {H : Sorts} {V : Type} [DecidableEq V]
    {d : ParametricDecode.Declarations H} {E : ParametricSource.Environment d V}
    {Γ : List (Ty H V)} {outside : Nat} {i : Fin E.context.length}
    {vals : List (ParametricSource.Typed E Γ)} {v : ParametricSource.Typed E Γ}
    (hDep : (E.dependencies.lookup (E.context.get i).1).getD 0 = 0)
    (h : ParametricSource.occurrence (E := E) outside i vals = .ok v) :
    v.1 = (E.context.get i).2 := by
  unfold ParametricSource.occurrence at h
  dsimp only at h
  split at h
  · exact formal_zero_type hDep h
  · split at h
    · obtain ⟨actual, _, hForm⟩ := bind_ok_except h
      exact formal_zero_type hDep hForm
    · cases h

private theorem occurrence_nil_type {H : Sorts} {V : Type} [DecidableEq V]
    {d : ParametricDecode.Declarations H} {E : ParametricSource.Environment d V}
    {Γ : List (Ty H V)} {outside : Nat} {i : Fin E.context.length}
    {v : ParametricSource.Typed E Γ}
    (h : ParametricSource.occurrence (E := E) outside i [] = .ok v) :
    v.1 = (E.context.get i).2 := by
  unfold ParametricSource.occurrence at h
  dsimp only at h
  cases hLk : E.dependencies.lookup (E.context.get i).1 with
  | some n =>
    simp only [hLk, Option.isSome_some, ↓reduceIte] at h
    exact formal_nil_type h
  | none =>
    simp only [hLk, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · obtain ⟨actual, _, hForm⟩ := bind_ok_except h
      exact formal_zero_type (by rw [hLk]; rfl) hForm
    · cases h

private theorem descend_fvar_type {H : Sorts} {V : Type} [DecidableEq V]
    {d : ParametricDecode.Declarations H} {E : ParametricSource.Environment d V}
    {tail} {x : String} {i : Fin E.context.length} {st1 st2} {v : ParametricSource.Typed E []}
    (hPos : ParametricSource.position (fun p => p.1 == x) E.context = some i)
    (h : (ParametricSource.descend E 0 tail [] (.fvar x)).run st1 = .ok (v, st2)) :
    v.1 = (E.context.get i).2 := by
  unfold ParametricSource.descend at h
  simp only [hPos] at h
  cases hOcc : ParametricSource.occurrence (E := E) 0 i [] with
  | error _ => rw [hOcc] at h; cases h
  | ok u =>
    rw [hOcc] at h
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj h)
    exact occurrence_nil_type hOcc

private theorem remainder_zero_type {H : Sorts} {V : Type} [DecidableEq V]
    {d : ParametricDecode.Declarations H} {E : ParametricSource.Environment d V}
    {x : String} {i : Fin E.context.length} {st1 st2} {v : ParametricSource.Typed E []}
    (hPos : ParametricSource.position (fun p => p.1 == x) E.context = some i)
    (hDep : (E.dependencies.lookup (E.context.get i).1).getD 0 = 0)
    (h : (ParametricSource.remainder E [] 0 [] [] x).run st1 = .ok (v, st2)) :
    v.1 = (E.context.get i).2 := by
  unfold ParametricSource.remainder at h
  simp only [StateT.run_bind, StateT.run_get, StateT.run_modify] at h
  obtain ⟨⟨s0, st0⟩, _, h1⟩ := bind_ok_except h
  obtain ⟨⟨⟨args, rest⟩, st1'⟩, _, h1b⟩ := bind_ok_except h1
  obtain ⟨⟨_, stM⟩, _, h1c⟩ := bind_ok_except h1b
  obtain ⟨⟨vals, stMid⟩, _, h2⟩ := bind_ok_except h1c
  unfold ParametricSource.resolve at h2
  simp only [List.length_nil, Nat.sub_self, List.replicate_zero, List.nil_append,
    List.findIdx?_nil, hPos] at h2
  cases hOcc : ParametricSource.occurrence (E := E) 0 i vals with
  | error _ => rw [hOcc] at h2; cases h2
  | ok u =>
    rw [hOcc] at h2
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj h2)
    exact occurrence_zero_type hDep hOcc

private theorem under_premiseUses {H : Sorts} {frame : ReferenceStep.Frame}
    {ctx : CaptureContexts.Context} {active : List TypeExpr}
    {p : Premise} {h h' : ParametricDecode.Hypothesis (Ty H (Parameter []))}
    {scope : List (Option String)}
    (ok : CaptureContexts.under H frame ctx active p h = .ok h') :
    ParametricSource.premiseUses scope h' = ParametricSource.premiseUses scope h := by
  induction p generalizing frame ctx active h h' scope with
  | congruence s t =>
    cases h with
    | proving kind bs ends l r =>
      cases kind with
      | holds k =>
        cases k with
        | step =>
          cases bs with
          | nil =>
            unfold CaptureContexts.under at ok
            dsimp only at ok
            obtain ⟨bs', _, ok1⟩ := bind_ok_except ok
            split at ok1
            · cases hM : bs'.mapM (ParametricImports.ordinarySort H) with
              | error _ => rw [hM] at ok1; cases ok1
              | ok sorts =>
                rw [hM] at ok1
                dsimp only [pure, Except.pure] at ok1
                cases ok1; rfl
            · cases ok1
          | cons _ _ =>
            unfold CaptureContexts.under at ok
            dsimp only [pure, Except.pure] at ok
            cases ok; rfl
        | _ =>
          unfold CaptureContexts.under at ok
          dsimp only [pure, Except.pure] at ok
          cases ok; rfl
      | _ =>
        unfold CaptureContexts.under at ok
        dsimp only [pure, Except.pure] at ok
        cases ok; rfl
    | _ =>
      unfold CaptureContexts.under at ok
      dsimp only [pure, Except.pure] at ok
      cases ok; rfl
  | scopedStep s =>
    cases h with
    | proving kind bs ends l r =>
      cases kind with
      | holds k =>
        cases k with
        | step =>
          unfold CaptureContexts.under at ok
          dsimp only at ok
          split at ok
          · cases hM : active.mapM (ParametricImports.ordinarySort H) with
            | error _ => rw [hM] at ok; cases ok
            | ok sorts =>
              rw [hM] at ok
              dsimp only [pure, Except.pure] at ok
              cases ok; rfl
          · cases ok
        | _ =>
          unfold CaptureContexts.under at ok
          dsimp only [pure, Except.pure] at ok
          cases ok; rfl
      | _ =>
        unfold CaptureContexts.under at ok
        dsimp only [pure, Except.pure] at ok
        cases ok; rfl
    | _ =>
      unfold CaptureContexts.under at ok
      dsimp only [pure, Except.pure] at ok
      cases ok; rfl
  | forAll c x body ih =>
    cases h with
    | each nm y q =>
      unfold CaptureContexts.under at ok
      dsimp only at ok
      split at ok
      · cases hCb : CaptureContexts.combine active ((ctx.lookup c).getD []) with
        | error _ => rw [hCb] at ok; cases ok
        | ok act' =>
          rw [hCb] at ok
          dsimp only [bind, Except.bind] at ok
          cases hUn : CaptureContexts.under H (ReferenceStep.Inputs.schematic.localSites frame c x body)
              ((x, (ctx.lookup c).getD []) :: ctx) act' body q with
          | error _ => rw [hUn] at ok; cases ok
          | ok q' =>
            rw [hUn] at ok
            dsimp only [bind, Except.bind, pure, Except.pure] at ok
            cases ok
            simp only [ParametricSource.premiseUses]
            exact ih hUn
      · cases ok
    | _ =>
      unfold CaptureContexts.under at ok
      dsimp only [pure, Except.pure] at ok
      cases ok; rfl
  | freshness _ | relationQuery _ _ =>
    unfold CaptureContexts.under at ok
    dsimp only [pure, Except.pure] at ok
    cases ok; rfl

private theorem hypotheses_premiseUses {H : Sorts} {frame : ReferenceStep.Frame}
    {ctx : CaptureContexts.Context} {ps : List Premise}
    {hs hs' : List (ParametricDecode.Hypothesis (Ty H (Parameter [])))}
    {scope : List (Option String)}
    (ok : CaptureContexts.hypotheses H frame ctx ps hs = .ok hs') :
    ParametricSource.premisesUses scope hs' = ParametricSource.premisesUses scope hs := by
  induction ps generalizing frame hs hs' with
  | nil =>
    cases hs with
    | nil =>
      unfold CaptureContexts.hypotheses at ok
      dsimp only [pure, Except.pure] at ok
      cases ok; rfl
    | cons _ _ => cases ok
  | cons p ps ih =>
    cases hs with
    | nil => cases ok
    | cons h hs =>
      unfold CaptureContexts.hypotheses at ok
      obtain ⟨h', hh', ok1⟩ := bind_ok_except ok
      obtain ⟨hs'', hhs'', ok2⟩ := bind_ok_except ok1
      dsimp only [pure, Except.pure] at ok2
      cases ok2
      simp only [ParametricSource.premisesUses, under_premiseUses hh', ih hhs'']

private theorem lookup_map_zero {α : Type} [BEq α] (xs : List α) (k : α) :
    ((xs.map fun x => (x, 0)).lookup k).getD 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.lookup_cons]
    cases k == a <;> simp [ih]

private theorem dependencies_zero_of_no_uses {S : Type} {r : ParametricDecode.Rule S}
    (hBind : r.bindings = none) (hPrem : ParametricSource.premisesUses [] r.hypotheses = [])
    (hGoal : ParametricSource.goalUses r.goal = []) (k : String) :
    ((ParametricSource.dependencies r).lookup k).getD 0 = 0 := by
  unfold ParametricSource.dependencies
  simp only [hBind, hPrem, hGoal, List.nil_append]
  have hMap : ((r.context.filter fun p => ParametricSource.callerParameter r p.1).map fun x => (x.1, 0)) =
      ((r.context.filter fun p => ParametricSource.callerParameter r p.1).map Prod.fst).map fun x => (x, 0) := by
    rw [List.map_map]; rfl
  rw [hMap]
  exact lookup_map_zero _ k

private theorem declared_mono_arity {H : Sorts} {V : Type}
    {d : ParametricDecode.Declarations H} {label : String} {i : Fin d.constructors.length}
    {st1 st2} {op : Constructor.Operator (ParametricSource.constructors d) V}
    (hPos : ParametricSource.position (fun c => c.body.label == label) d.constructors = some i)
    (h : (ParametricSource.declared d label).run st1 = .ok (op, st2)) :
    ∃ σ, op = .declared ⟨.inl i, σ⟩ ∧
      op.arity = (d.constructors.get i).body.fields.map fun p =>
        (p.binders.map (fun b => b.2.subst σ), p.body.subst σ) := by
  unfold ParametricSource.declared at h
  simp only [hPos, StateT.run_bind] at h
  obtain ⟨⟨σ, st'⟩, _, hEq⟩ := bind_ok_except h
  cases Except.ok.inj hEq
  refine ⟨σ, rfl, ?_⟩
  simp [Constructor.Operator.arity, Occurrence.arity, Occurrence.fields,
    ParametricSource.constructors, CollectionSplices.extend, Schemes.ofList,
    Field.arity, Field.map, List.map_map, Function.comp_def]

/-- Compute the closed field types (with empty binders) of a monomorphic constructor in `d`. -/
def monoConstructorFields {H : Sorts} (d : ParametricDecode.Declarations H) (label : String) :
    Option (List (Ty H (Parameter []))) := do
  let i ← ParametricSource.position (fun c => c.body.label == label) d.constructors
  let s := d.constructors.get i
  guard s.names.isEmpty
  s.body.fields.mapM fun fld => do
    guard fld.binders.isEmpty
    let some t := fld.body.expr.toTypeExpr? | none
    (ParametricImports.ordinarySort H t).toOption

private theorem ty_subst_ordinary_eq {H : Sorts} {V : Type} {t : TypeExpr}
    {a : Ty H V} {b : Ty H (Parameter [])} (σ : V → Ty H (Parameter []))
    (hTo : a.expr.toTypeExpr? = some t)
    (hOrd : ParametricImports.ordinarySort H t = .ok b) :
    a.subst σ = b := by
  have hExpr : a.expr = SortExpr.ofTypeExpr t := by
    have hAux : ∀ (e : SortExpr V) (t : TypeExpr),
        e.toTypeExpr? = some t → e = SortExpr.ofTypeExpr t := by
      intro e
      induction e using SortExpr.structuralCases with
      | variableCase x => intro t h; cases h
      | constructorCase c xs ih =>
        intro t h
        cases xs with
        | nil =>
          simp only [SortExpr.toTypeExpr?, Option.some.injEq] at h
          subst h; rfl
        | cons _ _ => simp [SortExpr.toTypeExpr?] at h
      | arrowCase a b iha ihb =>
        intro t h
        simp only [SortExpr.toTypeExpr?, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨ta, hta, tb, htb, rfl⟩ := h
        rw [iha ta hta, ihb tb htb]; rfl
      | binderCase a iha =>
        intro t h
        simp only [SortExpr.toTypeExpr?, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨ta, hta, rfl⟩ := h
        rw [iha ta hta]; rfl
      | collectionCase k a iha =>
        intro t h
        simp only [SortExpr.toTypeExpr?, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨ta, hta, rfl⟩ := h
        rw [iha ta hta]; rfl
    exact hAux a.expr t hTo
  have hSubOfType : ∀ (t : TypeExpr),
      (SortExpr.ofTypeExpr (V := V) t).subst (fun x => (σ x).expr) = SortExpr.ofTypeExpr t := by
    intro t
    induction t with
    | base c => rfl
    | arrow u v ihu ihv => simp [SortExpr.ofTypeExpr, SortExpr.subst, ihu, ihv]
    | multiBinder u ihu => simp [SortExpr.ofTypeExpr, SortExpr.subst, ihu]
    | collection k u ihu => simp [SortExpr.ofTypeExpr, SortExpr.subst, ihu]
  apply Ty.ext
  change a.expr.subst (fun x => (σ x).expr) = b.expr
  rw [hExpr, hSubOfType]
  unfold ParametricImports.ordinarySort at hOrd
  dsimp only at hOrd
  split at hOrd
  · cases Except.ok.inj hOrd; rfl
  · cases hOrd

private theorem monoConstructorFields_spec {H : Sorts}
    {d : ParametricDecode.Declarations H} {label : String} {fs : List (Ty H (Parameter []))}
    (h : monoConstructorFields d label = some fs) :
    ∃ i : Fin d.constructors.length,
      ParametricSource.position (fun c => c.body.label == label) d.constructors = some i ∧
      (d.constructors.get i).names = [] ∧
      ∀ (σ : Parameter (d.constructors.get i).names → Ty H (Parameter [])),
        ((d.constructors.get i).body.fields.map fun p =>
          (p.binders.map (fun b => b.2.subst σ), p.body.subst σ)) =
        fs.map fun t => ([], t) := by
  unfold monoConstructorFields at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨i, hPos, _, hGuard, hMap⟩ := h
  have hNil : (d.constructors.get i).names = [] := by
    simp only [guard, pure] at hGuard
    split at hGuard
    · exact List.isEmpty_iff.mp ‹_›
    · cases hGuard
  refine ⟨i, hPos, hNil, fun σ => ?_⟩
  have hAll := List.mapM_eq_some_iff_forall₂.mp hMap
  have hCast : ∀ (xs : List (Parametric.Field (Ty H (Parameter (d.constructors.get i).names))))
      (ys : List (Ty H (Parameter []))),
      List.Forall₂ (fun fld y =>
        (do guard fld.binders.isEmpty
            let some t := fld.body.expr.toTypeExpr? | none
            (ParametricImports.ordinarySort H t).toOption) = some y) xs ys →
      xs.map (fun p => (p.binders.map (fun b => b.2.subst σ), p.body.subst σ)) =
      ys.map (fun t => ([], t)) := by
    intro xs ys hF
    induction hF with
    | nil => rfl
    | @cons fld y xs ys hHead _ ih =>
      simp only [List.map_cons, ih, List.cons.injEq, and_true, Prod.mk.injEq]
      simp only [guard, bind, pure, Option.bind_eq_some_iff] at hHead
      obtain ⟨_, hEmp, hRest⟩ := hHead
      have hBNil : fld.binders = [] := by
        split at hEmp
        · exact List.isEmpty_iff.mp ‹_›
        · cases hEmp
      refine ⟨by rw [hBNil]; rfl, ?_⟩
      cases hTo : fld.body.expr.toTypeExpr? with
      | none => rw [hTo] at hRest; cases hRest
      | some t =>
        rw [hTo] at hRest
        dsimp only at hRest
        cases hOrd : ParametricImports.ordinarySort H t with
        | error _ => rw [hOrd] at hRest; cases hRest
        | ok b =>
          rw [hOrd] at hRest
          have hby : b = y := Option.some.inj hRest
          subst hby
          exact ty_subst_ordinary_eq σ hTo hOrd
  exact hCast _ _ hAll

private theorem prepare_of_bindings_none {r : RewriteRule} {p : DeclaredApplications.Prepared}
    (hNoBind : r.bindings = none) (h : DeclaredApplications.prepare r = .ok p) :
    p = ⟨r, [], []⟩ := by
  unfold DeclaredApplications.prepare at h
  rw [hNoBind] at h
  exact (Except.ok.inj h).symm

private theorem pack_ok_cast {H : Sorts} {V : Type} [DecidableEq V]
    {d : ParametricDecode.Declarations H} {E : ParametricSource.Environment d V}
    {Γ : List (Ty H V)}
    {ps qs : List (Mettapedia.OSLF.Binding.MetaArity (ParametricSource.terms E))}
    {vs : List (ParametricSource.Typed E Γ)} {args}
    (hEq : ps = qs) (h : ParametricSource.pack (E := E) (Γ := Γ) ps vs = .ok args) :
    ∃ args', ParametricSource.pack (E := E) (Γ := Γ) qs vs = .ok args' := by
  subst hEq; exact ⟨args, h⟩

private theorem descendList_nil_inv {H : Sorts} {V : Type} [DecidableEq V]
    {d : ParametricDecode.Declarations H} {E : ParametricSource.Environment d V}
    {outside : Nat} {tail} {Γ : List (Ty H V)} {st st'} {vs : List (ParametricSource.Typed E Γ)}
    (h : (ParametricSource.descendList E outside tail Γ []).run st = .ok (vs, st')) :
    vs = [] ∧ st' = st := by
  unfold ParametricSource.descendList at h
  dsimp only [StateT.run, pure, Except.pure] at h
  cases h
  exact ⟨rfl, rfl⟩

private theorem descendList_cons_inv {H : Sorts} {V : Type} [DecidableEq V]
    {d : ParametricDecode.Declarations H} {E : ParametricSource.Environment d V}
    {outside : Nat} {tail} {Γ : List (Ty H V)} {p : Pattern} {ps : List Pattern}
    {st st'} {vals : List (ParametricSource.Typed E Γ)}
    (h : (ParametricSource.descendList E outside tail Γ (p :: ps)).run st = .ok (vals, st')) :
    ∃ v st1 vs,
      (ParametricSource.descend E outside tail Γ p).run st = .ok (v, st1) ∧
      (ParametricSource.descendList E outside tail Γ ps).run st1 = .ok (vs, st') ∧
      vals = v :: vs := by
  unfold ParametricSource.descendList at h
  simp only [StateT.run_bind] at h
  obtain ⟨⟨v, st1⟩, hv, hRest⟩ := bind_ok_except h
  obtain ⟨⟨vs, st2⟩, hvs, hPure⟩ := bind_ok_except hRest
  dsimp only [StateT.run, pure, Except.pure] at hPure
  cases hPure
  exact ⟨v, st1, vs, hv, hvs, rfl⟩

private theorem mapM_ordinarySort_cons {H : Sorts} {x : String} {u : TypeExpr}
    {rest : List (String × TypeExpr)} {out : List (String × Ty H (Parameter []))}
    (h : ((x, u) :: rest).mapM (fun p : String × TypeExpr =>
      match p with | (nm, t) => do
        let s ← ParametricImports.ordinarySort H t
        pure (nm, s)) = .ok out) :
    ∃ s outRest, ParametricImports.ordinarySort H u = .ok s ∧
      rest.mapM (fun p : String × TypeExpr =>
        match p with | (nm, t) => do
          let s ← ParametricImports.ordinarySort H t
          pure (nm, s)) = .ok outRest ∧
      out = (x, s) :: outRest := by
  rw [List.mapM_cons] at h
  obtain ⟨hd, hHd, hTail⟩ := bind_ok_except h
  obtain ⟨s, hOrd, hPure1⟩ := bind_ok_except hHd
  dsimp only [pure, Except.pure] at hPure1; cases hPure1
  obtain ⟨outRest, hRest, hPure2⟩ := bind_ok_except hTail
  dsimp only [pure, Except.pure] at hPure2; cases hPure2
  exact ⟨s, outRest, hOrd, hRest, rfl⟩

private theorem mapM_ordinarySort_nil {H : Sorts} {out : List (String × Ty H (Parameter []))}
    (h : ([] : List (String × TypeExpr)).mapM (fun p : String × TypeExpr =>
      match p with | (nm, t) => do
        let s ← ParametricImports.ordinarySort H t
        pure (nm, s)) = .ok out) : out = [] := by
  dsimp only [List.mapM_nil, pure, Except.pure] at h
  cases h; rfl

private theorem specialize_apply_ok {l : LanguageDef} {r : RewriteRule}
    {a : TypedOccurrenceReader.Annotations l} {raw spec : DeclaredApplications.Prepared}
    (h : TypedOccurrenceReader.specialize l r a raw = .ok spec) :
    ∃ applied, CollectionViews.apply (l := l) raw a.collections = .ok applied ∧
      spec = {applied with rule := {applied.rule with typeContext := applied.rule.typeContext ++ a.extra}} := by
  unfold TypedOccurrenceReader.specialize at h
  dsimp only at h
  split at h
  · cases hApp : CollectionViews.apply (l := l) raw a.collections with
    | error _ => rw [hApp] at h; cases h
    | ok applied =>
      rw [hApp] at h
      dsimp only [pure, Except.pure] at h
      cases h
      exact ⟨applied, rfl, rfl⟩
  · cases h

/-- Forced `extra` for a unary-constructor rule `left = .apply op [.fvar x]` with
monomorphic constructor `op` taking `[sX]`, no `typeContext`, no `bindings`, and `missing = [x]`. -/
theorem extra_forced_unary_fvar {l : LanguageDef} {R : TypedOccurrenceReader.Reading l}
    {r : RewriteRule} {op x : String} {tX : TypeExpr} {sX : Ty (ParametricDecode.heads R.source.families) (Parameter [])}
    (hNoCtx : r.typeContext = []) (hNoBind : r.bindings = none)
    (hLeft : r.left = .apply op [.fvar x])
    (hNotEv : op ≠ Pattern.evalHead)
    (hMiss : TypedSourceContexts.missing (FormationChoices.schema r) = [x])
    (hStruct : CollectionViews.apply (l := l) ⟨r, [], []⟩
      ((CollectionViews.fields ⟨r, [], []⟩).map fun _ => none) = .ok ⟨r, [], []⟩)
    (hFields : monoConstructorFields R.source.signature op = some [sX])
    (hOrdX : ParametricImports.ordinarySort (ParametricDecode.heads R.source.families) tX = .ok sX)
    {extra : TypedSourceContexts.Context} {ts : ResolvedCollections.SortsAt R} {raw : R.code}
    (hForm : ResolvedCollections.form R r extra ts = .ok raw) :
    extra = [(x, tX)] := by
  unfold ResolvedCollections.form at hForm
  obtain ⟨prep, hPrep, hIss⟩ := bind_ok_except hForm
  cases hIss0 : TypedOccurrenceReader.issue l R.source.signature r
      (ResolvedCollections.structural l prep.val extra) ts with
  | error _ => rw [hIss0] at hIss; cases hIss
  | ok codeSub =>
    unfold TypedOccurrenceReader.issue at hIss0
    obtain ⟨prep', hPrep', hIss1⟩ := bind_ok_except hIss0
    obtain ⟨spec, hSpec, hIss2⟩ := bind_ok_except hIss1
    obtain ⟨s0, hS0, hIss3⟩ := bind_ok_except hIss2
    obtain ⟨q, hQ, hIss4⟩ := bind_ok_except hIss3
    dsimp only at hIss4
    split at hIss4
    · obtain ⟨uses, hUses, hIss5⟩ := bind_ok_except hIss4
      obtain ⟨hs, hHs, hIss6⟩ := bind_ok_except hIss5
      obtain ⟨b, hRec, _⟩ := bind_ok_except hIss6
      have hAcc := (FormationChoices.specialized hSpec).1
      have hNames := ((TypedSourceContexts.accepts_iff ..).mp hAcc).1.2
      simp only [ResolvedCollections.structural] at hNames
      rw [hMiss] at hNames
      rcases extra with _ | ⟨⟨x', uX⟩, _ | _⟩
      · cases hNames
      · have hx : x' = x := by simpa using hNames
        subst x'
        have hPrepVal : prep.val = ⟨r, [], []⟩ := prepare_of_bindings_none hNoBind prep.property
        have hSpecShape : spec.rule.typeContext = [(x, uX)] ∧ spec.rule.left = .apply op [.fvar x] ∧
            spec.rule.bindings = none := by
          obtain ⟨applied, hApp, hEq⟩ := specialize_apply_ok hSpec
          have hPrepEq : prep'.val = ⟨r, [], []⟩ := by
            have hEqP := Except.ok.inj (hPrep'.symm.trans hPrep)
            rw [hEqP, hPrepVal]
          rw [hPrepEq, hPrepVal] at hApp
          unfold ResolvedCollections.structural at hApp
          rw [hStruct] at hApp
          cases Except.ok.inj hApp
          rw [hEq, hNoCtx, hLeft, hNoBind]
          exact ⟨rfl, rfl, rfl⟩
        obtain ⟨uS, hOrdU, hSCtx, hSGoal⟩ :
            ∃ uS, ParametricImports.ordinarySort (ParametricDecode.heads R.source.families) uX = .ok uS ∧
              s0.context = [(x, uS)] ∧ s0.goal = .rewriting (.apply op [.fvar x]) spec.rule.right := by
          unfold ParametricImports.preparedRule at hS0
          dsimp only at hS0
          rw [hSpecShape.1, hSpecShape.2.1, hSpecShape.2.2] at hS0
          obtain ⟨inputs, hIn, hRest1⟩ := bind_ok_except hS0
          obtain ⟨_, _, hRest2⟩ := bind_ok_except hRest1
          dsimp only [pure, Except.pure] at hRest2
          cases hRest2
          obtain ⟨uS, outRest, hOrdU, hInNil, rfl⟩ := mapM_ordinarySort_cons hIn
          have hNil := mapM_ordinarySort_nil hInNil
          subst hNil
          exact ⟨uS, hOrdU, rfl, rfl⟩
        obtain ⟨st1, vRoot, st2, hBody⟩ :=
          reconstruct_rewriting_left (s := {s0 with hypotheses := hs}) hSGoal hRec
        unfold ParametricSource.body ParametricSource.term at hBody
        simp only [List.map_nil, ParametricSource.shiftMembers_empty,
          CoreReduction.bindNames, CoreReduction.bindNamesList] at hBody
        unfold ParametricSource.descend at hBody
        simp only [hNotEv, ↓reduceIte, StateT.run_bind] at hBody
        obtain ⟨⟨opVal, stA⟩, hDecl, hOpRest⟩ := bind_ok_except hBody
        obtain ⟨iOp, hPosOp, _, hArityOp⟩ := monoConstructorFields_spec hFields
        obtain ⟨σOp, rfl, hOpAr⟩ := declared_mono_arity hPosOp hDecl
        obtain ⟨⟨argVals, stB⟩, hDescArgs, hOpRun⟩ := bind_ok_except hOpRest
        obtain ⟨vX, stC, vs1, hVX, hDescNil, rfl⟩ := descendList_cons_inv hDescArgs
        obtain ⟨rfl, _⟩ := descendList_nil_inv hDescNil
        have hPosX : ParametricSource.position (fun p => p.1 == x)
            (ParametricSource.environment R.source.signature {s0 with hypotheses := hs}).context =
            some ⟨0, by simp [ParametricSource.environment, hSCtx]⟩ := by
          simp [ParametricSource.position, ParametricSource.environment, hSCtx]
        have hVXType : vX.1 = uS := by
          have ht := descend_fvar_type hPosX hVX
          simpa [ParametricSource.environment, hSCtx] using ht
        unfold ParametricSource.operation at hOpRun
        cases hPack0 : ParametricSource.pack _ [vX] with
        | error _ => rw [hPack0] at hOpRun; cases hOpRun
        | ok argsPack =>
          obtain ⟨_, hPack1⟩ := pack_ok_cast (hOpAr.trans (hArityOp σOp)) hPack0
          have hEqS : vX.1 = sX := (pack_cons_inv hPack1).1
          have huS : uS = sX := hVXType.symm.trans hEqS
          subst huS
          rw [ordinarySort_inj hOrdU hOrdX]
      · cases hNames
    · cases hIss4

/-- Forced `extra` for a binary-constructor rule `left = .apply op [.fvar x, .collection k [] (some z)]`
(covers `EachBag` and `EachSet`). -/
theorem extra_forced_binary_splice_nil {l : LanguageDef} {R : TypedOccurrenceReader.Reading l}
    {r : RewriteRule} {op x z : String} {k : CollType}
    {tX tElem : TypeExpr}
    {sX sElem : Ty (ParametricDecode.heads R.source.families) (Parameter [])}
    (hNoCtx : r.typeContext = []) (hNoBind : r.bindings = none)
    (hLeft : r.left = .apply op [.fvar x, .collection k [] (some z)])
    (hNotEv : op ≠ Pattern.evalHead) (hNeXZ : x ≠ z)
    (hMiss : TypedSourceContexts.missing (FormationChoices.schema r) = [x, z])
    (hStruct : CollectionViews.apply (l := l) ⟨r, [], []⟩
      ((CollectionViews.fields ⟨r, [], []⟩).map fun _ => none) = .ok ⟨r, [], []⟩)
    (hFields : monoConstructorFields R.source.signature op = some [sX, Ty.collection k sElem])
    (hOrdX : ParametricImports.ordinarySort (ParametricDecode.heads R.source.families) tX = .ok sX)
    (hOrdZ : ParametricImports.ordinarySort (ParametricDecode.heads R.source.families) (.collection k tElem) = .ok (Ty.collection k sElem))
    (hRightUses : ParametricSource.uses [] r.right = [])
    (hPremsUses : ∀ hs0, r.premises.mapM (ParametricImports.ordinaryCondition (ParametricDecode.heads R.source.families)) = .ok hs0 →
      ParametricSource.premisesUses [] hs0 = [])
    {extra : TypedSourceContexts.Context} {ts : ResolvedCollections.SortsAt R} {raw : R.code}
    (hForm : ResolvedCollections.form R r extra ts = .ok raw) :
    extra = [(x, tX), (z, .collection k tElem)] := by
  unfold ResolvedCollections.form at hForm
  obtain ⟨prep, hPrep, hIss⟩ := bind_ok_except hForm
  cases hIss0 : TypedOccurrenceReader.issue l R.source.signature r
      (ResolvedCollections.structural l prep.val extra) ts with
  | error _ => rw [hIss0] at hIss; cases hIss
  | ok codeSub =>
    unfold TypedOccurrenceReader.issue at hIss0
    obtain ⟨prep', hPrep', hIss1⟩ := bind_ok_except hIss0
    obtain ⟨spec, hSpec, hIss2⟩ := bind_ok_except hIss1
    obtain ⟨s0, hS0, hIss3⟩ := bind_ok_except hIss2
    obtain ⟨q, hQ, hIss4⟩ := bind_ok_except hIss3
    dsimp only at hIss4
    split at hIss4
    · obtain ⟨uses, hUses, hIss5⟩ := bind_ok_except hIss4
      obtain ⟨hs, hHs, hIss6⟩ := bind_ok_except hIss5
      obtain ⟨b, hRec, _⟩ := bind_ok_except hIss6
      have hAcc := (FormationChoices.specialized hSpec).1
      have hNames := ((TypedSourceContexts.accepts_iff ..).mp hAcc).1.2
      simp only [ResolvedCollections.structural] at hNames
      rw [hMiss] at hNames
      rcases extra with _ | ⟨⟨x', uX⟩, _ | ⟨⟨z', uZ⟩, _ | _⟩⟩
      · cases hNames
      · cases hNames
      · have hxz : x' = x ∧ z' = z := by simpa using hNames
        rcases hxz with ⟨hx', hz'⟩
        subst x'; subst z'
        have hPrepVal : prep.val = ⟨r, [], []⟩ := prepare_of_bindings_none hNoBind prep.property
        have hSpecShape : spec.rule.typeContext = [(x, uX), (z, uZ)] ∧
            spec.rule.left = .apply op [.fvar x, .collection k [] (some z)] ∧
            spec.rule.right = r.right ∧ spec.rule.premises = r.premises ∧
            spec.rule.bindings = none := by
          obtain ⟨applied, hApp, hEq⟩ := specialize_apply_ok hSpec
          have hPrepEq : prep'.val = ⟨r, [], []⟩ := by
            have hEqP := Except.ok.inj (hPrep'.symm.trans hPrep)
            rw [hEqP, hPrepVal]
          rw [hPrepEq, hPrepVal] at hApp
          unfold ResolvedCollections.structural at hApp
          rw [hStruct] at hApp
          cases Except.ok.inj hApp
          rw [hEq, hNoCtx, hLeft, hNoBind]
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨uSX, uSZ, hOrdUX, hOrdUZ, hSCtx, hSGoal, hSBind, hSHypsUses⟩ :
            ∃ uSX uSZ,
              ParametricImports.ordinarySort (ParametricDecode.heads R.source.families) uX = .ok uSX ∧
              ParametricImports.ordinarySort (ParametricDecode.heads R.source.families) uZ = .ok uSZ ∧
              s0.context = [(x, uSX), (z, uSZ)] ∧
              s0.goal = .rewriting (.apply op [.fvar x, .collection k [] (some z)]) r.right ∧
              s0.bindings = none ∧
              ParametricSource.premisesUses [] s0.hypotheses = [] := by
          unfold ParametricImports.preparedRule at hS0
          dsimp only at hS0
          rw [hSpecShape.1, hSpecShape.2.1, hSpecShape.2.2.1, hSpecShape.2.2.2.1, hSpecShape.2.2.2.2] at hS0
          obtain ⟨inputs, hIn, hRest1⟩ := bind_ok_except hS0
          obtain ⟨hyps0, hHyps0, hRest2⟩ := bind_ok_except hRest1
          dsimp only [pure, Except.pure] at hRest2
          cases hRest2
          obtain ⟨uSX, out1, hOrdUX, hIn1, rfl⟩ := mapM_ordinarySort_cons hIn
          obtain ⟨uSZ, out2, hOrdUZ, hIn2, rfl⟩ := mapM_ordinarySort_cons hIn1
          have hNil := mapM_ordinarySort_nil hIn2
          subst hNil
          exact ⟨uSX, uSZ, hOrdUX, hOrdUZ, rfl, rfl, rfl, hPremsUses hyps0 hHyps0⟩
        have hDepZero : ∀ k, ((ParametricSource.environment R.source.signature {s0 with hypotheses := hs}).dependencies.lookup k).getD 0 = 0 := by
          intro kName
          apply dependencies_zero_of_no_uses (r := {s0 with hypotheses := hs}) hSBind
          · exact (hypotheses_premiseUses hHs).trans hSHypsUses
          · rw [hSGoal]
            simp only [ParametricSource.goalUses, hRightUses, List.append_nil]
            simp [ParametricSource.uses, CoreReduction.bindNames, CoreReduction.bindNamesList,
              ParametricSource.applications, ParametricSource.applicationsList, hNotEv]
        obtain ⟨st1, vRoot, st2, hBody⟩ :=
          reconstruct_rewriting_left (s := {s0 with hypotheses := hs}) hSGoal hRec
        unfold ParametricSource.body ParametricSource.term at hBody
        simp only [List.map_nil, ParametricSource.shiftMembers_empty,
          CoreReduction.bindNames, CoreReduction.bindNamesList] at hBody
        unfold ParametricSource.descend at hBody
        simp only [hNotEv, ↓reduceIte, StateT.run_bind] at hBody
        obtain ⟨⟨opVal, stA⟩, hDecl, hOpRest⟩ := bind_ok_except hBody
        obtain ⟨iOp, hPosOp, _, hArityOp⟩ := monoConstructorFields_spec hFields
        obtain ⟨σOp, rfl, hOpAr⟩ := declared_mono_arity hPosOp hDecl
        obtain ⟨⟨argVals, stB⟩, hDescArgs, hOpRun⟩ := bind_ok_except hOpRest
        obtain ⟨vX, stC, vs1, hVX, hD1, rfl⟩ := descendList_cons_inv hDescArgs
        obtain ⟨vCol, stD, vs2, hVCol, hD2, rfl⟩ := descendList_cons_inv hD1
        obtain ⟨rfl, _⟩ := descendList_nil_inv hD2
        have hLenE : (ParametricSource.environment R.source.signature {s0 with hypotheses := hs}).context.length = 2 := by
          simp [ParametricSource.environment, hSCtx]
        have hPosX : ParametricSource.position (fun p => p.1 == x)
            (ParametricSource.environment R.source.signature {s0 with hypotheses := hs}).context =
            some ⟨0, by rw [hLenE]; decide⟩ := by
          simp [ParametricSource.position, ParametricSource.environment, hSCtx, List.findIdx_cons]
        have hPosZ : ParametricSource.position (fun p => p.1 == z)
            (ParametricSource.environment R.source.signature {s0 with hypotheses := hs}).context =
            some ⟨1, by rw [hLenE]; decide⟩ := by
          have hNe : (x == z) = false := beq_false_of_ne hNeXZ
          simp [ParametricSource.position, ParametricSource.environment, hSCtx, List.findIdx_cons, hNe]
        have hVXType : vX.1 = uSX := by
          have ht := descend_fvar_type hPosX hVX
          simpa [ParametricSource.environment, hSCtx] using ht
        unfold ParametricSource.descend at hVCol
        simp only [StateT.run_bind] at hVCol
        obtain ⟨⟨aElem, stC1⟩, _, hC1⟩ := bind_ok_except hVCol
        obtain ⟨⟨flds, stC2⟩, hFlds, hC2⟩ := bind_ok_except hC1
        obtain ⟨rfl, _⟩ := descendList_nil_inv hFlds
        obtain ⟨⟨vTail, stC3⟩, hTail, hC3⟩ := bind_ok_except hC2
        have hVTailType : vTail.1 = uSZ := by
          have ht := remainder_zero_type hPosZ (hDepZero _) hTail
          simpa [ParametricSource.environment, hSCtx] using ht
        unfold ParametricSource.operation at hC3
        dsimp only [List.nil_append] at hC3
        cases hPackCol : ParametricSource.pack _ [vTail] with
        | error _ => rw [hPackCol] at hC3; cases hC3
        | ok _ =>
          rw [hPackCol] at hC3
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj hC3)
          have hPackCol' := pack_cons_inv (s := Ty.collection k aElem) (ps := []) hPackCol
          have hUZIsCol : uSZ = Ty.collection k aElem := hVTailType.symm.trans hPackCol'.1
          unfold ParametricSource.operation at hOpRun
          cases hPackOp : ParametricSource.pack _ [vX, _] with
          | error _ => rw [hPackOp] at hOpRun; cases hOpRun
          | ok _ =>
            obtain ⟨_, hPackOp1⟩ := pack_ok_cast (hOpAr.trans (hArityOp σOp)) hPackOp
            obtain ⟨hEqX, _, hPackOp2⟩ := pack_cons_inv hPackOp1
            have hEqColS : Ty.collection k aElem = Ty.collection k sElem := (pack_cons_inv hPackOp2).1
            have huSX : uSX = sX := hVXType.symm.trans hEqX
            have huSZ : uSZ = Ty.collection k sElem := hUZIsCol.trans hEqColS
            subst huSX; subst huSZ
            rw [ordinarySort_inj hOrdUX hOrdX, ordinarySort_inj hOrdUZ hOrdZ]
      · cases hNames
    · cases hIss4

/-- Forced `extra` for a binary-constructor rule `left = .apply op [.fvar x, .collection k [.fvar y] (some z)]`
(covers `PeelBag`). -/
theorem extra_forced_binary_splice_one {l : LanguageDef} {R : TypedOccurrenceReader.Reading l}
    {r : RewriteRule} {op x y z : String} {k : CollType}
    {tX tElem : TypeExpr}
    {sX sElem : Ty (ParametricDecode.heads R.source.families) (Parameter [])}
    (hNoCtx : r.typeContext = []) (hNoBind : r.bindings = none)
    (hLeft : r.left = .apply op [.fvar x, .collection k [.fvar y] (some z)])
    (hNotEv : op ≠ Pattern.evalHead) (hNeXY : x ≠ y) (hNeXZ : x ≠ z) (hNeYZ : y ≠ z)
    (hMiss : TypedSourceContexts.missing (FormationChoices.schema r) = [x, y, z])
    (hStruct : CollectionViews.apply (l := l) ⟨r, [], []⟩
      ((CollectionViews.fields ⟨r, [], []⟩).map fun _ => none) = .ok ⟨r, [], []⟩)
    (hFields : monoConstructorFields R.source.signature op = some [sX, Ty.collection k sElem])
    (hOrdX : ParametricImports.ordinarySort (ParametricDecode.heads R.source.families) tX = .ok sX)
    (hOrdY : ParametricImports.ordinarySort (ParametricDecode.heads R.source.families) tElem = .ok sElem)
    (hOrdZ : ParametricImports.ordinarySort (ParametricDecode.heads R.source.families) (.collection k tElem) = .ok (Ty.collection k sElem))
    (hRightUses : ParametricSource.uses [] r.right = [])
    (hPremsUses : ∀ hs0, r.premises.mapM (ParametricImports.ordinaryCondition (ParametricDecode.heads R.source.families)) = .ok hs0 →
      ParametricSource.premisesUses [] hs0 = [])
    {extra : TypedSourceContexts.Context} {ts : ResolvedCollections.SortsAt R} {raw : R.code}
    (hForm : ResolvedCollections.form R r extra ts = .ok raw) :
    extra = [(x, tX), (y, tElem), (z, .collection k tElem)] := by
  unfold ResolvedCollections.form at hForm
  obtain ⟨prep, hPrep, hIss⟩ := bind_ok_except hForm
  cases hIss0 : TypedOccurrenceReader.issue l R.source.signature r
      (ResolvedCollections.structural l prep.val extra) ts with
  | error _ => rw [hIss0] at hIss; cases hIss
  | ok codeSub =>
    unfold TypedOccurrenceReader.issue at hIss0
    obtain ⟨prep', hPrep', hIss1⟩ := bind_ok_except hIss0
    obtain ⟨spec, hSpec, hIss2⟩ := bind_ok_except hIss1
    obtain ⟨s0, hS0, hIss3⟩ := bind_ok_except hIss2
    obtain ⟨q, hQ, hIss4⟩ := bind_ok_except hIss3
    dsimp only at hIss4
    split at hIss4
    · obtain ⟨uses, hUses, hIss5⟩ := bind_ok_except hIss4
      obtain ⟨hs, hHs, hIss6⟩ := bind_ok_except hIss5
      obtain ⟨b, hRec, _⟩ := bind_ok_except hIss6
      have hAcc := (FormationChoices.specialized hSpec).1
      have hNames := ((TypedSourceContexts.accepts_iff ..).mp hAcc).1.2
      simp only [ResolvedCollections.structural] at hNames
      rw [hMiss] at hNames
      rcases extra with _ | ⟨⟨x', uX⟩, _ | ⟨⟨y', uY⟩, _ | ⟨⟨z', uZ⟩, _ | _⟩⟩⟩
      · cases hNames
      · cases hNames
      · cases hNames
      · have hxyz : x' = x ∧ y' = y ∧ z' = z := by simpa using hNames
        rcases hxyz with ⟨hx', hy', hz'⟩
        subst x'; subst y'; subst z'
        have hPrepVal : prep.val = ⟨r, [], []⟩ := prepare_of_bindings_none hNoBind prep.property
        have hSpecShape : spec.rule.typeContext = [(x, uX), (y, uY), (z, uZ)] ∧
            spec.rule.left = .apply op [.fvar x, .collection k [.fvar y] (some z)] ∧
            spec.rule.right = r.right ∧ spec.rule.premises = r.premises ∧
            spec.rule.bindings = none := by
          obtain ⟨applied, hApp, hEq⟩ := specialize_apply_ok hSpec
          have hPrepEq : prep'.val = ⟨r, [], []⟩ := by
            have hEqP := Except.ok.inj (hPrep'.symm.trans hPrep)
            rw [hEqP, hPrepVal]
          rw [hPrepEq, hPrepVal] at hApp
          unfold ResolvedCollections.structural at hApp
          rw [hStruct] at hApp
          cases Except.ok.inj hApp
          rw [hEq, hNoCtx, hLeft, hNoBind]
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨uSX, uSY, uSZ, hOrdUX, hOrdUY, hOrdUZ, hSCtx, hSGoal, hSBind, hSHypsUses⟩ :
            ∃ uSX uSY uSZ,
              ParametricImports.ordinarySort (ParametricDecode.heads R.source.families) uX = .ok uSX ∧
              ParametricImports.ordinarySort (ParametricDecode.heads R.source.families) uY = .ok uSY ∧
              ParametricImports.ordinarySort (ParametricDecode.heads R.source.families) uZ = .ok uSZ ∧
              s0.context = [(x, uSX), (y, uSY), (z, uSZ)] ∧
              s0.goal = .rewriting (.apply op [.fvar x, .collection k [.fvar y] (some z)]) r.right ∧
              s0.bindings = none ∧
              ParametricSource.premisesUses [] s0.hypotheses = [] := by
          unfold ParametricImports.preparedRule at hS0
          dsimp only at hS0
          rw [hSpecShape.1, hSpecShape.2.1, hSpecShape.2.2.1, hSpecShape.2.2.2.1, hSpecShape.2.2.2.2] at hS0
          obtain ⟨inputs, hIn, hRest1⟩ := bind_ok_except hS0
          obtain ⟨hyps0, hHyps0, hRest2⟩ := bind_ok_except hRest1
          dsimp only [pure, Except.pure] at hRest2
          cases hRest2
          obtain ⟨uSX, out1, hOrdUX, hIn1, rfl⟩ := mapM_ordinarySort_cons hIn
          obtain ⟨uSY, out2, hOrdUY, hIn2, rfl⟩ := mapM_ordinarySort_cons hIn1
          obtain ⟨uSZ, out3, hOrdUZ, hIn3, rfl⟩ := mapM_ordinarySort_cons hIn2
          have hNil := mapM_ordinarySort_nil hIn3
          subst hNil
          exact ⟨uSX, uSY, uSZ, hOrdUX, hOrdUY, hOrdUZ, rfl, rfl, rfl, hPremsUses hyps0 hHyps0⟩
        have hDepZero : ∀ k, ((ParametricSource.environment R.source.signature {s0 with hypotheses := hs}).dependencies.lookup k).getD 0 = 0 := by
          intro kName
          apply dependencies_zero_of_no_uses (r := {s0 with hypotheses := hs}) hSBind
          · exact (hypotheses_premiseUses hHs).trans hSHypsUses
          · rw [hSGoal]
            simp only [ParametricSource.goalUses, hRightUses, List.append_nil]
            simp [ParametricSource.uses, CoreReduction.bindNames, CoreReduction.bindNamesList,
              ParametricSource.applications, ParametricSource.applicationsList, hNotEv]
        obtain ⟨st1, vRoot, st2, hBody⟩ :=
          reconstruct_rewriting_left (s := {s0 with hypotheses := hs}) hSGoal hRec
        unfold ParametricSource.body ParametricSource.term at hBody
        simp only [List.map_nil, ParametricSource.shiftMembers_empty,
          CoreReduction.bindNames, CoreReduction.bindNamesList] at hBody
        unfold ParametricSource.descend at hBody
        simp only [hNotEv, ↓reduceIte, StateT.run_bind] at hBody
        obtain ⟨⟨opVal, stA⟩, hDecl, hOpRest⟩ := bind_ok_except hBody
        obtain ⟨iOp, hPosOp, _, hArityOp⟩ := monoConstructorFields_spec hFields
        obtain ⟨σOp, rfl, hOpAr⟩ := declared_mono_arity hPosOp hDecl
        obtain ⟨⟨argVals, stB⟩, hDescArgs, hOpRun⟩ := bind_ok_except hOpRest
        obtain ⟨vX, stC, vs1, hVX, hD1, rfl⟩ := descendList_cons_inv hDescArgs
        obtain ⟨vCol, stD, vs2, hVCol, hD2, rfl⟩ := descendList_cons_inv hD1
        obtain ⟨rfl, _⟩ := descendList_nil_inv hD2
        have hLenE : (ParametricSource.environment R.source.signature {s0 with hypotheses := hs}).context.length = 3 := by
          simp [ParametricSource.environment, hSCtx]
        have hPosX : ParametricSource.position (fun p => p.1 == x)
            (ParametricSource.environment R.source.signature {s0 with hypotheses := hs}).context =
            some ⟨0, by rw [hLenE]; decide⟩ := by
          simp [ParametricSource.position, ParametricSource.environment, hSCtx, List.findIdx_cons]
        have hPosY : ParametricSource.position (fun p => p.1 == y)
            (ParametricSource.environment R.source.signature {s0 with hypotheses := hs}).context =
            some ⟨1, by rw [hLenE]; decide⟩ := by
          have hNe : (x == y) = false := beq_false_of_ne hNeXY
          simp [ParametricSource.position, ParametricSource.environment, hSCtx, List.findIdx_cons, hNe]
        have hPosZ : ParametricSource.position (fun p => p.1 == z)
            (ParametricSource.environment R.source.signature {s0 with hypotheses := hs}).context =
            some ⟨2, by rw [hLenE]; decide⟩ := by
          have h1 : (x == z) = false := beq_false_of_ne hNeXZ
          have h2 : (y == z) = false := beq_false_of_ne hNeYZ
          simp [ParametricSource.position, ParametricSource.environment, hSCtx, List.findIdx_cons, h1, h2]
        have hVXType : vX.1 = uSX := by
          have ht := descend_fvar_type hPosX hVX
          simpa [ParametricSource.environment, hSCtx] using ht
        unfold ParametricSource.descend at hVCol
        simp only [StateT.run_bind] at hVCol
        obtain ⟨⟨aElem, stC1⟩, _, hC1⟩ := bind_ok_except hVCol
        obtain ⟨⟨flds, stC2⟩, hFlds, hC2⟩ := bind_ok_except hC1
        obtain ⟨vY, stF1, fldsRest, hVY, hFldsNil, rfl⟩ := descendList_cons_inv hFlds
        obtain ⟨rfl, _⟩ := descendList_nil_inv hFldsNil
        have hVYType : vY.1 = uSY := by
          have ht := descend_fvar_type hPosY hVY
          simpa [ParametricSource.environment, hSCtx] using ht
        obtain ⟨⟨vTail, stC3⟩, hTail, hC3⟩ := bind_ok_except hC2
        have hVTailType : vTail.1 = uSZ := by
          have ht := remainder_zero_type hPosZ (hDepZero _) hTail
          simpa [ParametricSource.environment, hSCtx] using ht
        unfold ParametricSource.operation at hC3
        dsimp only [List.cons_append, List.nil_append] at hC3
        cases hPackCol : ParametricSource.pack _ [vY, vTail] with
        | error _ => rw [hPackCol] at hC3; cases hC3
        | ok _ =>
          rw [hPackCol] at hC3
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj hC3)
          obtain ⟨hEqY, _, hPackCol2⟩ := pack_cons_inv (s := aElem) (ps := [([], Ty.collection k aElem)]) hPackCol
          have hEqTail := (pack_cons_inv (s := Ty.collection k aElem) (ps := []) hPackCol2).1
          unfold ParametricSource.operation at hOpRun
          cases hPackOp : ParametricSource.pack _ [vX, _] with
          | error _ => rw [hPackOp] at hOpRun; cases hOpRun
          | ok _ =>
            obtain ⟨_, hPackOp1⟩ := pack_ok_cast (hOpAr.trans (hArityOp σOp)) hPackOp
            obtain ⟨hEqX, _, hPackOp2⟩ := pack_cons_inv hPackOp1
            have hEqColS : Ty.collection k aElem = Ty.collection k sElem := (pack_cons_inv hPackOp2).1
            have haElem : aElem = sElem := by
              apply Ty.ext
              have hE := congrArg Ty.expr hEqColS
              injection hE
            have huSX : uSX = sX := hVXType.symm.trans hEqX
            have huSY : uSY = sElem := (hVYType.symm.trans hEqY).trans haElem
            have huSZ : uSZ = Ty.collection k sElem := (hVTailType.symm.trans hEqTail).trans hEqColS
            subst huSX; subst huSY; subst huSZ
            rw [ordinarySort_inj hOrdUX hOrdX, ordinarySort_inj hOrdUY hOrdY, ordinarySort_inj hOrdUZ hOrdZ]
      · cases hNames
    · cases hIss4

/-- Given a rewrite ordinal `i` whose `CollectionViews.choices` is singleton `[choices0]`, whose
`extra` is uniquely forced to `extra0`, whose `DeterminedReadings.assignments` is `[ts0]`, and whose
`exposed` sort assignment is uniquely forced to `exp0` (either `none` when projection leaves
`raw.source` unchanged, or `some ts1` when the projected rule has a unique second assignment), every
`ResolvedCollections.Visit` at ordinal `i` equals the unique canonical visit `v0`. -/
theorem visit_unique_at_ordinal {lit l : LanguageDef} {R : TypedOccurrenceReader.Reading l}
    (i : Fin l.rewrites.length)
    (choices0 : List (CollectionViews.Choice lit))
    (extra0 : TypedSourceContexts.Context)
    (ts0 : ResolvedCollections.SortsAt R)
    (exp0 : Option (ResolvedCollections.SortsAt R))
    (v0 : ResolvedCollections.Visit lit R)
    (hV0Offer : v0.offer = ⟨i, ⟨extra0, choices0⟩, ts0, exp0⟩)
    (hChoices : CollectionViews.choices lit (ResolvedCollections.body (l.rewrites.get i)) = [choices0])
    (hExtraForced : ∀ {r : RewriteRule} {extra : TypedSourceContexts.Context}
      {ts : ResolvedCollections.SortsAt R} {raw : R.code},
      ResolvedCollections.resolve lit l (l.rewrites.get i) choices0 = .ok r →
      ResolvedCollections.form R r extra ts = .ok raw → extra = extra0)
    (hAssign : ∀ {r : RewriteRule} {p : {p // DeclaredApplications.prepare r = .ok p}}
      {q : FormationChoices.problem R},
      ResolvedCollections.resolve lit l (l.rewrites.get i) choices0 = .ok r →
      TypedOccurrenceReader.written r = .ok p →
      FormationChoices.constraints R r p.val (ResolvedCollections.structural l p.val extra0) = .ok q →
      DeterminedReadings.assignments q = some [ts0])
    (hExposed : ∀ {r : RewriteRule} {raw : R.code} {t : RewriteRule},
      ResolvedCollections.resolve lit l (l.rewrites.get i) choices0 = .ok r →
      ResolvedCollections.form R r extra0 ts0 = .ok raw →
      ResolvedCollections.project R raw extra0 = .ok t →
      (t = raw.source ∧ exp0 = none) ∨
      (t ≠ raw.source ∧ ∃ ts1, exp0 = some ts1 ∧
        ∀ {p2 : {p // DeclaredApplications.prepare t = .ok p}} {q2 : FormationChoices.problem R},
          TypedOccurrenceReader.written t = .ok p2 →
          FormationChoices.constraints R t p2.val (ResolvedCollections.structural l p2.val []) = .ok q2 →
          DeterminedReadings.assignments q2 = some [ts1])) :
    ∀ v : ResolvedCollections.Visit lit R, v.offer.position = i → v = v0 := by
  intro v hPos
  obtain ⟨raw, hRes, hForm, hProj, hFin, _⟩ := v.choices
  have hRes' : ResolvedCollections.resolve lit l (l.rewrites.get i) v.offer.annotations.collections = .ok raw.source := by
    rw [← hPos]; exact hRes
  have hColMem : v.offer.annotations.collections ∈ CollectionViews.choices lit (ResolvedCollections.body (l.rewrites.get i)) :=
    (ResolvedCollections.resolved hRes').placed.offered
  rw [hChoices, List.mem_singleton] at hColMem
  rw [hColMem] at hRes'
  have hExtraEq : v.offer.annotations.extra = extra0 := hExtraForced hRes' hForm
  have hArgsEq : v.offer.arguments = ts0 := by
    unfold ResolvedCollections.form at hForm
    obtain ⟨p, hWr, hIss⟩ := bind_ok_except hForm
    obtain ⟨_, p', hWr', _, _, q, hCon, hSolv⟩ := FormationChoices.issued R hIss
    cases Except.ok.inj (hWr'.symm.trans hWr)
    rw [hExtraEq] at hCon
    have hDet := hAssign hRes' hWr hCon
    exact List.mem_singleton.mp ((DeterminedReadings.solved_iff q hDet v.offer.arguments).mp hSolv)
  have hExpEq : v.offer.exposed = exp0 := by
    rw [hExtraEq] at hProj
    rw [hExtraEq, hArgsEq] at hForm
    rcases hExposed hRes' hForm hProj with ⟨hSame, rfl⟩ | ⟨hNe, ts1, rfl, hAss2⟩
    · rw [hSame] at hFin
      unfold ResolvedCollections.finish at hFin
      simp only [↓reduceIte] at hFin
      cases hE : v.offer.exposed with
      | none => rfl
      | some _ => simp [hE] at hFin
    · unfold ResolvedCollections.finish at hFin
      simp only [hNe, ↓reduceIte] at hFin
      cases hE : v.offer.exposed with
      | none => simp [hE] at hFin
      | some ts' =>
        rw [hE] at hFin
        dsimp only at hFin
        unfold ResolvedCollections.form at hFin
        obtain ⟨p2, hWr2, hIss2⟩ := bind_ok_except hFin
        obtain ⟨_, p2', hWr2', _, _, q2, hCon2, hSolv2⟩ := FormationChoices.issued R hIss2
        cases Except.ok.inj (hWr2'.symm.trans hWr2)
        have hDet2 := hAss2 hWr2 hCon2
        exact congrArg some (List.mem_singleton.mp ((DeterminedReadings.solved_iff q2 hDet2 ts').mp hSolv2))
  have hOfferEq : v.offer = v0.offer := by
    rw [hV0Offer]
    rcases v with ⟨⟨pos, ⟨ext, col⟩, args, exp⟩, res, chk⟩
    dsimp only at hPos hColMem hExtraEq hArgsEq hExpEq
    subst hPos; subst hColMem; subst hExtraEq; subst hArgsEq; subst hExpEq
    rfl
  exact Option.some.inj (((ResolvedCollections.accept_iff lit R v.offer v).mpr rfl).symm.trans
    (hOfferEq ▸ (ResolvedCollections.accept_iff lit R v0.offer v0).mpr rfl))

/-- Computable check that no instruction in `L` concluding judgment `jIdx` can instantiate
slot `slot` to constant `c`. -/
def cannotConcludeConst (L : DependentJudgments.Language) (jIdx slot : Nat) (c : DeclName) : Bool :=
  L.instructions.all fun rule =>
    if rule.conclusion.index.val == jIdx then
      if h : slot < (L.judgments.get rule.conclusion.index).count then
        match rule.conclusion.values ⟨slot, h⟩ with
        | .const c' => c' != c
        | _ => false
      else false
    else true

theorem not_derives_of_cannotConcludeConst {L : DependentJudgments.Language}
    {q : DependentJudgments.Request L.judgments} {slot : Nat} {c : DeclName}
    (hNoAssump : q.assumptions = [])
    (hSlot : slot < (L.judgments.get q.goal.index).count)
    (hVal : q.goal.values ⟨slot, hSlot⟩ = .const c)
    (hCheck : cannotConcludeConst L q.goal.index.val slot c = true) :
    ¬ DependentJudgments.Derives L q := by
  intro hD
  cases hD with
  | premise _ hFalse _ => exact hFalse
  | hypothesis _ _ _ hMem _ =>
    dsimp only at hNoAssump
    rw [hNoAssump] at hMem
    cases hMem
  | rule i Γ hs σ _ _ =>
    have hRuleMem : DependentJudgments.atIndex L i ∈ L.instructions := List.get_mem L.instructions i
    have hRuleChk := List.all_eq_true.mp hCheck _ hRuleMem
    simp only [DependentJudgments.instantiate, DependentJudgments.Call.atSub] at hSlot hVal
    simp only [DependentJudgments.instantiate, DependentJudgments.Call.atSub, beq_self_eq_true,
      ↓reduceIte, hSlot, ↓reduceDIte] at hRuleChk
    cases hTm : (DependentJudgments.atIndex L i).conclusion.values ⟨slot, hSlot⟩ with
    | const c' =>
      rw [hTm] at hRuleChk hVal
      simp only [bne_iff_ne] at hRuleChk
      simp only [subst, Tm.const.injEq] at hVal
      exact hRuleChk hVal
    | _ =>
      rw [hTm] at hRuleChk
      cases hRuleChk

end StageMapHelpers

end Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport
