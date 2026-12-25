module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClauseRun
public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.PathOrderPrimrec

/-!
# A computable ground selection for clocked clause sets

In `ClockedSaturation`, `Clauses.selection S` is defined via `Classical.choose` over `Clauses.Out S`.
Here we establish two stronger facts for every deterministic `System` (`S.out0 ≠ S.out1`):

1. **Zero ties (`out_selected_unique`)**: every ground clause `C` in `Clauses.final S` determines its
   selected literal (or absence of selection) uniquely; no two constructors of `Out S` can disagree
   on the selection of the same ground clause.
2. **Explicit computable selection (`effectiveSel`)**: we define a `Classical.choose`-free selection
   function `effectiveSel S : Selection T` by direct syntactic inspection of the literals of `C`,
   prove that it agrees with `Clauses.selection S` on every clause of `Clauses.final S`
   (`effectiveSel_eq_selection`), transfer ground saturation to it (`effectiveSel_saturated`,
   `effectiveSel_final_saturated`), and prove that its selection-absence test on coded literal lists
   is primitive recursive (`primrec_effectiveSelFree`).
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Logic.LP (GroundTerm)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition

abbrev tcode (t : T) : ℕ := Clauses.code t

private theorem tcode_eq_iff {a b : T} : tcode a = tcode b ↔ a = b :=
  ⟨fun h => by simpa [decode_code] using congrArg decode h, congrArg tcode⟩

/-! ## Strict-subterm irreflexivity helpers -/

private theorem ne_subterm_St (x : T) : x ≠ St x := fun h => by
  have hlt : x < St x := lt_St x
  rw [← h] at hlt
  exact lt_irrefl _ hlt

private theorem ne_subterm_Rn_St (t x : T) : x ≠ Rn t (St x) := fun h => by
  have hlt : x < Rn t (St x) := (lt_St x).trans (lt_Rn_right t (St x))
  rw [← h] at hlt
  exact lt_irrefl _ hlt

private theorem ne_subterm_Rn_St_Rn (t t' x : T) : x ≠ Rn t (St (Rn t' x)) := fun h => by
  have hlt : x < Rn t (St (Rn t' x)) :=
    (lt_Rn_right t' x).trans ((lt_St _).trans (lt_Rn_right t _))
  rw [← h] at hlt
  exact lt_irrefl _ hlt

private theorem ne_subterm_St_Rn (t x : T) : x ≠ St (Rn t x) := fun h => by
  have hlt : x < St (Rn t x) := (lt_Rn_right t x).trans (lt_St _)
  rw [← h] at hlt
  exact lt_irrefl _ hlt

/-! ## Term destructors and partner extraction -/

/-- Structural partner test: if `L` is a negative literal with one side equal to `a`, return the
other side. -/
def litPartner (a : T) (L : Lit T) : Option T :=
  if L.negative then
    if tcode L.lhs = tcode a then some L.rhs
    else if tcode L.rhs = tcode a then some L.lhs
    else none
  else none

theorem litPartner_ne (a b : T) : litPartner a (ne a b) = some b := by
  unfold litPartner
  have hneg : (ne a b).negative = true := rfl
  simp only [hneg, ↓reduceIte, tcode_eq_iff]
  show (if max a b = a then some (min a b) else if min a b = a then some (max a b) else none) = some b
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h]
    by_cases hab : b = a
    · subst hab; simp
    · simp [hab]
  · rw [max_eq_left h, min_eq_right h]
    simp

theorem litPartner_eq_some_iff {a : T} {L : Lit T} {b : T} :
    litPartner a L = some b ↔ L = ne a b := by
  constructor
  · intro h
    unfold litPartner at h
    split at h
    · next hneg =>
      simp only [tcode_eq_iff] at h
      split at h
      · next hl =>
        cases h
        have hor : L.rhs ≤ a := hl ▸ L.oriented
        exact Lit.ext (by rw [hl]; exact (max_eq_left hor).symm) hneg (min_eq_right hor).symm
      · next hnl =>
        split at h
        · next hr =>
          cases h
          have hor : a ≤ L.lhs := hr ▸ L.oriented
          exact Lit.ext (max_eq_right hor).symm hneg (by rw [hr]; exact (min_eq_left hor).symm)
        · cases h
    · cases h
  · rintro rfl
    exact litPartner_ne a b

/-- Extract the argument of `Sp x`. -/
def unSp : T → Option T
  | .app .sep args => some (args 0)
  | _ => none

/-- Extract the argument of `St x`. -/
def unSt : T → Option T
  | .app .step args => some (args 0)
  | _ => none

/-- Extract the arguments `(t, x)` of `Rn t x`. -/
def unRn : T → Option (T × T)
  | .app .run args => some (args 0, args 1)
  | _ => none

theorem unSp_Sp (x : T) : unSp (Sp x) = some x := rfl
theorem unSt_St (x : T) : unSt (St x) = some x := rfl
theorem unRn_Rn (t x : T) : unRn (Rn t x) = some (t, x) := rfl

theorem unSp_eq_some_iff {t x : T} : unSp t = some x ↔ t = Sp x := by
  cases t with
  | const _ => simp [unSp, Sp]
  | app f args =>
    cases f with
    | sep =>
      simp only [unSp, Option.some.injEq, Sp]
      constructor
      · intro h; subst h; congr 1; funext i; fin_cases i; rfl
      · intro h; exact (congrFun (eq_of_heq (GroundTerm.app.inj h).2) 0)
    | p | step | run | s => simp [unSp, Sp]

theorem unSt_eq_some_iff {t x : T} : unSt t = some x ↔ t = St x := by
  cases t with
  | const _ => simp [unSt, St]
  | app f args =>
    cases f with
    | step =>
      simp only [unSt, Option.some.injEq, St]
      constructor
      · intro h; subst h; congr 1; funext i; fin_cases i; rfl
      · intro h; exact (congrFun (eq_of_heq (GroundTerm.app.inj h).2) 0)
    | p | run | s | sep => simp [unSt, St]

theorem unRn_eq_some_iff {s t x : T} : unRn s = some (t, x) ↔ s = Rn t x := by
  cases s with
  | const _ => simp [unRn, Rn]
  | app f args =>
    cases f with
    | run =>
      simp only [unRn, Option.some.injEq, Prod.mk.injEq, Rn]
      constructor
      · rintro ⟨h1, h2⟩; subst h1 h2; congr 1; funext i; fin_cases i <;> rfl
      · intro h
        have ha := eq_of_heq (GroundTerm.app.inj h).2
        exact ⟨congrFun ha 0, congrFun ha 1⟩
    | p | step | s | sep => simp [unRn, Rn]

/-- Is `L = ne (Sp x) Tt`? If so, return `some x`. -/
def isNegSp (L : Lit T) : Option T :=
  (litPartner Tt L).bind unSp

theorem isNegSp_eq_some_iff {L : Lit T} {x : T} :
    isNegSp L = some x ↔ L = ne (Sp x) Tt := by
  unfold isNegSp
  cases h : litPartner Tt L with
  | none =>
    simp only [Option.bind_none, reduceCtorEq, false_iff]
    intro hL
    rw [hL, ne_comm', litPartner_ne] at h
    cases h
  | some s =>
    simp only [Option.bind_some, unSp_eq_some_iff]
    constructor
    · rintro rfl
      rw [litPartner_eq_some_iff, ne_comm'] at h
      exact h
    · rintro rfl
      have hs : litPartner Tt (ne (Sp x) Tt) = some (Sp x) := by rw [ne_comm', litPartner_ne]
      rw [h] at hs
      cases hs
      rfl

/-! ## Explicit pair selector (symmetric on unordered pairs) -/

/-- Decidable test: in a 2-literal clause `{L₁, L₂}`, is `L₁` the unique selected literal under
`Out S` with `L₂` as the other literal? -/
def isSelectedFirst (S : System) (L₁ L₂ : Lit T) : Bool :=
  (match isNegSp L₂, litPartner Clauses.h1 L₁ with
   | some x, some r =>
       match unRn r with
       | some (_, x') => decide (tcode x = tcode x')
       | none => false
   | _, _ => false) ||
  (match isNegSp L₁, litPartner (H S.out1) L₂ with
   | some x, some u =>
       decide (tcode u = tcode x) ||
       match unRn u with
       | some (_, x') =>
           decide (tcode x' = tcode x) ||
           match unSt x' with
           | some x'' => decide (tcode x'' = tcode x)
           | none => false
       | none => false
   | _, _ => false) ||
  (match litPartner (H S.out1) L₁, litPartner (H S.out0) L₂ with
   | some u, some v =>
       match unRn v with
       | some (_, vx) =>
           decide (tcode vx = tcode u) ||
           match unRn u with
           | some (_, ux) => decide (tcode ux = tcode vx)
           | none => false
       | none => false
   | _, _ => false) ||
  (match litPartner (H S.out0) L₁, litPartner (H S.out1) L₂ with
   | some v, some u =>
       match unRn u with
       | some (_, ux) =>
           match unSt ux with
           | some y =>
               decide (tcode v = tcode y) ||
               match unRn v with
               | some (_, vx) => decide (tcode vx = tcode y)
               | none => false
           | none => false
       | none => false
   | _, _ => false)

/-- Logical characterization of `isSelectedFirst S L₁ L₂ = true`. -/
def SelectedFirstSpec (S : System) (L₁ L₂ : Lit T) : Prop :=
  (∃ t x, L₁ = ne Clauses.h1 (Rn t x) ∧ L₂ = ne (Sp x) Tt) ∨
  (∃ x, L₁ = ne (Sp x) Tt ∧
    (L₂ = ne (H S.out1) x ∨ (∃ t, L₂ = ne (H S.out1) (Rn t x)) ∨
      ∃ t, L₂ = ne (H S.out1) (Rn t (St x)))) ∨
  (∃ t x, L₁ = ne (H S.out1) x ∧ L₂ = ne (H S.out0) (Rn t x)) ∨
  (∃ t t' x, L₁ = ne (H S.out1) (Rn t x) ∧ L₂ = ne (H S.out0) (Rn t' x)) ∨
  (∃ t x, L₁ = ne (H S.out0) x ∧ L₂ = ne (H S.out1) (Rn t (St x))) ∨
  (∃ t t' x, L₁ = ne (H S.out0) (Rn t' x) ∧ L₂ = ne (H S.out1) (Rn t (St x)))

theorem isSelectedFirst_iff (S : System) (L₁ L₂ : Lit T) :
    isSelectedFirst S L₁ L₂ = true ↔ SelectedFirstSpec S L₁ L₂ := by
  unfold isSelectedFirst SelectedFirstSpec
  simp only [Bool.or_eq_true]
  constructor
  · rintro (((hc1 | hc2) | hc3) | hc4)
    · cases hs : isNegSp L₂ with
      | none => simp [hs] at hc1
      | some x =>
        cases hr : litPartner Clauses.h1 L₁ with
        | none => simp [hs, hr] at hc1
        | some r =>
          cases hu : unRn r with
          | none => simp [hs, hr, hu] at hc1
          | some p =>
            simp only [hs, hr, hu, decide_eq_true_eq] at hc1
            have hxx : x = p.2 := tcode_eq_iff.mp hc1
            subst hxx
            have hL2 := isNegSp_eq_some_iff.mp hs
            have hL1 := litPartner_eq_some_iff.mp hr
            have hr_eq := unRn_eq_some_iff.mp hu
            exact Or.inl ⟨p.1, p.2, hr_eq ▸ hL1, hL2⟩
    · cases hs : isNegSp L₁ with
      | none => simp [hs] at hc2
      | some x =>
        cases hu : litPartner (H S.out1) L₂ with
        | none => simp [hs, hu] at hc2
        | some u =>
          simp only [hs, hu, Bool.or_eq_true, decide_eq_true_eq] at hc2
          have hL1 := isNegSp_eq_some_iff.mp hs
          have hL2 := litPartner_eq_some_iff.mp hu
          rcases hc2 with hux | hc2
          · have : u = x := tcode_eq_iff.mp hux
            subst this
            exact Or.inr (Or.inl ⟨u, hL1, Or.inl hL2⟩)
          · cases hrn : unRn u with
            | none => simp [hrn] at hc2
            | some p =>
              simp only [hrn, Bool.or_eq_true, decide_eq_true_eq] at hc2
              have hu_eq := unRn_eq_some_iff.mp hrn
              rcases hc2 with hpx | hc2
              · have : p.2 = x := tcode_eq_iff.mp hpx
                rw [this] at hu_eq
                exact Or.inr (Or.inl ⟨x, hL1, Or.inr (Or.inl ⟨p.1, hu_eq ▸ hL2⟩)⟩)
              · cases hst : unSt p.2 with
                | none => simp [hst] at hc2
                | some y =>
                  simp only [hst, decide_eq_true_eq] at hc2
                  have : y = x := tcode_eq_iff.mp hc2
                  subst this
                  have hp2 := unSt_eq_some_iff.mp hst
                  exact Or.inr (Or.inl ⟨y, hL1, Or.inr (Or.inr ⟨p.1, hp2 ▸ hu_eq ▸ hL2⟩)⟩)
    · cases hu : litPartner (H S.out1) L₁ with
      | none => simp [hu] at hc3
      | some u =>
        cases hv : litPartner (H S.out0) L₂ with
        | none => simp [hu, hv] at hc3
        | some v =>
          cases hrv : unRn v with
          | none => simp [hu, hv, hrv] at hc3
          | some pv =>
            simp only [hu, hv, hrv, Bool.or_eq_true, decide_eq_true_eq] at hc3
            have hL1 := litPartner_eq_some_iff.mp hu
            have hL2 := litPartner_eq_some_iff.mp hv
            have hv_eq := unRn_eq_some_iff.mp hrv
            rcases hc3 with hvu | hc3
            · have : pv.2 = u := tcode_eq_iff.mp hvu
              rw [this] at hv_eq
              exact Or.inr (Or.inr (Or.inl ⟨pv.1, u, hL1, hv_eq ▸ hL2⟩))
            · cases hru : unRn u with
              | none => simp [hru] at hc3
              | some pu =>
                simp only [hru, decide_eq_true_eq] at hc3
                have hu_eq := unRn_eq_some_iff.mp hru
                have : pu.2 = pv.2 := tcode_eq_iff.mp hc3
                rw [this] at hu_eq
                exact Or.inr (Or.inr (Or.inr (Or.inl ⟨pu.1, pv.1, pv.2, hu_eq ▸ hL1, hv_eq ▸ hL2⟩)))
    · cases hv : litPartner (H S.out0) L₁ with
      | none => simp [hv] at hc4
      | some v =>
        cases hu : litPartner (H S.out1) L₂ with
        | none => simp [hv, hu] at hc4
        | some u =>
          cases hru : unRn u with
          | none => simp [hv, hu, hru] at hc4
          | some pu =>
            cases hst : unSt pu.2 with
            | none => simp [hv, hu, hru, hst] at hc4
            | some y =>
              simp only [hv, hu, hru, hst, Bool.or_eq_true, decide_eq_true_eq] at hc4
              have hL1 := litPartner_eq_some_iff.mp hv
              have hL2 := litPartner_eq_some_iff.mp hu
              have hu_eq := unRn_eq_some_iff.mp hru
              have hpu2 := unSt_eq_some_iff.mp hst
              rcases hc4 with hvy | hc4
              · have : v = y := tcode_eq_iff.mp hvy
                subst this
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pu.1, v, hL1, hpu2 ▸ hu_eq ▸ hL2⟩))))
              · cases hrv : unRn v with
                | none => simp [hrv] at hc4
                | some pv =>
                  simp only [hrv, decide_eq_true_eq] at hc4
                  have hv_eq := unRn_eq_some_iff.mp hrv
                  have : pv.2 = y := tcode_eq_iff.mp hc4
                  rw [this] at hv_eq
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    ⟨pu.1, pv.1, y, hv_eq ▸ hL1, hpu2 ▸ hu_eq ▸ hL2⟩))))
  · rintro (⟨t, x, rfl, rfl⟩ | ⟨x, rfl, rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩⟩ |
            ⟨t, x, rfl, rfl⟩ | ⟨t, t', x, rfl, rfl⟩ |
            ⟨t, x, rfl, rfl⟩ | ⟨t, t', x, rfl, rfl⟩)
    · left; left; left
      simp [isNegSp_eq_some_iff.mpr rfl, litPartner_ne, unRn_Rn]
    · left; left; right
      simp [isNegSp_eq_some_iff.mpr rfl, litPartner_ne]
    · left; left; right
      simp [isNegSp_eq_some_iff.mpr rfl, litPartner_ne, unRn_Rn]
    · left; left; right
      simp [isNegSp_eq_some_iff.mpr rfl, litPartner_ne, unRn_Rn, unSt_St]
    · left; right
      simp [litPartner_ne, unRn_Rn]
    · left; right
      simp [litPartner_ne, unRn_Rn]
    · right
      simp [litPartner_ne, unRn_Rn, unSt_St]
    · right
      simp [litPartner_ne, unRn_Rn, unSt_St]

theorem isSelectedFirst_neg {S : System} {L₁ L₂ : Lit T} (h : isSelectedFirst S L₁ L₂ = true) :
    L₁.negative = true := by
  rcases (isSelectedFirst_iff S L₁ L₂).mp h with
    ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ |
    ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ <;> rfl

/-- Helper: `ne a b = ne c d` iff `{a, b} = {c, d}`. -/
private theorem ne_eq_ne_iff {a b c d : T} :
    ne a b = ne c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have hmax : max a b = max c d := congrArg Lit.lhs h
    have hmin : min a b = min c d := congrArg Lit.rhs h
    rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
    · rw [max_eq_right hab, max_eq_right hcd] at hmax
      rw [min_eq_left hab, min_eq_left hcd] at hmin
      exact Or.inl ⟨hmin, hmax⟩
    · rw [max_eq_right hab, max_eq_left hcd] at hmax
      rw [min_eq_left hab, min_eq_right hcd] at hmin
      exact Or.inr ⟨hmin, hmax⟩
    · rw [max_eq_left hab, max_eq_right hcd] at hmax
      rw [min_eq_right hab, min_eq_left hcd] at hmin
      exact Or.inr ⟨hmax, hmin⟩
    · rw [max_eq_left hab, max_eq_left hcd] at hmax
      rw [min_eq_right hab, min_eq_right hcd] at hmin
      exact Or.inl ⟨hmax, hmin⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact ne_comm' a b

private theorem H_ne_H {S : System} (hne : S.out0 ≠ S.out1) : H S.out0 ≠ H S.out1 :=
  fun h => hne (emb_injective (St_inj h))

private theorem ne_h1_Rn_ne_Sp (t x y : T) : ne Clauses.h1 (Rn t x) ≠ ne (Sp y) Tt := by
  intro h; rcases ne_eq_ne_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1

private theorem ne_H_ne_Sp (o u y : T) : ne (St o) u ≠ ne (Sp y) Tt := by
  intro h; rcases ne_eq_ne_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1

private theorem ne_H_ne_h1_Rn (o u t x : T) : ne (St o) u ≠ ne Clauses.h1 (Rn t x) := by
  intro h; rcases ne_eq_ne_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1

private theorem ne_H_same_Rn {o : BTree} {t x y : T}
    (h : ne (H o) (Rn t x) = ne (H o) y) : y = Rn t x := by
  rcases ne_eq_ne_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
  · exact h2.symm
  · cases h2

private theorem ne_H_diff_Rn {o₁ o₂ : BTree} (hne : H o₁ ≠ H o₂) {t x y : T}
    (h : ne (H o₁) (Rn t x) = ne (H o₂) y) : False := by
  rcases ne_eq_ne_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact hne h1
  · cases h2

/-- **Mutual exclusivity (no ties)**: whenever `S.out0 ≠ S.out1`, `SelectedFirstSpec S L₁ L₂` and
`SelectedFirstSpec S L₂ L₁` can never both hold. -/
theorem selectedFirstSpec_asymm {S : System} (hne : S.out0 ≠ S.out1) {L₁ L₂ : Lit T}
    (h12 : SelectedFirstSpec S L₁ L₂) (h21 : SelectedFirstSpec S L₂ L₁) : False := by
  have hHne : H S.out0 ≠ H S.out1 := H_ne_H hne
  have hHne' : H S.out1 ≠ H S.out0 := hHne.symm
  rcases h12 with ⟨t1, x1, rfl, rfl⟩ | ⟨x1, rfl, h1b⟩ | ⟨t1, x1, rfl, rfl⟩ |
                  ⟨t1, t1', x1, rfl, rfl⟩ | ⟨t1, x1, rfl, rfl⟩ | ⟨t1, t1', x1, rfl, rfl⟩
  · rcases h21 with ⟨t2, x2, hA, _⟩ | ⟨x2, _, hB⟩ | ⟨t2, x2, hA, _⟩ |
                    ⟨t2, t2', x2, hA, _⟩ | ⟨t2, x2, hA, _⟩ | ⟨t2, t2', x2, hA, _⟩
    · exact ne_h1_Rn_ne_Sp t2 x2 x1 hA.symm
    · rcases hB with hB | ⟨t2, hB⟩ | ⟨t2, hB⟩ <;> exact ne_H_ne_h1_Rn _ _ t1 x1 hB.symm
    · exact ne_H_ne_Sp _ x2 x1 hA.symm
    · exact ne_H_ne_Sp _ (Rn t2 x2) x1 hA.symm
    · exact ne_H_ne_Sp _ x2 x1 hA.symm
    · exact ne_H_ne_Sp _ (Rn t2' x2) x1 hA.symm
  · rcases h21 with ⟨t2, x2, hA, _⟩ | ⟨x2, hA, _⟩ | ⟨t2, x2, _, hB⟩ |
                    ⟨t2, t2', x2, _, hB⟩ | ⟨t2, x2, _, hB⟩ | ⟨t2, t2', x2, _, hB⟩
    · rcases h1b with rfl | ⟨t1, rfl⟩ | ⟨t1, rfl⟩ <;> exact ne_H_ne_h1_Rn _ _ t2 x2 hA
    · rcases h1b with rfl | ⟨t1, rfl⟩ | ⟨t1, rfl⟩ <;> exact ne_H_ne_Sp _ _ x2 hA
    · exact ne_H_ne_Sp _ (Rn t2 x2) x1 hB.symm
    · exact ne_H_ne_Sp _ (Rn t2' x2) x1 hB.symm
    · exact ne_H_ne_Sp _ (Rn t2 (St x2)) x1 hB.symm
    · exact ne_H_ne_Sp _ (Rn t2 (St x2)) x1 hB.symm
  · -- L₁ = ne (H out1) x1, L₂ = ne (H out0) (Rn t1 x1)
    rcases h21 with ⟨t2, x2, hA, _⟩ | ⟨x2, hA, _⟩ | ⟨t2, x2, hA, _⟩ |
                    ⟨t2, t2', x2, hA, _⟩ | ⟨t2, x2, hA, hB⟩ | ⟨t2, t2', x2, hA, hB⟩
    · exact ne_H_ne_h1_Rn _ _ t2 x2 hA
    · exact ne_H_ne_Sp _ _ x2 hA
    · exact ne_H_diff_Rn hHne hA
    · exact ne_H_diff_Rn hHne hA
    · have hx2 : x2 = Rn t1 x1 := ne_H_same_Rn hA
      have hx1 : x1 = Rn t2 (St x2) := ne_H_same_Rn hB.symm
      rw [hx2] at hx1
      exact ne_subterm_Rn_St_Rn t2 t1 x1 hx1
    · have h1 := ne_H_same_Rn hA
      have hx1 : x1 = Rn t2 (St x2) := ne_H_same_Rn hB.symm
      obtain ⟨_, hxx⟩ := Rn_inj h1
      rw [hxx] at hx1
      exact ne_subterm_Rn_St t2 x1 hx1
  · -- L₁ = ne (H out1) (Rn t1 x1), L₂ = ne (H out0) (Rn t1' x1)
    rcases h21 with ⟨t2, x2, hA, _⟩ | ⟨x2, hA, _⟩ | ⟨t2, x2, hA, _⟩ |
                    ⟨t2, t2', x2, hA, _⟩ | ⟨t2, x2, hA, hB⟩ | ⟨t2, t2', x2, hA, hB⟩
    · exact ne_H_ne_h1_Rn _ _ t2 x2 hA
    · exact ne_H_ne_Sp _ _ x2 hA
    · exact ne_H_diff_Rn hHne hA
    · exact ne_H_diff_Rn hHne hA
    · have hx2 : x2 = Rn t1' x1 := ne_H_same_Rn hA
      have h2 := ne_H_same_Rn hB
      obtain ⟨_, hxx⟩ := Rn_inj h2
      rw [hx2] at hxx
      exact ne_subterm_St_Rn t1' x1 hxx.symm
    · have h1 := ne_H_same_Rn hA
      have h2 := ne_H_same_Rn hB
      obtain ⟨_, hxx1⟩ := Rn_inj h1
      obtain ⟨_, hxx2⟩ := Rn_inj h2
      rw [← hxx1] at hxx2
      exact ne_subterm_St x2 hxx2.symm
  · -- L₁ = ne (H out0) x1, L₂ = ne (H out1) (Rn t1 (St x1))
    rcases h21 with ⟨t2, x2, hA, _⟩ | ⟨x2, hA, _⟩ | ⟨t2, x2, hA, hB⟩ |
                    ⟨t2, t2', x2, hA, hB⟩ | ⟨t2, x2, hA, _⟩ | ⟨t2, t2', x2, hA, _⟩
    · exact ne_H_ne_h1_Rn _ _ t2 x2 hA
    · exact ne_H_ne_Sp _ _ x2 hA
    · have hx2 : x2 = Rn t1 (St x1) := ne_H_same_Rn hA
      have hx1 : x1 = Rn t2 x2 := ne_H_same_Rn hB.symm
      rw [hx1] at hx2
      exact ne_subterm_Rn_St_Rn t1 t2 x2 hx2
    · have h1 := ne_H_same_Rn hA
      have hx1 : x1 = Rn t2' x2 := ne_H_same_Rn hB.symm
      obtain ⟨_, hxx⟩ := Rn_inj h1
      rw [hx1] at hxx
      exact ne_subterm_St_Rn t2' x2 hxx
    · exact ne_H_diff_Rn hHne' hA
    · exact ne_H_diff_Rn hHne' hA
  · -- L₁ = ne (H out0) (Rn t1' x1), L₂ = ne (H out1) (Rn t1 (St x1))
    rcases h21 with ⟨t2, x2, hA, _⟩ | ⟨x2, hA, _⟩ | ⟨t2, x2, hA, hB⟩ |
                    ⟨t2, t2', x2, hA, hB⟩ | ⟨t2, x2, hA, _⟩ | ⟨t2, t2', x2, hA, _⟩
    · exact ne_H_ne_h1_Rn _ _ t2 x2 hA
    · exact ne_H_ne_Sp _ _ x2 hA
    · have hx2 : x2 = Rn t1 (St x1) := ne_H_same_Rn hA
      have h2 := ne_H_same_Rn hB
      obtain ⟨_, hxx⟩ := Rn_inj h2
      rw [hx2] at hxx
      exact ne_subterm_Rn_St t1 x1 hxx.symm
    · have h1 := ne_H_same_Rn hA
      have h2 := ne_H_same_Rn hB
      obtain ⟨_, hxx1⟩ := Rn_inj h1
      obtain ⟨_, hxx2⟩ := Rn_inj h2
      rw [← hxx2] at hxx1
      exact ne_subterm_St x2 hxx1
    · exact ne_H_diff_Rn hHne' hA
    · exact ne_H_diff_Rn hHne' hA

/-- Symmetric pair selector on two literals. -/
def selectPair (S : System) (L₁ L₂ : Lit T) : Option (Lit T) :=
  let b1 := isSelectedFirst S L₁ L₂
  let b2 := isSelectedFirst S L₂ L₁
  if b1 && !b2 then some L₁
  else if b2 && !b1 then some L₂
  else none

theorem selectPair_comm (S : System) (L₁ L₂ : Lit T) :
    selectPair S L₁ L₂ = selectPair S L₂ L₁ := by
  unfold selectPair
  cases isSelectedFirst S L₁ L₂ <;> cases isSelectedFirst S L₂ L₁ <;> rfl

theorem selectPair_mem {S : System} {L₁ L₂ L : Lit T} (h : selectPair S L₁ L₂ = some L) :
    L = L₁ ∨ L = L₂ := by
  unfold selectPair at h
  cases h1 : isSelectedFirst S L₁ L₂ <;> cases h2 : isSelectedFirst S L₂ L₁ <;>
    simp [h1, h2] at h
  · exact Or.inr h.symm
  · exact Or.inl h.symm

theorem selectPair_neg {S : System} {L₁ L₂ L : Lit T} (h : selectPair S L₁ L₂ = some L) :
    L.negative = true := by
  unfold selectPair at h
  cases h1 : isSelectedFirst S L₁ L₂ <;> cases h2 : isSelectedFirst S L₂ L₁ <;>
    simp [h1, h2] at h
  · subst h; exact isSelectedFirst_neg h2
  · subst h; exact isSelectedFirst_neg h1

/-- Explicit list-level selector (permutation-invariant). -/
def selectList (S : System) : List (Lit T) → Option (Lit T)
  | [L] => if L.negative then some L else none
  | [L₁, L₂] => selectPair S L₁ L₂
  | _ => none

theorem selectList_perm (S : System) {l₁ l₂ : List (Lit T)} (hp : l₁.Perm l₂) :
    selectList S l₁ = selectList S l₂ := by
  cases l₁ with
  | nil =>
    have hnil : l₂ = [] := List.perm_nil.mp hp.symm
    rw [hnil]
  | cons a t =>
    cases t with
    | nil =>
      rw [List.perm_singleton.mp hp.symm]
    | cons b t' =>
      cases t' with
      | nil =>
        have hlen := hp.length_eq
        cases l₂ with
        | nil => simp at hlen
        | cons x xs =>
          cases xs with
          | nil => simp at hlen
          | cons y ys =>
            cases ys with
            | cons _ _ => simp at hlen
            | nil =>
              have hx : x ∈ [a, b] := hp.mem_iff.mpr (by simp)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · rw [List.perm_singleton.mp hp.cons_inv.symm]
              · have hp2 : [x, a].Perm [x, y] := (List.Perm.swap x a []).symm.trans hp
                rw [List.perm_singleton.mp hp2.cons_inv.symm]
                exact selectPair_comm S a x
      | cons c cs =>
        have hlen := hp.length_eq
        cases l₂ with
        | nil => simp at hlen
        | cons _ xs =>
          cases xs with
          | nil => simp at hlen
          | cons _ ys =>
            cases ys with
            | nil => simp at hlen
            | cons _ _ => rfl

/-- **Explicit, `Classical.choose`-free computable ground selection for clocked clause sets.** -/
def effectiveSel (S : System) : Selection T where
  sel C := Quot.liftOn C (selectList S) (fun _ _ hp => selectList_perm S hp)
  mem := by
    intro C L h
    induction C using Quot.inductionOn with
    | _ l =>
      change selectList S l = some L at h
      cases l with
      | nil => cases h
      | cons a t =>
        cases t with
        | nil =>
          simp only [selectList] at h
          split at h
          · cases h; exact Multiset.mem_coe.mpr List.mem_cons_self
          · cases h
        | cons b t' =>
          cases t' with
          | nil =>
            rcases selectPair_mem h with rfl | rfl
            · exact Multiset.mem_coe.mpr List.mem_cons_self
            · exact Multiset.mem_coe.mpr (List.mem_cons_of_mem _ List.mem_cons_self)
          | cons _ _ => cases h
  negative := by
    intro C L h
    induction C using Quot.inductionOn with
    | _ l =>
      change selectList S l = some L at h
      cases l with
      | nil => cases h
      | cons a t =>
        cases t with
        | nil =>
          simp only [selectList] at h
          split at h
          · next hn => cases h; exact hn
          · cases h
        | cons b t' =>
          cases t' with
          | nil => exact selectPair_neg h
          | cons _ _ => cases h

/-! ## Agreement with `Out S` and zero-tie theorem -/

theorem effectiveSel_of_out {S : System} (hne : S.out0 ≠ S.out1) {C : Clause T} {s : Option (Lit T)}
    (h : Out S C s) : (effectiveSel S).sel C = s := by
  have hpair : ∀ L₁ L₂ : Lit T, SelectedFirstSpec S L₁ L₂ →
      (effectiveSel S).sel (L₁ ::ₘ L₂ ::ₘ 0) = some L₁ := by
    intro L₁ L₂ hsp
    change selectPair S L₁ L₂ = some L₁
    have h1 : isSelectedFirst S L₁ L₂ = true := (isSelectedFirst_iff S L₁ L₂).mpr hsp
    have h2 : isSelectedFirst S L₂ L₁ = false := by
      cases hb : isSelectedFirst S L₂ L₁ with
      | false => rfl
      | true => exact False.elim (selectedFirstSpec_asymm hne hsp ((isSelectedFirst_iff S L₂ L₁).mp hb))
    simp [selectPair, h1, h2]
  cases h with
  | unit _ => rfl
  | @sep t x _ _ =>
    change selectPair S _ _ = none
    have h1 : isSelectedFirst S (eqn (Sp x) Tt) (ne Clauses.h0 (Rn t x)) = false := by
      cases hb : isSelectedFirst S _ _ with
      | false => rfl
      | true => exact False.elim (Bool.false_ne_true (isSelectedFirst_neg hb))
    have h2 : isSelectedFirst S (ne Clauses.h0 (Rn t x)) (eqn (Sp x) Tt) = false := by
      cases hb : isSelectedFirst S _ _ with
      | false => rfl
      | true =>
        rcases (isSelectedFirst_iff S _ _).mp hb with
          ⟨_, _, _, h2'⟩ | ⟨_, _, h2'⟩ | ⟨_, _, _, h2'⟩ |
          ⟨_, _, _, _, h2'⟩ | ⟨_, _, _, h2'⟩ | ⟨_, _, _, _, h2'⟩
        · exact False.elim (Bool.false_ne_true (congrArg Lit.negative h2'))
        · rcases h2' with h2' | ⟨_, h2'⟩ | ⟨_, h2'⟩ <;>
            exact False.elim (Bool.false_ne_true (congrArg Lit.negative h2'))
        · exact False.elim (Bool.false_ne_true (congrArg Lit.negative h2'))
        · exact False.elim (Bool.false_ne_true (congrArg Lit.negative h2'))
        · exact False.elim (Bool.false_ne_true (congrArg Lit.negative h2'))
        · exact False.elim (Bool.false_ne_true (congrArg Lit.negative h2'))
    simp [selectPair, h1, h2]
  | dist => rfl
  | distH => rfl
  | nsep _ _ => exact hpair _ _ (Or.inl ⟨_, _, rfl, rfl⟩)
  | nsepH _ _ => exact hpair _ _ (Or.inr (Or.inl ⟨_, rfl, Or.inr (Or.inl ⟨_, rfl⟩)⟩))
  | nsepZ _ => exact hpair _ _ (Or.inr (Or.inl ⟨_, rfl, Or.inl rfl⟩))
  | nsepS _ _ => exact hpair _ _ (Or.inr (Or.inl ⟨_, rfl, Or.inr (Or.inr ⟨_, rfl⟩)⟩))
  | nsepOut => rfl
  | zr _ _ => exact hpair _ _ (Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl⟩)))
  | rr _ _ _ => exact hpair _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl, rfl⟩))))
  | rs _ _ _ => exact hpair _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl, rfl⟩)))))
  | zs _ _ => exact hpair _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl⟩)))))

/-- **Zero ties in `Out S`**: if `S.out0 ≠ S.out1`, every ground clause has at most one `Out S`
selection outcome (including `none` vs `some L` and `some L₁` vs `some L₂`). -/
theorem out_selected_unique {S : System} (hne : S.out0 ≠ S.out1) {C : Clause T}
    {s₁ s₂ : Option (Lit T)} (h₁ : Out S C s₁) (h₂ : Out S C s₂) : s₁ = s₂ :=
  (effectiveSel_of_out hne h₁).symm.trans (effectiveSel_of_out hne h₂)

/-- **`effectiveSel S` agrees identically with `Clauses.selection S` on every clause of `final S`.** -/
theorem effectiveSel_eq_selection {S : System} (hne : S.out0 ≠ S.out1) {C : Clause T}
    (hC : C ∈ Clauses.final S) : (effectiveSel S).sel C = (Clauses.selection S).sel C := by
  obtain ⟨s, hs⟩ := hC
  rw [effectiveSel_of_out hne hs]
  cases s with
  | none =>
    cases hsel : (Clauses.selection S).sel C with
    | none => rfl
    | some L =>
      have hL : Out S C (some L) := Clauses.out_of_sel hsel
      have hEq : (none : Option (Lit T)) = some L := out_selected_unique hne hs hL
      cases hEq
  | some L =>
    cases hsel : (Clauses.selection S).sel C with
    | none => exact absurd hs (Clauses.not_out_of_sel hsel L)
    | some L' =>
      have hL' : Out S C (some L') := Clauses.out_of_sel hsel
      exact out_selected_unique hne hs hL'

/-- Any two selections that agree on a clause set `N` have identical `SelSaturated` status on `N`. -/
theorem selSaturated_congr {S₁ S₂ : Selection T} {N : Set (Clause T)}
    (heq : ∀ C ∈ N, S₁.sel C = S₂.sel C) (hsat : SelSaturated S₁ N) :
    SelSaturated S₂ N := by
  intro side main concl hinf hside hmain
  have hinf1 : SelInference S₁ side main concl := by
    cases hinf with
    | posSup D C L c dec sf sm pos lg st mf mm sm' =>
      have hD : Lit.pos _ _ dec.le ::ₘ D ∈ N := hside _ rfl
      rw [← heq _ hD] at sf
      rw [← heq _ hmain] at mf
      exact .posSup D C L c dec sf sm pos lg st mf mm sm'
    | negSup D C L c dec sf sm neg lg st elig =>
      have hD : Lit.pos _ _ dec.le ::ₘ D ∈ N := hside _ rfl
      rw [← heq _ hD] at sf
      have elig1 : Eligible S₁ L C := by
        rcases elig with hs | ⟨hf, hmax⟩
        · exact Or.inl ((heq _ hmain).trans hs)
        · exact Or.inr ⟨(heq _ hmain).trans hf, hmax⟩
      exact .negSup D C L c dec sf sm neg lg st elig1
    | eqRes _ L neg triv elig =>
      have elig1 : Eligible S₁ L concl := by
        rcases elig with hs | ⟨hf, hmax⟩
        · exact Or.inl ((heq _ hmain).trans hs)
        · exact Or.inr ⟨(heq _ hmain).trans hf, hmax⟩
      exact .eqRes concl L neg triv elig1
    | eqFact C L L' pos pos' same st mf mm =>
      rw [← heq _ hmain] at mf
      exact .eqFact C L L' pos pos' same st mf mm
  exact hsat side main concl hinf1 hside hmain

/-- **Ground saturation with the explicit computable selection `effectiveSel S`.** -/
theorem effectiveSel_saturated {S : System} (hS : Clauses.Orthogonal S) :
    SelSaturated (effectiveSel S) (Clauses.final S) :=
  selSaturated_congr (fun _ hC => (effectiveSel_eq_selection hS.ne hC).symm) (Clauses.saturated hS)

/-- **Both finite final clause lists (`d = true` and `d = false`) are ground-saturated under
`effectiveSel S`.** -/
theorem effectiveSel_final_saturated {S : System} (hS : Clauses.Orthogonal S) (d : Bool) :
    SelSaturated (effectiveSel S) (Reading.groundSet (Reading.finalBodies S d)) := by
  refine selSaturated_congr (fun C hC => ?_) (Reading.final_saturated hS d)
  have hsub : Reading.groundSet (Reading.finalBodies S d) ⊆ Clauses.final S := by
    cases d with
    | true => exact (Reading.groundSet_out S).le
    | false => rw [Reading.ground_insert]; exact Set.subset_insert _ _
  exact (effectiveSel_eq_selection hS.ne (hsub hC)).symm

/-! ## Primitive-recursive witness for selection-absence on coded literal lists -/

/-- Decidable check on an explicit list of signed term pairs `(negative, a, b)`: is nothing selected
by `effectiveSel S`? The LPO comparison is not needed. -/
def pairPartner (a : T) (L : Bool × T × T) : Option T :=
  if L.1 then
    if tcode L.2.1 = tcode a then some L.2.2
    else if tcode L.2.2 = tcode a then some L.2.1
    else none
  else none

theorem pairPartner_eq_litPartner (a : T) (L : Bool × T × T) :
    pairPartner a L = litPartner a (Lit.make L.1 L.2.1 L.2.2) := by
  unfold pairPartner litPartner
  cases L with
  | mk neg p =>
    cases p with
    | mk u v =>
      cases neg with
      | false => rfl
      | true =>
        simp only [Lit.make, ↓reduceIte, tcode_eq_iff]
        rcases le_total u v with h | h
        · rw [max_eq_right h, min_eq_left h]
          by_cases huv : u = a
          · subst huv
            by_cases hvv : v = u <;> simp [hvv]
          · by_cases hvv : v = a <;> simp [huv, hvv]
        · rw [max_eq_left h, min_eq_right h]

def isNegSpRaw (L : Bool × T × T) : Option T :=
  (pairPartner Tt L).bind unSp

/-- Helper: extract the second argument of `Rn t x`, or `none`. -/
def unRnSnd (t : T) : Option T := (unRn t).map Prod.snd

/-- Helper: check if `o = some t` and `p t = true`. -/
def optCheck {α : Type} (o : Option α) (p : α → Bool) : Bool :=
  (o.map p).getD false

def isSelectedFirstRaw (S : System) (L₁ L₂ : Bool × T × T) : Bool :=
  (optCheck (isNegSpRaw L₂) fun x =>
    optCheck ((pairPartner Clauses.h1 L₁).bind unRnSnd) fun x' => decide (tcode x = tcode x')) ||
  (optCheck (isNegSpRaw L₁) fun x =>
    optCheck (pairPartner (H S.out1) L₂) fun u =>
      decide (tcode u = tcode x) ||
      optCheck (unRnSnd u) fun x' =>
        decide (tcode x' = tcode x) ||
        optCheck (unSt x') fun x'' => decide (tcode x'' = tcode x)) ||
  (optCheck (pairPartner (H S.out1) L₁) fun u =>
    optCheck ((pairPartner (H S.out0) L₂).bind unRnSnd) fun vx =>
      decide (tcode vx = tcode u) ||
      optCheck (unRnSnd u) fun ux => decide (tcode ux = tcode vx)) ||
  (optCheck (pairPartner (H S.out0) L₁) fun v =>
    optCheck (((pairPartner (H S.out1) L₂).bind unRnSnd).bind unSt) fun y =>
      decide (tcode v = tcode y) ||
      optCheck (unRnSnd v) fun vx => decide (tcode vx = tcode y))

def effectiveSelFreeRaw (S : System) : List (Bool × T × T) → Bool
  | [L] => !L.1
  | [L₁, L₂] =>
      let b1 := isSelectedFirstRaw S L₁ L₂
      let b2 := isSelectedFirstRaw S L₂ L₁
      !((b1 && !b2) || (b2 && !b1))
  | _ => true

private theorem isSelectedFirstRaw_eq (S : System) (L₁ L₂ : Bool × T × T) :
    isSelectedFirstRaw S L₁ L₂ =
      isSelectedFirst S (Lit.make L₁.1 L₁.2.1 L₁.2.2) (Lit.make L₂.1 L₂.2.1 L₂.2.2) := by
  have hsp : ∀ L, isNegSpRaw L = isNegSp (Lit.make L.1 L.2.1 L.2.2) := fun L => by
    simp [isNegSpRaw, isNegSp, pairPartner_eq_litPartner]
  unfold isSelectedFirstRaw isSelectedFirst optCheck unRnSnd
  rw [hsp L₁, hsp L₂,
    pairPartner_eq_litPartner Clauses.h1 L₁,
    pairPartner_eq_litPartner (H S.out1) L₂,
    pairPartner_eq_litPartner (H S.out1) L₁,
    pairPartner_eq_litPartner (H S.out0) L₂,
    pairPartner_eq_litPartner (H S.out0) L₁]
  congr 1; congr 1; congr 1
  · cases isNegSp (Lit.make L₂.1 L₂.2.1 L₂.2.2) <;>
      cases litPartner Clauses.h1 (Lit.make L₁.1 L₁.2.1 L₁.2.2) <;> try rfl
    rename_i x r; cases h : unRn r <;> simp [h]
  · cases isNegSp (Lit.make L₁.1 L₁.2.1 L₁.2.2) <;>
      cases litPartner (H S.out1) (Lit.make L₂.1 L₂.2.1 L₂.2.2) <;> try rfl
    rename_i x u; cases h : unRn u with
    | none => simp [h]
    | some p => cases h2 : unSt p.2 <;> simp [h, h2]
  · cases litPartner (H S.out1) (Lit.make L₁.1 L₁.2.1 L₁.2.2) <;>
      cases litPartner (H S.out0) (Lit.make L₂.1 L₂.2.1 L₂.2.2) <;> try rfl
    rename_i u v; cases h : unRn v with
    | none => simp [h]
    | some pv => cases h2 : unRn u <;> simp [h, h2]
  · cases litPartner (H S.out0) (Lit.make L₁.1 L₁.2.1 L₁.2.2) <;>
      cases litPartner (H S.out1) (Lit.make L₂.1 L₂.2.1 L₂.2.2) <;> try rfl
    rename_i v u; cases h : unRn u with
    | none => simp [h]
    | some pu =>
      cases h2 : unSt pu.2 with
      | none => simp [h, h2]
      | some y => cases h3 : unRn v <;> simp [h, h2, h3]

theorem effectiveSelFreeRaw_iff (S : System) (D : List (Bool × T × T)) :
    effectiveSelFreeRaw S D = true ↔
      (effectiveSel S).sel (D.map fun L => Lit.make L.1 L.2.1 L.2.2) = none := by
  cases D with
  | nil =>
    change true = true ↔ selectList S [] = none
    simp [selectList]
  | cons L₁ rest =>
    cases rest with
    | nil =>
      change (!L₁.1 = true) ↔ (if L₁.1 then some (Lit.make L₁.1 L₁.2.1 L₁.2.2) else none) = none
      cases L₁.1 <;> simp
    | cons L₂ rest' =>
      cases rest' with
      | nil =>
        change (!((isSelectedFirstRaw S L₁ L₂ && !isSelectedFirstRaw S L₂ L₁) ||
            (isSelectedFirstRaw S L₂ L₁ && !isSelectedFirstRaw S L₁ L₂)) = true) ↔
          selectPair S (Lit.make L₁.1 L₁.2.1 L₁.2.2) (Lit.make L₂.1 L₂.2.1 L₂.2.2) = none
        unfold selectPair
        rw [isSelectedFirstRaw_eq S L₁ L₂, isSelectedFirstRaw_eq S L₂ L₁]
        cases isSelectedFirst S (Lit.make L₁.1 L₁.2.1 L₁.2.2) (Lit.make L₂.1 L₂.2.1 L₂.2.2) <;>
          cases isSelectedFirst S (Lit.make L₂.1 L₂.2.1 L₂.2.2) (Lit.make L₁.1 L₁.2.1 L₁.2.2) <;>
          simp
      | cons L₃ rest'' =>
        change true = true ↔
          selectList S ((L₁ :: L₂ :: L₃ :: rest'').map fun L => Lit.make L.1 L.2.1 L.2.2) = none
        simp [selectList]

private theorem primrec_optBind {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → Option β} {g : β → Option γ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => (f a).bind g := by
  refine (Primrec.option_casesOn hf (Primrec.const none) (hg.comp Primrec.snd).to₂).of_eq fun a => ?_
  cases f a <;> rfl

private theorem primrec_optCheck {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → Option β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec fun q : α × β => p q.1 q.2) :
    Primrec fun a => optCheck (f a) (p a) :=
  Primrec.option_getD.comp (Primrec.option_map hf hp.to₂) (Primrec.const false)

private theorem primrec_unSp : Primrec unSp := by
  let g : ℕ → Option ℕ := fun n =>
    if n < 5 then none else if (n - 5) % 5 = 4 then some ((n - 5) / 5) else none
  have hg : Primrec g :=
    Primrec.ite (Primrec.nat_lt.comp Primrec.id (Primrec.const 5)) (Primrec.const none)
      (Primrec.ite (Primrec.eq.comp
        (Primrec.nat_mod.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 5)) (Primrec.const 5))
        (Primrec.const 4))
        (Primrec.option_some.comp (Primrec.nat_div.comp
          (Primrec.nat_sub.comp Primrec.id (Primrec.const 5)) (Primrec.const 5)))
        (Primrec.const none))
  refine (Primrec.option_map (hg.comp primrec_code) (primrec_decode.comp Primrec.snd).to₂).of_eq fun t => ?_
  cases t with
  | const c =>
    show Option.map decode (g (conIndex c)) = none
    unfold g; rw [ite_eq_left (conIndex_lt c)]; rfl
  | app f args =>
    cases f with
    | p =>
      show Option.map decode (g (5 + 5 * Nat.pair (Clauses.code (args 0)) (Clauses.code (args 1)) + 0)) = none
      unfold g; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
    | step =>
      show Option.map decode (g (5 + 5 * Clauses.code (args 0) + 1)) = none
      unfold g; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
    | run =>
      show Option.map decode (g (5 + 5 * Nat.pair (Clauses.code (args 0)) (Clauses.code (args 1)) + 2)) = none
      unfold g; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
    | s =>
      show Option.map decode (g (5 + 5 * Clauses.code (args 0) + 3)) = none
      unfold g; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
    | sep =>
      show Option.map decode (g (5 + 5 * Clauses.code (args 0) + 4)) = some (args 0)
      unfold g
      rw [ite_eq_right (by omega), ite_eq_left (by omega),
        show (5 + 5 * Clauses.code (args 0) + 4 - 5) / 5 = Clauses.code (args 0) by omega]
      simp [decode_code]

private theorem primrec_unSt : Primrec unSt := by
  let g : ℕ → Option ℕ := fun n =>
    if n < 5 then none else if (n - 5) % 5 = 1 then some ((n - 5) / 5) else none
  have hg : Primrec g :=
    Primrec.ite (Primrec.nat_lt.comp Primrec.id (Primrec.const 5)) (Primrec.const none)
      (Primrec.ite (Primrec.eq.comp
        (Primrec.nat_mod.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 5)) (Primrec.const 5))
        (Primrec.const 1))
        (Primrec.option_some.comp (Primrec.nat_div.comp
          (Primrec.nat_sub.comp Primrec.id (Primrec.const 5)) (Primrec.const 5)))
        (Primrec.const none))
  refine (Primrec.option_map (hg.comp primrec_code) (primrec_decode.comp Primrec.snd).to₂).of_eq fun t => ?_
  cases t with
  | const c =>
    show Option.map decode (g (conIndex c)) = none
    unfold g; rw [ite_eq_left (conIndex_lt c)]; rfl
  | app f args =>
    cases f with
    | p =>
      show Option.map decode (g (5 + 5 * Nat.pair (Clauses.code (args 0)) (Clauses.code (args 1)) + 0)) = none
      unfold g; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
    | step =>
      show Option.map decode (g (5 + 5 * Clauses.code (args 0) + 1)) = some (args 0)
      unfold g
      rw [ite_eq_right (by omega), ite_eq_left (by omega),
        show (5 + 5 * Clauses.code (args 0) + 1 - 5) / 5 = Clauses.code (args 0) by omega]
      simp [decode_code]
    | run =>
      show Option.map decode (g (5 + 5 * Nat.pair (Clauses.code (args 0)) (Clauses.code (args 1)) + 2)) = none
      unfold g; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
    | s =>
      show Option.map decode (g (5 + 5 * Clauses.code (args 0) + 3)) = none
      unfold g; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
    | sep =>
      show Option.map decode (g (5 + 5 * Clauses.code (args 0) + 4)) = none
      unfold g; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl

private theorem primrec_unRnSnd : Primrec unRnSnd := by
  let g : ℕ → Option ℕ := fun n =>
    if n < 5 then none else if (n - 5) % 5 = 2 then some (Nat.unpair ((n - 5) / 5)).2 else none
  have hg : Primrec g :=
    Primrec.ite (Primrec.nat_lt.comp Primrec.id (Primrec.const 5)) (Primrec.const none)
      (Primrec.ite (Primrec.eq.comp
        (Primrec.nat_mod.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 5)) (Primrec.const 5))
        (Primrec.const 2))
        (Primrec.option_some.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.nat_div.comp
          (Primrec.nat_sub.comp Primrec.id (Primrec.const 5)) (Primrec.const 5)))))
        (Primrec.const none))
  refine (Primrec.option_map (hg.comp primrec_code) (primrec_decode.comp Primrec.snd).to₂).of_eq fun t => ?_
  cases t with
  | const c =>
    show Option.map decode (g (conIndex c)) = none
    unfold g; rw [ite_eq_left (conIndex_lt c)]; rfl
  | app f args =>
    cases f with
    | p =>
      show Option.map decode (g (5 + 5 * Nat.pair (Clauses.code (args 0)) (Clauses.code (args 1)) + 0)) = none
      unfold g; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
    | step =>
      show Option.map decode (g (5 + 5 * Clauses.code (args 0) + 1)) = none
      unfold g; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
    | run =>
      show Option.map decode (g (5 + 5 * Nat.pair (Clauses.code (args 0)) (Clauses.code (args 1)) + 2)) =
        some (args 1)
      unfold g
      rw [ite_eq_right (by omega), ite_eq_left (by omega),
        show (5 + 5 * Nat.pair (Clauses.code (args 0)) (Clauses.code (args 1)) + 2 - 5) / 5 =
          Nat.pair (Clauses.code (args 0)) (Clauses.code (args 1)) by omega, Nat.unpair_pair]
      simp [decode_code]
    | s =>
      show Option.map decode (g (5 + 5 * Clauses.code (args 0) + 3)) = none
      unfold g; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
    | sep =>
      show Option.map decode (g (5 + 5 * Clauses.code (args 0) + 4)) = none
      unfold g; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl

private theorem primrec_pairPartner (a : T) : Primrec (pairPartner a) := by
  unfold pairPartner
  exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
    (Primrec.ite (Primrec.eq.comp (primrec_code.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const (tcode a)))
      (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.ite (Primrec.eq.comp (primrec_code.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const (tcode a)))
        (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.const none)))
    (Primrec.const none)

private theorem primrec_isNegSpRaw : Primrec isNegSpRaw :=
  primrec_optBind (primrec_pairPartner Tt) primrec_unSp

private theorem primrec_eqCode {α : Type} [Primcodable α] {f g : α → T}
    (hf : Primrec f) (hg : Primrec g) : Primrec fun a => decide (tcode (f a) = tcode (g a)) :=
  (Primrec.eq.comp (primrec_code.comp hf) (primrec_code.comp hg)).decide

private theorem primrec_isSelectedFirstRaw (S : System) : Primrec₂ (isSelectedFirstRaw S) := by
  let P := (Bool × T × T) × (Bool × T × T)
  have hc1 : Primrec fun p : P =>
      optCheck (isNegSpRaw p.2) fun x =>
        optCheck ((pairPartner Clauses.h1 p.1).bind unRnSnd) fun x' => decide (tcode x = tcode x') := by
    refine primrec_optCheck (primrec_isNegSpRaw.comp Primrec.snd) ?_
    refine primrec_optCheck
      (primrec_optBind ((primrec_pairPartner Clauses.h1).comp (Primrec.fst.comp Primrec.fst)) primrec_unRnSnd) ?_
    exact primrec_eqCode (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hc2 : Primrec fun p : P =>
      optCheck (isNegSpRaw p.1) fun x =>
        optCheck (pairPartner (H S.out1) p.2) fun u =>
          decide (tcode u = tcode x) ||
          optCheck (unRnSnd u) fun x' =>
            decide (tcode x' = tcode x) ||
            optCheck (unSt x') fun x'' => decide (tcode x'' = tcode x) := by
    refine primrec_optCheck (primrec_isNegSpRaw.comp Primrec.fst) ?_
    refine primrec_optCheck ((primrec_pairPartner (H S.out1)).comp (Primrec.snd.comp Primrec.fst)) ?_
    refine Primrec.or.comp (primrec_eqCode Primrec.snd (Primrec.snd.comp Primrec.fst)) ?_
    refine primrec_optCheck (primrec_unRnSnd.comp Primrec.snd) ?_
    refine Primrec.or.comp
      (primrec_eqCode Primrec.snd (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))) ?_
    refine primrec_optCheck (primrec_unSt.comp Primrec.snd) ?_
    exact primrec_eqCode Primrec.snd
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have hc3 : Primrec fun p : P =>
      optCheck (pairPartner (H S.out1) p.1) fun u =>
        optCheck ((pairPartner (H S.out0) p.2).bind unRnSnd) fun vx =>
          decide (tcode vx = tcode u) ||
          optCheck (unRnSnd u) fun ux => decide (tcode ux = tcode vx) := by
    refine primrec_optCheck ((primrec_pairPartner (H S.out1)).comp Primrec.fst) ?_
    refine primrec_optCheck
      (primrec_optBind ((primrec_pairPartner (H S.out0)).comp (Primrec.snd.comp Primrec.fst)) primrec_unRnSnd) ?_
    refine Primrec.or.comp (primrec_eqCode Primrec.snd (Primrec.snd.comp Primrec.fst)) ?_
    refine primrec_optCheck (primrec_unRnSnd.comp (Primrec.snd.comp Primrec.fst)) ?_
    exact primrec_eqCode Primrec.snd (Primrec.snd.comp Primrec.fst)
  have hc4 : Primrec fun p : P =>
      optCheck (pairPartner (H S.out0) p.1) fun v =>
        optCheck (((pairPartner (H S.out1) p.2).bind unRnSnd).bind unSt) fun y =>
          decide (tcode v = tcode y) ||
          optCheck (unRnSnd v) fun vx => decide (tcode vx = tcode y) := by
    refine primrec_optCheck ((primrec_pairPartner (H S.out0)).comp Primrec.fst) ?_
    refine primrec_optCheck
      (primrec_optBind
        (primrec_optBind ((primrec_pairPartner (H S.out1)).comp (Primrec.snd.comp Primrec.fst)) primrec_unRnSnd)
        primrec_unSt) ?_
    refine Primrec.or.comp (primrec_eqCode (Primrec.snd.comp Primrec.fst) Primrec.snd) ?_
    refine primrec_optCheck (primrec_unRnSnd.comp (Primrec.snd.comp Primrec.fst)) ?_
    exact primrec_eqCode Primrec.snd (Primrec.snd.comp Primrec.fst)
  exact (Primrec.or.comp (Primrec.or.comp (Primrec.or.comp hc1 hc2) hc3) hc4).to₂

/-- **Primitive recursiveness of the explicit selection-absence test** on coded literal lists. -/
theorem primrec_effectiveSelFree (S : System) : Primrec (effectiveSelFreeRaw S) := by
  let dflt : Bool × T × T := (false, Tt, Tt)
  let get0 : List (Bool × T × T) → Bool × T × T := fun D => D.getD 0 dflt
  let get1 : List (Bool × T × T) → Bool × T × T := fun D => D.getD 1 dflt
  have hg0 : Primrec get0 := (Primrec.list_getD dflt).comp Primrec.id (Primrec.const 0)
  have hg1 : Primrec get1 := (Primrec.list_getD dflt).comp Primrec.id (Primrec.const 1)
  have hlen : Primrec (List.length : List (Bool × T × T) → ℕ) := Primrec.list_length
  have hb1 : Primrec fun D => isSelectedFirstRaw S (get0 D) (get1 D) :=
    (primrec_isSelectedFirstRaw S).comp hg0 hg1
  have hb2 : Primrec fun D => isSelectedFirstRaw S (get1 D) (get0 D) :=
    (primrec_isSelectedFirstRaw S).comp hg1 hg0
  have hformula : Primrec fun D : List (Bool × T × T) =>
      if D.length = 1 then !(get0 D).1
      else if D.length = 2 then !((isSelectedFirstRaw S (get0 D) (get1 D) && !isSelectedFirstRaw S (get1 D) (get0 D)) ||
        (isSelectedFirstRaw S (get1 D) (get0 D) && !isSelectedFirstRaw S (get0 D) (get1 D)))
      else true :=
    Primrec.ite (Primrec.eq.comp hlen (Primrec.const 1))
      (Primrec.not.comp (Primrec.fst.comp hg0))
      (Primrec.ite (Primrec.eq.comp hlen (Primrec.const 2))
        (Primrec.not.comp (Primrec.or.comp
          (Primrec.and.comp hb1 (Primrec.not.comp hb2))
          (Primrec.and.comp hb2 (Primrec.not.comp hb1))))
        (Primrec.const true))
  refine hformula.of_eq fun D => ?_
  cases D with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => rfl
    | cons b t' =>
      cases t' <;> rfl

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition

#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.out_selected_unique
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.effectiveSel_eq_selection
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.effectiveSel_saturated
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.effectiveSel_final_saturated
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.primrec_effectiveSelFree
