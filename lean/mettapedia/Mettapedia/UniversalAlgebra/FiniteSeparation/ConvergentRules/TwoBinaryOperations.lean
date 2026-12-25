module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.ConvergentRules.TwoRules

/-!
# One rule in two binary operations whose finite models satisfy a given equation

For terms `P` and `Q` in a binary operation `m`, not variables, and a second binary operation `k`,
consider the rule

    k(k(P, P), k(k(P, P), k(k(y, k(w, w)), k(y, k(x, k(P, Q)))))) → x.

* `twoOperationRule_terminating`, `twoOperationRule_confluent`: it is convergent.
* `twoOperationRule_forces_identity`: every finite model satisfies `P ≈ Q`. Cancelling translations
  shows first that `k(w, w)` is constant and then that `k(P, Q) = k(P, P)`.
* `twoOperationRule_finSep_iff`, `twoOperationRule_finSepWithin_iff`: finite separation of terms in
  `m` is the same as for the equation `P ≈ Q`, with models of the same size; for the converse take
  `k(a, b) = a - b`.
* `twoOperationRule_undecidableLaw_undecidable`: so there is one convergent rule in two binary
  operations with undecidable finite separation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.ConvergentRules.TwoBinaryOperations

open Magma Magma.EffectiveConsequences Magma.Variables SingleLaw.Undecidable
open ConvergentRules.NoConvergentPresentation ConvergentRules.TwoRules Relation

/-! ## 1. Terms with `m` and `k`, and the rule -/

inductive MKTerm : Type
  | var : ℕ → MKTerm
  | m : MKTerm → MKTerm → MKTerm
  | k : MKTerm → MKTerm → MKTerm
  deriving DecidableEq

def mkEmb : MagmaTerm → MKTerm
  | .var i => .var i
  | .ap a b => .m (mkEmb a) (mkEmb b)

theorem mkEmb_injective : Function.Injective mkEmb := by
  intro a b h
  induction a generalizing b with
  | var i => cases b <;> simp_all [mkEmb]
  | ap a1 a2 ih1 ih2 =>
      cases b with
      | var _ => simp [mkEmb] at h
      | ap b1 b2 =>
          simp only [mkEmb, MKTerm.m.injEq] at h
          rw [ih1 h.1, ih2 h.2]

def MKTerm.subst (σ : ℕ → MKTerm) : MKTerm → MKTerm
  | .var i => σ i
  | .m a b => .m (a.subst σ) (b.subst σ)
  | .k a b => .k (a.subst σ) (b.subst σ)

def mkSize : MKTerm → ℕ
  | .var _ => 1
  | .m a b => 1 + mkSize a + mkSize b
  | .k a b => 1 + mkSize a + mkSize b

theorem mkSize_pos : ∀ t : MKTerm, 1 ≤ mkSize t
  | .var _ => le_refl 1
  | .m a _ => by have := mkSize_pos a; simp only [mkSize]; omega
  | .k a _ => by have := mkSize_pos a; simp only [mkSize]; omega

/-- Fresh variable indices `w, y, x` strictly above all variables in `P` and `Q`. -/
def freshBase (P Q : MagmaTerm) : ℕ := max (maxVar P) (maxVar Q)
def varW (P Q : MagmaTerm) : ℕ := freshBase P Q
def varY (P Q : MagmaTerm) : ℕ := freshBase P Q + 1
def varX (P Q : MagmaTerm) : ℕ := freshBase P Q + 2

/-- The single `C3` LHS pattern over `{m/2, k/2}`. -/
def twoOperationCore (P Q : MagmaTerm) : MKTerm :=
  .k (.k (.var (varY P Q)) (.k (.var (varW P Q)) (.var (varW P Q))))
     (.k (.var (varY P Q)) (.k (.var (varX P Q)) (.k (mkEmb P) (mkEmb Q))))

def twoOperationLhs (P Q : MagmaTerm) : MKTerm :=
  let pp := MKTerm.k (mkEmb P) (mkEmb P)
  .k pp (.k pp (twoOperationCore P Q))

/-- Root step of the single rule `twoOperationLhs P Q → .var (varX P Q)`. -/
inductive RootStepMK (P Q : MagmaTerm) : MKTerm → MKTerm → Prop
  | rule (σ : ℕ → MKTerm) : RootStepMK P Q ((twoOperationLhs P Q).subst σ) (σ (varX P Q))

inductive StepMK (P Q : MagmaTerm) : MKTerm → MKTerm → Prop
  | root {a b : MKTerm} : RootStepMK P Q a b → StepMK P Q a b
  | mL {a a' b : MKTerm} : StepMK P Q a a' → StepMK P Q (.m a b) (.m a' b)
  | mR {a b b' : MKTerm} : StepMK P Q b b' → StepMK P Q (.m a b) (.m a b')
  | kL {a a' b : MKTerm} : StepMK P Q a a' → StepMK P Q (.k a b) (.k a' b)
  | kR {a b b' : MKTerm} : StepMK P Q b b' → StepMK P Q (.k a b) (.k a b')

abbrev StepMKStar (P Q : MagmaTerm) : MKTerm → MKTerm → Prop := ReflTransGen (StepMK P Q)

theorem stepMKStar_mL {P Q : MagmaTerm} {a a' b : MKTerm} (h : StepMKStar P Q a a') :
    StepMKStar P Q (.m a b) (.m a' b) := by
  induction h with | refl => exact .refl | tail _ hs ih => exact ih.tail (.mL hs)

theorem stepMKStar_mR {P Q : MagmaTerm} {a b b' : MKTerm} (h : StepMKStar P Q b b') :
    StepMKStar P Q (.m a b) (.m a b') := by
  induction h with | refl => exact .refl | tail _ hs ih => exact ih.tail (.mR hs)

theorem stepMKStar_kL {P Q : MagmaTerm} {a a' b : MKTerm} (h : StepMKStar P Q a a') :
    StepMKStar P Q (.k a b) (.k a' b) := by
  induction h with | refl => exact .refl | tail _ hs ih => exact ih.tail (.kL hs)

theorem stepMKStar_kR {P Q : MagmaTerm} {a b b' : MKTerm} (h : StepMKStar P Q b b') :
    StepMKStar P Q (.k a b) (.k a b') := by
  induction h with | refl => exact .refl | tail _ hs ih => exact ih.tail (.kR hs)

theorem stepMKStar_subst {P Q : MagmaTerm} {σ σ' : ℕ → MKTerm}
    (h : ∀ i, StepMKStar P Q (σ i) (σ' i)) :
    ∀ t : MKTerm, StepMKStar P Q (t.subst σ) (t.subst σ')
  | .var i => h i
  | .m a b => (stepMKStar_mL (stepMKStar_subst h a)).trans (stepMKStar_mR (stepMKStar_subst h b))
  | .k a b => (stepMKStar_kL (stepMKStar_subst h a)).trans (stepMKStar_kR (stepMKStar_subst h b))

/-! ## 2. Termination -/

theorem stepMK_mkSize_lt {P Q : MagmaTerm} {a b : MKTerm} (h : StepMK P Q a b) : mkSize b < mkSize a := by
  induction h with
  | root hr =>
      cases hr with
      | rule σ =>
          simp only [twoOperationLhs, twoOperationCore, MKTerm.subst, mkSize]
          omega
  | mL _ ih => simp only [mkSize]; omega
  | mR _ ih => simp only [mkSize]; omega
  | kL _ ih => simp only [mkSize]; omega
  | kR _ ih => simp only [mkSize]; omega

theorem twoOperationRule_terminating (P Q : MagmaTerm) :
    WellFounded (fun b a => StepMK P Q a b) :=
  Subrelation.wf (fun h => stepMK_mkSize_lt h) (InvImage.wf mkSize Nat.lt_wfRel.wf)

/-! ## 3. Overlaps and confluence -/

def isMHead : MKTerm → Prop
  | .m _ _ => True
  | _ => False

theorem isMHead_mkEmb {t : MagmaTerm} (ht : ∃ a b, t = .ap a b) (σ : ℕ → MKTerm) :
    isMHead ((mkEmb t).subst σ) := by
  obtain ⟨a, b, rfl⟩ := ht
  trivial

/-- A term in `m` alone contains no redex. -/
def noK : MKTerm → Prop
  | .var _ => True
  | .m a b => noK a ∧ noK b
  | .k _ _ => False

theorem noK_mkEmb : ∀ t : MagmaTerm, noK (mkEmb t)
  | .var _ => trivial
  | .ap a b => ⟨noK_mkEmb a, noK_mkEmb b⟩

/-- Every step inside `(mkEmb u).subst σ` takes place inside `σ i` for some variable `i`. -/
theorem step_in_mkEmb_subst {P Q : MagmaTerm} :
    ∀ (u : MagmaTerm) (σ : ℕ → MKTerm) {c : MKTerm},
      StepMK P Q ((mkEmb u).subst σ) c →
      ∃ i t', StepMK P Q (σ i) t' ∧ StepMKStar P Q c ((mkEmb u).subst (Function.update σ i t'))
  | .var i, σ, c, hst =>
      ⟨i, c, hst, by simp [mkEmb, MKTerm.subst, Function.update]; exact .refl⟩
  | .ap a b, σ, c, hst => by
      simp only [mkEmb, MKTerm.subst] at hst
      generalize hw : MKTerm.m ((mkEmb a).subst σ) ((mkEmb b).subst σ) = w at hst
      cases hst with
      | root hr =>
          cases hr with
          | rule σ2 => simp [twoOperationLhs, MKTerm.subst] at hw
      | mL hL =>
          cases hw
          obtain ⟨i, t', hs, hred⟩ := step_in_mkEmb_subst a σ hL
          refine ⟨i, t', hs, ?_⟩
          have hupd : ∀ j, StepMKStar P Q (σ j) (Function.update σ i t' j) := fun j => by
            by_cases hj : j = i
            · subst hj; simpa [Function.update] using ReflTransGen.single hs
            · rw [Function.update_of_ne hj]
          exact (stepMKStar_mL hred).trans (stepMKStar_mR (stepMKStar_subst hupd (mkEmb b)))
      | mR hR =>
          cases hw
          obtain ⟨i, t', hs, hred⟩ := step_in_mkEmb_subst b σ hR
          refine ⟨i, t', hs, ?_⟩
          have hupd : ∀ j, StepMKStar P Q (σ j) (Function.update σ i t' j) := fun j => by
            by_cases hj : j = i
            · subst hj; simpa [Function.update] using ReflTransGen.single hs
            · rw [Function.update_of_ne hj]
          exact (stepMKStar_mR hred).trans (stepMKStar_mL (stepMKStar_subst hupd (mkEmb a)))
      | kL _ => cases hw
      | kR _ => cases hw

/-- None of the nine proper subterms of the left side with
`k` at the root unifies with the left side, if `P` and `Q` are not variables: one has `m` where the
other has `k`. -/
theorem twoOperationLhs_no_overlap {P Q : MagmaTerm} (hP : ∃ a b, P = .ap a b) (hQ : ∃ a b, Q = .ap a b)
    (σ1 σ2 : ℕ → MKTerm) :
    let pp1 := MKTerm.k ((mkEmb P).subst σ1) ((mkEmb P).subst σ1)
    let pq1 := MKTerm.k ((mkEmb P).subst σ1) ((mkEmb Q).subst σ1)
    let ww1 := MKTerm.k (σ1 (varW P Q)) (σ1 (varW P Q))
    let yww1 := MKTerm.k (σ1 (varY P Q)) ww1
    let xpq1 := MKTerm.k (σ1 (varX P Q)) pq1
    let yxpq1 := MKTerm.k (σ1 (varY P Q)) xpq1
    let core1 := MKTerm.k yww1 yxpq1
    let r1 := MKTerm.k pp1 core1
    let L2 := (twoOperationLhs P Q).subst σ2
    pp1 ≠ L2 ∧ pq1 ≠ L2 ∧ ww1 ≠ L2 ∧ yww1 ≠ L2 ∧ xpq1 ≠ L2 ∧ yxpq1 ≠ L2 ∧ core1 ≠ L2 ∧ r1 ≠ L2 := by
  obtain ⟨P1, P2, rfl⟩ := hP
  obtain ⟨Q1, Q2, rfl⟩ := hQ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; simp [twoOperationLhs, mkEmb, MKTerm.subst] at h
  · intro h; simp [twoOperationLhs, mkEmb, MKTerm.subst] at h
  · intro h
    simp only [twoOperationLhs, twoOperationCore, mkEmb, MKTerm.subst, MKTerm.k.injEq] at h
    have heq := h.1.symm.trans h.2
    simp at heq
  · intro h
    simp only [twoOperationLhs, twoOperationCore, mkEmb, MKTerm.subst, MKTerm.k.injEq] at h
    have heq := h.2.1.symm.trans h.2.2
    simp at heq
  · intro h; simp [twoOperationLhs, twoOperationCore, mkEmb, MKTerm.subst] at h
  · intro h; simp [twoOperationLhs, twoOperationCore, mkEmb, MKTerm.subst] at h
  · intro h; simp [twoOperationLhs, twoOperationCore, mkEmb, MKTerm.subst] at h
  · intro h; simp [twoOperationLhs, twoOperationCore, mkEmb, MKTerm.subst] at h

/-- Every step inside a child of an instance of the left side takes place inside some `σ i`. -/
theorem step_in_twoOperation_child {P Q : MagmaTerm} (hP : ∃ a b, P = .ap a b) (hQ : ∃ a b, Q = .ap a b)
    (σ : ℕ → MKTerm) :
    (∀ {c}, StepMK P Q ((MKTerm.k (mkEmb P) (mkEmb P)).subst σ) c →
      ∃ i t', StepMK P Q (σ i) t' ∧ StepMKStar P Q c ((MKTerm.k (mkEmb P) (mkEmb P)).subst (Function.update σ i t'))) ∧
    (∀ {c}, StepMK P Q ((MKTerm.k (MKTerm.k (mkEmb P) (mkEmb P)) (twoOperationCore P Q)).subst σ) c →
      ∃ i t', StepMK P Q (σ i) t' ∧
        StepMKStar P Q c ((MKTerm.k (MKTerm.k (mkEmb P) (mkEmb P)) (twoOperationCore P Q)).subst (Function.update σ i t'))) := by
  have hmkUpd : ∀ (i : ℕ) (t' : MKTerm), StepMK P Q (σ i) t' →
      ∀ j, StepMKStar P Q (σ j) (Function.update σ i t' j) := fun i t' hs j => by
    by_cases hj : j = i
    · subst hj; simpa [Function.update] using ReflTransGen.single hs
    · rw [Function.update_of_ne hj]
  have hpp : ∀ {c}, StepMK P Q ((MKTerm.k (mkEmb P) (mkEmb P)).subst σ) c →
      ∃ i t', StepMK P Q (σ i) t' ∧ StepMKStar P Q c ((MKTerm.k (mkEmb P) (mkEmb P)).subst (Function.update σ i t')) := by
    intro c hst
    simp only [MKTerm.subst] at hst
    generalize hw : MKTerm.k ((mkEmb P).subst σ) ((mkEmb P).subst σ) = w at hst
    cases hst with
    | root hr =>
        cases hr with | rule σ2 => exact absurd hw (twoOperationLhs_no_overlap hP hQ σ σ2).1
    | kL hL =>
        cases hw
        obtain ⟨i, t', hs, hred⟩ := step_in_mkEmb_subst P σ hL
        exact ⟨i, t', hs, (stepMKStar_kL hred).trans (stepMKStar_kR (stepMKStar_subst (hmkUpd i t' hs) (mkEmb P)))⟩
    | kR hR =>
        cases hw
        obtain ⟨i, t', hs, hred⟩ := step_in_mkEmb_subst P σ hR
        exact ⟨i, t', hs, (stepMKStar_kR hred).trans (stepMKStar_kL (stepMKStar_subst (hmkUpd i t' hs) (mkEmb P)))⟩
    | mL _ => cases hw
    | mR _ => cases hw
  have hpq : ∀ {c}, StepMK P Q ((MKTerm.k (mkEmb P) (mkEmb Q)).subst σ) c →
      ∃ i t', StepMK P Q (σ i) t' ∧ StepMKStar P Q c ((MKTerm.k (mkEmb P) (mkEmb Q)).subst (Function.update σ i t')) := by
    intro c hst
    simp only [MKTerm.subst] at hst
    generalize hw : MKTerm.k ((mkEmb P).subst σ) ((mkEmb Q).subst σ) = w at hst
    cases hst with
    | root hr => cases hr with | rule σ2 => exact absurd hw (twoOperationLhs_no_overlap hP hQ σ σ2).2.1
    | kL hL =>
        cases hw
        obtain ⟨i, t', hs, hred⟩ := step_in_mkEmb_subst P σ hL
        exact ⟨i, t', hs, (stepMKStar_kL hred).trans (stepMKStar_kR (stepMKStar_subst (hmkUpd i t' hs) (mkEmb Q)))⟩
    | kR hR =>
        cases hw
        obtain ⟨i, t', hs, hred⟩ := step_in_mkEmb_subst Q σ hR
        exact ⟨i, t', hs, (stepMKStar_kR hred).trans (stepMKStar_kL (stepMKStar_subst (hmkUpd i t' hs) (mkEmb P)))⟩
    | mL _ => cases hw
    | mR _ => cases hw
  have hww : ∀ {c}, StepMK P Q ((MKTerm.k (.var (varW P Q)) (.var (varW P Q))).subst σ) c →
      ∃ i t', StepMK P Q (σ i) t' ∧
        StepMKStar P Q c ((MKTerm.k (.var (varW P Q)) (.var (varW P Q))).subst (Function.update σ i t')) := by
    intro c hst
    simp only [MKTerm.subst] at hst
    generalize hw : MKTerm.k (σ (varW P Q)) (σ (varW P Q)) = w at hst
    cases hst with
    | root hr => cases hr with | rule σ2 => exact absurd hw (twoOperationLhs_no_overlap hP hQ σ σ2).2.2.1
    | kL hL =>
        cases hw
        refine ⟨varW P Q, _, hL, ?_⟩
        simp only [MKTerm.subst, Function.update_self]
        exact stepMKStar_kR (ReflTransGen.single hL)
    | kR hR =>
        cases hw
        refine ⟨varW P Q, _, hR, ?_⟩
        simp only [MKTerm.subst, Function.update_self]
        exact stepMKStar_kL (ReflTransGen.single hR)
    | mL _ => cases hw
    | mR _ => cases hw
  have hyww : ∀ {c}, StepMK P Q ((MKTerm.k (.var (varY P Q)) (.k (.var (varW P Q)) (.var (varW P Q)))).subst σ) c →
      ∃ i t', StepMK P Q (σ i) t' ∧
        StepMKStar P Q c ((MKTerm.k (.var (varY P Q)) (.k (.var (varW P Q)) (.var (varW P Q)))).subst (Function.update σ i t')) := by
    intro c hst
    simp only [MKTerm.subst] at hst
    generalize hw : MKTerm.k (σ (varY P Q)) (.k (σ (varW P Q)) (σ (varW P Q))) = w at hst
    cases hst with
    | root hr => cases hr with | rule σ2 => exact absurd hw (twoOperationLhs_no_overlap hP hQ σ σ2).2.2.2.1
    | kL hL =>
        cases hw
        rename_i t'
        refine ⟨varY P Q, t', hL, ?_⟩
        simpa [MKTerm.subst, Function.update_self] using
          stepMKStar_kR (a := t') (stepMKStar_subst (hmkUpd (varY P Q) t' hL) (.k (.var (varW P Q)) (.var (varW P Q))))
    | kR hR =>
        cases hw
        obtain ⟨i, t', hs, hred⟩ := hww hR
        exact ⟨i, t', hs, (stepMKStar_kR hred).trans (stepMKStar_kL (hmkUpd i t' hs (varY P Q)))⟩
    | mL _ => cases hw
    | mR _ => cases hw
  have hxpq : ∀ {c}, StepMK P Q ((MKTerm.k (.var (varX P Q)) (.k (mkEmb P) (mkEmb Q))).subst σ) c →
      ∃ i t', StepMK P Q (σ i) t' ∧
        StepMKStar P Q c ((MKTerm.k (.var (varX P Q)) (.k (mkEmb P) (mkEmb Q))).subst (Function.update σ i t')) := by
    intro c hst
    simp only [MKTerm.subst] at hst
    generalize hw : MKTerm.k (σ (varX P Q)) (.k ((mkEmb P).subst σ) ((mkEmb Q).subst σ)) = w at hst
    cases hst with
    | root hr => cases hr with | rule σ2 => exact absurd hw (twoOperationLhs_no_overlap hP hQ σ σ2).2.2.2.2.1
    | kL hL =>
        cases hw
        rename_i t'
        refine ⟨varX P Q, t', hL, ?_⟩
        simpa [MKTerm.subst, Function.update_self] using
          stepMKStar_kR (stepMKStar_subst (hmkUpd (varX P Q) t' hL) (.k (mkEmb P) (mkEmb Q)))
    | kR hR =>
        cases hw
        obtain ⟨i, t', hs, hred⟩ := hpq hR
        exact ⟨i, t', hs, (stepMKStar_kR hred).trans (stepMKStar_kL (hmkUpd i t' hs (varX P Q)))⟩
    | mL _ => cases hw
    | mR _ => cases hw
  have hyxpq : ∀ {c}, StepMK P Q ((MKTerm.k (.var (varY P Q)) (.k (.var (varX P Q)) (.k (mkEmb P) (mkEmb Q)))).subst σ) c →
      ∃ i t', StepMK P Q (σ i) t' ∧
        StepMKStar P Q c ((MKTerm.k (.var (varY P Q)) (.k (.var (varX P Q)) (.k (mkEmb P) (mkEmb Q)))).subst (Function.update σ i t')) := by
    intro c hst
    simp only [MKTerm.subst] at hst
    generalize hw : MKTerm.k (σ (varY P Q)) (.k (σ (varX P Q)) (.k ((mkEmb P).subst σ) ((mkEmb Q).subst σ))) = w at hst
    cases hst with
    | root hr => cases hr with | rule σ2 => exact absurd hw (twoOperationLhs_no_overlap hP hQ σ σ2).2.2.2.2.2.1
    | kL hL =>
        cases hw
        rename_i t'
        refine ⟨varY P Q, t', hL, ?_⟩
        simpa [MKTerm.subst, Function.update_self] using
          stepMKStar_kR (a := t') (stepMKStar_subst (hmkUpd (varY P Q) t' hL) (.k (.var (varX P Q)) (.k (mkEmb P) (mkEmb Q))))
    | kR hR =>
        cases hw
        obtain ⟨i, t', hs, hred⟩ := hxpq hR
        exact ⟨i, t', hs, (stepMKStar_kR hred).trans (stepMKStar_kL (hmkUpd i t' hs (varY P Q)))⟩
    | mL _ => cases hw
    | mR _ => cases hw
  have hcore : ∀ {c}, StepMK P Q ((twoOperationCore P Q).subst σ) c →
      ∃ i t', StepMK P Q (σ i) t' ∧ StepMKStar P Q c ((twoOperationCore P Q).subst (Function.update σ i t')) := by
    intro c hst
    simp only [twoOperationCore, MKTerm.subst] at hst
    generalize hw : MKTerm.k (.k (σ (varY P Q)) (.k (σ (varW P Q)) (σ (varW P Q))))
        (.k (σ (varY P Q)) (.k (σ (varX P Q)) (.k ((mkEmb P).subst σ) ((mkEmb Q).subst σ)))) = w at hst
    cases hst with
    | root hr => cases hr with | rule σ2 => exact absurd hw (twoOperationLhs_no_overlap hP hQ σ σ2).2.2.2.2.2.2.1
    | kL hL =>
        cases hw
        obtain ⟨i, t', hs, hred⟩ := hyww hL
        exact ⟨i, t', hs, (stepMKStar_kL hred).trans (stepMKStar_kR (stepMKStar_subst (hmkUpd i t' hs)
          (.k (.var (varY P Q)) (.k (.var (varX P Q)) (.k (mkEmb P) (mkEmb Q))))))⟩
    | kR hR =>
        cases hw
        obtain ⟨i, t', hs, hred⟩ := hyxpq hR
        exact ⟨i, t', hs, (stepMKStar_kR hred).trans (stepMKStar_kL (stepMKStar_subst (hmkUpd i t' hs)
          (.k (.var (varY P Q)) (.k (.var (varW P Q)) (.var (varW P Q))))))⟩
    | mL _ => cases hw
    | mR _ => cases hw
  refine ⟨hpp, ?_⟩
  intro c hst
  simp only [MKTerm.subst] at hst
  generalize hw : MKTerm.k (.k ((mkEmb P).subst σ) ((mkEmb P).subst σ)) ((twoOperationCore P Q).subst σ) = w at hst
  cases hst with
  | root hr => cases hr with | rule σ2 => exact absurd hw (twoOperationLhs_no_overlap hP hQ σ σ2).2.2.2.2.2.2.2
  | kL hL =>
      cases hw
      obtain ⟨i, t', hs, hred⟩ := hpp hL
      exact ⟨i, t', hs, (stepMKStar_kL hred).trans (stepMKStar_kR (stepMKStar_subst (hmkUpd i t' hs) (twoOperationCore P Q)))⟩
  | kR hR =>
      cases hw
      obtain ⟨i, t', hs, hred⟩ := hcore hR
      exact ⟨i, t', hs, (stepMKStar_kR hred).trans (stepMKStar_kL (stepMKStar_subst (hmkUpd i t' hs)
        (.k (mkEmb P) (mkEmb P))))⟩
  | mL _ => cases hw
  | mR _ => cases hw

theorem rootStepMK_unique {P Q : MagmaTerm} {a b c : MKTerm}
    (h1 : RootStepMK P Q a b) (h2 : RootStepMK P Q a c) : b = c := by
  have aux : ∀ w, RootStepMK P Q w c → w = a → b = c := by
    intro w h2' hw
    cases h1 with
    | rule σ1 =>
        cases h2' with
        | rule σ2 =>
            simp only [twoOperationLhs, twoOperationCore, MKTerm.subst, MKTerm.k.injEq] at hw
            exact hw.2.2.2.2.1.symm
  exact aux a h2 rfl

theorem twoOperationRule_locally_confluent {P Q : MagmaTerm} (hP : ∃ a b, P = .ap a b) (hQ : ∃ a b, Q = .ap a b) :
    ∀ a b c : MKTerm, StepMK P Q a b → StepMK P Q a c →
      ∃ d, StepMKStar P Q b d ∧ StepMKStar P Q c d := by
  intro a
  induction a with
  | var n =>
      intro _ _ h
      generalize hw : MKTerm.var n = w at h
      cases h with
      | root hr => cases hr with | rule _ => simp [twoOperationLhs, MKTerm.subst] at hw
      | _ => cases hw
  | m x y ihx ihy =>
      intro b c hb hc
      have hnr : ∀ z, ¬ RootStepMK P Q (.m x y) z := by
        intro z hr; generalize hw : MKTerm.m x y = w at hr
        cases hr with | rule _ => simp [twoOperationLhs, MKTerm.subst] at hw
      cases hb with
      | root hr => exact absurd hr (hnr _)
      | mL hb' =>
          cases hc with
          | root hr => exact absurd hr (hnr _)
          | mL hc' => obtain ⟨d, h1, h2⟩ := ihx _ _ hb' hc'; exact ⟨.m d y, stepMKStar_mL h1, stepMKStar_mL h2⟩
          | mR hc' => rename_i x' y'; exact ⟨.m x' y', .single (.mR hc'), .single (.mL hb')⟩
      | mR hb' =>
          cases hc with
          | root hr => exact absurd hr (hnr _)
          | mL hc' => rename_i y' x'; exact ⟨.m x' y', .single (.mL hc'), .single (.mR hb')⟩
          | mR hc' => obtain ⟨d, h1, h2⟩ := ihy _ _ hb' hc'; exact ⟨.m x d, stepMKStar_mR h1, stepMKStar_mR h2⟩
  | k x y ihx ihy =>
      intro b c hb hc
      have hroot_kL : ∀ (σ : ℕ → MKTerm) (x' : MKTerm),
          (twoOperationLhs P Q).subst σ = .k x y → StepMK P Q x x' →
          ∃ d, StepMKStar P Q (σ (varX P Q)) d ∧ StepMKStar P Q (.k x' y) d := by
        intro σ x' heq hx'
        simp only [twoOperationLhs, MKTerm.subst, MKTerm.k.injEq] at heq
        obtain ⟨hx1, hy1⟩ := heq
        rw [← hx1] at hx'
        obtain ⟨i, t', hst, hred⟩ := (step_in_twoOperation_child hP hQ σ).1 hx'
        have hupd : ∀ j, StepMKStar P Q (σ j) (Function.update σ i t' j) := fun j => by
          by_cases hj : j = i
          · subst hj; simpa [Function.update] using ReflTransGen.single hst
          · rw [Function.update_of_ne hj]
        refine ⟨Function.update σ i t' (varX P Q), hupd (varX P Q), ?_⟩
        rw [← hy1]
        have h1 : StepMKStar P Q (.k x' (.k (.k ((mkEmb P).subst σ) ((mkEmb P).subst σ)) ((twoOperationCore P Q).subst σ)))
            ((twoOperationLhs P Q).subst (Function.update σ i t')) :=
          (stepMKStar_kL hred).trans (stepMKStar_kR (stepMKStar_subst hupd
            (.k (.k (mkEmb P) (mkEmb P)) (twoOperationCore P Q))))
        exact h1.tail (.root (.rule (Function.update σ i t')))
      have hroot_kR : ∀ (σ : ℕ → MKTerm) (y' : MKTerm),
          (twoOperationLhs P Q).subst σ = .k x y → StepMK P Q y y' →
          ∃ d, StepMKStar P Q (σ (varX P Q)) d ∧ StepMKStar P Q (.k x y') d := by
        intro σ y' heq hy'
        simp only [twoOperationLhs, MKTerm.subst, MKTerm.k.injEq] at heq
        obtain ⟨hx1, hy1⟩ := heq
        rw [← hy1] at hy'
        obtain ⟨i, t', hst, hred⟩ := (step_in_twoOperation_child hP hQ σ).2 hy'
        have hupd : ∀ j, StepMKStar P Q (σ j) (Function.update σ i t' j) := fun j => by
          by_cases hj : j = i
          · subst hj; simpa [Function.update] using ReflTransGen.single hst
          · rw [Function.update_of_ne hj]
        refine ⟨Function.update σ i t' (varX P Q), hupd (varX P Q), ?_⟩
        rw [← hx1]
        have h1 : StepMKStar P Q (.k (.k ((mkEmb P).subst σ) ((mkEmb P).subst σ)) y')
            ((twoOperationLhs P Q).subst (Function.update σ i t')) :=
          (stepMKStar_kR hred).trans (stepMKStar_kL (stepMKStar_subst hupd
            (.k (mkEmb P) (mkEmb P))))
        exact h1.tail (.root (.rule (Function.update σ i t')))
      have hroot_iff : ∀ u, RootStepMK P Q (.k x y) u →
          ∃ σ, (twoOperationLhs P Q).subst σ = .k x y ∧ u = σ (varX P Q) := by
        intro u hr
        have aux : ∀ w, RootStepMK P Q w u → w = .k x y →
            ∃ σ, (twoOperationLhs P Q).subst σ = .k x y ∧ u = σ (varX P Q) := by
          intro w h hw; cases h with | rule σ => exact ⟨σ, hw, rfl⟩
        exact aux _ hr rfl
      cases hb with
      | root hr1 =>
          cases hc with
          | root hr2 =>
              rw [rootStepMK_unique hr1 hr2]; exact ⟨c, .refl, .refl⟩
          | kL hc' =>
              obtain ⟨σ, heq, rfl⟩ := hroot_iff b hr1
              exact hroot_kL σ _ heq hc'
          | kR hc' =>
              obtain ⟨σ, heq, rfl⟩ := hroot_iff b hr1
              exact hroot_kR σ _ heq hc'
      | kL hb' =>
          cases hc with
          | root hr2 =>
              obtain ⟨σ, heq, rfl⟩ := hroot_iff c hr2
              obtain ⟨d, h1, h2⟩ := hroot_kL σ _ heq hb'
              exact ⟨d, h2, h1⟩
          | kL hc' => obtain ⟨d, h1, h2⟩ := ihx _ _ hb' hc'; exact ⟨.k d y, stepMKStar_kL h1, stepMKStar_kL h2⟩
          | kR hc' => rename_i x' y'; exact ⟨.k x' y', .single (.kR hc'), .single (.kL hb')⟩
      | kR hb' =>
          cases hc with
          | root hr2 =>
              obtain ⟨σ, heq, rfl⟩ := hroot_iff c hr2
              obtain ⟨d, h1, h2⟩ := hroot_kR σ _ heq hb'
              exact ⟨d, h2, h1⟩
          | kL hc' => rename_i y' x'; exact ⟨.k x' y', .single (.kL hc'), .single (.kR hb')⟩
          | kR hc' => obtain ⟨d, h1, h2⟩ := ihy _ _ hb' hc'; exact ⟨.k x d, stepMKStar_kR h1, stepMKStar_kR h2⟩

/-- The rule is confluent on all terms. -/
theorem twoOperationRule_confluent {P Q : MagmaTerm} (hP : ∃ a b, P = .ap a b) (hQ : ∃ a b, Q = .ap a b) :
    ∀ a b c : MKTerm, StepMKStar P Q a b → StepMKStar P Q a c →
      ∃ d, StepMKStar P Q b d ∧ StepMKStar P Q c d :=
  newman (twoOperationRule_terminating P Q) (twoOperationRule_locally_confluent hP hQ)

/-- Every term `mkEmb t` in `m` alone is in normal form. -/
theorem mkEmb_isNF (P Q t : MagmaTerm) : ∀ u : MKTerm, ¬ StepMK P Q (mkEmb t) u := by
  have hnr : ∀ w u, noK w → ¬ RootStepMK P Q w u := by
    intro w u hnk hr
    cases hr with | rule _ => exact hnk
  have key : ∀ w u, noK w → ¬ StepMK P Q w u := by
    intro w u hnk hs
    induction hs with
    | root hr => exact hnr _ _ hnk hr
    | mL _ ih => exact ih hnk.1
    | mR _ ih => exact ih hnk.2
    | kL _ _ => exact hnk
    | kR _ _ => exact hnk
  intro u hs
  exact key (mkEmb t) u (noK_mkEmb t) hs

/-! ## 4. Finite models, and finite separation with the size of the model -/

def MKTerm.eval {M : Type} (m k : M → M → M) (ρ : ℕ → M) : MKTerm → M
  | .var i => ρ i
  | .m a b => m (a.eval m k ρ) (b.eval m k ρ)
  | .k a b => k (a.eval m k ρ) (b.eval m k ρ)

theorem eval_mkEmb {M : Type} (m k : M → M → M) (ρ : ℕ → M) :
    ∀ t : MagmaTerm, (mkEmb t).eval m k ρ = t.eval m ρ
  | .var _ => rfl
  | .ap a b => by simp [mkEmb, MKTerm.eval, MagmaTerm.eval, eval_mkEmb m k ρ a, eval_mkEmb m k ρ b]

def ModelsMK {M : Type} (m k : M → M → M) (P Q : MagmaTerm) : Prop :=
  ∀ ρ : ℕ → M, (twoOperationLhs P Q).eval m k ρ = ρ (varX P Q)

def FinSepMK (P Q : MagmaTerm) (s t : MKTerm) : Prop :=
  ∃ (M : Type) (_ : Finite M) (m k : M → M → M),
    ModelsMK m k P Q ∧ ∃ ρ : ℕ → M, s.eval m k ρ ≠ t.eval m k ρ

def FinSepMKWithin (P Q : MagmaTerm) (s t : MKTerm) (n : ℕ) : Prop :=
  ∃ (m k : Fin (n + 1) → Fin (n + 1) → Fin (n + 1)),
    ModelsMK m k P Q ∧ ∃ ρ : ℕ → Fin (n + 1), s.eval m k ρ ≠ t.eval m k ρ

/-- In a finite magma `(M, k)` with elements `p` and `q` that satisfies the identity of the rule,
`p = q`. -/
theorem twoOperationRule_forces_identity {M : Type} [Finite M] {k : M → M → M} {p q : M}
    (h : ∀ x y w : M, k (k p p) (k (k p p) (k (k y (k w w)) (k y (k x (k p q))))) = x) :
    p = q := by
  let p0 : M := k p p
  let c : M := k p q
  -- 1. Every `L_y` and `R_c` is bijective.
  have hRc_inj : Function.Injective (fun x => k x c) := by
    intro x1 x2 hx
    change k x1 (k p q) = k x2 (k p q) at hx
    have h1 := h x1 p p
    have h2 := h x2 p p
    rw [hx] at h1
    exact h1.symm.trans h2
  have hRc_surj : Function.Surjective (fun x => k x c) :=
    Finite.injective_iff_surjective.mp hRc_inj
  have hLy_inj : ∀ y : M, Function.Injective (fun u => k y u) := by
    intro y u1 u2 hu
    change k y u1 = k y u2 at hu
    obtain ⟨x1, hx1⟩ := hRc_surj u1
    obtain ⟨x2, hx2⟩ := hRc_surj u2
    change k x1 (k p q) = u1 at hx1
    change k x2 (k p q) = u2 at hx2
    have h1 := h x1 y p
    have h2 := h x2 y p
    rw [hx1] at h1
    rw [hx2] at h2
    rw [hu] at h1
    have hx : x1 = x2 := h1.symm.trans h2
    rw [← hx1, ← hx2, hx]
  have hLy_surj : ∀ y : M, Function.Surjective (fun u => k y u) := fun y =>
    Finite.injective_iff_surjective.mp (hLy_inj y)
  have hLp0_inj : Function.Injective (fun u => k p0 u) := hLy_inj p0
  -- 2. `k w w` is constant = `e` for all `w : M`.
  have hdiag : ∀ w1 w2 : M, k w1 w1 = k w2 w2 := by
    intro w1 w2
    have hL_eq : ∀ z : M, k (k p (k w1 w1)) z = k (k p (k w2 w2)) z := by
      intro z
      obtain ⟨v, hv⟩ := hLy_surj p z
      obtain ⟨x, hx⟩ := hRc_surj v
      change k p v = z at hv
      change k x c = v at hx
      have h1 := h x p w1
      have h2 := h x p w2
      have h12 : k p0 (k p0 (k (k p (k w1 w1)) (k p (k x c)))) =
          k p0 (k p0 (k (k p (k w2 w2)) (k p (k x c)))) := h1.trans h2.symm
      have hmid := hLp0_inj (hLp0_inj h12)
      rwa [hx, hv] at hmid
    have h1 := hL_eq c
    exact hLy_inj p (hRc_inj h1)
  let e : M := k p p
  have he : ∀ w : M, k w w = e := fun w => hdiag w p
  -- 3. Pick `x0` with `k x0 c = e`, plug `(x0, e, e)` to get `x0 = e`.
  obtain ⟨x0, hx0⟩ := hRc_surj e
  change k x0 c = e at hx0
  have hstep := h x0 e e
  have hx0_eq : x0 = e := by
    have hp0e : k p p = e := rfl
    have hce' : k x0 (k p q) = e := hx0
    rw [hce', hp0e, he e, he e, he e, he e, he e] at hstep
    exact hstep.symm
  -- 4. `k e c = e = k e e` ⇒ `c = e`, then `k p q = e = k p p` ⇒ `q = p`.
  have hce : c = e := hLy_inj e (show k e c = k e e by rw [← hx0_eq, hx0, ← he e, hx0_eq])
  exact (hLy_inj p (hce.trans (he p).symm)).symm

/-- The operation `m` of a finite model of the rule satisfies `P = Q`. -/
theorem finite_reduct_modelsMK {M : Type} [Finite M] {m k : M → M → M} {P Q : MagmaTerm}
    (hM : ModelsMK m k P Q) : MModels m [(P, Q)] := by
  intro r hr γ
  simp only [List.mem_singleton] at hr; subst hr
  have hbaseP : varsLt (freshBase P Q) P :=
    varsLt_mono (Nat.le_max_left _ _) P (varsLt_maxVar P)
  have hbaseQ : varsLt (freshBase P Q) Q :=
    varsLt_mono (Nat.le_max_right _ _) Q (varsLt_maxVar Q)
  apply twoOperationRule_forces_identity (k := k)
  intro x y w
  let ρ : ℕ → M := fun n =>
    if n = varX P Q then x
    else if n = varY P Q then y
    else if n = varW P Q then w
    else γ n
  have hPeq : P.eval m ρ = P.eval m γ := by
    apply eval_congr_varsLt m P hbaseP
    intro n hn
    have h1 : n ≠ varX P Q := by simp only [varX]; omega
    have h2 : n ≠ varY P Q := by simp only [varY]; omega
    have h3 : n ≠ varW P Q := by simp only [varW]; omega
    simp [ρ, h1, h2, h3]
  have hQeq : Q.eval m ρ = Q.eval m γ := by
    apply eval_congr_varsLt m Q hbaseQ
    intro n hn
    have h1 : n ≠ varX P Q := by simp only [varX]; omega
    have h2 : n ≠ varY P Q := by simp only [varY]; omega
    have h3 : n ≠ varW P Q := by simp only [varW]; omega
    simp [ρ, h1, h2, h3]
  have hinst := hM ρ
  simp only [twoOperationLhs, twoOperationCore, MKTerm.eval, eval_mkEmb, hPeq, hQeq] at hinst
  have hx : ρ (varX P Q) = x := by simp [ρ]
  have hy : ρ (varY P Q) = y := by
    have hne : varY P Q ≠ varX P Q := by simp [varY, varX]
    simp [ρ, hne]
  have hw : ρ (varW P Q) = w := by
    have h1 : varW P Q ≠ varX P Q := by simp [varW, varX]
    have h2 : varW P Q ≠ varY P Q := by simp [varW, varY]
    simp [ρ, h1, h2]
  rwa [hx, hy, hw] at hinst

/-- Modular subtraction on `Fin (n + 1)` without `%`, so `omega` closes every identity cleanly. -/
def finSub {n : ℕ} (a b : Fin (n + 1)) : Fin (n + 1) :=
  if h : b.val ≤ a.val then ⟨a.val - b.val, by have := a.isLt; omega⟩
  else ⟨a.val + (n + 1) - b.val, by have := a.isLt; have := b.isLt; omega⟩

theorem finSub_self {n : ℕ} (a : Fin (n + 1)) : finSub a a = ⟨0, Nat.succ_pos n⟩ := by
  apply Fin.ext; simp only [finSub, le_refl, ↓reduceDIte, Nat.sub_self]

theorem finSub_zero {n : ℕ} (a : Fin (n + 1)) : finSub a ⟨0, Nat.succ_pos n⟩ = a := by
  apply Fin.ext; simp only [finSub, Nat.zero_le, ↓reduceDIte, Nat.sub_zero]

theorem finSub_cancel_left {n : ℕ} (y x : Fin (n + 1)) : finSub y (finSub y x) = x := by
  rcases y with ⟨yv, hy⟩; rcases x with ⟨xv, hx⟩
  apply Fin.ext
  unfold finSub
  by_cases h1 : xv ≤ yv
  · simp only [h1, ↓reduceDIte]
    have h2 : yv - xv ≤ yv := Nat.sub_le yv xv
    simp only [h2, ↓reduceDIte]
    omega
  · simp only [h1, ↓reduceDIte]
    have h2 : ¬ (yv + (n + 1) - xv ≤ yv) := by omega
    simp only [h2, ↓reduceDIte]
    omega

/-- A model `(Fin (n + 1), m)` of `P = Q` becomes a model of the rule with `k(a, b) := finSub a b`,
subtraction modulo `n + 1`. -/
theorem expand_modelsMK_fin {n : ℕ} {m : Fin (n + 1) → Fin (n + 1) → Fin (n + 1)} {P Q : MagmaTerm}
    (hM : MModels m [(P, Q)]) : ModelsMK m finSub P Q := by
  intro ρ
  have hpq : P.eval m ρ = Q.eval m ρ := hM (P, Q) (List.mem_singleton.mpr rfl) ρ
  simp only [twoOperationLhs, twoOperationCore, MKTerm.eval, eval_mkEmb, hpq, finSub_self, finSub_zero,
    finSub_cancel_left]

theorem twoOperationRule_finSepWithin_iff (P Q s t : MagmaTerm) (n : ℕ) :
    FinSepMKWithin P Q (mkEmb s) (mkEmb t) n ↔ FinSepWithin [(P, Q)] s t n := by
  constructor
  · rintro ⟨m, k, hM, ρ, hne⟩
    rw [eval_mkEmb, eval_mkEmb] at hne
    exact ⟨m, finite_reduct_modelsMK hM, ρ, hne⟩
  · rintro ⟨m, hM, ρ, hne⟩
    refine ⟨m, finSub, expand_modelsMK_fin hM, ρ, ?_⟩
    rwa [eval_mkEmb, eval_mkEmb]

theorem twoOperationRule_finSep_iff (P Q s t : MagmaTerm) :
    FinSepMK P Q (mkEmb s) (mkEmb t) ↔ FinSepM [(P, Q)] s t := by
  constructor
  · rintro ⟨M, hFin, m, k, hM, ρ, hne⟩
    rw [eval_mkEmb, eval_mkEmb] at hne
    exact ⟨M, hFin, m, finite_reduct_modelsMK hM, ρ, hne⟩
  · rintro ⟨M, hFin, m, hM, ρ, hne⟩
    have _ : Finite M := hFin
    obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin M
    cases N with
    | zero => exact (e (ρ 0)).elim0
    | succ n =>
        let mF : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) :=
          fun a b => e (m (e.symm a) (e.symm b))
        have heval : ∀ (u : MagmaTerm) (γ : ℕ → M),
            u.eval mF (fun i => e (γ i)) = e (u.eval m γ) := by
          intro u γ; induction u with
          | var _ => rfl
          | ap a b iha ihb => simp [MagmaTerm.eval, mF, iha, ihb]
        have hMF : MModels mF [(P, Q)] := by
          intro r hr δ
          have h := hM r hr (fun i => e.symm (δ i))
          have h1 := heval r.1 (fun i => e.symm (δ i))
          have h2 := heval r.2 (fun i => e.symm (δ i))
          simp only [Equiv.apply_symm_apply] at h1 h2
          rw [h1, h2, h]
        refine ⟨Fin (n + 1), inferInstance, mF, finSub, expand_modelsMK_fin hMF,
          fun i => e (ρ i), ?_⟩
        rw [eval_mkEmb, eval_mkEmb, heval s ρ, heval t ρ]
        intro h; exact hne (e.injective h)

/-- One convergent rule in two binary operations, with undecidable finite separation on pairs of
different normal forms in one variable. -/
theorem twoOperationRule_undecidableLaw_undecidable :
    WellFounded (fun b a => StepMK lawLargeSide lawSmallSide a b) ∧
    (∀ a b c, StepMKStar lawLargeSide lawSmallSide a b → StepMKStar lawLargeSide lawSmallSide a c →
      ∃ d, StepMKStar lawLargeSide lawSmallSide b d ∧ StepMKStar lawLargeSide lawSmallSide c d) ∧
    (∀ e, (∀ u, ¬ StepMK lawLargeSide lawSmallSide (mkEmb (lawInputTerm e)) u) ∧
          (∀ u, ¬ StepMK lawLargeSide lawSmallSide (mkEmb lawAcceptTerm) u) ∧
          mkEmb (lawInputTerm e) ≠ mkEmb lawAcceptTerm) ∧
    ¬ ComputablePred (fun e => FinSepMK lawLargeSide lawSmallSide (mkEmb (lawInputTerm e)) (mkEmb lawAcceptTerm)) := by
  have hP : ∃ a b, lawLargeSide = .ap a b := ⟨_, _, rfl⟩
  have hQ : ∃ a b, lawSmallSide = .ap a b := ⟨_, _, rfl⟩
  have hne : ∀ e, lawInputTerm e ≠ lawAcceptTerm := fun e h => undecidableLaw_always_separated e (h ▸ Derives.refl _)
  have hiff : ∀ e, FinSepMK lawLargeSide lawSmallSide (mkEmb (lawInputTerm e)) (mkEmb lawAcceptTerm) ↔
      FinSepM [undecidableLaw] (lawInputTerm e) lawAcceptTerm := fun e => by
    rw [twoOperationRule_finSep_iff]
    constructor
    · rintro ⟨M, hF, op, hM, γ, hne'⟩; exact ⟨M, hF, op, (models_oriented_iff op).mp hM, γ, hne'⟩
    · rintro ⟨M, hF, op, hM, γ, hne'⟩; exact ⟨M, hF, op, (models_oriented_iff op).mpr hM, γ, hne'⟩
  refine ⟨twoOperationRule_terminating lawLargeSide lawSmallSide, twoOperationRule_confluent hP hQ,
    fun e => ⟨mkEmb_isNF lawLargeSide lawSmallSide _, mkEmb_isNF lawLargeSide lawSmallSide _, fun h => hne e (mkEmb_injective h)⟩,
    ?_⟩
  simpa only [hiff] using undecidableLaw_finSep_not_computable

end Mettapedia.UniversalAlgebra.FiniteSeparation.ConvergentRules.TwoBinaryOperations
