module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.ConvergentRules.TwoRules

/-!
# One convergent rule whose finite models satisfy a given equation

Rules `L → x` in one binary operation, where `x` is a variable of `L`.

* `singleCollapsing_convergent`: such a rule is terminating and confluent if no proper subterm of
  `L` other than a variable unifies with `L`. Variables may occur several times in `L`.
* `enforcingRule P Q`: for arbitrary terms `P` and `Q`, a rule of this kind. Its left side contains
  `P` and `Q` with every variable `v` replaced by `(u ⋆ u) ⋆ ((u ⋆ u) ⋆ v)`, below a left comb that
  is deeper than both.
* `enforcingLhs_no_proper_overlap`, `enforcingRule_convergent`: it has no overlaps with itself, so
  it is convergent.
* `enforcingRule_nf_of_noRightDiag`: a term in which no right factor is a square is in normal form.
* `enforcingRule_finite_sound`: every finite model of the rule satisfies `P ≈ Q`.
* `enforcingRule_invRow_complete`: conversely, a magma with `w ⋆ w = e`, `u ⋆ e = u` and
  `y ⋆ (y ⋆ x) = x` that satisfies `P ≈ Q` satisfies the rule.

Two related facts on quasigroups:

* `quasigroup_independence`: a finite model of `y ⋆ (x ⋆ T(y, z)) = x` is a quasigroup, and `T` does
  not depend on `z`.
* `eq477_convergent`, `eq477_finite_1426_and_not_derives`: law 477 of the Equational Theories
  Project, read as a rule, is convergent. Law 1426 holds in all its finite models, but does not
  follow from it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.ConvergentRules.EnforcingRule

open Magma Magma.Variables Magma.Rewriting PresentationTransfer
open ConvergentRules.NoConvergentPresentation ConvergentRules.TwoRules Relation

/-! ## 1. Convergence of a single collapsing rule without overlaps -/

theorem mtSubst_agree_on_occurs : ∀ {u : MagmaTerm} {σ₁ σ₂ : ℕ → MagmaTerm},
    u.subst σ₁ = u.subst σ₂ → ∀ i, u.occurs i = true → σ₁ i = σ₂ i
  | .var n, _, _, h, i, hi => by
      simp only [MagmaTerm.occurs, beq_iff_eq] at hi; subst hi; exact h
  | .ap a b, _, _, h, i, hi => by
      simp only [MagmaTerm.subst, MagmaTerm.ap.injEq] at h
      simp only [MagmaTerm.occurs, Bool.or_eq_true] at hi
      rcases hi with ha | hb
      · exact mtSubst_agree_on_occurs h.1 i ha
      · exact mtSubst_agree_on_occurs h.2 i hb

theorem mRewStar_apL {R : List (MagmaTerm × MagmaTerm)} {a a' b : MagmaTerm} (h : MRewStar R a a') :
    MRewStar R (.ap a b) (.ap a' b) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (.apL hs)

theorem mRewStar_apR {R : List (MagmaTerm × MagmaTerm)} {a b b' : MagmaTerm} (h : MRewStar R b b') :
    MRewStar R (.ap a b) (.ap a b') := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (.apR hs)

theorem mRewStar_subst {R : List (MagmaTerm × MagmaTerm)} {σ σ' : ℕ → MagmaTerm}
    (h : ∀ i, MRewStar R (σ i) (σ' i)) :
    ∀ t : MagmaTerm, MRewStar R (t.subst σ) (t.subst σ')
  | .var i => h i
  | .ap a b => (mRewStar_apL (mRewStar_subst h a)).trans (mRewStar_apR (mRewStar_subst h b))

theorem strictSubterm_of_occurs {L : MagmaTerm} {x : ℕ} (hnonvar : ∃ a b, L = .ap a b)
    (hocc : L.occurs x = true) : StrictSubterm (.var x) L := by
  obtain ⟨a, b, rfl⟩ := hnonvar
  have aux : ∀ u : MagmaTerm, u.occurs x = true → u = .var x ∨ StrictSubterm (.var x) u := by
    intro u hu
    induction u with
    | var n =>
        simp only [MagmaTerm.occurs, beq_iff_eq] at hu
        exact Or.inl (congrArg MagmaTerm.var hu)
    | ap u1 u2 ih1 ih2 =>
        simp only [MagmaTerm.occurs, Bool.or_eq_true] at hu
        rcases hu with h1 | h2
        · rcases ih1 h1 with rfl | hs
          · exact Or.inr (.left _ _ rfl)
          · exact Or.inr (.inLeft hs)
        · rcases ih2 h2 with rfl | hs
          · exact Or.inr (.right _ _ rfl)
          · exact Or.inr (.inRight hs)
  simp only [MagmaTerm.occurs, Bool.or_eq_true] at hocc
  rcases hocc with ha | hb
  · rcases aux a ha with rfl | hs
    · exact .left _ _ rfl
    · exact .inLeft hs
  · rcases aux b hb with rfl | hs
    · exact .right _ _ rfl
    · exact .inRight hs

theorem strictSubterm_subst_size_lt {u v : MagmaTerm} (h : StrictSubterm u v) (σ : ℕ → MagmaTerm) :
    termSize (u.subst σ) < termSize (v.subst σ) := by
  induction h with
  | left a b heq => subst heq; have := termSize_pos (b.subst σ); simp only [MagmaTerm.subst, termSize]; omega
  | right a b heq => subst heq; have := termSize_pos (a.subst σ); simp only [MagmaTerm.subst, termSize]; omega
  | inLeft _ ih => simp only [MagmaTerm.subst, termSize]; omega
  | inRight _ ih => simp only [MagmaTerm.subst, termSize]; omega

theorem singleCollapsing_step_size_lt {L : MagmaTerm} {x : ℕ}
    (hnonvar : ∃ a b, L = .ap a b) (hocc : L.occurs x = true)
    {a b : MagmaTerm} (hs : MRew [(L, .var x)] a b) : termSize b < termSize a := by
  have hsub := strictSubterm_of_occurs hnonvar hocc
  induction hs with
  | root hr σ =>
      simp only [List.mem_singleton] at hr; cases hr
      exact strictSubterm_subst_size_lt hsub σ
  | apL _ ih => simp only [termSize]; omega
  | apR _ ih => simp only [termSize]; omega

theorem singleCollapsing_terminating {L : MagmaTerm} {x : ℕ}
    (hnonvar : ∃ a b, L = .ap a b) (hocc : L.occurs x = true) :
    WellFounded (fun b a => MRew [(L, .var x)] a b) :=
  Subrelation.wf (fun h => singleCollapsing_step_size_lt hnonvar hocc h)
    (InvImage.wf termSize Nat.lt_wfRel.wf)

/-- Inversion lemma for a single-rule step `MRew [(L, .var x)] (.ap a b) c`. -/
theorem mRew_single_cases {L : MagmaTerm} {x : ℕ} {a b c : MagmaTerm}
    (h : MRew [(L, .var x)] (.ap a b) c) :
    (∃ σ, L.subst σ = .ap a b ∧ c = σ x) ∨
    (∃ a', MRew [(L, .var x)] a a' ∧ c = .ap a' b) ∨
    (∃ b', MRew [(L, .var x)] b b' ∧ c = .ap a b') := by
  have aux : ∀ w, MRew [(L, .var x)] w c → w = .ap a b →
      (∃ σ, L.subst σ = .ap a b ∧ c = σ x) ∨
      (∃ a', MRew [(L, .var x)] a a' ∧ c = .ap a' b) ∨
      (∃ b', MRew [(L, .var x)] b b' ∧ c = .ap a b') := by
    intro w hs hw
    cases hs with
    | root hr σ =>
        simp only [List.mem_singleton] at hr; cases hr
        exact Or.inl ⟨σ, hw, rfl⟩
    | apL hL => cases hw; exact Or.inr (Or.inl ⟨_, hL, rfl⟩)
    | apR hR => cases hw; exact Or.inr (Or.inr ⟨_, hR, rfl⟩)
  exact aux (.ap a b) h rfl

theorem mRew_single_var_false {L : MagmaTerm} {x : ℕ} (hnonvar : ∃ a b, L = .ap a b) (n : ℕ) (c : MagmaTerm) :
    ¬ MRew [(L, .var x)] (.var n) c := by
  intro h
  have aux : ∀ w, MRew [(L, .var x)] w c → w = .var n → False := by
    intro w hs hw
    cases hs with
    | root hr σ =>
        simp only [List.mem_singleton] at hr; cases hr
        obtain ⟨a, b, rfl⟩ := hnonvar
        simp [MagmaTerm.subst] at hw
    | apL _ => cases hw
    | apR _ => cases hw
  exact aux (.var n) h rfl

/-- If `L` has no overlap with itself, a step inside an instance of a proper subterm of `L` takes
place inside the value of a variable. -/
theorem step_in_proper_collapsing {L : MagmaTerm} {x : ℕ}
    (hnoov : ∀ {S : MagmaTerm}, StrictSubterm S L → (∃ a b, S = .ap a b) →
      ∀ σ₁ σ₂ : ℕ → MagmaTerm, S.subst σ₁ ≠ L.subst σ₂) :
    ∀ {u : MagmaTerm}, StrictSubterm u L → ∀ (σ : ℕ → MagmaTerm) {c : MagmaTerm},
      MRew [(L, .var x)] (u.subst σ) c →
      ∃ i t', MRew [(L, .var x)] (σ i) t' ∧ MRewStar [(L, .var x)] c (u.subst (Function.update σ i t'))
  | .var i, _, σ, c, hs =>
      ⟨i, c, hs, by simp [MagmaTerm.subst, Function.update]; exact .refl⟩
  | .ap u1 u2, hu, σ, c, hs => by
      have hu1 : StrictSubterm u1 L := strictSubterm_trans (.left u1 u2 rfl) hu
      have hu2 : StrictSubterm u2 L := strictSubterm_trans (.right u1 u2 rfl) hu
      simp only [MagmaTerm.subst] at hs
      rcases mRew_single_cases hs with ⟨σ2, heq, _⟩ | ⟨a', hL, rfl⟩ | ⟨b', hR, rfl⟩
      · exact absurd heq.symm (hnoov hu ⟨u1, u2, rfl⟩ σ σ2)
      · obtain ⟨i, t', hst, hred⟩ := step_in_proper_collapsing hnoov hu1 σ hL
        have hupd : ∀ j, MRewStar [(L, .var x)] (σ j) (Function.update σ i t' j) := fun j => by
          by_cases hj : j = i
          · subst hj; simpa [Function.update] using ReflTransGen.single hst
          · rw [Function.update_of_ne hj]
        exact ⟨i, t', hst, (mRewStar_apL hred).trans (mRewStar_apR (mRewStar_subst hupd u2))⟩
      · obtain ⟨i, t', hst, hred⟩ := step_in_proper_collapsing hnoov hu2 σ hR
        have hupd : ∀ j, MRewStar [(L, .var x)] (σ j) (Function.update σ i t' j) := fun j => by
          by_cases hj : j = i
          · subst hj; simpa [Function.update] using ReflTransGen.single hst
          · rw [Function.update_of_ne hj]
        exact ⟨i, t', hst, (mRewStar_apR hred).trans (mRewStar_apL (mRewStar_subst hupd u1))⟩

/-- A rule `(L, .var x)`, where `L` is not a variable, contains `x`, and has no overlap with itself
at a proper subterm other than a variable, is terminating and confluent on all terms. Variables may
occur several times in `L`. -/
theorem singleCollapsing_convergent {L : MagmaTerm} {x : ℕ}
    (hnonvar : ∃ a b, L = .ap a b) (hocc : L.occurs x = true)
    (hnoov : ∀ {S : MagmaTerm}, StrictSubterm S L → (∃ a b, S = .ap a b) →
      ∀ σ₁ σ₂ : ℕ → MagmaTerm, S.subst σ₁ ≠ L.subst σ₂) :
    IsConvergent [(L, .var x)] := by
  refine ⟨singleCollapsing_terminating hnonvar hocc, ?_⟩
  apply newman (singleCollapsing_terminating hnonvar hocc)
  intro a
  induction a with
  | var n => intro _ _ h; exact absurd h (mRew_single_var_false hnonvar n _)
  | ap a1 a2 ih1 ih2 =>
      intro b c hb hc
      obtain ⟨L1, L2, hLeq⟩ := hnonvar
      have hroot_L : ∀ (σ : ℕ → MagmaTerm) (a1' : MagmaTerm), L.subst σ = .ap a1 a2 →
          MRew [(L, .var x)] a1 a1' →
          ∃ d, MRewStar [(L, .var x)] (σ x) d ∧ MRewStar [(L, .var x)] (.ap a1' a2) d := by
        intro σ a1' heq ha1'
        have heq' : MagmaTerm.ap (L1.subst σ) (L2.subst σ) = .ap a1 a2 := by simpa [hLeq, MagmaTerm.subst] using heq
        obtain ⟨h1, h2⟩ := MagmaTerm.ap.inj heq'
        have hL1 : StrictSubterm L1 L := by rw [hLeq]; exact .left L1 L2 rfl
        rw [← h1] at ha1'
        obtain ⟨i, t', hst, hred⟩ := step_in_proper_collapsing hnoov hL1 σ ha1'
        have hupd : ∀ j, MRewStar [(L, .var x)] (σ j) (Function.update σ i t' j) := fun j => by
          by_cases hj : j = i
          · subst hj; simpa [Function.update] using ReflTransGen.single hst
          · rw [Function.update_of_ne hj]
        refine ⟨Function.update σ i t' x, hupd x, ?_⟩
        rw [← h2]
        have hstar : MRewStar [(L, .var x)] (.ap a1' (L2.subst σ))
            (L.subst (Function.update σ i t')) := by
          have hLsubst : L.subst (Function.update σ i t') =
              .ap (L1.subst (Function.update σ i t')) (L2.subst (Function.update σ i t')) := by
            simp only [hLeq, MagmaTerm.subst]
          rw [hLsubst]
          exact (mRewStar_apL hred).trans (mRewStar_apR (mRewStar_subst hupd L2))
        exact hstar.tail (.root (List.mem_singleton.mpr rfl) (Function.update σ i t'))
      have hroot_R : ∀ (σ : ℕ → MagmaTerm) (a2' : MagmaTerm), L.subst σ = .ap a1 a2 →
          MRew [(L, .var x)] a2 a2' →
          ∃ d, MRewStar [(L, .var x)] (σ x) d ∧ MRewStar [(L, .var x)] (.ap a1 a2') d := by
        intro σ a2' heq ha2'
        have heq' : MagmaTerm.ap (L1.subst σ) (L2.subst σ) = .ap a1 a2 := by simpa [hLeq, MagmaTerm.subst] using heq
        obtain ⟨h1, h2⟩ := MagmaTerm.ap.inj heq'
        have hL2 : StrictSubterm L2 L := by rw [hLeq]; exact .right L1 L2 rfl
        rw [← h2] at ha2'
        obtain ⟨i, t', hst, hred⟩ := step_in_proper_collapsing hnoov hL2 σ ha2'
        have hupd : ∀ j, MRewStar [(L, .var x)] (σ j) (Function.update σ i t' j) := fun j => by
          by_cases hj : j = i
          · subst hj; simpa [Function.update] using ReflTransGen.single hst
          · rw [Function.update_of_ne hj]
        refine ⟨Function.update σ i t' x, hupd x, ?_⟩
        rw [← h1]
        have hstar : MRewStar [(L, .var x)] (.ap (L1.subst σ) a2')
            (L.subst (Function.update σ i t')) := by
          have hLsubst : L.subst (Function.update σ i t') =
              .ap (L1.subst (Function.update σ i t')) (L2.subst (Function.update σ i t')) := by
            simp only [hLeq, MagmaTerm.subst]
          rw [hLsubst]
          exact (mRewStar_apR hred).trans (mRewStar_apL (mRewStar_subst hupd L1))
        exact hstar.tail (.root (List.mem_singleton.mpr rfl) (Function.update σ i t'))
      rcases mRew_single_cases hb with ⟨σ1, heq1, rfl⟩ | ⟨b1, hb1, rfl⟩ | ⟨b2, hb2, rfl⟩
      · rcases mRew_single_cases hc with ⟨σ2, heq2, rfl⟩ | ⟨c1, hc1, rfl⟩ | ⟨c2, hc2, rfl⟩
        · have hx := mtSubst_agree_on_occurs (heq1.trans heq2.symm) x hocc
          rw [hx]; exact ⟨σ2 x, .refl, .refl⟩
        · exact hroot_L σ1 c1 heq1 hc1
        · exact hroot_R σ1 c2 heq1 hc2
      · rcases mRew_single_cases hc with ⟨σ2, heq2, rfl⟩ | ⟨c1, hc1, rfl⟩ | ⟨c2, hc2, rfl⟩
        · obtain ⟨d, h1, h2⟩ := hroot_L σ2 b1 heq2 hb1; exact ⟨d, h2, h1⟩
        · obtain ⟨d, h1, h2⟩ := ih1 b1 c1 hb1 hc1; exact ⟨.ap d a2, mRewStar_apL h1, mRewStar_apL h2⟩
        · exact ⟨.ap b1 c2, .single (.apR hc2), .single (.apL hb1)⟩
      · rcases mRew_single_cases hc with ⟨σ2, heq2, rfl⟩ | ⟨c1, hc1, rfl⟩ | ⟨c2, hc2, rfl⟩
        · obtain ⟨d, h1, h2⟩ := hroot_R σ2 b2 heq2 hb2; exact ⟨d, h2, h1⟩
        · exact ⟨.ap c1 b2, .single (.apL hc1), .single (.apR hb2)⟩
        · obtain ⟨d, h1, h2⟩ := ih2 b2 c2 hb2 hc2; exact ⟨.ap a1 d, mRewStar_apR h1, mRewStar_apR h2⟩

/-! ## 2. The rule `enforcingRule P Q` -/

def enforcingBase (P Q : MagmaTerm) : ℕ := max (maxVar P) (maxVar Q)
def uVar (P Q : MagmaTerm) : ℕ := enforcingBase P Q
def wVar (P Q : MagmaTerm) : ℕ := enforcingBase P Q + 1
def yVar (P Q : MagmaTerm) : ℕ := enforcingBase P Q + 2
def xVar (P Q : MagmaTerm) : ℕ := enforcingBase P Q + 3

def eVar (v : ℕ) : MagmaTerm := .ap (.var v) (.var v)

def leftCombU (u : ℕ) : ℕ → MagmaTerm
  | 0 => eVar u
  | k + 1 => .ap (leftCombU u k) (eVar u)

def wrapW (u : ℕ) (t : MagmaTerm) : MagmaTerm := .ap (eVar u) (.ap (eVar u) t)

def markW (u : ℕ) : MagmaTerm → MagmaTerm
  | .var i => wrapW u (.var i)
  | .ap a b => .ap (markW u a) (markW u b)

def termDepth : MagmaTerm → ℕ
  | .var _ => 0
  | .ap a b => 1 + max (termDepth a) (termDepth b)

def enforcingCore (P Q : MagmaTerm) : MagmaTerm :=
  let u := uVar P Q
  .ap (.ap (wrapW u (.var (yVar P Q))) (eVar (wVar P Q)))
      (.ap (wrapW u (.var (yVar P Q)))
           (.ap (wrapW u (.var (xVar P Q))) (.ap (markW u P) (markW u Q))))

def enforcingDepth (P Q : MagmaTerm) : ℕ := max (termDepth P) (termDepth Q) + 10

def enforcingLhs (P Q : MagmaTerm) : MagmaTerm :=
  let u := uVar P Q
  let K := enforcingDepth P Q
  .ap (leftCombU u K) (.ap (leftCombU u K) (enforcingCore P Q))

/-- The rule for the equation `P ≈ Q`. -/
def enforcingRule (P Q : MagmaTerm) : MagmaTerm × MagmaTerm := (enforcingLhs P Q, .var (xVar P Q))

theorem enforcingRule_occurs_x (P Q : MagmaTerm) : (enforcingLhs P Q).occurs (xVar P Q) = true := by
  simp [enforcingLhs, enforcingCore, wrapW, MagmaTerm.occurs]

/-- `LeftCapped d S`: walking `m ≤ d` left children from `S` hits a diagonal `.ap (.var v) (.var v)`. -/
inductive LeftCapped : ℕ → MagmaTerm → Prop
  | diag (d v : ℕ) : LeftCapped d (.ap (.var v) (.var v))
  | step {d : ℕ} {a b : MagmaTerm} : LeftCapped d a → LeftCapped (d + 1) (.ap a b)

theorem leftCapped_mono {d d' : ℕ} (h : d ≤ d') {t : MagmaTerm} (ht : LeftCapped d t) : LeftCapped d' t := by
  induction ht generalizing d' with
  | diag _ v => exact .diag d' v
  | step _ ih =>
      cases d' with
      | zero => omega
      | succ k => exact .step (ih (by omega))

/-- Helper: every nonvariable subterm (including `self`) of `eVar v` is `LeftCapped 0`. -/
theorem eVar_subterm_leftCapped (v : ℕ) :
    LeftCapped 0 (eVar v) ∧
    ∀ {S : MagmaTerm}, StrictSubterm S (eVar v) → (∃ a b, S = .ap a b) → LeftCapped 0 S := by
  refine ⟨.diag 0 v, ?_⟩
  intro S hsub ⟨a, b, hab⟩
  cases hsub with
  | left _ _ heq => rw [hab] at heq; cases heq
  | right _ _ heq => rw [hab] at heq; cases heq
  | inLeft h1 => cases h1
  | inRight h1 => cases h1

/-- Helper: every nonvariable subterm (including `self`) of `wrapW u (.var i)` is `LeftCapped 1`. -/
theorem wrapW_var_subterm_leftCapped (u i : ℕ) :
    LeftCapped 1 (wrapW u (.var i)) ∧
    ∀ {S : MagmaTerm}, StrictSubterm S (wrapW u (.var i)) → (∃ a b, S = .ap a b) → LeftCapped 1 S := by
  refine ⟨.step (.diag 0 u), ?_⟩
  intro S hsub hnv
  have hcases : S = eVar u ∨ S = .ap (eVar u) (.var i) := by
    cases hsub with
    | left _ _ heq => exact Or.inl heq
    | right _ _ heq => exact Or.inr heq
    | inLeft h1 => exact absurd (eVar_subterm_leftCapped u |>.2 h1 hnv) (by
        cases h1 with
        | left _ _ heq => obtain ⟨a, b, hab⟩ := hnv; rw [hab] at heq; cases heq
        | right _ _ heq => obtain ⟨a, b, hab⟩ := hnv; rw [hab] at heq; cases heq
        | inLeft h2 => cases h2
        | inRight h2 => cases h2)
    | inRight h1 =>
        cases h1 with
        | left _ _ heq => exact Or.inl heq
        | right _ _ heq => obtain ⟨a, b, hab⟩ := hnv; rw [hab] at heq; cases heq
        | inLeft h2 =>
            cases h2 with
            | left _ _ heq => obtain ⟨a, b, hab⟩ := hnv; rw [hab] at heq; cases heq
            | right _ _ heq => obtain ⟨a, b, hab⟩ := hnv; rw [hab] at heq; cases heq
            | inLeft h3 => cases h3
            | inRight h3 => cases h3
        | inRight h2 => cases h2
  rcases hcases with rfl | rfl
  · exact .diag 1 u
  · exact .step (.diag 0 u)

/-- Closure of `LeftCapped` under pairing `ap A B`. -/
theorem ap_subterm_leftCapped {d1 d2 : ℕ} {A B : MagmaTerm}
    (hA : LeftCapped d1 A ∧ ∀ {S}, StrictSubterm S A → (∃ a b, S = .ap a b) → LeftCapped d1 S)
    (hB : LeftCapped d2 B ∧ ∀ {S}, StrictSubterm S B → (∃ a b, S = .ap a b) → LeftCapped d2 S) :
    LeftCapped (max d1 d2 + 1) (.ap A B) ∧
    ∀ {S}, StrictSubterm S (.ap A B) → (∃ a b, S = .ap a b) → LeftCapped (max d1 d2 + 1) S := by
  refine ⟨.step (leftCapped_mono (Nat.le_max_left d1 d2) hA.1), ?_⟩
  intro S hsub hnv
  cases hsub with
  | left _ _ heq => subst heq; exact leftCapped_mono (by omega) hA.1
  | right _ _ heq => subst heq; exact leftCapped_mono (by omega) hB.1
  | inLeft h1 => exact leftCapped_mono (by omega) (hA.2 h1 hnv)
  | inRight h1 => exact leftCapped_mono (by omega) (hB.2 h1 hnv)

/-- Every subterm of `markW u t` that is not a variable is `LeftCapped (termDepth t + 1)`. -/
theorem markW_subterm_leftCapped (u : ℕ) :
    ∀ (t : MagmaTerm),
      LeftCapped (termDepth t + 1) (markW u t) ∧
      ∀ {S : MagmaTerm}, StrictSubterm S (markW u t) → (∃ a b, S = .ap a b) →
        LeftCapped (termDepth t + 1) S
  | .var i => wrapW_var_subterm_leftCapped u i
  | .ap a b => by
      have h := ap_subterm_leftCapped (markW_subterm_leftCapped u a) (markW_subterm_leftCapped u b)
      have hle : max (termDepth a + 1) (termDepth b + 1) + 1 ≤ termDepth (.ap a b) + 1 := by
        simp only [termDepth]; omega
      exact ⟨leftCapped_mono hle h.1, fun hsub hnv => leftCapped_mono hle (h.2 hsub hnv)⟩

/-- Every subterm of `enforcingCore P Q` that is not a variable is
`LeftCapped (max (termDepth P) (termDepth Q) + 5)`. -/
theorem enforcingCore_subterm_leftCapped (P Q : MagmaTerm) :
    LeftCapped (max (termDepth P) (termDepth Q) + 5) (enforcingCore P Q) ∧
    ∀ {S : MagmaTerm}, StrictSubterm S (enforcingCore P Q) → (∃ a b, S = .ap a b) →
      LeftCapped (max (termDepth P) (termDepth Q) + 5) S := by
  let u := uVar P Q
  have hP := markW_subterm_leftCapped u P
  have hQ := markW_subterm_leftCapped u Q
  have hPQ := ap_subterm_leftCapped hP hQ
  have hWx := wrapW_var_subterm_leftCapped u (xVar P Q)
  have hWy := wrapW_var_subterm_leftCapped u (yVar P Q)
  have hEw := eVar_subterm_leftCapped (wVar P Q)
  have h1 := ap_subterm_leftCapped hWx hPQ
  have h2 := ap_subterm_leftCapped hWy h1
  have hL := ap_subterm_leftCapped hWy hEw
  have hAll := ap_subterm_leftCapped hL h2
  have hle : max (max 1 0 + 1) (max 1 (max 1 (max (termDepth P + 1) (termDepth Q + 1) + 1) + 1) + 1) + 1 ≤
      max (termDepth P) (termDepth Q) + 5 := by omega
  exact ⟨leftCapped_mono hle hAll.1, fun hsub hnv => leftCapped_mono hle (hAll.2 hsub hnv)⟩

/-- A term with `LeftCapped d S` does not unify with `leftCombU u K` if `K ≥ d + 2`. -/
theorem leftCapped_ne_leftCombU :
    ∀ {d K u : ℕ} {S : MagmaTerm}, LeftCapped d S → d + 2 ≤ K → ∀ (σ1 σ2 : ℕ → MagmaTerm),
      S.subst σ1 ≠ (leftCombU u K).subst σ2 := by
  intro d K u S hc
  induction hc generalizing K with
  | diag d v =>
      intro hK σ1 σ2 heq
      obtain ⟨K1, rfl⟩ : ∃ K1, K = K1 + 2 := ⟨K - 2, by omega⟩
      simp only [leftCombU, eVar, MagmaTerm.subst, MagmaTerm.ap.injEq] at heq
      have heq2 : (leftCombU u (K1 + 1)).subst σ2 = .ap (σ2 u) (σ2 u) := heq.1.symm.trans heq.2
      simp only [leftCombU, eVar, MagmaTerm.subst, MagmaTerm.ap.injEq] at heq2
      have hsz := congrArg termSize heq2.2
      simp only [termSize] at hsz; omega
  | @step d a b ha ih =>
      intro hK σ1 σ2 heq
      cases K with
      | zero => omega
      | succ K' =>
          simp only [leftCombU, MagmaTerm.subst, MagmaTerm.ap.injEq] at heq
          exact ih (by omega) σ1 σ2 heq.1

/-- A term with `LeftCapped d S` does not unify with `enforcingLhs P Q` if
`d + 2 ≤ enforcingDepth P Q`. -/
theorem leftCapped_ne_enforcingLhs {P Q : MagmaTerm} {d : ℕ} {S : MagmaTerm} (hc : LeftCapped d S)
    (hd : d + 2 ≤ enforcingDepth P Q) (σ1 σ2 : ℕ → MagmaTerm) :
    S.subst σ1 ≠ (enforcingLhs P Q).subst σ2 := by
  cases hc with
  | diag _ v =>
      intro heq
      simp only [enforcingLhs, MagmaTerm.subst, MagmaTerm.ap.injEq] at heq
      have h2 := heq.1.symm.trans heq.2
      have hsz := congrArg termSize h2
      simp only [termSize] at hsz; omega
  | @step d' a b ha =>
      intro heq
      simp only [enforcingLhs, MagmaTerm.subst, MagmaTerm.ap.injEq] at heq
      exact leftCapped_ne_leftCombU ha (by omega) σ1 σ2 heq.1

/-- Every subterm of `leftCombU u K` that is not a variable is `leftCombU u j` for some `j ≤ K`. -/
theorem leftCombU_subterm_cases (u : ℕ) :
    ∀ (K : ℕ) {S : MagmaTerm}, StrictSubterm S (leftCombU u K) → (∃ a b, S = .ap a b) →
      ∃ j ≤ K, S = leftCombU u j
  | 0, S, hsub, hnv => by
      cases hsub with
      | left _ _ heq => obtain ⟨a, b, hab⟩ := hnv; rw [hab] at heq; cases heq
      | right _ _ heq => obtain ⟨a, b, hab⟩ := hnv; rw [hab] at heq; cases heq
      | inLeft h1 => cases h1
      | inRight h1 => cases h1
  | K + 1, S, hsub, hnv => by
      cases hsub with
      | left _ _ heq => exact ⟨K, Nat.le_succ K, heq⟩
      | right _ _ heq => exact ⟨0, Nat.zero_le _, heq⟩
      | inLeft h1 =>
          obtain ⟨j, hj, rfl⟩ := leftCombU_subterm_cases u K h1 hnv
          exact ⟨j, by omega, rfl⟩
      | inRight h1 =>
          cases h1 with
          | left _ _ heq => obtain ⟨a, b, hab⟩ := hnv; rw [hab] at heq; cases heq
          | right _ _ heq => obtain ⟨a, b, hab⟩ := hnv; rw [hab] at heq; cases heq
          | inLeft h2 => cases h2
          | inRight h2 => cases h2

/-- No `leftCombU u j` unifies with `enforcingLhs P Q`. -/
theorem leftCombU_ne_enforcingLhs (P Q : MagmaTerm) (j : ℕ) (σ1 σ2 : ℕ → MagmaTerm) :
    (leftCombU (uVar P Q) j).subst σ1 ≠ (enforcingLhs P Q).subst σ2 := by
  intro heq
  cases j with
  | zero =>
      simp only [leftCombU, eVar, enforcingLhs, MagmaTerm.subst, MagmaTerm.ap.injEq] at heq
      have h2 := heq.1.symm.trans heq.2
      have hsz := congrArg termSize h2
      simp only [termSize] at hsz; omega
  | succ j' =>
      simp only [leftCombU, eVar, enforcingLhs, MagmaTerm.subst, MagmaTerm.ap.injEq] at heq
      have hcomb_eq : (leftCombU (uVar P Q) (enforcingDepth P Q)).subst σ2 = (enforcingCore P Q).subst σ2 :=
        heq.2.1.symm.trans heq.2.2
      have hK : 1 ≤ enforcingDepth P Q := by simp only [enforcingDepth]; omega
      obtain ⟨K1, hK1⟩ : ∃ K1, enforcingDepth P Q = K1 + 1 := ⟨enforcingDepth P Q - 1, by omega⟩
      rw [hK1] at hcomb_eq
      simp only [leftCombU, eVar, enforcingCore, wrapW, MagmaTerm.subst, MagmaTerm.ap.injEq] at hcomb_eq
      -- The right factor of `leftCombU u (K1+1)` is `u⋆u`, that of `enforcingCore` is
      -- `wrapW u y ⋆ (...)`.
      have hu_eq : σ2 (uVar P Q) =
          MagmaTerm.ap (MagmaTerm.ap (σ2 (uVar P Q)) (σ2 (uVar P Q)))
                (MagmaTerm.ap (MagmaTerm.ap (σ2 (uVar P Q)) (σ2 (uVar P Q))) (σ2 (yVar P Q))) := hcomb_eq.2.1
      have hsz := congrArg termSize hu_eq
      simp only [termSize] at hsz; omega

/-- The right factor `(leftCombU u K) ⋆ enforcingCore` does not unify with `enforcingLhs P Q`. -/
theorem enforcingRight_ne_enforcingLhs (P Q : MagmaTerm) (σ1 σ2 : ℕ → MagmaTerm) :
    (MagmaTerm.ap (leftCombU (uVar P Q) (enforcingDepth P Q)) (enforcingCore P Q)).subst σ1 ≠
      (enforcingLhs P Q).subst σ2 := by
  intro heq
  simp only [enforcingLhs, MagmaTerm.subst, MagmaTerm.ap.injEq] at heq
  -- From `heq.2`: `(enforcingCore P Q).subst σ1 = ((leftCombU u K).ap (enforcingCore P Q)).subst σ2`,
  -- so the left factor of `enforcingCore` is `leftCombU u
  -- K`, contradicting `leftCapped_ne_leftCombU`.
  have hL : (MagmaTerm.ap (wrapW (uVar P Q) (.var (yVar P Q))) (eVar (wVar P Q))).subst σ1 =
      (leftCombU (uVar P Q) (enforcingDepth P Q)).subst σ2 := by
    have h2 := heq.2
    simp only [enforcingCore, MagmaTerm.subst, MagmaTerm.ap.injEq] at h2
    exact h2.1
  have hcap : LeftCapped 2 (MagmaTerm.ap (wrapW (uVar P Q) (.var (yVar P Q))) (eVar (wVar P Q))) :=
    .step (.step (.diag 0 (uVar P Q)))
  exact leftCapped_ne_leftCombU hcap (by simp only [enforcingDepth]; omega) σ1 σ2 hL

/-- `enforcingLhs P Q` has no overlap with itself at a proper subterm other than a variable. -/
theorem enforcingLhs_no_proper_overlap (P Q : MagmaTerm) {S : MagmaTerm} (hsub : StrictSubterm S (enforcingLhs P Q))
    (hnv : ∃ a b, S = .ap a b) (σ1 σ2 : ℕ → MagmaTerm) :
    S.subst σ1 ≠ (enforcingLhs P Q).subst σ2 := by
  have hCoreCap := enforcingCore_subterm_leftCapped P Q
  have hd : max (termDepth P) (termDepth Q) + 5 + 2 ≤ enforcingDepth P Q := by simp only [enforcingDepth]; omega
  cases hsub with
  | left _ _ heq => subst heq; exact leftCombU_ne_enforcingLhs P Q (enforcingDepth P Q) σ1 σ2
  | right _ _ heq => subst heq; exact enforcingRight_ne_enforcingLhs P Q σ1 σ2
  | inLeft h1 =>
      obtain ⟨j, _, rfl⟩ := leftCombU_subterm_cases (uVar P Q) (enforcingDepth P Q) h1 hnv
      exact leftCombU_ne_enforcingLhs P Q j σ1 σ2
  | inRight h1 =>
      cases h1 with
      | left _ _ heq => subst heq; exact leftCombU_ne_enforcingLhs P Q (enforcingDepth P Q) σ1 σ2
      | right _ _ heq => subst heq; exact leftCapped_ne_enforcingLhs hCoreCap.1 hd σ1 σ2
      | inLeft h2 =>
          obtain ⟨j, _, rfl⟩ := leftCombU_subterm_cases (uVar P Q) (enforcingDepth P Q) h2 hnv
          exact leftCombU_ne_enforcingLhs P Q j σ1 σ2
      | inRight h2 =>
          exact leftCapped_ne_enforcingLhs (hCoreCap.2 h2 hnv) hd σ1 σ2

/-- `enforcingRule P Q` is terminating and confluent on all terms, for all `P` and `Q`. -/
theorem enforcingRule_convergent (P Q : MagmaTerm) : IsConvergent [enforcingRule P Q] :=
  singleCollapsing_convergent ⟨_, _, rfl⟩ (enforcingRule_occurs_x P Q)
    (fun hsub hnv σ1 σ2 => enforcingLhs_no_proper_overlap P Q hsub hnv σ1 σ2)

/-! ## 3. Terms in normal form -/

def isNotDiag (t : MagmaTerm) : Prop := ∀ u : MagmaTerm, t ≠ .ap u u

def noRightDiag : MagmaTerm → Prop
  | .var _ => True
  | .ap a b => noRightDiag a ∧ noRightDiag b ∧ isNotDiag b

theorem not_noRightDiag_enforcingLhs (P Q : MagmaTerm) (σ : ℕ → MagmaTerm) :
    ¬ noRightDiag ((enforcingLhs P Q).subst σ) := by
  intro h
  have hL : noRightDiag ((leftCombU (uVar P Q) (enforcingDepth P Q)).subst σ) := h.1
  have hK : 1 ≤ enforcingDepth P Q := by simp only [enforcingDepth]; omega
  obtain ⟨K1, hK1⟩ : ∃ K1, enforcingDepth P Q = K1 + 1 := ⟨enforcingDepth P Q - 1, by omega⟩
  rw [hK1] at hL
  exact hL.2.2 (σ (uVar P Q)) rfl

/-- A term that satisfies `noRightDiag` is in normal form for `enforcingRule P Q`. -/
theorem enforcingRule_nf_of_noRightDiag (P Q : MagmaTerm) {t : MagmaTerm} (ht : noRightDiag t) :
    IsNF [enforcingRule P Q] t := by
  intro t' hs
  induction hs with
  | root hr σ =>
      simp only [List.mem_singleton] at hr; cases hr
      exact not_noRightDiag_enforcingLhs P Q σ ht
  | apL _ ih => exact ih ht.1
  | apR _ ih => exact ih ht.2.1

/-! ## 4. Finite models satisfy the equation, and a class of models that satisfy the rule -/

theorem eval_leftCombU_const {M : Type} (op : M → M → M) {e : M} (hee : op e e = e)
    (u : ℕ) (γ : ℕ → M) (hu : op (γ u) (γ u) = e) :
    ∀ k, (leftCombU u k).eval op γ = e
  | 0 => hu
  | k + 1 => by simp only [leftCombU, eVar, MagmaTerm.eval, eval_leftCombU_const op hee u γ hu k, hu, hee]

theorem eval_markW {M : Type} (op : M → M → M) (u : ℕ) (γ : ℕ → M) :
    ∀ t : MagmaTerm, (markW u t).eval op γ =
      t.eval op (fun i => op (op (γ u) (γ u)) (op (op (γ u) (γ u)) (γ i)))
  | .var _ => rfl
  | .ap a b => by simp only [markW, MagmaTerm.eval, eval_markW op u γ a, eval_markW op u γ b]

/-- Every finite model of `enforcingRule P Q` satisfies `P ≈ Q`. -/
theorem enforcingRule_finite_sound {M : Type} [Finite M] {op : M → M → M} {P Q : MagmaTerm}
    (hM : MModels op [enforcingRule P Q]) : MModels op [(P, Q)] := by
  have hrule : ∀ γ : ℕ → M, (enforcingLhs P Q).eval op γ = γ (xVar P Q) := fun γ =>
    hM (enforcingRule P Q) (List.mem_singleton.mpr rfl) γ
  have hbaseP : varsLt (enforcingBase P Q) P := varsLt_mono (Nat.le_max_left _ _) P (varsLt_maxVar P)
  have hbaseQ : varsLt (enforcingBase P Q) Q := varsLt_mono (Nat.le_max_right _ _) Q (varsLt_maxVar Q)
  -- The rule at `u, w, y, x`, with the variables of `P` and `Q` given by `γ`.
  let inst (γ : ℕ → M) (u v w y x : M) : ℕ → M := fun n =>
    if n = xVar P Q then x
    else if n = yVar P Q then y
    else if n = wVar P Q then w
    else if n = uVar P Q then u
    else γ n
  have hinst_eval : ∀ (γ : ℕ → M) (u w y x : M),
      let b := op u u
      let W : M → M := fun z => op b (op b z)
      let a := (leftCombU (uVar P Q) (enforcingDepth P Q)).eval op (fun _ => u)
      let c := op (P.eval op (fun i => W (γ i))) (Q.eval op (fun i => W (γ i)))
      op a (op a (op (op (W y) (op w w)) (op (W y) (op (W x) c)))) = x := by
    intro γ u w y x
    let ρ := inst γ u u w y x
    have hρx : ρ (xVar P Q) = x := by simp [ρ, inst]
    have hρy : ρ (yVar P Q) = y := by
      have h1 : yVar P Q ≠ xVar P Q := by simp [yVar, xVar]
      simp [ρ, inst, h1]
    have hρw : ρ (wVar P Q) = w := by
      have h1 : wVar P Q ≠ xVar P Q := by simp [wVar, xVar]
      have h2 : wVar P Q ≠ yVar P Q := by simp [wVar, yVar]
      simp [ρ, inst, h1, h2]
    have hρu : ρ (uVar P Q) = u := by
      have h1 : uVar P Q ≠ xVar P Q := by simp [uVar, xVar]
      have h2 : uVar P Q ≠ yVar P Q := by simp [uVar, yVar]
      have h3 : uVar P Q ≠ wVar P Q := by simp [uVar, wVar]
      simp [ρ, inst, h1, h2, h3]
    have hcomb : ∀ k, (leftCombU (uVar P Q) k).eval op ρ =
        (leftCombU (uVar P Q) k).eval op (fun _ => u) := by
      intro k; induction k with
      | zero => simp [leftCombU, eVar, MagmaTerm.eval, hρu]
      | succ k ih => simp [leftCombU, eVar, MagmaTerm.eval, ih, hρu]
    have hPeq : (markW (uVar P Q) P).eval op ρ =
        P.eval op (fun i => op (op u u) (op (op u u) (γ i))) := by
      rw [eval_markW]
      apply eval_congr_varsLt op P hbaseP
      intro i hi
      have h1 : i ≠ xVar P Q := by simp only [xVar]; omega
      have h2 : i ≠ yVar P Q := by simp only [yVar]; omega
      have h3 : i ≠ wVar P Q := by simp only [wVar]; omega
      have h4 : i ≠ uVar P Q := by simp only [uVar]; omega
      simp [ρ, inst, h1, h2, h3, h4, hρu]
    have hQeq : (markW (uVar P Q) Q).eval op ρ =
        Q.eval op (fun i => op (op u u) (op (op u u) (γ i))) := by
      rw [eval_markW]
      apply eval_congr_varsLt op Q hbaseQ
      intro i hi
      have h1 : i ≠ xVar P Q := by simp only [xVar]; omega
      have h2 : i ≠ yVar P Q := by simp only [yVar]; omega
      have h3 : i ≠ wVar P Q := by simp only [wVar]; omega
      have h4 : i ≠ uVar P Q := by simp only [uVar]; omega
      simp [ρ, inst, h1, h2, h3, h4, hρu]
    have h := hrule ρ
    simp only [enforcingLhs, enforcingCore, wrapW, eVar, MagmaTerm.eval, hcomb, hPeq, hQeq, hρu, hρw, hρy, hρx] at h
    exact h
  -- Now `P.eval op δ = Q.eval op δ` for every `δ : ℕ → M`.
  intro r hr δ
  simp only [List.mem_singleton] at hr; subst hr
  -- Let `u0 := δ 0`.
  let u0 : M := δ 0
  let b0 : M := op u0 u0
  let W0 : M → M := fun z => op b0 (op b0 z)
  -- Step 1: `W0` is injective, so it is bijective on the finite set `M`.
  have hW0_inj : Function.Injective W0 := by
    intro x1 x2 hx
    have h1 := hinst_eval δ u0 u0 u0 x1
    have h2 := hinst_eval δ u0 u0 u0 x2
    dsimp only at h1 h2
    change op _ (op _ (op _ (op _ (op (W0 x1) _)))) = x1 at h1
    change op _ (op _ (op _ (op _ (op (W0 x2) _)))) = x2 at h2
    rw [hx] at h1
    exact h1.symm.trans h2
  have hW0_surj : Function.Surjective W0 := Finite.injective_iff_surjective.mp hW0_inj
  -- Lift `δ` through `W0`: choose `γ` with `W0 (γ i) = δ i`.
  choose γ hγ using fun i => hW0_surj (δ i)
  have hW0γ : (fun i => W0 (γ i)) = δ := funext hγ
  let a0 : M := (leftCombU (uVar P Q) (enforcingDepth P Q)).eval op (fun _ => u0)
  let c : M := op (P.eval op δ) (Q.eval op δ)
  have hstep : ∀ w y x : M,
      op a0 (op a0 (op (op (W0 y) (op w w)) (op (W0 y) (op (W0 x) c)))) = x := by
    intro w y x
    have h := hinst_eval γ u0 w y x
    dsimp only at h
    simpa only [b0, W0, a0, c, hW0γ] using h
  -- Step 2: `R_c` and every `L_v` are bijective.
  have hRc_inj : Function.Injective (fun z => op z c) := by
    intro z1 z2 hz
    dsimp only at hz
    obtain ⟨x1, hx1⟩ := hW0_surj z1
    obtain ⟨x2, hx2⟩ := hW0_surj z2
    have h1 := hstep u0 u0 x1
    have h2 := hstep u0 u0 x2
    rw [hx1] at h1; rw [hx2] at h2; rw [hz] at h1
    have hx : x1 = x2 := h1.symm.trans h2
    rw [← hx1, ← hx2, hx]
  have hRc_surj : Function.Surjective (fun z => op z c) := Finite.injective_iff_surjective.mp hRc_inj
  have hLv_inj : ∀ v : M, Function.Injective (fun z => op v z) := by
    intro v z1 z2 hz
    dsimp only at hz
    obtain ⟨y, hy⟩ := hW0_surj v
    obtain ⟨z1', hz1'⟩ := hRc_surj z1
    obtain ⟨x1, hx1⟩ := hW0_surj z1'
    obtain ⟨z2', hz2'⟩ := hRc_surj z2
    obtain ⟨x2, hx2⟩ := hW0_surj z2'
    dsimp only at hz1' hz2'
    have h1 := hstep u0 y x1
    have h2 := hstep u0 y x2
    rw [hy, hx1, hz1'] at h1
    rw [hy, hx2, hz2'] at h2
    rw [hz] at h1
    have hx : x1 = x2 := h1.symm.trans h2
    rw [← hz1', ← hx1, ← hz2', ← hx2, hx]
  have hLv_surj : ∀ v : M, Function.Surjective (fun z => op v z) := fun v =>
    Finite.injective_iff_surjective.mp (hLv_inj v)
  -- Step 3: `op w w` is a constant `e`.
  have hdiag : ∀ w1 w2 : M, op w1 w1 = op w2 w2 := by
    intro w1 w2
    have hL_eq : ∀ z : M, op (op (W0 u0) (op w1 w1)) z = op (op (W0 u0) (op w2 w2)) z := by
      intro z
      obtain ⟨v, hv⟩ := hLv_surj (W0 u0) z
      obtain ⟨z', hz'⟩ := hRc_surj v
      obtain ⟨x, hx⟩ := hW0_surj z'
      dsimp only at hv hz'
      have h1 := hstep w1 u0 x
      have h2 := hstep w2 u0 x
      have h12 := h1.trans h2.symm
      have hmid := hLv_inj a0 (hLv_inj a0 h12)
      rwa [hx, hz', hv] at hmid
    exact hLv_inj (W0 u0) (hRc_inj (hL_eq c))
  let e : M := op u0 u0
  have he : ∀ w : M, op w w = e := fun w => hdiag w u0
  have hee : op e e = e := he e
  -- So `b0 = e`, `W0 e = e` and `a0 = e`.
  have hb0e : b0 = e := rfl
  have hW0e : W0 e = e := by simp only [W0, hb0e, hee]
  have ha0e : a0 = e := eval_leftCombU_const op hee (uVar P Q) (fun _ => u0) rfl (enforcingDepth P Q)
  -- Step 4: choose `x0` with `op (W0 x0) c = e`. With `w := e, y := e, x := x0` this gives `x0 =
  -- e`.
  obtain ⟨z0, hz0⟩ := hRc_surj e
  obtain ⟨x0, hx0⟩ := hW0_surj z0
  dsimp only at hz0
  have hWx0c : op (W0 x0) c = e := by rw [hx0]; exact hz0
  have hx0_eq : x0 = e := by
    have h := hstep e e x0
    rw [ha0e, hW0e, hWx0c, hee, hee, hee, hee, hee] at h
    exact h.symm
  -- Step 5: `op e c = e = op e e` gives `c = e`, and then `op P Q = e = op P P` gives `Q = P`.
  have hce : c = e := hLv_inj e (show op e c = op e e by rw [← hW0e, ← hx0_eq, hWx0c, ← hee, hx0_eq, hW0e])
  exact (hLv_inj (P.eval op δ) (hce.trans (he (P.eval op δ)).symm)).symm

/-- Let `(M, op)` satisfy `w⋆w = e`, `u⋆e = u` and `y⋆(y⋆x) = x`. If it satisfies `P ≈ Q`, it is a
model of `enforcingRule P Q`. -/
theorem enforcingRule_invRow_complete {M : Type} {op : M → M → M} {e : M}
    (hdiag : ∀ w : M, op w w = e)
    (hre : ∀ u : M, op u e = u)
    (hinv : ∀ y x : M, op y (op y x) = x)
    {P Q : MagmaTerm} (hPQ : MModels op [(P, Q)]) :
    MModels op [enforcingRule P Q] := by
  intro r hr γ
  simp only [List.mem_singleton] at hr; subst hr
  have hee : op e e = e := hdiag e
  have hcomb : (leftCombU (uVar P Q) (enforcingDepth P Q)).eval op γ = e :=
    eval_leftCombU_const op hee (uVar P Q) γ (hdiag _) (enforcingDepth P Q)
  have hP : (markW (uVar P Q) P).eval op γ = P.eval op γ := by
    rw [eval_markW]
    have hfn : (fun i => op (op (γ (uVar P Q)) (γ (uVar P Q))) (op (op (γ (uVar P Q)) (γ (uVar P Q))) (γ i))) = γ := by
      funext i; rw [hdiag, hinv]
    rw [hfn]
  have hQ : (markW (uVar P Q) Q).eval op γ = Q.eval op γ := by
    rw [eval_markW]
    have hfn : (fun i => op (op (γ (uVar P Q)) (γ (uVar P Q))) (op (op (γ (uVar P Q)) (γ (uVar P Q))) (γ i))) = γ := by
      funext i; rw [hdiag, hinv]
    rw [hfn]
  have hpq : P.eval op γ = Q.eval op γ := hPQ (P, Q) (List.mem_singleton.mpr rfl) γ
  simp only [enforcingRule, enforcingLhs, enforcingCore, wrapW, eVar, MagmaTerm.eval, hcomb, hP, hQ, hpq, hdiag, hinv, hre]

/-! ## 5. Quasigroups, and law 477 -/

/-- In a finite magma with `op y (op x (T y z)) = x` for all `x`, `y` and
`z`, all translations are bijective, `T y z` does not depend on `z`, and `y ↦ T y z0` is bijective.
-/
theorem quasigroup_independence {M Z : Type} [Finite M] {op : M → M → M} {T : M → Z → M}
    (z0 : Z) (h : ∀ x y : M, ∀ z : Z, op y (op x (T y z)) = x) :
    (∀ y : M, Function.Bijective (fun x => op y x)) ∧
    (∀ y : M, ∀ z1 z2 : Z, T y z1 = T y z2) ∧
    Function.Bijective (fun y => T y z0) ∧
    (∀ w : M, Function.Bijective (fun x => op x w)) := by
  have hLy_surj : ∀ y : M, Function.Surjective (fun x => op y x) := fun y x =>
    ⟨op x (T y z0), h x y z0⟩
  have hLy_bij : ∀ y : M, Function.Bijective (fun x => op y x) := fun y =>
    ⟨Finite.injective_iff_surjective.mpr (hLy_surj y), hLy_surj y⟩
  have hRT_inj : ∀ y : M, ∀ z : Z, Function.Injective (fun x => op x (T y z)) := by
    intro y z x1 x2 hx
    dsimp only at hx
    have h1 := h x1 y z
    have h2 := h x2 y z
    rw [hx] at h1; exact h1.symm.trans h2
  have hRT_bij : ∀ y : M, ∀ z : Z, Function.Bijective (fun x => op x (T y z)) := fun y z =>
    ⟨hRT_inj y z, Finite.injective_iff_surjective.mp (hRT_inj y z)⟩
  have hT_indep : ∀ y : M, ∀ z1 z2 : Z, T y z1 = T y z2 := by
    intro y z1 z2
    have h1 := h y y z1
    have h2 := h y y z2
    have h3 : op y (T y z1) = op y (T y z2) := (hLy_bij y).1 (h1.trans h2.symm)
    exact (hLy_bij y).1 h3
  have htau_inj : Function.Injective (fun y => T y z0) := by
    intro y1 y2 hy
    dsimp only at hy
    have hL_eq : ∀ u : M, op y1 u = op y2 u := by
      intro u
      obtain ⟨x, hx⟩ := (hRT_bij y1 z0).2 u
      dsimp only at hx
      have h1 := h x y1 z0
      have h2 := h x y2 z0
      rw [← hy] at h2
      rw [hx] at h1 h2
      exact h1.trans h2.symm
    -- Evaluate `hL_eq` at `T y1 z0`, whose right translation is bijective.
    exact hRT_inj y1 z0 (hL_eq (T y1 z0))
  have htau_bij : Function.Bijective (fun y => T y z0) :=
    ⟨htau_inj, Finite.injective_iff_surjective.mp htau_inj⟩
  have hRw_bij : ∀ w : M, Function.Bijective (fun x => op x w) := by
    intro w
    obtain ⟨y, hy⟩ := htau_bij.2 w
    dsimp only at hy
    rw [← hy]
    exact hRT_bij y z0
  exact ⟨hLy_bij, hT_indep, htau_bij, hRw_bij⟩

/-- Equation 477 (`y ⋆ (x ⋆ (y ⋆ (y ⋆ y))) → x`) and Equation 1426 (`(x ⋆ x) ⋆ (x ⋆ (x ⋆ x)) = x`). -/
def lhs477 : MagmaTerm := .ap (.var 1) (.ap (.var 0) (.ap (.var 1) (.ap (.var 1) (.var 1))))
def rule477 : MagmaTerm × MagmaTerm := (lhs477, .var 0)
def lhs1426 : MagmaTerm := .ap (.ap (.var 0) (.var 0)) (.ap (.var 0) (.ap (.var 0) (.var 0)))

/-- Law 477, read as a rule, has no overlap with itself at a proper subterm other than a variable,
so it is convergent. -/
theorem eq477_convergent : IsConvergent [rule477] := by
  apply singleCollapsing_convergent (L := lhs477) (x := 0) ⟨_, _, rfl⟩ (by decide)
  intro S hsub hnv σ1 σ2 heq
  -- Proper nonvariable subterms of `1 ⋆ (0 ⋆ (1 ⋆ (1 ⋆ 1)))`:
  -- (a) `0 ⋆ (1 ⋆ (1 ⋆ 1))`, (b) `1 ⋆ (1 ⋆ 1)`, (c) `1 ⋆ 1`.
  have hcases : S = .ap (.var 0) (.ap (.var 1) (.ap (.var 1) (.var 1))) ∨
      S = .ap (.var 1) (.ap (.var 1) (.var 1)) ∨ S = .ap (.var 1) (.var 1) := by
    cases hsub with
    | left _ _ h => obtain ⟨a, b, hab⟩ := hnv; rw [hab] at h; cases h
    | right _ _ h => exact Or.inl h
    | inLeft h1 => cases h1
    | inRight h1 =>
        cases h1 with
        | left _ _ h => obtain ⟨a, b, hab⟩ := hnv; rw [hab] at h; cases h
        | right _ _ h => exact Or.inr (Or.inl h)
        | inLeft h2 => cases h2
        | inRight h2 =>
            cases h2 with
            | left _ _ h => obtain ⟨a, b, hab⟩ := hnv; rw [hab] at h; cases h
            | right _ _ h => exact Or.inr (Or.inr h)
            | inLeft h3 => cases h3
            | inRight h3 =>
                cases h3 with
                | left _ _ h => obtain ⟨a, b, hab⟩ := hnv; rw [hab] at h; cases h
                | right _ _ h => obtain ⟨a, b, hab⟩ := hnv; rw [hab] at h; cases h
                | inLeft h4 => cases h4
                | inRight h4 => cases h4
  rcases hcases with rfl | rfl | rfl
  · -- `0 ⋆ (1 ⋆ (1 ⋆ 1)) = 1' ⋆ (0' ⋆ (1' ⋆ (1' ⋆ 1')))` ⇒ `σ1 1 = σ2 0` and `σ1 1 ⋆ σ1 1 = σ2 1 ⋆ (σ2 1 ⋆ σ2 1)`
    -- ⇒ `σ1 1 = σ2 1` and `σ1 1 = σ2 1 ⋆ σ2 1`, which is impossible by size.
    simp only [lhs477, MagmaTerm.subst, MagmaTerm.ap.injEq] at heq
    have hsz := congrArg termSize (heq.2.2.1.symm.trans heq.2.2.2)
    simp only [termSize] at hsz; omega
  · -- `1 ⋆ (1 ⋆ 1) = 1' ⋆ (0' ⋆ (1' ⋆ (1' ⋆ 1')))` ⇒ `σ1 1 = σ2 1` and `σ1 1 = σ2 1 ⋆ (σ2 1 ⋆ σ2 1)`.
    simp only [lhs477, MagmaTerm.subst, MagmaTerm.ap.injEq] at heq
    have hsz := congrArg termSize (heq.1.symm.trans heq.2.2)
    simp only [termSize] at hsz; omega
  · -- `1 ⋆ 1 = 1' ⋆ (0' ⋆ (1' ⋆ (1' ⋆ 1')))` ⇒ `σ1 1 = σ2 1` and `σ1 1 = σ2 0 ⋆ ...`.
    simp only [lhs477, MagmaTerm.subst, MagmaTerm.ap.injEq] at heq
    have hsz := congrArg termSize (heq.1.symm.trans heq.2)
    simp only [termSize] at hsz; omega

/-- Law 1426 holds in every finite model of law 477, but does not follow from it, since its sides
are different normal forms. So the free algebra of a convergent rule need not be residually finite.
-/
theorem eq477_finite_1426_and_not_derives :
    ¬ FinSepM [rule477] lhs1426 (.var 0) ∧
    IsNF [rule477] lhs1426 ∧ IsNF [rule477] (.var 0) ∧ lhs1426 ≠ .var 0 ∧
    ¬ Derives [rule477] lhs1426 (.var 0) := by
  have hfin : ¬ FinSepM [rule477] lhs1426 (.var 0) := by
    rintro ⟨M, hFin, op, hM, γ, hne⟩
    have _ : Finite M := hFin
    have h477 : ∀ x y : M, op y (op x (op y (op y y))) = x := fun x y =>
      hM rule477 (List.mem_singleton.mpr rfl) (fun n => match n with | 0 => x | _ => y)
    -- `L_y ∘ R_{y⋆(y⋆y)} = id` on finite `M` ⇒ `R_{y⋆(y⋆y)} ∘ L_y = id`.
    have hLy_inj : ∀ y : M, Function.Injective (fun u => op y u) := fun y =>
      Finite.injective_iff_surjective.mpr (fun x => ⟨op x (op y (op y y)), h477 x y⟩)
    apply hne
    simp only [lhs1426, MagmaTerm.eval]
    have hx := h477 (op (γ 0) (γ 0)) (γ 0)
    -- `op y (op (op y y) (op y (op y y))) = op y y` ⇒ cancel `L_y` ⇒ `op (op y y) (op y (op y y)) = y`.
    exact hLy_inj (γ 0) hx
  have hnf0 : IsNF [rule477] (.var 0) := fun _ h => mRew_single_var_false ⟨_, _, rfl⟩ 0 _ h
  have hnf1426 : IsNF [rule477] lhs1426 := by
    have hsize_ge : ∀ a b, MRew [rule477] a b → 9 ≤ termSize a := by
      intro a b h; induction h with
      | root hr σ =>
          simp only [List.mem_singleton] at hr; cases hr
          have h0 := termSize_pos (σ 0); have h1 := termSize_pos (σ 1)
          simp only [rule477, lhs477, MagmaTerm.subst, termSize]; omega
      | apL _ ih => simp only [termSize]; omega
      | apR _ ih => simp only [termSize]; omega
    have hno : ∀ u : MagmaTerm, termSize u < 9 → IsNF [rule477] u := fun u hu t' hs => by
      have := hsize_ge u t' hs; omega
    intro t' hs
    rcases mRew_single_cases hs with ⟨σ, heq, _⟩ | ⟨_, hL, _⟩ | ⟨_, hR, _⟩
    · simp only [lhs477, MagmaTerm.subst, MagmaTerm.ap.injEq] at heq
      cases heq.2.2.2
    · exact hno (.ap (.var 0) (.var 0)) (by decide) _ hL
    · exact hno (.ap (.var 0) (.ap (.var 0) (.var 0))) (by decide) _ hR
  have hcr : ∀ a b : MagmaTerm, Derives [rule477] a b →
      ∃ d, MRewStar [rule477] a d ∧ MRewStar [rule477] b d := by
    intro a b hd
    induction hd with
    | ax hr σ =>
        simp only [List.mem_singleton] at hr; cases hr
        exact ⟨σ 0, .single (.root (List.mem_singleton.mpr rfl) σ), .refl⟩
    | refl => exact ⟨_, .refl, .refl⟩
    | symm _ ih => obtain ⟨d, h1, h2⟩ := ih; exact ⟨d, h2, h1⟩
    | trans _ _ ih1 ih2 =>
        obtain ⟨u1, ha, hm1⟩ := ih1
        obtain ⟨u2, hm2, hc⟩ := ih2
        obtain ⟨d, hd1, hd2⟩ := eq477_convergent.2 _ u1 u2 hm1 hm2
        exact ⟨d, ha.trans hd1, hc.trans hd2⟩
    | cong _ _ ih1 ih2 =>
        obtain ⟨d1, ha1, hb1⟩ := ih1
        obtain ⟨d2, ha2, hb2⟩ := ih2
        exact ⟨.ap d1 d2, (mRewStar_apL ha1).trans (mRewStar_apR ha2),
          (mRewStar_apL hb1).trans (mRewStar_apR hb2)⟩
  have hnder : ¬ Derives [rule477] lhs1426 (.var 0) := by
    intro hd
    obtain ⟨d, h1, h2⟩ := hcr lhs1426 (.var 0) hd
    have e1 : lhs1426 = d := by
      rcases ReflTransGen.cases_head h1 with rfl | ⟨_, hs, _⟩
      · rfl
      · exact absurd hs (hnf1426 _)
    have e2 : MagmaTerm.var 0 = d := by
      rcases ReflTransGen.cases_head h2 with rfl | ⟨_, hs, _⟩
      · rfl
      · exact absurd hs (hnf0 _)
    exact absurd (e1.trans e2.symm) (by decide)
  exact ⟨hfin, hnf1426, hnf0, by decide, hnder⟩

end Mettapedia.UniversalAlgebra.FiniteSeparation.ConvergentRules.EnforcingRule
