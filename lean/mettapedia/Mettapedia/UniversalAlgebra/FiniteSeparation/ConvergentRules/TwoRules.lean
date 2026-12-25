module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.ConvergentRules.NoConvergentPresentation
public import Mettapedia.UniversalAlgebra.FiniteSeparation.PresentationTransfer
public import Mettapedia.UniversalAlgebra.FiniteSeparation.SingleLaw.Effective

/-!
# Two rules whose finite models satisfy a given equation

Let `Q` be a proper subterm of `P`. Over the binary symbol and two unary symbols `f, g`, write
`H(P)` for `P` with every variable `x` replaced by `f(x)`, and consider the rules

    g(f(x)) → x        H(P) → H(Q).

* `twoRule_terminating`, `H_no_proper_self_overlap`, `twoRule_confluent`: they are convergent.
* `twoRule_finSep_iff`, `twoRule_finSepWithin_iff`: in a finite model `f` is onto, so `P ≈ Q` holds.
  Finite separation of terms without `f` and `g` is the same as for the equation `P ≈ Q`, with
  models of the same size.
* `twoRule_undecidableLaw_undecidable`: for the sides of `undecidableLaw` finite separation is
  undecidable, although all pairs consist of different normal forms. The system is not conservative
  over the law.
* `without_inverse_finSep_iff_ne`: without the first rule finite separation is decidable, since then
  only equal terms cannot be separated.

One section works out the example `(x ⋆ y) ⋆ z → x`: the rule itself is not confluent, its guarded
form is, and the guarded form still identifies `a ⋆ b` and `a ⋆ d` in every finite model, but not on
the natural numbers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.ConvergentRules.TwoRules

open Magma Magma.EffectiveConsequences Magma.BalancedLaws SingleLaw.DefinableRetractOneBasing
open SingleLaw.Undecidable SingleLaw.Effective Magma.Rewriting PresentationTransfer
open ConvergentRules.NoConvergentPresentation Relation

/-! ## 1. Terms with `m`, `f` and `g`, the embedding `emb`, the marking `H`, and rewriting -/

/-- Open terms over one binary operation `m` and two unary operations `f, g`. -/
inductive BTerm : Type
  | var : ℕ → BTerm
  | m : BTerm → BTerm → BTerm
  | f : BTerm → BTerm
  | g : BTerm → BTerm
  deriving DecidableEq

/-- Unmarked embedding of a pure binary term `MagmaTerm` into `BTerm`. -/
def emb : MagmaTerm → BTerm
  | .var n => .var n
  | .ap a b => .m (emb a) (emb b)

/-- Leaf-marking translation `H`: wraps every variable occurrence in `f`. -/
def H : MagmaTerm → BTerm
  | .var n => .f (.var n)
  | .ap a b => .m (H a) (H b)

def BTerm.subst (σ : ℕ → BTerm) : BTerm → BTerm
  | .var n => σ n
  | .m a b => .m (a.subst σ) (b.subst σ)
  | .f a => .f (a.subst σ)
  | .g a => .g (a.subst σ)

def btSize : BTerm → ℕ
  | .var _ => 1
  | .m a b => 1 + btSize a + btSize b
  | .f a => 1 + btSize a
  | .g a => 1 + btSize a

theorem btSize_pos : ∀ t : BTerm, 1 ≤ btSize t
  | .var _ => le_refl 1
  | .m a _ => by have := btSize_pos a; simp only [btSize]; omega
  | .f a => by have := btSize_pos a; simp only [btSize]; omega
  | .g a => by have := btSize_pos a; simp only [btSize]; omega

theorem emb_injective : Function.Injective emb := by
  intro a b h
  induction a generalizing b with
  | var i => cases b <;> simp_all [emb]
  | ap a1 a2 ih1 ih2 =>
      cases b with
      | var _ => simp [emb] at h
      | ap b1 b2 =>
          simp only [emb, BTerm.m.injEq] at h
          rw [ih1 h.1, ih2 h.2]

/-- Root step of the two-rule system `{ g(f(x)) → x, H(P) → H(Q) }`. -/
inductive RootStep2 (P Q : MagmaTerm) : BTerm → BTerm → Prop
  | inv (t : BTerm) : RootStep2 P Q (.g (.f t)) t
  | main (σ : ℕ → BTerm) : RootStep2 P Q ((H P).subst σ) ((H Q).subst σ)

/-- Contextual one-step rewrite of `{ g(f(x)) → x, H(P) → H(Q) }`. -/
inductive Step2 (P Q : MagmaTerm) : BTerm → BTerm → Prop
  | root {a b : BTerm} : RootStep2 P Q a b → Step2 P Q a b
  | mL {a a' b : BTerm} : Step2 P Q a a' → Step2 P Q (.m a b) (.m a' b)
  | mR {a b b' : BTerm} : Step2 P Q b b' → Step2 P Q (.m a b) (.m a b')
  | fArg {a a' : BTerm} : Step2 P Q a a' → Step2 P Q (.f a) (.f a')
  | gArg {a a' : BTerm} : Step2 P Q a a' → Step2 P Q (.g a) (.g a')

abbrev Step2Star (P Q : MagmaTerm) : BTerm → BTerm → Prop := ReflTransGen (Step2 P Q)

theorem step2Star_mL {P Q : MagmaTerm} {a a' b : BTerm} (h : Step2Star P Q a a') :
    Step2Star P Q (.m a b) (.m a' b) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (Step2.mL hs)

theorem step2Star_mR {P Q : MagmaTerm} {a b b' : BTerm} (h : Step2Star P Q b b') :
    Step2Star P Q (.m a b) (.m a b') := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (Step2.mR hs)

theorem step2Star_fArg {P Q : MagmaTerm} {a a' : BTerm} (h : Step2Star P Q a a') :
    Step2Star P Q (.f a) (.f a') := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (Step2.fArg hs)

theorem step2Star_gArg {P Q : MagmaTerm} {a a' : BTerm} (h : Step2Star P Q a a') :
    Step2Star P Q (.g a) (.g a') := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (Step2.gArg hs)

theorem step2Star_subst {P Q : MagmaTerm} {σ σ' : ℕ → BTerm}
    (h : ∀ i, Step2Star P Q (σ i) (σ' i)) :
    ∀ t : BTerm, Step2Star P Q (t.subst σ) (t.subst σ')
  | .var i => h i
  | .m a b =>
      (step2Star_mL (step2Star_subst h a)).trans (step2Star_mR (step2Star_subst h b))
  | .f a => step2Star_fArg (step2Star_subst h a)
  | .g a => step2Star_gArg (step2Star_subst h a)

/-! ## 2. Termination -/

theorem strictSubterm_H_size_lt {u v : MagmaTerm} (h : StrictSubterm u v) (σ : ℕ → BTerm) :
    btSize ((H u).subst σ) < btSize ((H v).subst σ) := by
  induction h with
  | left a b heq =>
      subst heq
      have := btSize_pos ((H b).subst σ)
      simp only [H, BTerm.subst, btSize]; omega
  | right a b heq =>
      subst heq
      have := btSize_pos ((H a).subst σ)
      simp only [H, BTerm.subst, btSize]; omega
  | inLeft _ ih => simp only [H, BTerm.subst, btSize]; omega
  | inRight _ ih => simp only [H, BTerm.subst, btSize]; omega

theorem step2_btSize_lt {P Q : MagmaTerm} (hsub : StrictSubterm Q P) {a b : BTerm}
    (h : Step2 P Q a b) : btSize b < btSize a := by
  induction h with
  | root hr =>
      cases hr with
      | inv t => simp [btSize]; omega
      | main σ => exact strictSubterm_H_size_lt hsub σ
  | mL _ ih => simp [btSize]; omega
  | mR _ ih => simp [btSize]; omega
  | fArg _ ih => simp [btSize]; omega
  | gArg _ ih => simp [btSize]; omega

/-- The two rules terminate on all terms if `StrictSubterm Q P`. -/
theorem twoRule_terminating {P Q : MagmaTerm} (hsub : StrictSubterm Q P) :
    WellFounded (fun b a => Step2 P Q a b) :=
  Subrelation.wf (fun h => step2_btSize_lt hsub h) (InvImage.wf btSize Nat.lt_wfRel.wf)

/-! ## 3. Overlaps and confluence -/

/-- Exact binary-tree skeleton equality (ignoring variable indices). -/
inductive SameShape : MagmaTerm → MagmaTerm → Prop
  | var (i j : ℕ) : SameShape (.var i) (.var j)
  | ap {a1 a2 b1 b2 : MagmaTerm} : SameShape a1 b1 → SameShape a2 b2 → SameShape (.ap a1 a2) (.ap b1 b2)

theorem sameShape_termSize_eq {u v : MagmaTerm} (h : SameShape u v) : termSize u = termSize v := by
  induction h with
  | var _ _ => rfl
  | ap _ _ ih1 ih2 => simp [termSize, ih1, ih2]

/-- If `(H u).subst σ₁ = (H v).subst σ₂` for two substitutions, then `u` and `v` have the same
shape: the symbol `f` at a leaf of one does not match the symbol `m` at an inner node of the other.
-/
theorem H_sameShape_of_eq : ∀ {u v : MagmaTerm} {σ₁ σ₂ : ℕ → BTerm},
    (H u).subst σ₁ = (H v).subst σ₂ → SameShape u v
  | .var i, .var j, _, _, _ => .var i j
  | .var _, .ap _ _, _, _, h => by simp [H, BTerm.subst] at h
  | .ap _ _, .var _, _, _, h => by simp [H, BTerm.subst] at h
  | .ap u1 u2, .ap v1 v2, _, _, h => by
      simp only [H, BTerm.subst, BTerm.m.injEq] at h
      exact .ap (H_sameShape_of_eq h.1) (H_sameShape_of_eq h.2)

/-- `H(P)` does not unify with a proper subterm of itself other than a variable. -/
theorem H_no_proper_self_overlap {u P : MagmaTerm} (hsub : StrictSubterm u P) (σ₁ σ₂ : ℕ → BTerm) :
    (H u).subst σ₁ ≠ (H P).subst σ₂ := fun heq => by
  have hsh := sameShape_termSize_eq (H_sameShape_of_eq heq)
  have hlt := strictSubterm_termSize_lt hsub
  omega

/-- Root uniqueness even with repeated variables: if `(H P).subst σ₁ = (H P).subst σ₂`, then
`σ₁` and `σ₂` agree on every variable occurring in `P`. -/
theorem H_subst_agree_on_occurs : ∀ {u : MagmaTerm} {σ₁ σ₂ : ℕ → BTerm},
    (H u).subst σ₁ = (H u).subst σ₂ → ∀ i, u.occurs i = true → σ₁ i = σ₂ i
  | .var n, σ₁, σ₂, h, i, hi => by
      simp only [MagmaTerm.occurs, beq_iff_eq] at hi; subst hi
      simp only [H, BTerm.subst, BTerm.f.injEq] at h
      exact h
  | .ap a b, σ₁, σ₂, h, i, hi => by
      simp only [H, BTerm.subst, BTerm.m.injEq] at h
      simp only [MagmaTerm.occurs, Bool.or_eq_true] at hi
      rcases hi with ha | hb
      · exact H_subst_agree_on_occurs h.1 i ha
      · exact H_subst_agree_on_occurs h.2 i hb

theorem subst_congr_occurs {u : MagmaTerm} {σ₁ σ₂ : ℕ → BTerm}
    (h : ∀ i, u.occurs i = true → σ₁ i = σ₂ i) : (H u).subst σ₁ = (H u).subst σ₂ := by
  induction u with
  | var n => simp only [H, BTerm.subst]; exact congrArg BTerm.f (h n (by simp [MagmaTerm.occurs]))
  | ap a b iha ihb =>
      simp only [H, BTerm.subst]
      rw [iha (fun i hi => h i (by simp [MagmaTerm.occurs, hi])),
          ihb (fun i hi => h i (by simp [MagmaTerm.occurs, hi]))]

theorem strictSubterm_occurs {u v : MagmaTerm} (h : StrictSubterm u v) (i : ℕ) (hu : u.occurs i = true) :
    v.occurs i = true := by
  induction h with
  | left a b heq => subst heq; simp [MagmaTerm.occurs, hu]
  | right a b heq => subst heq; simp [MagmaTerm.occurs, hu]
  | inLeft _ ih => simp [MagmaTerm.occurs, ih]
  | inRight _ ih => simp [MagmaTerm.occurs, ih]

theorem strictSubterm_is_ap {u P : MagmaTerm} (hsub : StrictSubterm u P) :
    ∃ P1 P2, P = .ap P1 P2 := by
  cases P with
  | var _ => cases hsub
  | ap a b => exact ⟨a, b, rfl⟩

/-- Inversion lemmas for `RootStep2` avoiding dependent-elimination clashes. -/
theorem rootStep2_var_false {P Q : MagmaTerm} (hsub : StrictSubterm Q P) (n : ℕ) (b : BTerm) :
    ¬ RootStep2 P Q (.var n) b := by
  intro h
  generalize ha : BTerm.var n = a at h
  cases h with
  | inv _ => cases ha
  | main _ =>
      obtain ⟨P1, P2, rfl⟩ := strictSubterm_is_ap hsub
      simp [H, BTerm.subst] at ha

theorem rootStep2_f_false {P Q : MagmaTerm} (hsub : StrictSubterm Q P) (x b : BTerm) :
    ¬ RootStep2 P Q (.f x) b := by
  intro h
  generalize ha : BTerm.f x = a at h
  cases h with
  | inv _ => cases ha
  | main _ =>
      obtain ⟨P1, P2, rfl⟩ := strictSubterm_is_ap hsub
      simp [H, BTerm.subst] at ha

theorem rootStep2_g_iff {P Q : MagmaTerm} (hsub : StrictSubterm Q P) (x b : BTerm) :
    RootStep2 P Q (.g x) b ↔ x = .f b := by
  constructor
  · intro h
    generalize ha : BTerm.g x = a at h
    cases h with
    | inv t => cases ha; rfl
    | main _ =>
        obtain ⟨P1, P2, rfl⟩ := strictSubterm_is_ap hsub
        simp [H, BTerm.subst] at ha
  · rintro rfl; exact .inv b

theorem rootStep2_m_iff {P Q : MagmaTerm} (x y b : BTerm) :
    RootStep2 P Q (.m x y) b ↔ ∃ σ, (H P).subst σ = .m x y ∧ b = (H Q).subst σ := by
  constructor
  · have aux : ∀ a, RootStep2 P Q a b → a = .m x y →
        ∃ σ, (H P).subst σ = .m x y ∧ b = (H Q).subst σ := by
      intro a h ha
      cases h with
      | inv _ => cases ha
      | main σ => exact ⟨σ, ha, rfl⟩
    intro h; exact aux (.m x y) h rfl
  · rintro ⟨σ, h1, rfl⟩
    rw [← h1]
    exact .main σ

theorem step2_var_false {P Q : MagmaTerm} (hsub : StrictSubterm Q P) (n : ℕ) (b : BTerm) :
    ¬ Step2 P Q (.var n) b := by
  intro h
  generalize ha : BTerm.var n = a at h
  cases h with
  | root hr => rw [← ha] at hr; exact rootStep2_var_false hsub n b hr
  | mL _ => cases ha
  | mR _ => cases ha
  | fArg _ => cases ha
  | gArg _ => cases ha

theorem step2_f_iff {P Q : MagmaTerm} (hsub : StrictSubterm Q P) (x b : BTerm) :
    Step2 P Q (.f x) b ↔ ∃ x', Step2 P Q x x' ∧ b = .f x' := by
  constructor
  · intro h
    generalize ha : BTerm.f x = a at h
    cases h with
    | root hr => rw [← ha] at hr; exact absurd hr (rootStep2_f_false hsub x b)
    | fArg h' => cases ha; exact ⟨_, h', rfl⟩
    | mL _ => cases ha
    | mR _ => cases ha
    | gArg _ => cases ha
  · rintro ⟨x', h', rfl⟩; exact .fArg h'

/-- Two root steps from the same term have the same result. -/
theorem rootStep2_unique {P Q : MagmaTerm} (hsub : StrictSubterm Q P) {a b c : BTerm}
    (h1 : RootStep2 P Q a b) (h2 : RootStep2 P Q a c) : b = c := by
  cases h1 with
  | inv =>
      have h := (rootStep2_g_iff hsub (.f b) c).mp h2
      exact BTerm.f.inj h
  | main σ1 =>
      obtain ⟨P1, P2, rfl⟩ := strictSubterm_is_ap hsub
      simp only [H, BTerm.subst] at h2
      obtain ⟨σ2, heq, rfl⟩ := (rootStep2_m_iff _ _ c).mp h2
      apply subst_congr_occurs
      intro i hi
      exact H_subst_agree_on_occurs (u := .ap P1 P2) heq.symm i (strictSubterm_occurs hsub i hi)

/-- No `.g`-headed term can ever equal `(H u).subst σ` (so `g(f(x))` never overlaps `H(u)`). -/
theorem H_subst_ne_g (u : MagmaTerm) (σ : ℕ → BTerm) (t : BTerm) : (H u).subst σ ≠ .g t := by
  cases u <;> simp [H, BTerm.subst]

/-- Let `u` be a proper subterm of `P`. Every step `Step2 P Q ((H u).subst σ) c` takes place inside
`σ i` for some variable `i`, and `c` rewrites to `(H u).subst (Function.update σ i t')`. Variables
may occur several times. -/
theorem step_in_proper_H_subst {P Q : MagmaTerm} (hsub : StrictSubterm Q P) :
    ∀ {u : MagmaTerm}, StrictSubterm u P → ∀ (σ : ℕ → BTerm) {c : BTerm},
      Step2 P Q ((H u).subst σ) c →
      ∃ i t', Step2 P Q (σ i) t' ∧ Step2Star P Q c ((H u).subst (Function.update σ i t'))
  | .var i, _, σ, c, hstep => by
      simp only [H, BTerm.subst] at hstep
      obtain ⟨t', hinner, rfl⟩ := (step2_f_iff hsub (σ i) c).mp hstep
      refine ⟨i, t', hinner, ?_⟩
      simp [H, BTerm.subst, Function.update]
      exact ReflTransGen.refl
  | .ap u1 u2, hu, σ, c, hstep => by
      have hu1 : StrictSubterm u1 P := strictSubterm_trans (.left u1 u2 rfl) hu
      have hu2 : StrictSubterm u2 P := strictSubterm_trans (.right u1 u2 rfl) hu
      simp only [H, BTerm.subst] at hstep
      generalize ha : BTerm.m ((H u1).subst σ) ((H u2).subst σ) = a at hstep
      cases hstep with
      | root hr =>
          rw [← ha] at hr
          obtain ⟨σ2, heq, _⟩ := (rootStep2_m_iff _ _ _).mp hr
          exact absurd heq.symm (H_no_proper_self_overlap hu σ σ2)
      | mL hL =>
          cases ha
          obtain ⟨i, t', hst, hred1⟩ := step_in_proper_H_subst hsub hu1 σ hL
          refine ⟨i, t', hst, ?_⟩
          have hupd : ∀ j, Step2Star P Q (σ j) (Function.update σ i t' j) := fun j => by
            by_cases hj : j = i
            · subst hj; simpa [Function.update] using ReflTransGen.single hst
            · rw [Function.update_of_ne hj]
          exact (step2Star_mL hred1).trans (step2Star_mR (step2Star_subst hupd (H u2)))
      | mR hR =>
          cases ha
          obtain ⟨i, t', hst, hred2⟩ := step_in_proper_H_subst hsub hu2 σ hR
          refine ⟨i, t', hst, ?_⟩
          have hupd : ∀ j, Step2Star P Q (σ j) (Function.update σ i t' j) := fun j => by
            by_cases hj : j = i
            · subst hj; simpa [Function.update] using ReflTransGen.single hst
            · rw [Function.update_of_ne hj]
          exact (step2Star_mR hred2).trans (step2Star_mL (step2Star_subst hupd (H u1)))
      | fArg _ => cases ha
      | gArg _ => cases ha

/-- `Step2 P Q` is locally confluent on all terms, also if variables occur several times. -/
theorem twoRule_locally_confluent {P Q : MagmaTerm} (hsub : StrictSubterm Q P) :
    ∀ a b c : BTerm, Step2 P Q a b → Step2 P Q a c →
      ∃ d, Step2Star P Q b d ∧ Step2Star P Q c d := by
  intro a
  induction a with
  | var n => intro _ _ h; exact absurd h (step2_var_false hsub n _)
  | f x ihx =>
      intro b c hb hc
      obtain ⟨b', hb', rfl⟩ := (step2_f_iff hsub x b).mp hb
      obtain ⟨c', hc', rfl⟩ := (step2_f_iff hsub x c).mp hc
      obtain ⟨d, h1, h2⟩ := ihx b' c' hb' hc'
      exact ⟨.f d, step2Star_fArg h1, step2Star_fArg h2⟩
  | g x ihx =>
      intro b c hb hc
      cases hb with
      | root hr1 =>
          have hx : x = .f b := (rootStep2_g_iff hsub x b).mp hr1
          cases hc with
          | root hr2 =>
              rw [rootStep2_unique hsub hr1 hr2]
              exact ⟨c, ReflTransGen.refl, ReflTransGen.refl⟩
          | gArg hc' =>
              subst hx
              obtain ⟨t', ht', rfl⟩ := (step2_f_iff hsub b _).mp hc'
              exact ⟨t', ReflTransGen.single ht', ReflTransGen.single (Step2.root (RootStep2.inv t'))⟩
      | gArg hb' =>
          cases hc with
          | root hr2 =>
              have hx : x = .f c := (rootStep2_g_iff hsub x c).mp hr2
              subst hx
              obtain ⟨t', ht', rfl⟩ := (step2_f_iff hsub c _).mp hb'
              exact ⟨t', ReflTransGen.single (Step2.root (RootStep2.inv t')), ReflTransGen.single ht'⟩
          | gArg hc' =>
              obtain ⟨d, h1, h2⟩ := ihx _ _ hb' hc'
              exact ⟨.g d, step2Star_gArg h1, step2Star_gArg h2⟩
  | m x y ihx ihy =>
      intro b c hb hc
      obtain ⟨P1, P2, hPeq⟩ := strictSubterm_is_ap hsub
      have hroot_mL : ∀ (σ : ℕ → BTerm) (x' : BTerm),
          (H P).subst σ = .m x y → Step2 P Q x x' →
          ∃ d, Step2Star P Q ((H Q).subst σ) d ∧ Step2Star P Q (.m x' y) d := by
        intro σ x' heq hx'
        have heq' : BTerm.m ((H P1).subst σ) ((H P2).subst σ) = .m x y := by
          simpa [hPeq, H, BTerm.subst] using heq
        obtain ⟨hx1, hy1⟩ := BTerm.m.inj heq'
        have hP1 : StrictSubterm P1 P := by rw [hPeq]; exact .left P1 P2 rfl
        rw [← hx1] at hx'
        obtain ⟨i, t', hst, hred1⟩ := step_in_proper_H_subst hsub hP1 σ hx'
        have hupd : ∀ j, Step2Star P Q (σ j) (Function.update σ i t' j) := fun j => by
          by_cases hj : j = i
          · subst hj; simpa [Function.update] using ReflTransGen.single hst
          · rw [Function.update_of_ne hj]
        refine ⟨(H Q).subst (Function.update σ i t'), step2Star_subst hupd (H Q), ?_⟩
        have h1 : Step2Star P Q (.m x' y)
            (.m ((H P1).subst (Function.update σ i t')) ((H P2).subst (Function.update σ i t'))) := by
          rw [← hy1]
          exact (step2Star_mL hred1).trans (step2Star_mR (step2Star_subst hupd (H P2)))
        have hroot : Step2 P Q
            (.m ((H P1).subst (Function.update σ i t')) ((H P2).subst (Function.update σ i t')))
            ((H Q).subst (Function.update σ i t')) := by
          have h := Step2.root (P := P) (Q := Q) (RootStep2.main (Function.update σ i t'))
          simpa [hPeq, H, BTerm.subst] using h
        exact h1.tail hroot
      have hroot_mR : ∀ (σ : ℕ → BTerm) (y' : BTerm),
          (H P).subst σ = .m x y → Step2 P Q y y' →
          ∃ d, Step2Star P Q ((H Q).subst σ) d ∧ Step2Star P Q (.m x y') d := by
        intro σ y' heq hy'
        have heq' : BTerm.m ((H P1).subst σ) ((H P2).subst σ) = .m x y := by
          simpa [hPeq, H, BTerm.subst] using heq
        obtain ⟨hx1, hy1⟩ := BTerm.m.inj heq'
        have hP2 : StrictSubterm P2 P := by rw [hPeq]; exact .right P1 P2 rfl
        rw [← hy1] at hy'
        obtain ⟨i, t', hst, hred2⟩ := step_in_proper_H_subst hsub hP2 σ hy'
        have hupd : ∀ j, Step2Star P Q (σ j) (Function.update σ i t' j) := fun j => by
          by_cases hj : j = i
          · subst hj; simpa [Function.update] using ReflTransGen.single hst
          · rw [Function.update_of_ne hj]
        refine ⟨(H Q).subst (Function.update σ i t'), step2Star_subst hupd (H Q), ?_⟩
        have h1 : Step2Star P Q (.m x y')
            (.m ((H P1).subst (Function.update σ i t')) ((H P2).subst (Function.update σ i t'))) := by
          rw [← hx1]
          exact (step2Star_mR hred2).trans (step2Star_mL (step2Star_subst hupd (H P1)))
        have hroot : Step2 P Q
            (.m ((H P1).subst (Function.update σ i t')) ((H P2).subst (Function.update σ i t')))
            ((H Q).subst (Function.update σ i t')) := by
          have h := Step2.root (P := P) (Q := Q) (RootStep2.main (Function.update σ i t'))
          simpa [hPeq, H, BTerm.subst] using h
        exact h1.tail hroot
      cases hb with
      | root hr1 =>
          cases hc with
          | root hr2 =>
              rw [rootStep2_unique hsub hr1 hr2]
              exact ⟨c, ReflTransGen.refl, ReflTransGen.refl⟩
          | mL hc' =>
              obtain ⟨σ, heq, rfl⟩ := (rootStep2_m_iff x y b).mp hr1
              exact hroot_mL σ _ heq hc'
          | mR hc' =>
              obtain ⟨σ, heq, rfl⟩ := (rootStep2_m_iff x y b).mp hr1
              exact hroot_mR σ _ heq hc'
      | mL hb' =>
          cases hc with
          | root hr2 =>
              obtain ⟨σ, heq, rfl⟩ := (rootStep2_m_iff x y c).mp hr2
              obtain ⟨d, h1, h2⟩ := hroot_mL σ _ heq hb'
              exact ⟨d, h2, h1⟩
          | mL hc' =>
              obtain ⟨d, h1, h2⟩ := ihx _ _ hb' hc'
              exact ⟨.m d y, step2Star_mL h1, step2Star_mL h2⟩
          | mR hc' =>
              rename_i x' y'
              exact ⟨.m x' y', ReflTransGen.single (Step2.mR hc'), ReflTransGen.single (Step2.mL hb')⟩
      | mR hb' =>
          cases hc with
          | root hr2 =>
              obtain ⟨σ, heq, rfl⟩ := (rootStep2_m_iff x y c).mp hr2
              obtain ⟨d, h1, h2⟩ := hroot_mR σ _ heq hb'
              exact ⟨d, h2, h1⟩
          | mL hc' =>
              rename_i y' x'
              exact ⟨.m x' y', ReflTransGen.single (Step2.mL hc'), ReflTransGen.single (Step2.mR hb')⟩
          | mR hc' =>
              obtain ⟨d, h1, h2⟩ := ihy _ _ hb' hc'
              exact ⟨.m x d, step2Star_mR h1, step2Star_mR h2⟩

/-- Self-contained Newman's Lemma: well-founded + locally confluent ⇒ confluent. -/
theorem newman {α : Type} {R : α → α → Prop}
    (hwf : WellFounded (fun b a => R a b))
    (hlc : ∀ a b c, R a b → R a c → ∃ d, ReflTransGen R b d ∧ ReflTransGen R c d) :
    ∀ a b c, ReflTransGen R a b → ReflTransGen R a c →
      ∃ d, ReflTransGen R b d ∧ ReflTransGen R c d := by
  intro a
  induction a using hwf.induction with
  | h a ih =>
      intro b c hab hac
      rcases ReflTransGen.cases_head hab with rfl | ⟨b1, ha1, h1b⟩
      · exact ⟨c, hac, ReflTransGen.refl⟩
      · rcases ReflTransGen.cases_head hac with rfl | ⟨c1, ha2, h2c⟩
        · exact ⟨b, ReflTransGen.refl, ReflTransGen.head ha1 h1b⟩
        · obtain ⟨u, hb1u, hc1u⟩ := hlc a b1 c1 ha1 ha2
          obtain ⟨v, hbv, huv⟩ := ih b1 ha1 b u h1b hb1u
          obtain ⟨w, hcw, hvw⟩ := ih c1 ha2 c v h2c (hc1u.trans huv)
          exact ⟨w, hbv.trans hvw, hcw⟩

/-- The two rules are confluent on all terms if `StrictSubterm Q P`. -/
theorem twoRule_confluent {P Q : MagmaTerm} (hsub : StrictSubterm Q P) :
    ∀ a b c : BTerm, Step2Star P Q a b → Step2Star P Q a c →
      ∃ d, Step2Star P Q b d ∧ Step2Star P Q c d :=
  newman (twoRule_terminating hsub) (twoRule_locally_confluent hsub)

/-- A term `emb t` contains neither `f` nor `g`, so it is in normal form. -/
def noFG : BTerm → Prop
  | .var _ => True
  | .m a b => noFG a ∧ noFG b
  | .f _ => False
  | .g _ => False

theorem noFG_emb : ∀ t : MagmaTerm, noFG (emb t)
  | .var _ => trivial
  | .ap a b => ⟨noFG_emb a, noFG_emb b⟩

theorem not_noFG_H_subst : ∀ (u : MagmaTerm) (σ : ℕ → BTerm), ¬ noFG ((H u).subst σ)
  | .var _, _ => fun h => h
  | .ap a _, σ => fun ⟨ha, _⟩ => not_noFG_H_subst a σ ha

theorem emb_isNF (P Q t : MagmaTerm) : ∀ t', ¬ Step2 P Q (emb t) t' := by
  have key : ∀ a b : BTerm, noFG a → ¬ Step2 P Q a b := by
    intro a b hno hs
    induction hs with
    | root hr =>
        cases hr with
        | inv _ => exact hno
        | main σ => exact not_noFG_H_subst P σ hno
    | mL _ ih => exact ih hno.1
    | mR _ ih => exact ih hno.2
    | fArg _ _ => exact hno
    | gArg _ _ => exact hno
  intro t' hs
  exact key (emb t) t' (noFG_emb t) hs

/-! ## 4. Finite separation, with the size of the model -/

def BTerm.eval {M : Type} (m : M → M → M) (f g : M → M) (ρ : ℕ → M) : BTerm → M
  | .var n => ρ n
  | .m a b => m (a.eval m f g ρ) (b.eval m f g ρ)
  | .f a => f (a.eval m f g ρ)
  | .g a => g (a.eval m f g ρ)

theorem eval_emb {M : Type} (m : M → M → M) (f g : M → M) (ρ : ℕ → M) :
    ∀ t : MagmaTerm, (emb t).eval m f g ρ = t.eval m ρ
  | .var _ => rfl
  | .ap a b => by simp [emb, BTerm.eval, MagmaTerm.eval, eval_emb m f g ρ a, eval_emb m f g ρ b]

theorem eval_H {M : Type} (m : M → M → M) (f g : M → M) (ρ : ℕ → M) :
    ∀ t : MagmaTerm, (H t).eval m f g ρ = t.eval m (fun i => f (ρ i))
  | .var _ => rfl
  | .ap a b => by simp [H, BTerm.eval, MagmaTerm.eval, eval_H m f g ρ a, eval_H m f g ρ b]

/-- A `{m/2, f/1, g/1}`-algebra models the two-rule system `{ g(f(x)) = x, H(P) = H(Q) }`. -/
def Models2 {M : Type} (m : M → M → M) (f g : M → M) (P Q : MagmaTerm) : Prop :=
  (∀ x : M, g (f x) = x) ∧ ∀ ρ : ℕ → M, (H P).eval m f g ρ = (H Q).eval m f g ρ

/-- Finite separability under the two-rule system `{ g(f(x)) = x, H(P) = H(Q) }`. -/
def FinSep2 (P Q : MagmaTerm) (s t : BTerm) : Prop :=
  ∃ (M : Type) (_ : Finite M) (m : M → M → M) (f g : M → M),
    Models2 m f g P Q ∧ ∃ ρ : ℕ → M, s.eval m f g ρ ≠ t.eval m f g ρ

/-- Size-indexed finite separability on `Fin (n + 1)` under the two-rule system. -/
def FinSep2Within (P Q : MagmaTerm) (s t : BTerm) (n : ℕ) : Prop :=
  ∃ (m : Fin (n + 1) → Fin (n + 1) → Fin (n + 1)) (f g : Fin (n + 1) → Fin (n + 1)),
    Models2 m f g P Q ∧ ∃ ρ : ℕ → Fin (n + 1), s.eval m f g ρ ≠ t.eval m f g ρ

/-- In a finite model of `{ g(f(x)) = x, H(P) = H(Q) }` the map `f` is onto, so the operation `m`
satisfies `P = Q`. -/
theorem finite_reduct_models {M : Type} [Finite M] {m : M → M → M} {f g : M → M} {P Q : MagmaTerm}
    (h : Models2 m f g P Q) : MModels m [(P, Q)] := by
  intro r hr δ
  simp only [List.mem_singleton] at hr
  subst hr
  have hfinj : Function.Injective f := fun a b hab => by rw [← h.1 a, ← h.1 b, hab]
  have hfsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hfinj
  choose ρ hρ using fun i => hfsurj (δ i)
  have hδ : δ = fun i => f (ρ i) := funext fun i => (hρ i).symm
  rw [hδ, ← eval_H m f g ρ P, ← eval_H m f g ρ Q]
  exact h.2 ρ

/-- Every model of `P = Q` becomes a model of the two rules on the same carrier with `f = g = id`.
-/
theorem expand_models2 {M : Type} {m : M → M → M} {P Q : MagmaTerm}
    (h : MModels m [(P, Q)]) : Models2 m id id P Q :=
  ⟨fun _ => rfl, fun ρ => by
    rw [eval_H, eval_H]
    exact h (P, Q) (List.mem_singleton.mpr rfl) ρ⟩

/-- For terms `s` and `t` without `f` and `g`: `FinSep2 P Q (emb s) (emb t) ↔ FinSepM [(P, Q)] s t`,
with models of the same size in both directions. -/
theorem twoRule_finSepWithin_iff (P Q s t : MagmaTerm) (n : ℕ) :
    FinSep2Within P Q (emb s) (emb t) n ↔ FinSepWithin [(P, Q)] s t n := by
  constructor
  · rintro ⟨m, f, g, hM, ρ, hne⟩
    rw [eval_emb, eval_emb] at hne
    exact ⟨m, finite_reduct_models hM, ρ, hne⟩
  · rintro ⟨m, hM, ρ, hne⟩
    refine ⟨m, id, id, expand_models2 hM, ρ, ?_⟩
    rwa [eval_emb, eval_emb]

theorem twoRule_finSep_iff (P Q s t : MagmaTerm) :
    FinSep2 P Q (emb s) (emb t) ↔ FinSepM [(P, Q)] s t := by
  constructor
  · rintro ⟨M, hF, m, f, g, hM, ρ, hne⟩
    rw [eval_emb, eval_emb] at hne
    exact ⟨M, hF, m, finite_reduct_models hM, ρ, hne⟩
  · rintro ⟨M, hF, m, hM, ρ, hne⟩
    refine ⟨M, hF, m, id, id, expand_models2 hM, ρ, ?_⟩
    rwa [eval_emb, eval_emb]

/-! ## 5. The case of `undecidableLaw` -/

/-- Free normal-form / term-quotient algebra of the two-rule system `{ g(f(x)) → x, H(P) → H(Q) }`. -/
def NFAlg (P Q : MagmaTerm) : Type := Quot (Step2 P Q)

def nfM (P Q : MagmaTerm) : NFAlg P Q → NFAlg P Q → NFAlg P Q :=
  Quot.lift₂ (fun a b => Quot.mk _ (.m a b))
    (fun _ _ _ h => Quot.sound (Step2.mR h))
    (fun _ _ _ h => Quot.sound (Step2.mL h))

def nfF (P Q : MagmaTerm) : NFAlg P Q → NFAlg P Q :=
  Quot.lift (fun a => Quot.mk _ (.f a)) (fun _ _ h => Quot.sound (Step2.fArg h))

def nfG (P Q : MagmaTerm) : NFAlg P Q → NFAlg P Q :=
  Quot.lift (fun a => Quot.mk _ (.g a)) (fun _ _ h => Quot.sound (Step2.gArg h))

theorem eval_nfAlg (P Q : MagmaTerm) (σ : ℕ → BTerm) :
    ∀ t : BTerm, t.eval (nfM P Q) (nfF P Q) (nfG P Q) (fun i => Quot.mk _ (σ i)) =
      Quot.mk _ (t.subst σ)
  | .var _ => rfl
  | .m a b => by simp [BTerm.eval, BTerm.subst, eval_nfAlg P Q σ a, eval_nfAlg P Q σ b]; rfl
  | .f a => by simp [BTerm.eval, BTerm.subst, eval_nfAlg P Q σ a]; rfl
  | .g a => by simp [BTerm.eval, BTerm.subst, eval_nfAlg P Q σ a]; rfl

theorem nfAlg_models2 (P Q : MagmaTerm) : Models2 (nfM P Q) (nfF P Q) (nfG P Q) P Q := by
  constructor
  · intro x
    obtain ⟨t, rfl⟩ := Quot.exists_rep x
    exact Quot.sound (Step2.root (RootStep2.inv t))
  · intro ρ
    choose σ hσ using fun i => Quot.exists_rep (ρ i)
    have hρ : ρ = fun i => Quot.mk _ (σ i) := funext fun i => (hσ i).symm
    rw [hρ, eval_nfAlg, eval_nfAlg]
    exact Quot.sound (Step2.root (RootStep2.main σ))

/-- Different normal forms are different elements of the algebra `NFAlg P Q` of normal forms. -/
theorem nfAlg_separates_distinct_emb {P Q : MagmaTerm} (hsub : StrictSubterm Q P)
    {s t : MagmaTerm} (hne : s ≠ t) :
    (emb s).eval (nfM P Q) (nfF P Q) (nfG P Q) (fun i => Quot.mk _ (.var i)) ≠
    (emb t).eval (nfM P Q) (nfF P Q) (nfG P Q) (fun i => Quot.mk _ (.var i)) := by
  have hsub_id : ∀ u : BTerm, u.subst BTerm.var = u := by
    intro u; induction u with
    | var _ => rfl
    | m a b iha ihb => simp [BTerm.subst, iha, ihb]
    | f a ih => simp [BTerm.subst, ih]
    | g a ih => simp [BTerm.subst, ih]
  rw [eval_nfAlg, eval_nfAlg, hsub_id, hsub_id]
  intro heq
  have heqv := Quot.eqvGen_exact heq
  have hconf := twoRule_confluent hsub
  have hcr : ∀ x y : BTerm, EqvGen (Step2 P Q) x y →
      ∃ d, Step2Star P Q x d ∧ Step2Star P Q y d := by
    intro x y h
    induction h with
    | rel _ _ hs => exact ⟨_, ReflTransGen.single hs, ReflTransGen.refl⟩
    | refl => exact ⟨_, ReflTransGen.refl, ReflTransGen.refl⟩
    | symm _ _ _ ih => obtain ⟨d, h1, h2⟩ := ih; exact ⟨d, h2, h1⟩
    | trans _ _ _ _ _ ih1 ih2 =>
        obtain ⟨u1, h1x, h1m⟩ := ih1
        obtain ⟨u2, h2m, h2z⟩ := ih2
        obtain ⟨d, hd1, hd2⟩ := hconf _ u1 u2 h1m h2m
        exact ⟨d, h1x.trans hd1, h2z.trans hd2⟩
  obtain ⟨d, hd1, hd2⟩ := hcr (emb s) (emb t) heqv
  have h1 : emb s = d := by
    cases hd1 using ReflTransGen.head_induction_on with
    | refl => rfl
    | head hs _ _ => exact absurd hs (emb_isNF P Q s _)
  have h2 : emb t = d := by
    cases hd2 using ReflTransGen.head_induction_on with
    | refl => rfl
    | head hs _ _ => exact absurd hs (emb_isNF P Q t _)
  exact hne (emb_injective (h1.trans h2.symm))

/-- The system `{ g(f(x)) → x, H(lawLargeSide) → H(lawSmallSide) }`:
1. is terminating and confluent on all terms;
2. for every `e`, `emb (lawInputTerm e)` and `emb lawAcceptTerm` are different normal forms in one
   variable, separated by the algebra of normal forms;
3. finite separation of these pairs is recursively enumerable and not computable, its complement is
   not recursively enumerable, and no computable function bounds the size of a least separating
   model;
4. it is not conservative over the law: the two sides of `rIdem` are equal under the law, but are
   different normal forms. -/
theorem twoRule_undecidableLaw_undecidable :
    WellFounded (fun b a => Step2 lawLargeSide lawSmallSide a b) ∧
    (∀ a b c, Step2Star lawLargeSide lawSmallSide a b → Step2Star lawLargeSide lawSmallSide a c →
      ∃ d, Step2Star lawLargeSide lawSmallSide b d ∧ Step2Star lawLargeSide lawSmallSide c d) ∧
    (∀ e, (∀ u, ¬ Step2 lawLargeSide lawSmallSide (emb (lawInputTerm e)) u) ∧
          (∀ u, ¬ Step2 lawLargeSide lawSmallSide (emb lawAcceptTerm) u) ∧
          emb (lawInputTerm e) ≠ emb lawAcceptTerm) ∧
    ¬ ComputablePred (fun e => FinSep2 lawLargeSide lawSmallSide (emb (lawInputTerm e)) (emb lawAcceptTerm)) ∧
    REPred (fun e => FinSep2 lawLargeSide lawSmallSide (emb (lawInputTerm e)) (emb lawAcceptTerm)) ∧
    ¬ REPred (fun e => ¬ FinSep2 lawLargeSide lawSmallSide (emb (lawInputTerm e)) (emb lawAcceptTerm)) ∧
    ¬ (∃ b : ℕ → ℕ, Computable b ∧
        ∀ e, FinSep2 lawLargeSide lawSmallSide (emb (lawInputTerm e)) (emb lawAcceptTerm) →
             FinSep2Within lawLargeSide lawSmallSide (emb (lawInputTerm e)) (emb lawAcceptTerm) (b e)) ∧
    ((emb (andT (rT (.var 0)) (rT (.var 0)))).eval (nfM lawLargeSide lawSmallSide) (nfF lawLargeSide lawSmallSide)
        (nfG lawLargeSide lawSmallSide) (fun i => Quot.mk _ (.var i)) ≠
     (emb (rT (.var 0))).eval (nfM lawLargeSide lawSmallSide) (nfF lawLargeSide lawSmallSide)
        (nfG lawLargeSide lawSmallSide) (fun i => Quot.mk _ (.var i))) := by
  have hiff_pt : ∀ e, FinSep2 lawLargeSide lawSmallSide (emb (lawInputTerm e)) (emb lawAcceptTerm) ↔
      FinSepM [undecidableLaw] (lawInputTerm e) lawAcceptTerm := fun e => by
    rw [twoRule_finSep_iff]
    constructor
    · rintro ⟨M, hF, op, hM, γ, hne⟩; exact ⟨M, hF, op, (models_oriented_iff op).mp hM, γ, hne⟩
    · rintro ⟨M, hF, op, hM, γ, hne⟩; exact ⟨M, hF, op, (models_oriented_iff op).mpr hM, γ, hne⟩
  have hiff_within : ∀ e n, FinSep2Within lawLargeSide lawSmallSide (emb (lawInputTerm e)) (emb lawAcceptTerm) n ↔
      FinSepWithin [undecidableLaw] (lawInputTerm e) lawAcceptTerm n := fun e n => by
    rw [twoRule_finSepWithin_iff]
    constructor
    · rintro ⟨op, hM, γ, hne⟩; exact ⟨op, (models_oriented_iff op).mp hM, γ, hne⟩
    · rintro ⟨op, hM, γ, hne⟩; exact ⟨op, (models_oriented_iff op).mpr hM, γ, hne⟩
  have hne_q : ∀ e, lawInputTerm e ≠ lawAcceptTerm := fun e h =>
    undecidableLaw_always_separated e (h ▸ Derives.refl _)
  have heff := undecidableLaw_effective
  refine ⟨twoRule_terminating strictSubterm_Q_P, twoRule_confluent strictSubterm_Q_P,
    fun e => ⟨emb_isNF lawLargeSide lawSmallSide _, emb_isNF lawLargeSide lawSmallSide _, fun h => hne_q e (emb_injective h)⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hiff_pt] using undecidableLaw_finSep_not_computable
  · simpa only [hiff_pt] using heff.1
  · simpa only [hiff_pt] using heff.2.1
  · rintro ⟨b, hb, hbd⟩
    apply heff.2.2.2
    refine ⟨b, hb, fun e he => (hiff_within e (b e)).mp (hbd e ((hiff_pt e).mpr he))⟩
  · exact nfAlg_separates_distinct_emb strictSubterm_Q_P undecidableLaw_oriented_not_confluent.2.2.1

/-! ## 6. Without the rule `g(f(x)) → x` -/

/-- Finite separation with `H(P) = H(Q)` alone. -/
def FinSepNoInv (P Q : MagmaTerm) (s t : BTerm) : Prop :=
  ∃ (M : Type) (_ : Finite M) (m : M → M → M) (f g : M → M),
    (∀ ρ : ℕ → M, (H P).eval m f g ρ = (H Q).eval m f g ρ) ∧
    ∃ ρ : ℕ → M, s.eval m f g ρ ≠ t.eval m f g ρ

/-- Without `g(f(x)) → x`, a finite model separates `emb s` from `emb t` exactly if `s ≠ t`, for all
`P` and `Q`. -/
theorem without_inverse_finSep_iff_ne (P Q s t : MagmaTerm) :
    FinSepNoInv P Q (emb s) (emb t) ↔ s ≠ t := by
  constructor
  · rintro ⟨_, _, m, f, g, _, ρ, hne⟩ rfl
    exact hne rfl
  · intro hne
    -- The empty theory is balanced, so `s ≠ t` gives `FinSepM [] s t`.
    have hnder : ¬ Derives [] s t := by
      intro hd
      have hsame : ∀ a b : MagmaTerm, Derives [] a b → a = b := by
        intro a b h; induction h with
        | ax hr _ => exact absurd hr List.not_mem_nil
        | refl => rfl
        | symm _ ih => exact ih.symm
        | trans _ _ ih1 ih2 => exact ih1.trans ih2
        | cong _ _ ih1 ih2 => rw [ih1, ih2]
      exact hne (hsame s t hd)
    have hbal : Balanced ([] : List (MagmaTerm × MagmaTerm)) := fun _ hr => absurd hr List.not_mem_nil
    obtain ⟨M, hF, op, _, γ, hsep⟩ := (balanced_finSep_iff hbal s t).mpr hnder
    -- Adjoin an idempotent element `none` and interpret `f` as the constant `none`.
    let op' : Option M → Option M → Option M := fun a b =>
      match a, b with
      | some x, some y => some (op x y)
      | _, _ => none
    let f' : Option M → Option M := fun _ => none
    let g' : Option M → Option M := fun x => x
    have hEvalNone : ∀ u : MagmaTerm, u.eval op' (fun _ => none) = none := by
      intro u; induction u with
      | var _ => rfl
      | ap a b iha ihb => simp [MagmaTerm.eval, iha, ihb, op']
    have hEvalSome : ∀ u : MagmaTerm, u.eval op' (fun i => some (γ i)) = some (u.eval op γ) := by
      intro u; induction u with
      | var _ => rfl
      | ap a b iha ihb => simp [MagmaTerm.eval, iha, ihb, op']
    have hFinOpt : Finite (Option M) := inferInstance
    refine ⟨Option M, hFinOpt, op', f', g', ?_, fun i => some (γ i), ?_⟩
    · intro ρ
      rw [eval_H, eval_H]
      exact (hEvalNone P).trans (hEvalNone Q).symm
    · rw [eval_emb, eval_emb, hEvalSome s, hEvalSome t]
      intro h; exact hsep (Option.some.inj h)

/-! ## 7. A small example

The rule `(x ⋆ y) ⋆ z → x`, and the pair `g(f(x)) → x`, `(f(x) ⋆ f(y)) ⋆ f(z) → f(x)`. -/

def exampleLeft : MagmaTerm := .ap (.ap (.var 0) (.var 1)) (.var 2)
def exampleRight : MagmaTerm := .var 0

theorem example_strictSubterm : StrictSubterm exampleRight exampleLeft := .inLeft (.left _ _ rfl)

/-- For the rule alone, `((a ⋆ b) ⋆ c) ⋆ d` rewrites to the two normal forms `a ⋆ b` and `a ⋆ d`. -/
theorem example_peak_not_joinable :
    let a := MagmaTerm.var 0; let b := MagmaTerm.var 1; let c := MagmaTerm.var 2; let d := MagmaTerm.var 3
    let peak := MagmaTerm.ap (MagmaTerm.ap (MagmaTerm.ap a b) c) d
    MRew [(exampleLeft, exampleRight)] peak (.ap a b) ∧
    MRew [(exampleLeft, exampleRight)] peak (.ap a d) ∧
    IsNF [(exampleLeft, exampleRight)] (.ap a b) ∧
    IsNF [(exampleLeft, exampleRight)] (.ap a d) ∧
    MagmaTerm.ap a b ≠ MagmaTerm.ap a d := by
  intro a b c d peak
  have h1 : MRew [(exampleLeft, exampleRight)] peak (.ap a b) := by
    have h := MRew.root (R := [(exampleLeft, exampleRight)]) (List.mem_singleton.mpr rfl)
      (fun i => match i with | 0 => .ap a b | 1 => c | _ => d)
    simpa [exampleLeft, exampleRight, MagmaTerm.subst, peak] using h
  have h2 : MRew [(exampleLeft, exampleRight)] peak (.ap a d) := by
    have h := MRew.root (R := [(exampleLeft, exampleRight)]) (List.mem_singleton.mpr rfl)
      (fun i => match i with | 0 => a | 1 => b | _ => c)
    exact MRew.apL (by simpa [exampleLeft, exampleRight, MagmaTerm.subst] using h)
  have hnf_ab : ∀ x y : ℕ, IsNF [(exampleLeft, exampleRight)] (.ap (.var x) (.var y)) := by
    intro x y t' hs
    generalize hw : MagmaTerm.ap (.var x) (.var y) = w at hs
    cases hs with
    | root hr σ =>
        simp only [List.mem_singleton] at hr; cases hr
        simp [exampleLeft, MagmaTerm.subst] at hw
    | apL h =>
        cases hw
        generalize hw1 : MagmaTerm.var x = w1 at h
        cases h with
        | root hr _ => simp only [List.mem_singleton] at hr; cases hr; simp [exampleLeft, MagmaTerm.subst] at hw1
        | apL _ => cases hw1
        | apR _ => cases hw1
    | apR h =>
        cases hw
        generalize hw2 : MagmaTerm.var y = w2 at h
        cases h with
        | root hr _ => simp only [List.mem_singleton] at hr; cases hr; simp [exampleLeft, MagmaTerm.subst] at hw2
        | apL _ => cases hw2
        | apR _ => cases hw2
  refine ⟨h1, h2, hnf_ab 0 1, hnf_ab 0 3, by decide⟩

/-- Every finite model of the pair satisfies `a ⋆ b = a ⋆ d`. -/
theorem example_finite_identifies :
    ¬ FinSep2 exampleLeft exampleRight (emb (.ap (.var 0) (.var 1))) (emb (.ap (.var 0) (.var 3))) := by
  rw [twoRule_finSep_iff]
  rintro ⟨M, _, op, hM, γ, hne⟩
  have hlaw : ∀ x y z : M, op (op x y) z = x := fun x y z =>
    hM (exampleLeft, exampleRight) (List.mem_singleton.mpr rfl) (fun i => match i with | 0 => x | 1 => y | _ => z)
  simp only [MagmaTerm.eval] at hne
  apply hne
  calc op (γ 0) (γ 1) = op (op (op (γ 0) (γ 1)) (γ 2)) (γ 3) := (hlaw _ _ _).symm
    _ = op (γ 0) (γ 3) := by rw [hlaw (γ 0) (γ 1) (γ 2)]

/-- An infinite model of the pair in which `a ⋆ b ≠ a ⋆ d`: on `ℕ` take `f(n) = 2n`, `g(n) = n /
2`, and let `x ⋆ y` be `x` if both are even and `y` otherwise, at `a = 0, b = 1, d = 3`. -/
def exampleNatMul (x y : ℕ) : ℕ := if x % 2 = 0 ∧ y % 2 = 0 then x else y
def exampleNatF (n : ℕ) : ℕ := 2 * n
def exampleNatG (n : ℕ) : ℕ := n / 2

theorem example_infinite_model :
    Models2 exampleNatMul exampleNatF exampleNatG exampleLeft exampleRight ∧
    (emb (.ap (.var 0) (.var 1))).eval exampleNatMul exampleNatF exampleNatG
      (fun i => match i with | 0 => 0 | 1 => 1 | _ => 3) ≠
    (emb (.ap (.var 0) (.var 3))).eval exampleNatMul exampleNatF exampleNatG
      (fun i => match i with | 0 => 0 | 1 => 1 | _ => 3) := by
  refine ⟨⟨fun x => by simp [exampleNatF, exampleNatG], fun ρ => ?_⟩, ?_⟩
  · simp [exampleLeft, exampleRight, H, BTerm.eval, exampleNatMul, exampleNatF]
  · decide

/-- Without `g(f(x)) = x` a finite model separates the two terms: on `Fin 2` take the constant
`0` for `f` and the second projection for `⋆`. -/
theorem example_without_inverse :
    FinSepNoInv exampleLeft exampleRight (emb (.ap (.var 0) (.var 1))) (emb (.ap (.var 0) (.var 3))) :=
  (without_inverse_finSep_iff_ne exampleLeft exampleRight _ _).mpr (by decide)

/-- A model with two elements separates different variables, and no model separates a variable from
itself. -/
theorem example_variables :
    FinSep2 exampleLeft exampleRight (emb (.var 0)) (emb (.var 1)) ∧
    ¬ FinSep2 exampleLeft exampleRight (emb (.var 0)) (emb (.var 0)) := by
  refine ⟨?_, fun ⟨_, _, _, _, _, _, _, hne⟩ => hne rfl⟩
  rw [twoRule_finSep_iff]
  refine ⟨Bool, inferInstance, (fun x _ => x), ?_, (fun i => i == 0), by decide⟩
  intro r hr γ; simp only [List.mem_singleton] at hr; subst hr; rfl

/-! ## 8. Computing normal forms, finite quotients, and terms with new constants -/

/-- Partial substitution environment as an association list for computable matching against `H u`. -/
def envLookup : List (ℕ × BTerm) → ℕ → Option BTerm
  | [], _ => none
  | (k, v) :: rest, i => if k = i then some v else envLookup rest i

def envExtend (env : List (ℕ × BTerm)) (i : ℕ) (v : BTerm) : Option (List (ℕ × BTerm)) :=
  match envLookup env i with
  | none => some ((i, v) :: env)
  | some v' => if v = v' then some env else none

def envToFun (env : List (ℕ × BTerm)) (i : ℕ) : BTerm :=
  (envLookup env i).getD (.var i)

/-- Matches the pattern `H u` against a term, computing the substitution. -/
def matchH : MagmaTerm → BTerm → List (ℕ × BTerm) → Option (List (ℕ × BTerm))
  | .var i, .f t, env => envExtend env i t
  | .ap a b, .m x y, env =>
      match matchH a x env with
      | none => none
      | some env1 => matchH b y env1
  | _, _, _ => none

theorem envLookup_extend_preserve {env : List (ℕ × BTerm)} {i : ℕ} {v : BTerm} {env' : List (ℕ × BTerm)}
    (h : envExtend env i v = some env') :
    (∀ k w, envLookup env k = some w → envLookup env' k = some w) ∧
    envLookup env' i = some v := by
  unfold envExtend at h
  cases hlu : envLookup env i with
  | none =>
      rw [hlu] at h
      cases h
      refine ⟨fun k w hk => ?_, by simp [envLookup]⟩
      by_cases hki : i = k
      · subst hki; rw [hlu] at hk; cases hk
      · simp [envLookup, hki, hk]
  | some v' =>
      simp only [hlu] at h
      split_ifs at h with heq
      · cases h; subst heq; exact ⟨fun _ _ hk => hk, hlu⟩

theorem matchH_sound : ∀ {u : MagmaTerm} {t : BTerm} {env env' : List (ℕ × BTerm)},
    matchH u t env = some env' →
    (∀ k w, envLookup env k = some w → envLookup env' k = some w) ∧
    (∀ σ : ℕ → BTerm, (∀ k w, envLookup env' k = some w → σ k = w) → (H u).subst σ = t)
  | .var i, .f x, env, env', h => by
      simp only [matchH] at h
      obtain ⟨hpres, hi⟩ := envLookup_extend_preserve h
      exact ⟨hpres, fun σ hσ => by simp [H, BTerm.subst, hσ i x hi]⟩
  | .var _, .var _, _, _, h => by simp [matchH] at h
  | .var _, .m _ _, _, _, h => by simp [matchH] at h
  | .var _, .g _, _, _, h => by simp [matchH] at h
  | .ap a b, .m x y, env, env', h => by
      simp only [matchH] at h
      cases h1 : matchH a x env with
      | none => rw [h1] at h; cases h
      | some env1 =>
          rw [h1] at h
          obtain ⟨hp1, ha⟩ := matchH_sound h1
          obtain ⟨hp2, hb⟩ := matchH_sound h
          refine ⟨fun k w hk => hp2 k w (hp1 k w hk), fun σ hσ => ?_⟩
          simp only [H, BTerm.subst]
          rw [ha σ (fun k w hk => hσ k w (hp2 k w hk)), hb σ hσ]
  | .ap _ _, .var _, _, _, h => by simp [matchH] at h
  | .ap _ _, .f _, _, _, h => by simp [matchH] at h
  | .ap _ _, .g _, _, _, h => by simp [matchH] at h

theorem matchH_complete : ∀ {u : MagmaTerm} {σ : ℕ → BTerm} {env : List (ℕ × BTerm)},
    (∀ k w, envLookup env k = some w → σ k = w) →
    ∃ env', matchH u ((H u).subst σ) env = some env' ∧
      (∀ k w, envLookup env' k = some w → σ k = w)
  | .var i, σ, env, hcompat => by
      simp only [H, BTerm.subst, matchH, envExtend]
      cases hlu : envLookup env i with
      | none =>
          refine ⟨(i, σ i) :: env, rfl, fun k w hk => ?_⟩
          simp only [envLookup] at hk
          split_ifs at hk with hki
          · subst hki; cases hk; rfl
          · exact hcompat k w hk
      | some v' =>
          have hv : σ i = v' := hcompat i v' hlu
          rw [hv]; simp only [↓reduceIte]
          exact ⟨env, rfl, hcompat⟩
  | .ap a b, σ, env, hcompat => by
      obtain ⟨env1, h1, hc1⟩ := matchH_complete (u := a) (σ := σ) hcompat
      obtain ⟨env2, h2, hc2⟩ := matchH_complete (u := b) (σ := σ) hc1
      exact ⟨env2, by simp only [H, BTerm.subst, matchH, h1, h2], hc2⟩

/-- Computable single-step finder for `{ g(f(x)) → x, H(P) → H(Q) }`. -/
def step2? (P Q : MagmaTerm) : BTerm → Option BTerm
  | .var _ => none
  | .g (.f t) => some t
  | .g a => (step2? P Q a).map BTerm.g
  | .f a => (step2? P Q a).map BTerm.f
  | .m a b =>
      match matchH P (.m a b) [] with
      | some env => some ((H Q).subst (envToFun env))
      | none =>
          match step2? P Q a with
          | some a' => some (.m a' b)
          | none => (step2? P Q b).map (BTerm.m a)

theorem step2?_sound {P Q : MagmaTerm} : ∀ {t t' : BTerm}, step2? P Q t = some t' → Step2 P Q t t'
  | .var _, _, h => by simp [step2?] at h
  | .g (.f x), t', h => by simp [step2?] at h; subst h; exact .root (.inv x)
  | .g (.var n), t', h => by
      simp only [step2?, Option.map_eq_some_iff] at h
      obtain ⟨a', ha', rfl⟩ := h
      exact .gArg (step2?_sound ha')
  | .g (.m x y), t', h => by
      simp only [step2?, Option.map_eq_some_iff] at h
      obtain ⟨a', ha', rfl⟩ := h
      exact .gArg (step2?_sound ha')
  | .g (.g x), t', h => by
      simp only [step2?, Option.map_eq_some_iff] at h
      obtain ⟨a', ha', rfl⟩ := h
      exact .gArg (step2?_sound ha')
  | .f a, t', h => by
      simp only [step2?, Option.map_eq_some_iff] at h
      obtain ⟨a', ha', rfl⟩ := h
      exact .fArg (step2?_sound ha')
  | .m a b, t', h => by
      simp only [step2?] at h
      cases hm : matchH P (.m a b) [] with
      | some env =>
          rw [hm] at h; cases h
          have heq := (matchH_sound hm).2 (envToFun env) (fun k w hk => by simp [envToFun, hk])
          rw [← heq]; exact .root (.main (envToFun env))
      | none =>
          rw [hm] at h
          cases ha : step2? P Q a with
          | some a' => rw [ha] at h; cases h; exact .mL (step2?_sound ha)
          | none =>
              rw [ha] at h
              simp only [Option.map_eq_some_iff] at h
              obtain ⟨b', hb', rfl⟩ := h
              exact .mR (step2?_sound hb')

theorem step2?_complete {P Q : MagmaTerm} (hsub : StrictSubterm Q P) :
    ∀ {t u : BTerm}, Step2 P Q t u → ∃ t', step2? P Q t = some t'
  | .var n, u, h => absurd h (step2_var_false hsub n u)
  | .g (.f x), _, _ => ⟨x, rfl⟩
  | .g (.var n), u, h => by
      generalize hw : BTerm.g (.var n) = w at h
      cases h with
      | root hr => rw [← hw] at hr; cases (rootStep2_g_iff hsub _ _).mp hr
      | gArg h' => cases hw; exact absurd h' (step2_var_false hsub n _)
      | mL _ => cases hw
      | mR _ => cases hw
      | fArg _ => cases hw
  | .g (.m x y), u, h => by
      generalize hw : BTerm.g (.m x y) = w at h
      cases h with
      | root hr => rw [← hw] at hr; cases (rootStep2_g_iff hsub _ _).mp hr
      | gArg h' =>
          cases hw
          obtain ⟨a', ha'⟩ := step2?_complete hsub h'
          exact ⟨.g a', by change (step2? P Q (.m x y)).map BTerm.g = some (.g a'); rw [ha']; rfl⟩
      | mL _ => cases hw
      | mR _ => cases hw
      | fArg _ => cases hw
  | .g (.g x), u, h => by
      generalize hw : BTerm.g (.g x) = w at h
      cases h with
      | root hr => rw [← hw] at hr; cases (rootStep2_g_iff hsub _ _).mp hr
      | gArg h' =>
          cases hw
          obtain ⟨a', ha'⟩ := step2?_complete hsub h'
          exact ⟨.g a', by change (step2? P Q (.g x)).map BTerm.g = some (.g a'); rw [ha']; rfl⟩
      | mL _ => cases hw
      | mR _ => cases hw
      | fArg _ => cases hw
  | .f a, u, h => by
      obtain ⟨a', ha', _⟩ := (step2_f_iff hsub a u).mp h
      obtain ⟨b', hb'⟩ := step2?_complete hsub ha'
      exact ⟨.f b', by simp [step2?, hb']⟩
  | .m a b, u, h => by
      cases hm : matchH P (.m a b) [] with
      | some env => exact ⟨(H Q).subst (envToFun env), by simp [step2?, hm]⟩
      | none =>
          generalize hw : BTerm.m a b = w at h
          cases h with
          | root hr =>
              rw [← hw] at hr
              obtain ⟨σ, heq, _⟩ := (rootStep2_m_iff a b u).mp hr
              obtain ⟨env', henv', _⟩ := matchH_complete (u := P) (σ := σ) (env := []) (fun _ _ hk => by simp [envLookup] at hk)
              rw [heq] at henv'
              rw [hm] at henv'; cases henv'
          | mL hL =>
              cases hw
              obtain ⟨a', ha'⟩ := step2?_complete hsub hL
              exact ⟨.m a' b, by simp [step2?, hm, ha']⟩
          | mR hR =>
              cases hw
              cases ha : step2? P Q a with
              | some a' => exact ⟨.m a' b, by simp [step2?, hm, ha]⟩
              | none =>
                  obtain ⟨b', hb'⟩ := step2?_complete hsub hR
                  exact ⟨.m a b', by simp [step2?, hm, ha, hb']⟩
          | fArg _ => cases hw
          | gArg _ => cases hw

/-- Normalizes with a bound on the number of steps; `btSize t` steps suffice. -/
def norm2Fuel (P Q : MagmaTerm) : ℕ → BTerm → BTerm
  | 0, t => t
  | fuel + 1, t =>
      match step2? P Q t with
      | none => t
      | some t' => norm2Fuel P Q fuel t'

def norm2 (P Q : MagmaTerm) (t : BTerm) : BTerm := norm2Fuel P Q (btSize t) t

theorem norm2Fuel_spec {P Q : MagmaTerm} (hsub : StrictSubterm Q P) :
    ∀ (fuel : ℕ) (t : BTerm), btSize t ≤ fuel + 1 →
      Step2Star P Q t (norm2Fuel P Q fuel t) ∧ ∀ u, ¬ Step2 P Q (norm2Fuel P Q fuel t) u
  | 0, t, hle => by
      have hpos := btSize_pos t
      refine ⟨ReflTransGen.refl, fun u hs => ?_⟩
      simp only [norm2Fuel] at hs
      have hlt := step2_btSize_lt hsub hs
      have hpos' := btSize_pos u
      omega
  | fuel + 1, t, hle => by
      simp only [norm2Fuel]
      cases hst : step2? P Q t with
      | none =>
          refine ⟨ReflTransGen.refl, fun u hs => ?_⟩
          obtain ⟨t', ht'⟩ := step2?_complete hsub hs
          rw [hst] at ht'; cases ht'
      | some t' =>
          have hstep : Step2 P Q t t' := step2?_sound hst
          have hlt := step2_btSize_lt hsub hstep
          obtain ⟨hstar, hnf⟩ := norm2Fuel_spec hsub fuel t' (by omega)
          exact ⟨ReflTransGen.head hstep hstar, hnf⟩

/-- `norm2 P Q t` is the normal form of `t`, reached in at most `btSize t` steps. -/
theorem norm2_spec {P Q : MagmaTerm} (hsub : StrictSubterm Q P) (t : BTerm) :
    Step2Star P Q t (norm2 P Q t) ∧ ∀ u, ¬ Step2 P Q (norm2 P Q t) u :=
  norm2Fuel_spec hsub (btSize t) t (Nat.le_succ _)

/-- `FinSep2 P Q s t` holds exactly if some homomorphism from `NFAlg P Q` to a finite algebra
separates the classes of `s` and `t`. -/
def IsHom2 {P Q : MagmaTerm} {F : Type} (mF : F → F → F) (fF gF : F → F) (φ : NFAlg P Q → F) : Prop :=
  (∀ x y, φ (nfM P Q x y) = mF (φ x) (φ y)) ∧
  (∀ x, φ (nfF P Q x) = fF (φ x)) ∧
  (∀ x, φ (nfG P Q x) = gF (φ x))

theorem finSep2_iff_finite_quotient (P Q s t : MagmaTerm) :
    FinSep2 P Q (emb s) (emb t) ↔
      ∃ (F : Type) (_ : Finite F) (mF : F → F → F) (fF gF : F → F) (φ : NFAlg P Q → F),
        IsHom2 mF fF gF φ ∧
        φ (Quot.mk _ (emb s)) ≠ φ (Quot.mk _ (emb t)) := by
  have hsub_id : ∀ u : BTerm, u.subst BTerm.var = u := by
    intro u; induction u with
    | var _ => rfl
    | m a b iha ihb => simp [BTerm.subst, iha, ihb]
    | f a ih => simp [BTerm.subst, ih]
    | g a ih => simp [BTerm.subst, ih]
  constructor
  · rintro ⟨F, hFin, mF, fF, gF, hMod, ρ, hne⟩
    have hsound : ∀ a b : BTerm, Step2 P Q a b → a.eval mF fF gF ρ = b.eval mF fF gF ρ := by
      intro a b hs
      induction hs with
      | root hr =>
          cases hr with
          | inv => exact hMod.1 _
          | main σ =>
              have hev : ∀ u : BTerm, (u.subst σ).eval mF fF gF ρ =
                  u.eval mF fF gF (fun i => (σ i).eval mF fF gF ρ) := by
                intro u; induction u with
                | var _ => rfl
                | m a b iha ihb => simp [BTerm.subst, BTerm.eval, iha, ihb]
                | f a ih => simp [BTerm.subst, BTerm.eval, ih]
                | g a ih => simp [BTerm.subst, BTerm.eval, ih]
              rw [hev (H P), hev (H Q)]
              exact hMod.2 (fun i => (σ i).eval mF fF gF ρ)
      | mL _ ih => simp [BTerm.eval, ih]
      | mR _ ih => simp [BTerm.eval, ih]
      | fArg _ ih => simp [BTerm.eval, ih]
      | gArg _ ih => simp [BTerm.eval, ih]
    let φ : NFAlg P Q → F := Quot.lift (fun u => u.eval mF fF gF ρ) hsound
    refine ⟨F, hFin, mF, fF, gF, φ, ⟨?_, ?_, ?_⟩, hne⟩
    · intro x y
      obtain ⟨a, rfl⟩ := Quot.exists_rep x
      obtain ⟨b, rfl⟩ := Quot.exists_rep y
      rfl
    · intro x; obtain ⟨a, rfl⟩ := Quot.exists_rep x; rfl
    · intro x; obtain ⟨a, rfl⟩ := Quot.exists_rep x; rfl
  · rintro ⟨F, hFin, mF, fF, gF, φ, hHom, hne⟩
    -- Take the image `Set.range φ`, which is finite since `F` is.
    let S : Type := { y : F // ∃ x : NFAlg P Q, φ x = y }
    have hFinS : Finite S := Subtype.finite
    let mS' : S → S → S := fun a b =>
      ⟨mF a.1 b.1, ⟨nfM P Q a.2.choose b.2.choose, by rw [hHom.1, a.2.choose_spec, b.2.choose_spec]⟩⟩
    let fS' : S → S := fun a =>
      ⟨fF a.1, ⟨nfF P Q a.2.choose, by rw [hHom.2.1, a.2.choose_spec]⟩⟩
    let gS' : S → S := fun a =>
      ⟨gF a.1, ⟨nfG P Q a.2.choose, by rw [hHom.2.2, a.2.choose_spec]⟩⟩
    have hHomVal : ∀ u : BTerm, ∀ σ : ℕ → NFAlg P Q,
        (u.eval mS' fS' gS' (fun i => ⟨φ (σ i), ⟨σ i, rfl⟩⟩)).1 =
          φ (u.eval (nfM P Q) (nfF P Q) (nfG P Q) σ) := by
      intro u σ
      induction u with
      | var _ => rfl
      | m a b iha ihb => simp only [BTerm.eval, mS', iha, ihb, hHom.1]
      | f a ih => simp only [BTerm.eval, fS', ih, hHom.2.1]
      | g a ih => simp only [BTerm.eval, gS', ih, hHom.2.2]
    have hModS : Models2 mS' fS' gS' P Q := by
      have hNF := nfAlg_models2 P Q
      constructor
      · intro a
        apply Subtype.ext
        show gF (fF a.1) = a.1
        rw [← a.2.choose_spec, ← hHom.2.1, ← hHom.2.2, hNF.1]
      · intro ρ
        apply Subtype.ext
        let σ : ℕ → NFAlg P Q := fun i => (ρ i).2.choose
        have hρ : ρ = fun i => ⟨φ (σ i), ⟨σ i, rfl⟩⟩ := funext fun i => Subtype.ext (ρ i).2.choose_spec.symm
        rw [hρ, hHomVal (H P) σ, hHomVal (H Q) σ, hNF.2 σ]
    refine ⟨S, hFinS, mS', fS', gS', hModS, fun i => ⟨φ (Quot.mk _ (.var i)), ⟨Quot.mk _ (.var i), rfl⟩⟩, ?_⟩
    intro heq
    have hval := congrArg Subtype.val heq
    rw [hHomVal (emb s) (fun i => Quot.mk _ (.var i)),
        hHomVal (emb t) (fun i => Quot.mk _ (.var i)),
        eval_nfAlg, eval_nfAlg, hsub_id, hsub_id] at hval
    exact hne hval

/-- Ground terms over `k` new constants correspond to terms in variables `< k`. -/
inductive BTermConst (k : ℕ) : Type
  | const : Fin k → BTermConst k
  | m : BTermConst k → BTermConst k → BTermConst k
  | f : BTermConst k → BTermConst k
  | g : BTermConst k → BTermConst k
  deriving DecidableEq

def BTermConst.toOpen {k : ℕ} : BTermConst k → BTerm
  | .const i => .var i.val
  | .m a b => .m a.toOpen b.toOpen
  | .f a => .f a.toOpen
  | .g a => .g a.toOpen

def BTermConst.eval {k : ℕ} {M : Type} (m : M → M → M) (f g : M → M) (c : Fin k → M) :
    BTermConst k → M
  | .const i => c i
  | .m a b => m (a.eval m f g c) (b.eval m f g c)
  | .f a => f (a.eval m f g c)
  | .g a => g (a.eval m f g c)

def FinSep2Ground {k : ℕ} (P Q : MagmaTerm) (s t : BTermConst k) : Prop :=
  ∃ (M : Type) (_ : Finite M) (m : M → M → M) (f g : M → M),
    Models2 m f g P Q ∧ ∃ c : Fin k → M, s.eval m f g c ≠ t.eval m f g c

theorem eval_toOpen_eq {k : ℕ} {M : Type} (m : M → M → M) (f g : M → M)
    (c : Fin k → M) (ρ : ℕ → M) (h : ∀ i : Fin k, ρ i.val = c i) :
    ∀ u : BTermConst k, u.toOpen.eval m f g ρ = u.eval m f g c
  | .const i => h i
  | .m a b => by simp [BTermConst.toOpen, BTerm.eval, BTermConst.eval,
      eval_toOpen_eq m f g c ρ h a, eval_toOpen_eq m f g c ρ h b]
  | .f a => by simp [BTermConst.toOpen, BTerm.eval, BTermConst.eval, eval_toOpen_eq m f g c ρ h a]
  | .g a => by simp [BTermConst.toOpen, BTerm.eval, BTermConst.eval, eval_toOpen_eq m f g c ρ h a]

/-- For `k ≥ 1`, finite separation of ground terms over `k` new constants is the same as finite
separation of the corresponding terms with variables. -/
theorem finSep2Ground_iff {k : ℕ} (hk : 0 < k) (P Q : MagmaTerm) (s t : BTermConst k) :
    FinSep2Ground P Q s t ↔ FinSep2 P Q s.toOpen t.toOpen := by
  constructor
  · rintro ⟨M, hFin, m, f, g, hMod, c, hne⟩
    let d : M := c ⟨0, hk⟩
    let ρ : ℕ → M := fun n => if h : n < k then c ⟨n, h⟩ else d
    refine ⟨M, hFin, m, f, g, hMod, ρ, ?_⟩
    rw [eval_toOpen_eq m f g c ρ (fun i => by simp [ρ, i.isLt]),
        eval_toOpen_eq m f g c ρ (fun i => by simp [ρ, i.isLt])]
    exact hne
  · rintro ⟨M, hFin, m, f, g, hMod, ρ, hne⟩
    let c : Fin k → M := fun i => ρ i.val
    refine ⟨M, hFin, m, f, g, hMod, c, ?_⟩
    rw [← eval_toOpen_eq m f g c ρ (fun _ => rfl), ← eval_toOpen_eq m f g c ρ (fun _ => rfl)]
    exact hne

/-- Translate any 1-variable `MagmaTerm` term (only variable `0`) into a ground term over `Fin 1` (`k = 1`). -/
def embGround1 : MagmaTerm → BTermConst 1
  | .var _ => .const ⟨0, Nat.zero_lt_one⟩
  | .ap a b => .m (embGround1 a) (embGround1 b)

theorem embGround1_toOpen_eq {t : MagmaTerm} (h1 : ∀ n, n ≠ 0 → t.occurs n = false) :
    (embGround1 t).toOpen = emb t := by
  induction t with
  | var n =>
      have hn : n = 0 := by
        by_contra hne
        have := h1 n hne
        simp [MagmaTerm.occurs] at this
      subst hn; rfl
  | ap a b iha ihb =>
      simp only [embGround1, BTermConst.toOpen, emb]
      rw [iha (fun n hn => by have := h1 n hn; simp [MagmaTerm.occurs] at this; exact this.1),
          ihb (fun n hn => by have := h1 n hn; simp [MagmaTerm.occurs] at this; exact this.2)]

/-- The system for `undecidableLaw` on ground terms over one new constant. -/
theorem twoRule_undecidableLaw_ground1_undecidable :
    ¬ ComputablePred (fun e => FinSep2Ground lawLargeSide lawSmallSide (embGround1 (lawInputTerm e)) (embGround1 lawAcceptTerm)) := by
  have hiff : ∀ e, FinSep2Ground lawLargeSide lawSmallSide (embGround1 (lawInputTerm e)) (embGround1 lawAcceptTerm) ↔
      FinSep2 lawLargeSide lawSmallSide (emb (lawInputTerm e)) (emb lawAcceptTerm) := fun e => by
    rw [finSep2Ground_iff Nat.zero_lt_one,
        embGround1_toOpen_eq (fun n hn => (undecidableLaw_terms_one_var e n hn).1),
        embGround1_toOpen_eq (fun n hn => (undecidableLaw_terms_one_var e n hn).2)]
  simpa only [hiff] using twoRule_undecidableLaw_undecidable.2.2.2.1

end Mettapedia.UniversalAlgebra.FiniteSeparation.ConvergentRules.TwoRules
