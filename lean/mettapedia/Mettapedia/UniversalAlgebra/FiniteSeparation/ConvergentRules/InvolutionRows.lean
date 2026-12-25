module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.ConvergentRules.EnforcingRule

/-!
# Finite magmas inside magmas with involutive rows

Let `(A, ·)` be a finite magma with an element `e₀ · e₀ = e₀`. There is a finite magma on
`InvCarrier A e₀` with

    w ⋆ w = base,    u ⋆ base = u,    y ⋆ (y ⋆ x) = x,

and a term `mOpT` in two variables that computes the operation of `A` in it.

* `mOpEval_invStar`: the term computes the operation of `A` on the images of its arguments.
* `invStar_models_enforcingRule`: if `A` satisfies an equation between terms that are not variables,
  the new magma is a model of the single convergent rule `enforcingRule` for the translated
  equation.
* `invStar_separates_translateMOp`: separated terms stay separated.
* `translateMOp_isNF`: every translated term is in normal form for every rule `enforcingRule P Q`,
  and the translation is injective.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.ConvergentRules.InvolutionRows

open Magma Encodings.BinaryConstantFree Magma.Rewriting PresentationTransfer
open ConvergentRules.NoConvergentPresentation ConvergentRules.EnforcingRule

/-! ## 1. The terms `mOpT` and `translateMOp` -/

def sT (u : MagmaTerm) : MagmaTerm := .ap (.ap u u) u
def r2T (u : MagmaTerm) : MagmaTerm := sT (.ap u (sT u))
def rhoT (u : MagmaTerm) : MagmaTerm := r2T (r2T (r2T u))
def qT (u : MagmaTerm) : MagmaTerm := .ap (sT u) u
def tT (u : MagmaTerm) : MagmaTerm := .ap (sT (qT u)) u
def pairT (u v : MagmaTerm) : MagmaTerm := .ap (qT u) (tT v)
def decT (w : MagmaTerm) : MagmaTerm := rhoT (.ap (.ap w (sT w)) w)
def mOpT (x y : MagmaTerm) : MagmaTerm := decT (pairT (rhoT x) (rhoT y))

/-- Translate any pure `MagmaTerm` term into `MagmaTerm` by replacing each `.ap` with `mOpT`. -/
def translateMOp : MagmaTerm → MagmaTerm
  | .var i => .var i
  | .ap a b => mOpT (translateMOp a) (translateMOp b)

/-- Semantic evaluation of the combinators in any magma `(M, star)`. -/
def sEval {M : Type} (star : M → M → M) (u : M) : M := star (star u u) u
def r2Eval {M : Type} (star : M → M → M) (u : M) : M := sEval star (star u (sEval star u))
def rhoEval {M : Type} (star : M → M → M) (u : M) : M := r2Eval star (r2Eval star (r2Eval star u))
def qEval {M : Type} (star : M → M → M) (u : M) : M := star (sEval star u) u
def tEval {M : Type} (star : M → M → M) (u : M) : M := star (sEval star (qEval star u)) u
def pairEval {M : Type} (star : M → M → M) (u v : M) : M := star (qEval star u) (tEval star v)
def decEval {M : Type} (star : M → M → M) (w : M) : M :=
  rhoEval star (star (star w (sEval star w)) w)
def mOpEval {M : Type} (star : M → M → M) (x y : M) : M :=
  decEval star (pairEval star (rhoEval star x) (rhoEval star y))

theorem eval_mOpT {M : Type} (star : M → M → M) (γ : ℕ → M) (a b : MagmaTerm) :
    (mOpT a b).eval star γ = mOpEval star (a.eval star γ) (b.eval star γ) := rfl

theorem eval_translateMOp {M : Type} (star : M → M → M) (γ : ℕ → M) :
    ∀ t : MagmaTerm, (translateMOp t).eval star γ = t.eval (mOpEval star) γ
  | .var _ => rfl
  | .ap a b => by
      simp only [translateMOp, eval_mOpT, MagmaTerm.eval, eval_translateMOp star γ a,
        eval_translateMOp star γ b]

theorem occurs_sT (u : MagmaTerm) (n : ℕ) : (sT u).occurs n = u.occurs n := by
  simp [sT, MagmaTerm.occurs]

theorem occurs_r2T (u : MagmaTerm) (n : ℕ) : (r2T u).occurs n = u.occurs n := by
  simp [r2T, occurs_sT, MagmaTerm.occurs]

theorem occurs_rhoT (u : MagmaTerm) (n : ℕ) : (rhoT u).occurs n = u.occurs n := by
  simp [rhoT, occurs_r2T]

theorem occurs_qT (u : MagmaTerm) (n : ℕ) : (qT u).occurs n = u.occurs n := by
  simp [qT, occurs_sT, MagmaTerm.occurs]

theorem occurs_tT (u : MagmaTerm) (n : ℕ) : (tT u).occurs n = u.occurs n := by
  simp [tT, occurs_sT, occurs_qT, MagmaTerm.occurs]

theorem occurs_mOpT (a b : MagmaTerm) (n : ℕ) :
    (mOpT a b).occurs n = (a.occurs n || b.occurs n) := by
  simp only [mOpT, decT, pairT, occurs_rhoT, MagmaTerm.occurs, occurs_sT, occurs_qT, occurs_tT]
  cases a.occurs n <;> cases b.occurs n <;> rfl

theorem occurs_translateMOp (n : ℕ) :
    ∀ t : MagmaTerm, (translateMOp t).occurs n = t.occurs n
  | .var _ => rfl
  | .ap a b => by simp [translateMOp, occurs_mOpT, MagmaTerm.occurs, occurs_translateMOp n a, occurs_translateMOp n b]

/-! ## 2. The translation is injective and gives normal forms -/

theorem sT_injective : Function.Injective sT := fun _ _ h => (MagmaTerm.ap.inj h).2
theorem r2T_injective : Function.Injective r2T := fun _ _ h => (MagmaTerm.ap.inj (sT_injective h)).1
theorem rhoT_injective : Function.Injective rhoT :=
  r2T_injective.comp (r2T_injective.comp r2T_injective)
theorem qT_injective : Function.Injective qT := fun _ _ h => (MagmaTerm.ap.inj h).2
theorem tT_injective : Function.Injective tT := fun _ _ h => (MagmaTerm.ap.inj h).2
theorem decT_injective : Function.Injective decT := fun _ _ h => (MagmaTerm.ap.inj (rhoT_injective h)).2

theorem mOpT_injective {a1 b1 a2 b2 : MagmaTerm} (h : mOpT a1 b1 = mOpT a2 b2) : a1 = a2 ∧ b1 = b2 := by
  have hp := decT_injective h
  obtain ⟨hq, ht⟩ := MagmaTerm.ap.inj hp
  exact ⟨rhoT_injective (qT_injective hq), rhoT_injective (tT_injective ht)⟩

theorem translateMOp_injective : Function.Injective translateMOp := by
  intro a b h
  induction a generalizing b with
  | var i =>
      cases b with
      | var j => exact congrArg MagmaTerm.var (MagmaTerm.var.inj h)
      | ap _ _ => simp [translateMOp, mOpT, decT, rhoT, r2T, sT] at h
  | ap a1 a2 ih1 ih2 =>
      cases b with
      | var _ => simp [translateMOp, mOpT, decT, rhoT, r2T, sT] at h
      | ap b1 b2 =>
          obtain ⟨h1, h2⟩ := mOpT_injective h
          rw [ih1 h1, ih2 h2]

/-- If `termSize a ≠ termSize b`, then `.ap a b` is not a square. -/
theorem isNotDiag_of_size_ne {a b : MagmaTerm} (hne : termSize a ≠ termSize b) : isNotDiag (.ap a b) := by
  intro u heq
  obtain ⟨rfl, h⟩ := MagmaTerm.ap.inj heq
  exact hne (congrArg termSize h.symm)

theorem termSize_sT_gt (u : MagmaTerm) : termSize u < termSize (sT u) := by
  simp only [sT, termSize]; omega

theorem termSize_qT_gt (u : MagmaTerm) : termSize u < termSize (qT u) := by
  have := termSize_sT_gt u; simp only [qT, termSize]; omega

theorem termSize_tT_gt (u : MagmaTerm) : termSize u < termSize (tT u) := by
  have := termSize_sT_gt (qT u); have := termSize_qT_gt u; simp only [tT, termSize]; omega

theorem sT_preserves {u : MagmaTerm} (hu : isNotDiag u ∧ noRightDiag u) :
    isNotDiag (sT u) ∧ noRightDiag (sT u) := by
  have hlt := termSize_sT_gt u
  refine ⟨isNotDiag_of_size_ne (by simp only [termSize]; omega), ?_⟩
  exact ⟨⟨hu.2, hu.2, hu.1⟩, hu.2, hu.1⟩

theorem r2T_preserves {u : MagmaTerm} (hu : isNotDiag u ∧ noRightDiag u) :
    isNotDiag (r2T u) ∧ noRightDiag (r2T u) := by
  have hs := sT_preserves hu
  have hlt := termSize_sT_gt u
  exact sT_preserves ⟨isNotDiag_of_size_ne (by omega), hu.2, hs.2, hs.1⟩

theorem rhoT_preserves {u : MagmaTerm} (hu : isNotDiag u ∧ noRightDiag u) :
    isNotDiag (rhoT u) ∧ noRightDiag (rhoT u) :=
  r2T_preserves (r2T_preserves (r2T_preserves hu))

theorem qT_preserves {u : MagmaTerm} (hu : isNotDiag u ∧ noRightDiag u) :
    isNotDiag (qT u) ∧ noRightDiag (qT u) := by
  have hs := sT_preserves hu
  have hlt := termSize_sT_gt u
  exact ⟨isNotDiag_of_size_ne (by omega), hs.2, hu.2, hu.1⟩

theorem tT_preserves {u : MagmaTerm} (hu : isNotDiag u ∧ noRightDiag u) :
    isNotDiag (tT u) ∧ noRightDiag (tT u) := by
  have hsq := sT_preserves (qT_preserves hu)
  have h1 := termSize_sT_gt (qT u); have h2 := termSize_qT_gt u
  exact ⟨isNotDiag_of_size_ne (by omega), hsq.2, hu.2, hu.1⟩

theorem qT_ne_tT (u v : MagmaTerm) : qT u ≠ tT v := by
  intro h
  obtain ⟨hl, rfl⟩ := MagmaTerm.ap.inj h
  have hu : u = qT u := sT_injective hl
  have hlt := termSize_qT_gt u
  have hsz := congrArg termSize hu
  omega

theorem pairT_preserves {u v : MagmaTerm} (hu : isNotDiag u ∧ noRightDiag u) (hv : isNotDiag v ∧ noRightDiag v) :
    isNotDiag (pairT u v) ∧ noRightDiag (pairT u v) := by
  have hq := qT_preserves hu
  have ht := tT_preserves hv
  refine ⟨fun w hw => ?_, hq.2, ht.2, ht.1⟩
  obtain ⟨h1, h2⟩ := MagmaTerm.ap.inj hw
  exact qT_ne_tT u v (h1.trans h2.symm)

theorem decT_preserves {w : MagmaTerm} (hw : isNotDiag w ∧ noRightDiag w) :
    isNotDiag (decT w) ∧ noRightDiag (decT w) := by
  have hs := sT_preserves hw
  have hlt := termSize_sT_gt w
  have hwsw : isNotDiag (.ap w (sT w)) ∧ noRightDiag (.ap w (sT w)) :=
    ⟨isNotDiag_of_size_ne (by omega), hw.2, hs.2, hs.1⟩
  have hlt2 : termSize w < termSize (.ap w (sT w)) := by simp only [termSize]; omega
  exact rhoT_preserves ⟨isNotDiag_of_size_ne (by omega), hwsw.2, hw.2, hw.1⟩

theorem mOpT_preserves {a b : MagmaTerm} (ha : isNotDiag a ∧ noRightDiag a) (hb : isNotDiag b ∧ noRightDiag b) :
    isNotDiag (mOpT a b) ∧ noRightDiag (mOpT a b) :=
  decT_preserves (pairT_preserves (rhoT_preserves ha) (rhoT_preserves hb))

theorem translateMOp_noRightDiag : ∀ q : MagmaTerm, isNotDiag (translateMOp q) ∧ noRightDiag (translateMOp q)
  | .var _ => ⟨fun _ h => MagmaTerm.noConfusion h, trivial⟩
  | .ap a b => mOpT_preserves (translateMOp_noRightDiag a) (translateMOp_noRightDiag b)

/-- Every `translateMOp q` is in normal form for `enforcingRule P Q`. -/
theorem translateMOp_isNF (P Q q : MagmaTerm) : IsNF [enforcingRule P Q] (translateMOp q) :=
  enforcingRule_nf_of_noRightDiag P Q (translateMOp_noRightDiag q).2

/-! ## 3. The magma on `InvCarrier A e0` -/

section InvolutionRowModel

variable {A : Type} [DecidableEq A] (opA : A → A → A) (e0 : A)

abbrev Nz (A : Type) (e0 : A) := { a : A // a ≠ e0 }

inductive InvTag (A : Type) (e0 : A) : Type
  | q  : Nz A e0 → InvTag A e0
  | qp : Nz A e0 → InvTag A e0
  | t  : Nz A e0 → InvTag A e0
  | tp : Nz A e0 → InvTag A e0
  | p  : Nz A e0 → Nz A e0 → InvTag A e0
  | pp : Nz A e0 → Nz A e0 → InvTag A e0
  deriving DecidableEq

inductive InvCarrier (A : Type) (e0 : A) : Type
  | base : InvCarrier A e0
  | el   : Nz A e0 → InvCarrier A e0
  | ap   : Nz A e0 → InvCarrier A e0
  | tag  : InvTag A e0 → InvCarrier A e0
  | mid  : InvTag A e0 → InvCarrier A e0
  | sink : InvCarrier A e0
  deriving DecidableEq

instance instFiniteInvTag [Finite A] : Finite (InvTag A e0) := by
  let enc : InvTag A e0 → (A ⊕ A ⊕ A ⊕ A ⊕ (A × A) ⊕ (A × A))
    | .q a => .inl a.1
    | .qp a => .inr (.inl a.1)
    | .t a => .inr (.inr (.inl a.1))
    | .tp a => .inr (.inr (.inr (.inl a.1)))
    | .p a b => .inr (.inr (.inr (.inr (.inl (a.1, b.1)))))
    | .pp a b => .inr (.inr (.inr (.inr (.inr (a.1, b.1)))))
  have hinj : Function.Injective enc := by
    intro x y h
    cases x <;> cases y <;> simp only [enc, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
    · exact congrArg InvTag.q (Subtype.ext h)
    · exact congrArg InvTag.qp (Subtype.ext h)
    · exact congrArg InvTag.t (Subtype.ext h)
    · exact congrArg InvTag.tp (Subtype.ext h)
    · exact congrArg₂ InvTag.p (Subtype.ext h.1) (Subtype.ext h.2)
    · exact congrArg₂ InvTag.pp (Subtype.ext h.1) (Subtype.ext h.2)
  exact Finite.of_injective enc hinj

instance instFiniteInvCarrier [Finite A] : Finite (InvCarrier A e0) := by
  let enc : InvCarrier A e0 → (Unit ⊕ A ⊕ A ⊕ InvTag A e0 ⊕ InvTag A e0 ⊕ Unit)
    | .base => .inl ()
    | .el a => .inr (.inl a.1)
    | .ap a => .inr (.inr (.inl a.1))
    | .tag w => .inr (.inr (.inr (.inl w)))
    | .mid w => .inr (.inr (.inr (.inr (.inl w))))
    | .sink => .inr (.inr (.inr (.inr (.inr ()))))
  have hinj : Function.Injective enc := by
    intro x y h
    cases x <;> cases y <;> simp only [enc, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    · rfl
    · exact congrArg InvCarrier.el (Subtype.ext h)
    · exact congrArg InvCarrier.ap (Subtype.ext h)
    · exact congrArg InvCarrier.tag h
    · exact congrArg InvCarrier.mid h
    · rfl
  exact Finite.of_injective enc hinj

def inA (a : A) : InvCarrier A e0 :=
  if h : a = e0 then .base else .el ⟨a, h⟩

def retractA : InvCarrier A e0 → A
  | .el a => a.1
  | _ => e0

theorem retractA_inA (a : A) : retractA e0 (inA e0 a) = a := by
  unfold inA
  split_ifs with h
  · exact h.symm
  · rfl

theorem inA_injective : Function.Injective (inA e0) := fun a b h => by
  have := congrArg (retractA e0) h
  rwa [retractA_inA, retractA_inA] at this

def tagPartner : InvTag A e0 → InvTag A e0
  | .q a => .qp a
  | .qp a => .q a
  | .t a => .tp a
  | .tp a => .t a
  | .p a b => .pp a b
  | .pp a b => .p a b

omit [DecidableEq A] in
theorem tagPartner_invol (w : InvTag A e0) : tagPartner e0 (tagPartner e0 w) = w := by
  cases w <;> rfl

omit [DecidableEq A] in
theorem tagPartner_ne (w : InvTag A e0) : tagPartner e0 w ≠ w := by
  cases w <;> simp [tagPartner]

def toVal (v : A) : InvCarrier A e0 :=
  if h : v = e0 then .sink else .el ⟨v, h⟩

def midTarget (w : InvTag A e0) : InvCarrier A e0 :=
  match w with
  | .q a => toVal e0 (opA a.1 e0)
  | .tp b => toVal e0 (opA e0 b.1)
  | .p a b => toVal e0 (opA a.1 b.1)
  | _ => .sink

theorem midTarget_ne_base (w : InvTag A e0) : midTarget opA e0 w ≠ .base := by
  cases w <;> simp [midTarget, toVal] <;> split_ifs <;> simp

theorem midTarget_ne_mid (w w' : InvTag A e0) : midTarget opA e0 w ≠ .mid w' := by
  cases w <;> simp [midTarget, toVal] <;> split_ifs <;> simp

theorem midTarget_ne_tag (w w' : InvTag A e0) : midTarget opA e0 w ≠ .tag w' := by
  cases w <;> simp [midTarget, toVal] <;> split_ifs <;> simp

/-- Elementary 2-cycle involution swapping `u ↔ v`. -/
def swap2 {α : Type} [DecidableEq α] (u v x : α) : α :=
  if x = u then v else if x = v then u else x

theorem swap2_invol {α : Type} [DecidableEq α] (u v x : α) : swap2 u v (swap2 u v x) = x := by
  unfold swap2
  by_cases h1 : x = u
  · subst x; by_cases h2 : v = u <;> simp [h2]
  · by_cases h2 : x = v
    · subst x; simp [h1]
    · simp [h1, h2]

theorem swap2_left {α : Type} [DecidableEq α] (u v : α) : swap2 u v u = v := by simp [swap2]
theorem swap2_right {α : Type} [DecidableEq α] (u v : α) : swap2 u v v = u := by
  unfold swap2; by_cases h : v = u <;> simp [h]
theorem swap2_other {α : Type} [DecidableEq α] {u v x : α} (h1 : x ≠ u) (h2 : x ≠ v) :
    swap2 u v x = x := by simp [swap2, h1, h2]

/-- Row-wise helpers for `invStar` (keeps each row tiny and fast for Lean's simplifier). -/
def rowBase (x : InvCarrier A e0) : InvCarrier A e0 :=
  match x with
  | .el a => .ap a
  | .ap a => .el a
  | .tag w => .tag (tagPartner e0 w)
  | other => other

def rowQ (a : Nz A e0) (x : InvCarrier A e0) : InvCarrier A e0 :=
  match x with
  | .tag (.q a') => if a' = a then .base else .tag (.q a')
  | .base => .tag (.q a)
  | .tag (.qp a') => if a' = a then .mid (.q a) else .tag (.qp a')
  | .mid (.q a') => if a' = a then .tag (.qp a) else .mid (.q a')
  | .tag (.t b) => .tag (.p a b)
  | .tag (.p a' b) => if a' = a then .tag (.t b) else .tag (.p a' b)
  | other => other

def rowQp (a : Nz A e0) (x : InvCarrier A e0) : InvCarrier A e0 :=
  swap2 (.tag (.qp a)) .base (swap2 (.tag (.q a)) (.mid (.qp a)) (swap2 (.el a) (.tag (.t a)) x))

def rowOtherTag (w : InvTag A e0) (x : InvCarrier A e0) : InvCarrier A e0 :=
  swap2 (.tag w) .base (swap2 (.tag (tagPartner e0 w)) (.mid w) x)

def rowMid (w : InvTag A e0) (x : InvCarrier A e0) : InvCarrier A e0 :=
  swap2 (.mid w) .base (swap2 (.tag w) (midTarget opA e0 w) x)

/-- The operation on `InvCarrier A e0`; every row is an involution. -/
def invStar : InvCarrier A e0 → InvCarrier A e0 → InvCarrier A e0
  | .base, x => rowBase e0 x
  | .el a, x => swap2 (.el a) .base x
  | .ap a, x => swap2 (.ap a) .base (swap2 (.el a) (.tag (.q a)) x)
  | .tag (.q a), x => rowQ e0 a x
  | .tag (.qp a), x => rowQp e0 a x
  | .tag (.t a), x => rowOtherTag e0 (.t a) x
  | .tag (.tp a), x => rowOtherTag e0 (.tp a) x
  | .tag (.p a b), x => rowOtherTag e0 (.p a b) x
  | .tag (.pp a b), x => rowOtherTag e0 (.pp a b) x
  | .mid w, x => rowMid opA e0 w x
  | .sink, x => swap2 .sink .base x

/-- The product of two disjoint transpositions is an involution. -/
theorem swap2_disj_invol {α : Type} [DecidableEq α] {u1 v1 u2 v2 : α}
    (h1 : u1 ≠ u2) (h2 : u1 ≠ v2) (h3 : v1 ≠ u2) (h4 : v1 ≠ v2) (x : α) :
    swap2 u1 v1 (swap2 u2 v2 (swap2 u1 v1 (swap2 u2 v2 x))) = x := by
  by_cases hx1 : x = u1
  · subst hx1; rw [swap2_other h1 h2, swap2_left, swap2_other h3 h4, swap2_right]
  · by_cases hx2 : x = v1
    · subst hx2; rw [swap2_other h3 h4, swap2_right, swap2_other h1 h2, swap2_left]
    · by_cases hx3 : x = u2
      · subst hx3; rw [swap2_left, swap2_other h2.symm h4.symm, swap2_right, swap2_other h1.symm h3.symm]
      · by_cases hx4 : x = v2
        · subst hx4; rw [swap2_right, swap2_other h1.symm h3.symm, swap2_left, swap2_other h2.symm h4.symm]
        · rw [swap2_other hx3 hx4, swap2_other hx1 hx2, swap2_other hx3 hx4, swap2_other hx1 hx2]

theorem invStar_diag (w : InvCarrier A e0) : invStar opA e0 w w = .base := by
  cases w with
  | base => rfl
  | el a => simp [invStar, swap2]
  | ap a => simp [invStar, swap2]
  | tag t => cases t <;> simp [invStar, rowQ, rowQp, rowOtherTag, tagPartner, swap2]
  | mid w =>
      have h := (midTarget_ne_mid opA e0 w w).symm
      simp [invStar, rowMid, swap2, h]
  | sink => simp [invStar, swap2]

theorem invStar_right_base (u : InvCarrier A e0) : invStar opA e0 u .base = u := by
  cases u with
  | base => rfl
  | el a => simp [invStar, swap2]
  | ap a => simp [invStar, swap2]
  | tag t => cases t <;> simp [invStar, rowQ, rowQp, rowOtherTag, tagPartner, swap2]
  | mid w =>
      have h := (midTarget_ne_base opA e0 w).symm
      simp [invStar, rowMid, swap2, h]
  | sink => simp [invStar, swap2]

theorem invStar_invol (y x : InvCarrier A e0) : invStar opA e0 y (invStar opA e0 y x) = x := by
  cases y with
  | base =>
      cases x with
      | tag w => simp [invStar, rowBase, tagPartner_invol]
      | _ => rfl
  | el a => exact swap2_invol _ _ _
  | ap a => exact swap2_disj_invol (by simp) (by simp) (by simp) (by simp) x
  | sink => exact swap2_invol _ _ _
  | mid w =>
      exact swap2_disj_invol (by simp) (midTarget_ne_mid opA e0 w w).symm
        (by simp) (midTarget_ne_base opA e0 w).symm x
  | tag w =>
      cases w with
      | q a =>
          show rowQ e0 a (rowQ e0 a x) = x
          cases x with
          | base => simp [rowQ]
          | el _ => rfl
          | ap _ => rfl
          | sink => rfl
          | tag t =>
              cases t with
              | q a' => by_cases h : a' = a <;> simp [rowQ, h]
              | qp a' => by_cases h : a' = a <;> simp [rowQ, h]
              | t b => simp [rowQ]
              | tp _ => rfl
              | p a' b => by_cases h : a' = a <;> simp [rowQ, h]
              | pp _ _ => rfl
          | mid t =>
              cases t with
              | q a' => by_cases h : a' = a <;> simp [rowQ, h]
              | _ => rfl
      | qp a =>
          dsimp only [invStar, rowQp]
          by_cases h1 : x = .el a
          · subst h1; simp [swap2]
          · by_cases h2 : x = .tag (.t a)
            · subst h2; simp [swap2]
            · rw [swap2_other h1 h2]
              have hne1 : swap2 (InvCarrier.tag (.qp a)) .base (swap2 (.tag (.q a)) (.mid (.qp a)) x) ≠ .el a := by
                unfold swap2; split_ifs <;> simp_all
              have hne2 : swap2 (InvCarrier.tag (.qp a)) .base (swap2 (.tag (.q a)) (.mid (.qp a)) x) ≠ .tag (.t a) := by
                unfold swap2; split_ifs <;> simp_all
              rw [swap2_other hne1 hne2]
              exact swap2_disj_invol (by simp) (by simp) (by simp) (by simp) x
      | t a => exact swap2_disj_invol (by simp [tagPartner]) (by simp) (by simp) (by simp) x
      | tp a => exact swap2_disj_invol (by simp [tagPartner]) (by simp) (by simp) (by simp) x
      | p a b => exact swap2_disj_invol (by simp [tagPartner]) (by simp) (by simp) (by simp) x
      | pp a b => exact swap2_disj_invol (by simp [tagPartner]) (by simp) (by simp) (by simp) x

/-! ## 4. The terms compute the operation of `A` -/

theorem sEval_invStar (u : InvCarrier A e0) :
    sEval (invStar opA e0) u = rowBase e0 u := by
  simp only [sEval, invStar_diag]; rfl

theorem r2Eval_base : r2Eval (invStar opA e0) .base = .base := rfl

theorem r2Eval_el (a : Nz A e0) : r2Eval (invStar opA e0) (.el a) = .el a := by
  simp [r2Eval, sEval_invStar, rowBase, invStar, swap2]

theorem r2Eval_mid (w : InvTag A e0) : r2Eval (invStar opA e0) (.mid w) = .base := by
  simp only [r2Eval, sEval_invStar, rowBase, invStar_diag]

theorem r2Eval_sink : r2Eval (invStar opA e0) .sink = .base := by
  simp only [r2Eval, sEval_invStar, rowBase, invStar_diag]

theorem invStar_tag_partner (w : InvTag A e0) :
    invStar opA e0 (.tag w) (.tag (tagPartner e0 w)) = .mid w := by
  cases w <;> simp [invStar, rowQ, rowQp, rowOtherTag, tagPartner, swap2]

theorem r2Eval_tag (w : InvTag A e0) : r2Eval (invStar opA e0) (.tag w) = .mid w := by
  simp only [r2Eval, sEval_invStar, rowBase, invStar_tag_partner]

theorem r2Eval_ap (a : Nz A e0) : r2Eval (invStar opA e0) (.ap a) = .tag (.qp a) := by
  simp [r2Eval, sEval_invStar, rowBase, invStar, swap2, tagPartner]

/-- `rhoEval` maps `InvCarrier A e0` onto the image of `A`. -/
theorem rhoEval_invStar (u : InvCarrier A e0) :
    rhoEval (invStar opA e0) u = inA e0 (retractA e0 u) := by
  cases u with
  | base => simp [rhoEval, r2Eval_base, retractA, inA]
  | el a => simp [rhoEval, r2Eval_el, retractA, inA, a.2]
  | ap a => simp [rhoEval, r2Eval_ap, r2Eval_tag, r2Eval_mid, retractA, inA]
  | tag w => simp [rhoEval, r2Eval_tag, r2Eval_mid, r2Eval_base, retractA, inA]
  | mid w => simp [rhoEval, r2Eval_mid, r2Eval_base, retractA, inA]
  | sink => simp [rhoEval, r2Eval_sink, r2Eval_base, retractA, inA]

theorem rhoEval_toVal (v : A) : rhoEval (invStar opA e0) (toVal e0 v) = inA e0 v := by
  unfold toVal inA
  split_ifs with h
  · simp [rhoEval, r2Eval_sink, r2Eval_base]
  · simp [rhoEval, r2Eval_el]

theorem decEval_tag (w : InvTag A e0) :
    decEval (invStar opA e0) (.tag w) = rhoEval (invStar opA e0) (midTarget opA e0 w) := by
  have h1 := midTarget_ne_mid opA e0 w w
  have h2 := midTarget_ne_base opA e0 w
  unfold decEval
  rw [sEval_invStar, show rowBase e0 (.tag w) = .tag (tagPartner e0 w) from rfl, invStar_tag_partner]
  simp only [invStar, rowMid, swap2, ↓reduceIte, h1, h2]

theorem qEval_base : qEval (invStar opA e0) .base = .base := rfl
theorem tEval_base : tEval (invStar opA e0) .base = .base := rfl

theorem qEval_el (a : Nz A e0) : qEval (invStar opA e0) (.el a) = .tag (.q a) := by
  simp [qEval, sEval_invStar, rowBase, invStar, swap2]

theorem tEval_el (a : Nz A e0) : tEval (invStar opA e0) (.el a) = .tag (.t a) := by
  simp [tEval, qEval_el, sEval_invStar, rowBase, tagPartner, invStar, rowQp, swap2]

/-- For a magma `(A, opA)` with `opA e0 e0 = e0` and all `u, v : InvCarrier A e0`:
`mOpEval (invStar opA e0) u v = inA (opA (retractA u) (retractA v))`. -/
theorem mOpEval_invStar (hidem : opA e0 e0 = e0) (u v : InvCarrier A e0) :
    mOpEval (invStar opA e0) u v = inA e0 (opA (retractA e0 u) (retractA e0 v)) := by
  simp only [mOpEval, rhoEval_invStar]
  by_cases hu : retractA e0 u = e0 <;> by_cases hv : retractA e0 v = e0
  · have hiu : inA e0 (retractA e0 u) = .base := by simp [inA, hu]
    have hiv : inA e0 (retractA e0 v) = .base := by simp [inA, hv]
    rw [hiu, hiv, hu, hv, hidem]
    simp only [pairEval, qEval_base, tEval_base, decEval, sEval_invStar, rowBase, invStar_diag,
      rhoEval, r2Eval_base, inA, ↓reduceDIte]
  · let b : Nz A e0 := ⟨retractA e0 v, hv⟩
    have hiu : inA e0 (retractA e0 u) = .base := by simp [inA, hu]
    have hiv : inA e0 (retractA e0 v) = .el b := by simp [inA, hv, b]
    have hp : pairEval (invStar opA e0) .base (.el b) = .tag (.tp b) := by
      simp only [pairEval, qEval_base, tEval_el]; rfl
    rw [hiu, hiv, hp, decEval_tag]
    simp only [midTarget, hu]
    exact rhoEval_toVal opA e0 (opA e0 b.1)
  · let a : Nz A e0 := ⟨retractA e0 u, hu⟩
    have hiu : inA e0 (retractA e0 u) = .el a := by simp [inA, hu, a]
    have hiv : inA e0 (retractA e0 v) = .base := by simp [inA, hv]
    have hp : pairEval (invStar opA e0) (.el a) .base = .tag (.q a) := by
      simp only [pairEval, qEval_el, tEval_base, invStar_right_base]
    rw [hiu, hiv, hp, decEval_tag]
    simp only [midTarget, hv]
    exact rhoEval_toVal opA e0 (opA a.1 e0)
  · let a : Nz A e0 := ⟨retractA e0 u, hu⟩
    let b : Nz A e0 := ⟨retractA e0 v, hv⟩
    have hiu : inA e0 (retractA e0 u) = .el a := by simp [inA, hu, a]
    have hiv : inA e0 (retractA e0 v) = .el b := by simp [inA, hv, b]
    have hp : pairEval (invStar opA e0) (.el a) (.el b) = .tag (.p a b) := by
      simp only [pairEval, qEval_el, tEval_el]; rfl
    rw [hiu, hiv, hp, decEval_tag]
    simp only [midTarget]
    exact rhoEval_toVal opA e0 (opA a.1 b.1)

/-- The value of a term that is not a variable in `(InvCarrier A e0, mOpEval)` is the image of its
value in `A` after `retractA`. -/
theorem eval_translateMOp_invStar (hidem : opA e0 e0 = e0) (γ : ℕ → InvCarrier A e0) :
    ∀ {t : MagmaTerm}, (∃ a b, t = .ap a b) →
      (translateMOp t).eval (invStar opA e0) γ = inA e0 (t.eval opA (fun i => retractA e0 (γ i))) := by
  intro t
  induction t with
  | var _ => rintro ⟨_, _, h⟩; cases h
  | ap a b iha ihb =>
      intro _
      rw [eval_translateMOp]
      simp only [MagmaTerm.eval]
      rw [mOpEval_invStar opA e0 hidem]
      congr 1
      have ha : retractA e0 (a.eval (mOpEval (invStar opA e0)) γ) = a.eval opA (fun i => retractA e0 (γ i)) := by
        cases a with
        | var i => rfl
        | ap a1 a2 =>
            rw [← eval_translateMOp, iha ⟨a1, a2, rfl⟩, retractA_inA]
      have hb : retractA e0 (b.eval (mOpEval (invStar opA e0)) γ) = b.eval opA (fun i => retractA e0 (γ i)) := by
        cases b with
        | var i => rfl
        | ap b1 b2 =>
            rw [← eval_translateMOp, ihb ⟨b1, b2, rfl⟩, retractA_inA]
      rw [ha, hb]

/-- If `(A, opA)` has an idempotent `e0` and satisfies an equation between terms `P0` and
`Q0` that are not variables, then `(InvCarrier A e0, invStar opA
e0)` is a finite model of the rule `enforcingRule (translateMOp P0) (translateMOp Q0)`. -/
theorem invStar_models_enforcingRule (hidem : opA e0 e0 = e0) {P0 Q0 : MagmaTerm}
    (hP : ∃ a b, P0 = .ap a b) (hQ : ∃ a b, Q0 = .ap a b)
    (hM : MModels opA [(P0, Q0)]) :
    MModels (invStar opA e0) [enforcingRule (translateMOp P0) (translateMOp Q0)] := by
  apply enforcingRule_invRow_complete (invStar_diag opA e0) (invStar_right_base opA e0)
    (invStar_invol opA e0)
  intro r hr γ
  simp only [List.mem_singleton] at hr; subst hr
  rw [eval_translateMOp_invStar opA e0 hidem γ hP, eval_translateMOp_invStar opA e0 hidem γ hQ]
  exact congrArg (inA e0) (hM (P0, Q0) (List.mem_singleton.mpr rfl) (fun i => retractA e0 (γ i)))

/-- If `(A, opA)` separates `s` and `t`, which are not variables, at `γ`, then `(InvCarrier A e0,
invStar opA e0)` separates their translations at `inA ∘ γ`. -/
theorem invStar_separates_translateMOp (hidem : opA e0 e0 = e0) {s t : MagmaTerm}
    (hs : ∃ a b, s = .ap a b) (ht : ∃ a b, t = .ap a b) {γ : ℕ → A}
    (hne : s.eval opA γ ≠ t.eval opA γ) :
    (translateMOp s).eval (invStar opA e0) (fun i => inA e0 (γ i)) ≠
    (translateMOp t).eval (invStar opA e0) (fun i => inA e0 (γ i)) := by
  rw [eval_translateMOp_invStar opA e0 hidem _ hs, eval_translateMOp_invStar opA e0 hidem _ ht]
  have hret : (fun i => retractA e0 (inA e0 (γ i))) = γ := funext (fun i => retractA_inA e0 (γ i))
  rw [hret]
  intro heq
  exact hne (inA_injective e0 heq)

end InvolutionRowModel

end Mettapedia.UniversalAlgebra.FiniteSeparation.ConvergentRules.InvolutionRows
