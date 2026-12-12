module

public import Mettapedia.Logic.Relation.GuardedConversion
public import Mettapedia.GSLT.LanguageDef.FormationFibred.IndexedVectors.Syntax

/-!
# The extrinsic conversion of indexed vectors

The same theory on raw judgments (`Judgment`): an index, a type, or a raw term together with a
context and a type it is not yet known to have. A raw frame (`RawFrame`) applies to every
judgment, and a guard (`Fits`) says where it fits: its hole has the right form, and its side
terms are formed, which the guard reads from the relation. The raw laws (`RawLaw`) generate
formation on the leaves, and state beta, irrelevance, transport and the congruence of `zeros`,
with formation premises read from the relation.

Its guarded conversion relates only judgments of one form, in one context, at one type, and only
formed ones (`sound`). Every formed term is formed in it (`formed_of_hasTy`).
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.FormationFibred.IndexedVectors

open Mettapedia.OSLF.Binding
open Mettapedia.Logic.Relation.DeclaredConversion (Frames)
open Mettapedia.Logic.Relation.Guarded

/-- A raw judgment: an index, a type, or a raw term with the context and type it is claimed at. -/
inductive Judgment
  | ix (i : Ix)
  | ty (A : Ty)
  | tm (Γ : Cx) (t : Raw Γ) (A : Ty)

/-- **Raw frames.** The side term of an application is given in every context, so that one raw
frame applies uniformly. -/
inductive RawFrame
  | succ
  | plusL (j : Ix)
  | plusR (i : Ix)
  | vec
  | arrowL (B : Ty)
  | arrowR (A : Ty)
  | appL (B : Ty) (u : (Γ : Cx) → Raw Γ)
  | appR (B : Ty) (f : (Γ : Cx) → Raw Γ)
  | lamBody

/-- Plug a raw judgment into a raw frame. Where the hole's form does not fit, the judgment is
left as it is. -/
def RawFrame.plug : RawFrame → Judgment → Judgment
  | .succ, .ix i => .ix (.succ i)
  | .plusL j, .ix i => .ix (.plus i j)
  | .plusR i, .ix j => .ix (.plus i j)
  | .vec, .ix i => .ty (.vec i)
  | .arrowL B, .ty A => .ty (.arrow A B)
  | .arrowR A, .ty B => .ty (.arrow A B)
  | .appL B u, .tm Γ f _ => .tm Γ (appT f (u Γ)) B
  | .appR B f, .tm Γ u _ => .tm Γ (appT (f Γ) u) B
  | .lamBody, .tm (A :: Γ) b B => .tm Γ (lamT b) (.arrow A B)
  | _, a => a

/-- The raw frames. -/
def rawFrames : Frames.{0, 0} Judgment := ⟨RawFrame, RawFrame.plug⟩

/-- **The guard**: a raw frame fits where its hole has the right form and its side terms are
formed. -/
def Fits (R : Judgment → Judgment → Prop) : RawFrame → Judgment → Prop
  | .succ, a => ∃ i, a = .ix i
  | .plusL _, a => ∃ i, a = .ix i
  | .plusR _, a => ∃ j, a = .ix j
  | .vec, a => ∃ i, a = .ix i
  | .arrowL _, a => ∃ A, a = .ty A
  | .arrowR _, a => ∃ B, a = .ty B
  | .appL B u, a => ∃ (Γ : Cx) (f : Raw Γ) (A : Ty),
      a = .tm Γ f (.arrow A B) ∧ R (.tm Γ (u Γ) A) (.tm Γ (u Γ) A)
  | .appR B f, a => ∃ (Γ : Cx) (u : Raw Γ) (A : Ty),
      a = .tm Γ u A ∧ R (.tm Γ (f Γ) (.arrow A B)) (.tm Γ (f Γ) (.arrow A B))
  | .lamBody, a => ∃ (Γ : Cx) (A : Ty) (b : Raw (A :: Γ)) (B : Ty), a = .tm (A :: Γ) b B

theorem Fits.mono {R R' : Judgment → Judgment → Prop} (le : R ≤ R') {g : RawFrame}
    {a : Judgment} (fits : Fits R g a) : Fits R' g a := by
  cases g with
  | appL B u =>
      obtain ⟨Γ, f, A, rfl, hu⟩ := fits
      exact ⟨Γ, f, A, rfl, le _ _ hu⟩
  | appR B f =>
      obtain ⟨Γ, u, A, rfl, hf⟩ := fits
      exact ⟨Γ, u, A, rfl, le _ _ hf⟩
  | _ => exact fits

/-- **The raw laws**, with formation premises read from the relation. -/
inductive RawLaw (R : Judgment → Judgment → Prop) : Judgment → Judgment → Prop
  | ixFormed (i : Ix) : RawLaw R (.ix i) (.ix i)
  | tyFormed (A : Ty) : RawLaw R (.ty A) (.ty A)
  | plusZero (j : Ix) : RawLaw R (.ix (.plus .zero j)) (.ix j)
  | plusSucc (i j : Ix) : RawLaw R (.ix (.plus (.succ i) j)) (.ix (.succ (.plus i j)))
  | var {Γ : Cx} (v : Var (scope Γ) ()) :
      RawLaw R (.tm Γ (.var v) (typeOf Γ v)) (.tm Γ (.var v) (typeOf Γ v))
  | zeros {Γ : Cx} (i : Ix) : RawLaw R (.tm Γ (zerosT i) (.vec i)) (.tm Γ (zerosT i) (.vec i))
  | beta {Γ : Cx} {A B : Ty} {b : Raw (A :: Γ)} {u : Raw Γ} :
      R (.tm (A :: Γ) b B) (.tm (A :: Γ) b B) → R (.tm Γ u A) (.tm Γ u A) →
        RawLaw R (.tm Γ (appT (lamT b) u) B) (.tm Γ (inst b u) B)
  | irrel {Γ : Cx} {A : Ty} {x y : Raw Γ} : IsProp A →
      R (.tm Γ x A) (.tm Γ x A) → R (.tm Γ y A) (.tm Γ y A) → RawLaw R (.tm Γ x A) (.tm Γ y A)
  | transport {Γ : Cx} {A B : Ty} {x y : Raw Γ} :
      R (.ty A) (.ty B) → R (.tm Γ x A) (.tm Γ y A) → RawLaw R (.tm Γ x B) (.tm Γ y B)
  | zerosCong {Γ : Cx} {i i' : Ix} :
      R (.ix i) (.ix i') → RawLaw R (.tm Γ (zerosT i) (.vec i)) (.tm Γ (zerosT i') (.vec i))

theorem RawLaw.mono {R R' : Judgment → Judgment → Prop} (le : R ≤ R') {a b : Judgment}
    (holds : RawLaw R a b) : RawLaw R' a b := by
  cases holds with
  | ixFormed i => exact .ixFormed i
  | tyFormed A => exact .tyFormed A
  | plusZero j => exact .plusZero j
  | plusSucc i j => exact .plusSucc i j
  | var v => exact .var v
  | zeros i => exact .zeros i
  | beta hb hu => exact .beta (le _ _ hb) (le _ _ hu)
  | irrel hp hx hy => exact .irrel hp (le _ _ hx) (le _ _ hy)
  | transport hAB hxy => exact .transport (le _ _ hAB) (le _ _ hxy)
  | zerosCong hii => exact .zerosCong (le _ _ hii)

/-- **The guarded declaration of indexed vectors.** -/
def guarded : Declaration rawFrames where
  laws := ⟨RawLaw, fun _ _ le _ _ holds => RawLaw.mono le holds⟩
  fits := ⟨fun R => Fits R, fun _ _ le _ _ fits => Fits.mono le fits⟩

/-! ## What the guarded conversion relates -/

/-- Two indices that are convertible, two convertible types, or two terms formed in one context
at one type. -/
def Sound : Judgment → Judgment → Prop
  | .ix i, .ix i' => IxConv i i'
  | .ty A, .ty B => TyConv A B
  | .tm Γ t A, .tm Γ' t' A' => Γ = Γ' ∧ A = A' ∧ HasTy Γ t A ∧ HasTy Γ' t' A'
  | _, _ => False

/-- **The guarded conversion relates only judgments of one form, in one context, at one type,
and only formed ones.** -/
theorem sound {a b : Judgment} (related : GuardedConversion guarded a b) : Sound a b := by
  refine least (D := guarded) (R := Sound) ?_ ?_ ?_ ?_ related
  · intro a b h
    cases a <;> cases b
    all_goals try exact False.elim h
    · exact IxConv.symm h
    · exact TyConv.symm h
    · obtain ⟨rfl, rfl, t, t'⟩ := h
      exact ⟨rfl, rfl, t', t⟩
  · intro a b c h₁ h₂
    cases a <;> cases b <;> cases c
    all_goals try exact False.elim h₁
    all_goals try exact False.elim h₂
    · exact IxConv.trans h₁ h₂
    · exact TyConv.trans h₁ h₂
    · obtain ⟨rfl, rfl, t₁, -⟩ := h₁
      obtain ⟨rfl, rfl, -, t₃⟩ := h₂
      exact ⟨rfl, rfl, t₁, t₃⟩
  · intro a b holds
    cases holds with
    | ixFormed i => exact IxConv.refl i
    | tyFormed A => exact TyConv.refl A
    | plusZero j => exact IxConv.plusZero j
    | plusSucc i j => exact IxConv.plusSucc i j
    | var v => exact ⟨rfl, rfl, .var v, .var v⟩
    | zeros i => exact ⟨rfl, rfl, .zeros i, .zeros i⟩
    | beta hb hu => exact ⟨rfl, rfl, .app (.lam hb.2.2.1) hu.2.2.1, hb.2.2.1.instantiate hu.2.2.1⟩
    | irrel _ hx hy => exact ⟨rfl, rfl, hx.2.2.1, hy.2.2.1⟩
    | transport hAB hxy => exact ⟨rfl, rfl, .conv hxy.2.2.1 hAB, .conv hxy.2.2.2 hAB⟩
    | zerosCong hii => exact ⟨rfl, rfl, .zeros _, .conv (.zeros _) (.vec (IxConv.symm hii))⟩
  · intro g a b fitsA fitsB h
    cases g with
    | succ =>
        obtain ⟨i, rfl⟩ := fitsA
        obtain ⟨i', rfl⟩ := fitsB
        exact IxConv.succ h
    | plusL j =>
        obtain ⟨i, rfl⟩ := fitsA
        obtain ⟨i', rfl⟩ := fitsB
        exact IxConv.plusL j h
    | plusR i =>
        obtain ⟨j, rfl⟩ := fitsA
        obtain ⟨j', rfl⟩ := fitsB
        exact IxConv.plusR i h
    | vec =>
        obtain ⟨i, rfl⟩ := fitsA
        obtain ⟨i', rfl⟩ := fitsB
        exact TyConv.vec h
    | arrowL B =>
        obtain ⟨A, rfl⟩ := fitsA
        obtain ⟨A', rfl⟩ := fitsB
        exact TyConv.arrowL B h
    | arrowR A =>
        obtain ⟨B, rfl⟩ := fitsA
        obtain ⟨B', rfl⟩ := fitsB
        exact TyConv.arrowR A h
    | appL B u =>
        obtain ⟨Γ, f, A, rfl, hu⟩ := fitsA
        obtain ⟨Γ', f', A', rfl, -⟩ := fitsB
        obtain ⟨rfl, sameArrow, hf, hf'⟩ := h
        injection sameArrow with sameDomain
        subst sameDomain
        exact ⟨rfl, rfl, .app hf hu.2.2.1, .app hf' hu.2.2.1⟩
    | appR B f =>
        obtain ⟨Γ, u, A, rfl, hf⟩ := fitsA
        obtain ⟨Γ', u', A', rfl, -⟩ := fitsB
        obtain ⟨rfl, rfl, hu, hu'⟩ := h
        exact ⟨rfl, rfl, .app hf.2.2.1 hu, .app hf.2.2.1 hu'⟩
    | lamBody =>
        obtain ⟨Γ, A, b, B, rfl⟩ := fitsA
        obtain ⟨Γ', A', b', B', rfl⟩ := fitsB
        obtain ⟨sameContext, rfl, hb, hb'⟩ := h
        injection sameContext with sameDomain sameRest
        subst sameDomain
        subst sameRest
        exact ⟨rfl, rfl, .lam hb, .lam hb'⟩

theorem guarded_ix {i i' : Ix} (related : GuardedConversion guarded (.ix i) (.ix i')) :
    IxConv i i' :=
  sound related

theorem guarded_ty {A B : Ty} (related : GuardedConversion guarded (.ty A) (.ty B)) :
    TyConv A B :=
  sound related

theorem guarded_tm {Γ Γ' : Cx} {t : Raw Γ} {t' : Raw Γ'} {A A' : Ty}
    (related : GuardedConversion guarded (.tm Γ t A) (.tm Γ' t' A')) :
    Γ = Γ' ∧ A = A' ∧ HasTy Γ t A ∧ HasTy Γ' t' A' :=
  sound related

/-! ## Formation is formed in the guarded conversion -/

theorem guarded_of_ixConv {i i' : Ix} (h : IxConv i i') :
    GuardedConversion guarded (.ix i) (.ix i') := by
  induction h with
  | plusZero j => exact contains (D := guarded) (RawLaw.plusZero j)
  | plusSucc i j => exact contains (D := guarded) (RawLaw.plusSucc i j)
  | succ _ ih => exact frame (D := guarded) RawFrame.succ ⟨_, rfl⟩ ⟨_, rfl⟩ ih
  | plusL j _ ih => exact frame (D := guarded) (RawFrame.plusL j) ⟨_, rfl⟩ ⟨_, rfl⟩ ih
  | plusR i _ ih => exact frame (D := guarded) (RawFrame.plusR i) ⟨_, rfl⟩ ⟨_, rfl⟩ ih
  | refl i => exact contains (D := guarded) (RawLaw.ixFormed i)
  | symm _ ih => exact symm ih
  | trans _ _ ih ih' => exact trans ih ih'

theorem guarded_of_tyConv {A B : Ty} (h : TyConv A B) :
    GuardedConversion guarded (.ty A) (.ty B) := by
  induction h with
  | vec h => exact frame (D := guarded) RawFrame.vec ⟨_, rfl⟩ ⟨_, rfl⟩ (guarded_of_ixConv h)
  | arrowL B _ ih => exact frame (D := guarded) (RawFrame.arrowL B) ⟨_, rfl⟩ ⟨_, rfl⟩ ih
  | arrowR A _ ih => exact frame (D := guarded) (RawFrame.arrowR A) ⟨_, rfl⟩ ⟨_, rfl⟩ ih
  | refl A => exact contains (D := guarded) (RawLaw.tyFormed A)
  | symm _ ih => exact symm ih
  | trans _ _ ih ih' => exact trans ih ih'

/-- A term of one context, given in every context: itself there, and `zeros zero` elsewhere. -/
def atContext {Γ : Cx} (t : Raw Γ) (Δ : Cx) : Raw Δ :=
  if same : Γ = Δ then same ▸ t else zerosT .zero

@[simp] theorem atContext_self {Γ : Cx} (t : Raw Γ) : atContext t Γ = t := by
  simp [atContext]

/-- **Every formed term is formed in the guarded conversion.** -/
theorem formed_of_hasTy {Γ : Cx} {t : Raw Γ} {A : Ty} (h : HasTy Γ t A) :
    Formed guarded (.tm Γ t A) := by
  induction h with
  | var v => exact contains (D := guarded) (RawLaw.var v)
  | @lam Γ A B b _ ih =>
      exact frame (D := guarded) RawFrame.lamBody ⟨Γ, A, b, B, rfl⟩ ⟨Γ, A, b, B, rfl⟩ ih
  | @app Γ A B f u _ _ ihf ihu =>
      have fits : guarded.fits (GuardedConversion guarded) (RawFrame.appL B (atContext u))
          (.tm Γ f (.arrow A B)) :=
        ⟨Γ, f, A, rfl, by rw [atContext_self]; exact ihu⟩
      have plugged := frame (D := guarded) (RawFrame.appL B (atContext u)) fits fits ihf
      change GuardedConversion guarded (.tm Γ (appT f (atContext u Γ)) B)
        (.tm Γ (appT f (atContext u Γ)) B) at plugged
      rw [atContext_self] at plugged
      exact plugged
  | zeros i => exact contains (D := guarded) (RawLaw.zeros i)
  | conv _ c ih => exact contains (D := guarded) (RawLaw.transport (guarded_of_tyConv c) ih)

/-! ## Examples -/

/-- `(λ x. λ y. x) (zeros zero) (zeros one)`: a projection applied to two vectors. -/
def misuse (proof : Raw []) : Raw [] :=
  appT (appT proof (zerosT .zero)) (zerosT (.succ .zero))

/-- Positive: the projections are converted at the proposition `P ⇒ P ⇒ P`. -/
theorem guarded_projections :
    GuardedConversion guarded (.tm [] first pairProp) (.tm [] second pairProp) :=
  contains (D := guarded)
    (RawLaw.irrel isProp_pairProp (formed_of_hasTy hasTy_first) (formed_of_hasTy hasTy_second))

/-- Negative: `vec zero` and `vec one` are not converted. -/
theorem not_guarded_vec_zero_one : ¬ GuardedConversion guarded (.ty (.vec .zero)) (.ty vecOne) :=
  fun related => not_tyConv_vec_zero_one (guarded_ty related)

/-- Negative: `zeros zero` and `zeros one` are converted at no type in no context. -/
theorem not_guarded_zeros_zero_one {Γ : Cx} {A : Ty} :
    ¬ GuardedConversion guarded (.tm Γ (zerosT .zero) A) (.tm Γ (zerosT (.succ .zero)) A) := by
  intro related
  obtain ⟨-, -, zero, one⟩ := guarded_tm related
  exact not_hasTy_zeros_zero_one zero one

/-! ## Axiom audit -/

#print axioms sound
#print axioms formed_of_hasTy
#print axioms guarded_projections
#print axioms not_guarded_vec_zero_one
#print axioms not_guarded_zeros_zero_one

end Mettapedia.GSLT.LanguageDef.FormationFibred.IndexedVectors
