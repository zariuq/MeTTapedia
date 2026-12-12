module

public import Mettapedia.GSLT.LanguageDef.FormationFibred.IndexedVectors.Fibred
public import Mettapedia.GSLT.LanguageDef.FormationFibred.IndexedVectors.Guarded

/-!
# Extrinsic and intrinsic conversion of indexed vectors agree

Erasing a formed term to its raw judgment (`erase`) is an erasure of the fibred declaration into
the guarded one (`erasure`). Hence:

* the guarded conversion of two formed terms of one sort is their conversion at that sort
  (`bridge`, `bridge_tm`);
* a raw judgment is formed in the guarded conversion exactly when it is a formed term
  (`formed_iff`, `formed_tm_iff`).

**The guard is needed.** Untyped application and beta, together with the erasure of the guarded
conversion, identify `zeros zero` and `zeros one` (`formation_blind_collapse`): irrelevance
relates the two projections at the proposition `P ⇒ P ⇒ P`, an unguarded application feeds
them two vectors, and beta reads them apart. The declared conversion over application frames
collapses the same way (`conditionalConversion_collapses`). The guarded conversion relates the
two vectors at no type (`not_guarded_zeros_zero_one`), and no sort of the intrinsic carrier holds
both (`no_common_fibre`). Applying a projection to the two vectors is itself well formed, at
`vec zero` for the first projection and at `vec one` for the second, and computes there
(`misuse_first_conv`, `misuse_second_conv`); the irrelevance at `P ⇒ P ⇒ P` never reaches it.
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.FormationFibred.IndexedVectors

open Mettapedia.OSLF.Binding
open Mettapedia.Logic.Relation.DeclaredConversion
  (Frames ConditionalConversion conditionalConversion_equivalence conditionalConversion_congruent
    conditionalConversion_contains)
open Mettapedia.Logic.Relation.Guarded (GuardedConversion Formed)
open Mettapedia.Logic.Relation.Fibred

/-- Erase a formed term to its raw judgment. -/
def erase : (i : Index) → Fibre i → Judgment
  | .ix, i => .ix i
  | .ty, A => .ty A
  | .tm Γ A, t => .tm Γ t.1 A

theorem erase_injective :
    Function.Injective (fun p : (i : Index) × Fibre i => erase p.1 p.2) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ same
  cases i with
  | ix =>
      cases j with
      | ix => cases same; rfl
      | ty => cases same
      | tm _ _ => cases same
  | ty =>
      cases j with
      | ix => cases same
      | ty => cases same; rfl
      | tm _ _ => cases same
  | tm Γ A =>
      cases j with
      | ix => cases same
      | ty => cases same
      | tm Γ' A' =>
          obtain ⟨t, ht⟩ := a
          obtain ⟨t', ht'⟩ := b
          cases same
          rfl

theorem image_ix {R : SortedRel Fibre} {i i' : Ix} (h : image erase R (.ix i) (.ix i')) :
    R .ix i i' := by
  obtain ⟨k, a, b, ha, hb, r⟩ := h
  cases k with
  | ix => cases ha; cases hb; exact r
  | ty => cases ha
  | tm _ _ => cases ha

theorem image_ty {R : SortedRel Fibre} {A B : Ty} (h : image erase R (.ty A) (.ty B)) :
    R .ty A B := by
  obtain ⟨k, a, b, ha, hb, r⟩ := h
  cases k with
  | ix => cases ha
  | ty => cases ha; cases hb; exact r
  | tm _ _ => cases ha

theorem image_tm {R : SortedRel Fibre} {Γ : Cx} {A : Ty} {x y : Raw Γ}
    (h : image erase R (.tm Γ x A) (.tm Γ y A)) :
    ∃ x' y' : Fibre (.tm Γ A), x'.1 = x ∧ y'.1 = y ∧ R (.tm Γ A) x' y' := by
  obtain ⟨k, a, b, ha, hb, r⟩ := h
  cases k with
  | ix => cases ha
  | ty => cases ha
  | tm Γ' A' =>
      obtain ⟨a, ta⟩ := a
      obtain ⟨b, tb⟩ := b
      cases ha
      cases hb
      exact ⟨⟨_, ta⟩, ⟨_, tb⟩, rfl, rfl, r⟩

/-- **Erasing formed terms is an erasure of the fibred declaration into the guarded one.** -/
def erasure : Erasure guarded declaration where
  erase := erase
  injective := erase_injective
  formed := by
    intro i a
    cases i with
    | ix => exact Mettapedia.Logic.Relation.Guarded.contains (D := guarded) (RawLaw.ixFormed a)
    | ty => exact Mettapedia.Logic.Relation.Guarded.contains (D := guarded) (RawLaw.tyFormed a)
    | tm Γ A => exact formed_of_hasTy a.2
  lawLift := by
    intro i a b holds
    change Law _ i a b at holds
    cases holds with
    | plusZero j => exact RawLaw.plusZero j
    | plusSucc i j => exact RawLaw.plusSucc i j
    | @beta Γ A B b u x y hb hu hx hy =>
        show RawLaw _ (.tm Γ x.1 B) (.tm Γ y.1 B)
        rw [hx, hy]
        exact RawLaw.beta (formed_of_hasTy hb) (formed_of_hasTy hu)
    | irrel x y hp => exact RawLaw.irrel hp (formed_of_hasTy x.2) (formed_of_hasTy y.2)
    | @transport Γ A B x y x' y' hAB hxy hx hy =>
        show RawLaw _ (.tm Γ x'.1 B) (.tm Γ y'.1 B)
        rw [hx, hy]
        exact RawLaw.transport hAB hxy
    | @zerosCong Γ i i' x y hii hx hy =>
        show RawLaw _ (.tm Γ x.1 (.vec i)) (.tm Γ y.1 (.vec i))
        rw [hx, hy]
        exact RawLaw.zerosCong hii
  frameLift := by
    intro i j f
    cases f with
    | succ => exact ⟨RawFrame.succ, fun a => ⟨⟨a, rfl⟩, rfl⟩⟩
    | plusL k => exact ⟨RawFrame.plusL k, fun a => ⟨⟨a, rfl⟩, rfl⟩⟩
    | plusR k => exact ⟨RawFrame.plusR k, fun a => ⟨⟨a, rfl⟩, rfl⟩⟩
    | vec => exact ⟨RawFrame.vec, fun a => ⟨⟨a, rfl⟩, rfl⟩⟩
    | arrowL B => exact ⟨RawFrame.arrowL B, fun a => ⟨⟨a, rfl⟩, rfl⟩⟩
    | arrowR A => exact ⟨RawFrame.arrowR A, fun a => ⟨⟨a, rfl⟩, rfl⟩⟩
    | @appL Γ A B u =>
        refine ⟨RawFrame.appL B (atContext u.1), fun a => ⟨⟨Γ, a.1, A, rfl, ?_⟩, ?_⟩⟩
        · rw [atContext_self]
          exact formed_of_hasTy u.2
        · show Judgment.tm Γ (appT a.1 (atContext u.1 Γ)) B = Judgment.tm Γ (appT a.1 u.1) B
          rw [atContext_self]
    | @appR Γ A B f =>
        refine ⟨RawFrame.appR B (atContext f.1), fun a => ⟨⟨Γ, a.1, A, rfl, ?_⟩, ?_⟩⟩
        · rw [atContext_self]
          exact formed_of_hasTy f.2
        · show Judgment.tm Γ (appT (atContext f.1 Γ) a.1) B = Judgment.tm Γ (appT f.1 a.1) B
          rw [atContext_self]
    | @lamBody Γ A B => exact ⟨RawFrame.lamBody, fun a => ⟨⟨Γ, A, a.1, B, rfl⟩, rfl⟩⟩
  lawErase := by
    intro R le a b holds
    cases holds with
    | ixFormed i => exact ⟨.ix, i, i, rfl, rfl, .inr rfl⟩
    | tyFormed A => exact ⟨.ty, A, A, rfl, rfl, .inr rfl⟩
    | plusZero j => exact ⟨.ix, _, _, rfl, rfl, .inl (Law.plusZero j)⟩
    | plusSucc i j => exact ⟨.ix, _, _, rfl, rfl, .inl (Law.plusSucc i j)⟩
    | var v => exact ⟨.tm _ _, ⟨_, .var v⟩, ⟨_, .var v⟩, rfl, rfl, .inr rfl⟩
    | zeros i => exact ⟨.tm _ _, ⟨_, .zeros i⟩, ⟨_, .zeros i⟩, rfl, rfl, .inr rfl⟩
    | beta hb hu =>
        have tb := (guarded_tm (le _ _ hb)).2.2.1
        have tu := (guarded_tm (le _ _ hu)).2.2.1
        exact ⟨.tm _ _, ⟨_, .app (.lam tb) tu⟩, ⟨_, tb.instantiate tu⟩, rfl, rfl,
          .inl (Law.beta _ _ tb tu rfl rfl)⟩
    | irrel hp hx hy =>
        have tx := (guarded_tm (le _ _ hx)).2.2.1
        have ty := (guarded_tm (le _ _ hy)).2.2.1
        exact ⟨.tm _ _, ⟨_, tx⟩, ⟨_, ty⟩, rfl, rfl, .inl (Law.irrel _ _ hp)⟩
    | transport hAB hxy =>
        have types := guarded_ty (le _ _ hAB)
        obtain ⟨-, -, tx, ty⟩ := guarded_tm (le _ _ hxy)
        obtain ⟨x', y', hx', hy', related⟩ := image_tm hxy
        exact ⟨.tm _ _, ⟨_, tx.conv types⟩, ⟨_, ty.conv types⟩, rfl, rfl,
          .inl (Law.transport x' y' _ _ (image_ty hAB) related hx'.symm hy'.symm)⟩
    | zerosCong hii =>
        have indices := guarded_ix (le _ _ hii)
        exact ⟨.tm _ _, ⟨_, .zeros _⟩, ⟨_, .conv (.zeros _) (.vec (IxConv.symm indices))⟩, rfl, rfl,
          .inl (Law.zerosCong _ _ (image_ix hii) rfl rfl)⟩
  frameErase := by
    intro R le g i a b fitsA _ _
    cases g with
    | succ =>
        obtain ⟨k, hk⟩ := fitsA
        cases i with
        | ix => exact ⟨.ix, Frame.succ, rfl, rfl⟩
        | ty => cases hk
        | tm _ _ => cases hk
    | plusL j =>
        obtain ⟨k, hk⟩ := fitsA
        cases i with
        | ix => exact ⟨.ix, Frame.plusL j, rfl, rfl⟩
        | ty => cases hk
        | tm _ _ => cases hk
    | plusR i' =>
        obtain ⟨k, hk⟩ := fitsA
        cases i with
        | ix => exact ⟨.ix, Frame.plusR i', rfl, rfl⟩
        | ty => cases hk
        | tm _ _ => cases hk
    | vec =>
        obtain ⟨k, hk⟩ := fitsA
        cases i with
        | ix => exact ⟨.ty, Frame.vec, rfl, rfl⟩
        | ty => cases hk
        | tm _ _ => cases hk
    | arrowL B =>
        obtain ⟨k, hk⟩ := fitsA
        cases i with
        | ix => cases hk
        | ty => exact ⟨.ty, Frame.arrowL B, rfl, rfl⟩
        | tm _ _ => cases hk
    | arrowR A =>
        obtain ⟨k, hk⟩ := fitsA
        cases i with
        | ix => cases hk
        | ty => exact ⟨.ty, Frame.arrowR A, rfl, rfl⟩
        | tm _ _ => cases hk
    | appL B u =>
        obtain ⟨Γ, f, A, hk, hu⟩ := fitsA
        cases i with
        | ix => cases hk
        | ty => cases hk
        | tm Γ' C =>
            injection hk with sameContext _ sameType
            subst sameContext
            subst sameType
            have tu := (guarded_tm (le _ _ hu)).2.2.1
            exact ⟨.tm Γ' B, Frame.appL ⟨u Γ', tu⟩, rfl, rfl⟩
    | appR B f =>
        obtain ⟨Γ, u, A, hk, hf⟩ := fitsA
        cases i with
        | ix => cases hk
        | ty => cases hk
        | tm Γ' C =>
            injection hk with sameContext _ sameType
            subst sameContext
            subst sameType
            have tf := (guarded_tm (le _ _ hf)).2.2.1
            exact ⟨.tm Γ' B, Frame.appR ⟨f Γ', tf⟩, rfl, rfl⟩
    | lamBody =>
        obtain ⟨Γ, A, body, B, hk⟩ := fitsA
        cases i with
        | ix => cases hk
        | ty => cases hk
        | tm Γ' C =>
            injection hk with sameContext _ sameType
            subst sameContext
            subst sameType
            exact ⟨_, Frame.lamBody, rfl, rfl⟩

/-! ## The bridge -/

/-- **The bridge for indexed vectors**: the guarded conversion of two formed terms of one sort is
their conversion at that sort. -/
theorem bridge {i : Index} {a b : Fibre i} :
    GuardedConversion guarded (erase i a) (erase i b) ↔ Conversion declaration i a b :=
  erasure.bridge

/-- The bridge at a term sort. -/
theorem bridge_tm {Γ : Cx} {A : Ty} {t t' : Raw Γ} (ht : HasTy Γ t A) (ht' : HasTy Γ t' A) :
    GuardedConversion guarded (.tm Γ t A) (.tm Γ t' A) ↔
      Conversion declaration (.tm Γ A) ⟨t, ht⟩ ⟨t', ht'⟩ :=
  bridge (i := .tm Γ A) (a := ⟨t, ht⟩) (b := ⟨t', ht'⟩)

/-- **Formation is the carrier.** -/
theorem formed_iff {a : Judgment} :
    Formed guarded a ↔ ∃ (i : Index) (x : Fibre i), erase i x = a :=
  erasure.formed_iff

/-- A raw term judgment is formed in the guarded conversion exactly when it is formed. -/
theorem formed_tm_iff {Γ : Cx} {t : Raw Γ} {A : Ty} : Formed guarded (.tm Γ t A) ↔ HasTy Γ t A :=
  ⟨fun formed => (guarded_tm formed).2.2.1, formed_of_hasTy⟩

/-- The guarded conversion never changes sort. -/
theorem same_sort {i j : Index} {a : Fibre i} {b : Fibre j}
    (related : GuardedConversion guarded (erase i a) (erase j b)) : i = j :=
  erasure.same_sort related

/-! ## The guard is needed -/

/-- No sort of the intrinsic carrier holds both `zeros zero` and `zeros one`. -/
theorem no_common_fibre {Γ : Cx} {A : Ty} (x y : Fibre (.tm Γ A)) (hx : x.1 = zerosT .zero)
    (hy : y.1 = zerosT (.succ .zero)) : False :=
  not_hasTy_zeros_zero_one (hx ▸ x.2) (hy ▸ y.2)

theorem first_applied :
    inst (lamT (.var (.succ .zero)) : Term sig [()] ()) (zerosT (Δ := []) .zero) =
      lamT (zerosT .zero) := rfl

theorem first_finished :
    inst (zerosT .zero : Term sig [()] ()) (zerosT (Δ := []) (.succ .zero)) = zerosT .zero := rfl

theorem second_applied :
    inst (lamT (.var .zero) : Term sig [()] ()) (zerosT (Δ := []) .zero) = lamT (.var .zero) := rfl

theorem second_finished :
    inst (.var .zero : Term sig [()] ()) (zerosT (Δ := []) (.succ .zero)) =
      zerosT (.succ .zero) := rfl

/-- **Irrelevance read apart.** A congruence on closed raw terms that ignores formation and
contains beta identifies `zeros zero` and `zeros one` as soon as it relates the two
projections. -/
theorem collapse_of_irrelevant {R : Raw [] → Raw [] → Prop}
    (refl : ∀ t, R t t) (symm : ∀ {a b}, R a b → R b a)
    (trans : ∀ {a b c}, R a b → R b c → R a c)
    (app : ∀ {f f' u u'}, R f f' → R u u' → R (appT f u) (appT f' u'))
    (beta : ∀ (b : Term sig [()] ()) (u : Raw []), R (appT (lamT b) u) (inst b u))
    (irrelevant : R first second) :
    R (zerosT .zero) (zerosT (.succ .zero)) := by
  have one : R (misuse first) (zerosT .zero) := by
    have step₁ := beta (lamT (.var (.succ .zero))) (zerosT .zero)
    rw [first_applied] at step₁
    have step₂ := beta (zerosT .zero) (zerosT (.succ .zero))
    rw [first_finished] at step₂
    exact trans (app step₁ (refl _)) step₂
  have two : R (misuse second) (zerosT (.succ .zero)) := by
    have step₁ := beta (lamT (.var .zero)) (zerosT .zero)
    rw [second_applied] at step₁
    have step₂ := beta (.var .zero) (zerosT (.succ .zero))
    rw [second_finished] at step₂
    exact trans (app step₁ (refl _)) step₂
  have apart : R (misuse first) (misuse second) :=
    app (app irrelevant (refl _)) (refl _)
  exact trans (symm one) (trans apart two)

/-- **The formation-blind collapse.** A congruence on closed raw terms that ignores formation,
contains beta and contains the erasure of the guarded conversion identifies `zeros zero` and
`zeros one`, which the guarded conversion relates at no type. -/
theorem formation_blind_collapse {R : Raw [] → Raw [] → Prop}
    (refl : ∀ t, R t t) (symm : ∀ {a b}, R a b → R b a)
    (trans : ∀ {a b c}, R a b → R b c → R a c)
    (app : ∀ {f f' u u'}, R f f' → R u u' → R (appT f u) (appT f' u'))
    (beta : ∀ (b : Term sig [()] ()) (u : Raw []), R (appT (lamT b) u) (inst b u))
    (erasure : ∀ {t t' : Raw []} {A : Ty},
      GuardedConversion guarded (.tm [] t A) (.tm [] t' A) → R t t') :
    R (zerosT .zero) (zerosT (.succ .zero)) ∧
      ∀ A : Ty, ¬ GuardedConversion guarded (.tm [] (zerosT .zero) A)
        (.tm [] (zerosT (.succ .zero)) A) :=
  ⟨collapse_of_irrelevant refl symm trans app beta (erasure guarded_projections),
    fun _ => not_guarded_zeros_zero_one⟩

/-- The application frames of closed raw terms: the hole left or right of an application. -/
def appFrames : Frames (Raw []) where
  Frame := Raw [] ⊕ Raw []
  plug
    | .inl u, f => appT f u
    | .inr f, u => appT f u

/-- **The declared conversion cannot host the theory.** Its formation-blind form, a conditional
conversion closed under application frames, identifies `zeros zero` and `zeros one` as soon as its
laws contain beta and the irrelevance of the two projections. -/
theorem conditionalConversion_collapses
    (laws : (Raw [] → Raw [] → Prop) →o (Raw [] → Raw [] → Prop))
    (beta : ∀ (b : Term sig [()] ()) (u : Raw []),
      laws (ConditionalConversion appFrames laws) (appT (lamT b) u) (inst b u))
    (irrelevant : laws (ConditionalConversion appFrames laws) first second) :
    ConditionalConversion appFrames laws (zerosT .zero) (zerosT (.succ .zero)) := by
  have equivalence := conditionalConversion_equivalence (F := appFrames) laws
  have congruent := conditionalConversion_congruent (F := appFrames) laws
  refine collapse_of_irrelevant equivalence.refl equivalence.symm equivalence.trans ?_
    (fun b u => conditionalConversion_contains (F := appFrames) laws (beta b u))
    (conditionalConversion_contains (F := appFrames) laws irrelevant)
  intro f f' u u' sameF sameU
  exact equivalence.trans (congruent (.inl u) sameF) (congruent (.inr f') sameU)

/-! ## The applied projections are formed, and compute at their own types -/

/-- `vec zero ⇒ vec one ⇒ vec zero`, a type of the first projection. -/
abbrev firstVecType : Ty := .arrow (.vec .zero) (.arrow vecOne (.vec .zero))

/-- `vec zero ⇒ vec one ⇒ vec one`, a type of the second projection. -/
abbrev secondVecType : Ty := .arrow (.vec .zero) (.arrow vecOne vecOne)

theorem first_body_typed : HasTy [.vec .zero] (lamT (.var (.succ .zero))) (.arrow vecOne (.vec .zero)) :=
  .lam (.var (Γ := [vecOne, .vec .zero]) (.succ .zero))

theorem second_body_typed : HasTy [.vec .zero] (lamT (.var .zero)) (.arrow vecOne vecOne) :=
  .lam (.var (Γ := [vecOne, .vec .zero]) .zero)

theorem misuse_first_typed : HasTy [] (misuse first) (.vec .zero) :=
  .app (.app (.lam first_body_typed) (.zeros _)) (.zeros _)

theorem misuse_second_typed : HasTy [] (misuse second) vecOne :=
  .app (.app (.lam second_body_typed) (.zeros _)) (.zeros _)

/-- Positive: the first projection applied to the two vectors computes to `zeros zero` at
`vec zero`. -/
theorem misuse_first_conv :
    Conversion declaration (.tm [] (.vec .zero)) ⟨misuse first, misuse_first_typed⟩
      ⟨zerosT .zero, .zeros _⟩ := by
  have inner : Conversion declaration (.tm [] (.arrow vecOne (.vec .zero)))
      ⟨appT first (zerosT .zero), .app (.lam first_body_typed) (.zeros _)⟩
      ⟨lamT (zerosT .zero), .lam (.zeros _)⟩ :=
    contains (D := declaration)
      (Law.beta (b := lamT (.var (.succ .zero))) _ _ first_body_typed (.zeros _) rfl first_applied)
  have outer := frame (D := declaration) (Frame.appL (B := .vec .zero) ⟨zerosT (.succ .zero), .zeros _⟩) inner
  have last : Conversion declaration (.tm [] (.vec .zero))
      ⟨appT (lamT (zerosT .zero)) (zerosT (.succ .zero)), .app (.lam (.zeros _)) (.zeros _)⟩
      ⟨zerosT .zero, .zeros _⟩ :=
    contains (D := declaration)
      (Law.beta (A := vecOne) (b := zerosT .zero) _ _ (.zeros _) (.zeros _) rfl first_finished)
  exact trans outer last

/-- Positive: the second projection applied to the two vectors computes to `zeros one` at
`vec one`. -/
theorem misuse_second_conv :
    Conversion declaration (.tm [] vecOne) ⟨misuse second, misuse_second_typed⟩
      ⟨zerosT (.succ .zero), .zeros _⟩ := by
  have inner : Conversion declaration (.tm [] (.arrow vecOne vecOne))
      ⟨appT second (zerosT .zero), .app (.lam second_body_typed) (.zeros _)⟩
      ⟨lamT (.var .zero), .lam (.var (Γ := [vecOne]) .zero)⟩ :=
    contains (D := declaration)
      (Law.beta (b := lamT (.var .zero)) _ _ second_body_typed (.zeros _) rfl second_applied)
  have outer := frame (D := declaration) (Frame.appL (B := vecOne) ⟨zerosT (.succ .zero), .zeros _⟩) inner
  have last : Conversion declaration (.tm [] vecOne)
      ⟨appT (lamT (.var .zero)) (zerosT (.succ .zero)),
        .app (.lam (.var (Γ := [vecOne]) .zero)) (.zeros _)⟩
      ⟨zerosT (.succ .zero), .zeros _⟩ :=
    contains (D := declaration)
      (Law.beta (A := vecOne) (b := .var .zero) _ _ (.var (Γ := [vecOne]) .zero) (.zeros _) rfl
        second_finished)
  exact trans outer last

/-- The same computation in the guarded conversion, through the bridge. -/
theorem guarded_misuse_first :
    GuardedConversion guarded (.tm [] (misuse first) (.vec .zero)) (.tm [] (zerosT .zero) (.vec .zero)) :=
  (bridge_tm misuse_first_typed (.zeros _)).mpr misuse_first_conv

/-! ## Axiom audit -/

#print axioms erasure
#print axioms bridge
#print axioms bridge_tm
#print axioms formed_iff
#print axioms formed_tm_iff
#print axioms same_sort
#print axioms no_common_fibre
#print axioms formation_blind_collapse
#print axioms conditionalConversion_collapses
#print axioms misuse_first_conv
#print axioms misuse_second_conv
#print axioms guarded_misuse_first

end Mettapedia.GSLT.LanguageDef.FormationFibred.IndexedVectors
