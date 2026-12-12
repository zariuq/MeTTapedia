module

public import Mettapedia.Languages.Megalodon.RuleModuleLazyConv
public import Mettapedia.Languages.Megalodon.RuleModuleHolBridge

/-!
# Completeness of Lazy Conversion (`conv.lazy`) for Megalodon's Compiled Kernel

Building on `RuleModuleLazyConv.lean` (soundness + `normalizingGenEnv_of_wellTyped`) and
`RuleModuleHolBridge.lean` (`fullEta_arr`, `stepOrSub_fullEta_lam`, `stepOrSub_fullEta_arr`,
`stepOrSub_fullEta_app_arg`, `acc_stepOrSub_pair`), this file proves completeness of `conv.lazy`:

1. **Half 1 (No false negatives, `convLazy_false_not_econv`)**: if `ConvLazy env.tt a b .f` on
   well-typed `tmBindClosed` terms of the same type (or generalized propositions), then their
   delta-expansions are NOT `EConv`-convertible.
2. **Half 2 (Totality, `convLazy_total_plain` / `convLazy_total_genProp`)**: on any pair of
   well-typed `tmBindClosed` terms of the same type (or generalized propositions) in a well-typed
   ranked-acyclic theory, `ConvLazy env.tt a b r` holds for some `r : MBool`.
3. **Headline Theorems (`convLazy_complete_plain`, `convLazy_complete_genProp`,
   `convLazy_iff_normEq_plain`, `convLazy_iff_normEq_genProp`)**: `conv.lazy` accepts a well-typed
   pair if and only if they have the same full `β η δ` normal form under `tm.norm.tt`.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.RuleModuleLazyConvComplete

open Mettapedia.Languages.Megalodon.RuleModuleBindings
  (UNat MBool Cmp Name Tp Tm NatCmp NatEq NatAdd natCmp_iff natEq_iff natAdd_iff
    tpEq_iff tmEq_iff)
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.RuleModuleHolBridge
open Mettapedia.Logic
open Mettapedia.Logic.HOL hiding Ctx
open Mettapedia.Logic.HOL.ContextualTrinity (BetaStep)
open Mettapedia.Logic.HOL.BetaNormalization (Reduces ReducesStar)

/-! ## Section 1: `ETm` Inversion & Rigid-Head Preservation under `EConv` -/

theorem eConv_lam_left {u v : ETm} (h : EConv (.lam u) v) :
    EConv u (.app (eshift 0 1 v) (.db 0)) := by
  have h1 : EConv (.app (.lam (eshift 1 1 u)) (.db 0)) (.app (eshift 0 1 v) (.db 0)) :=
    eConv_app (by simpa [eshift, PolymorphicBetaEtaConfluence.pshift] using eConv_eshift (c := 0) (k := 1) h) .refl
  have hbeta : EConv (.app (.lam (eshift 1 1 u)) (.db 0)) u := by
    have hstep : EParBeta (.app (.lam (eshift 1 1 u)) (.db 0))
        (einst 0 (.db 0) (eshift 1 1 u)) := .beta (eParBeta_refl _) (eParBeta_refl _)
    have hcancel : einst 0 (.db 0) (eshift 1 1 u) = u := einst_db0_eshift1_gen 0 u
    rw [hcancel] at hstep
    exact .step (Or.inl hstep)
  exact .trans (.symm hbeta) h1

theorem eConv_lam_right {u v : ETm} (h : EConv u (.lam v)) :
    EConv (.app (eshift 0 1 u) (.db 0)) v :=
  .symm (eConv_lam_left (.symm h))

theorem eConv_lam_lam {u v : ETm} (h : EConv (.lam u) (.lam v)) : EConv u v := by
  have h1 := eConv_lam_left h
  have hbeta : EConv (.app (.lam (eshift 1 1 v)) (.db 0)) v := by
    have hstep : EParBeta (.app (.lam (eshift 1 1 v)) (.db 0))
        (einst 0 (.db 0) (eshift 1 1 v)) := .beta (eParBeta_refl _) (eParBeta_refl _)
    have hcancel : einst 0 (.db 0) (eshift 1 1 v) = v := einst_db0_eshift1_gen 0 v
    rw [hcancel] at hstep
    exact .step (Or.inl hstep)
  exact .trans (by simpa [eshift, PolymorphicBetaEtaConfluence.pshift] using h1) hbeta

theorem eConv_typeLam_left {u v : ETm} (h : EConv (.typeLam u) v) :
    EConv u (.typeApp (etshift 0 1 v) (.var .z)) := by
  have h1 : EConv (.typeApp (.typeLam (etshift 1 1 u)) (.var .z))
      (.typeApp (etshift 0 1 v) (.var .z)) :=
    eConv_typeApp (by simpa [etshift, PolymorphicBetaEtaConfluence.ptshift] using eConv_etshift (c := 0) (k := 1) h)
  have htbeta : EConv (.typeApp (.typeLam (etshift 1 1 u)) (.var .z)) u := by
    have hstep : EParBeta (.typeApp (.typeLam (etshift 1 1 u)) (.var .z))
        (etinst 0 (.var .z) (etshift 1 1 u)) := .tbeta (eParBeta_refl _)
    have hcancel : etinst 0 (.var .z) (etshift 1 1 u) = u := etinst_var0_etshift1_gen 0 u
    rw [hcancel] at hstep
    exact .step (Or.inl hstep)
  exact .trans (.symm htbeta) h1

theorem eConv_typeLam_right {u v : ETm} (h : EConv u (.typeLam v)) :
    EConv (.typeApp (etshift 0 1 u) (.var .z)) v :=
  .symm (eConv_typeLam_left (.symm h))

theorem eConv_typeLam_typeLam {u v : ETm} (h : EConv (.typeLam u) (.typeLam v)) : EConv u v := by
  have h1 := eConv_typeLam_left h
  have htbeta : EConv (.typeApp (.typeLam (etshift 1 1 v)) (.var .z)) v := by
    have hstep : EParBeta (.typeApp (.typeLam (etshift 1 1 v)) (.var .z))
        (etinst 0 (.var .z) (etshift 1 1 v)) := .tbeta (eParBeta_refl _)
    have hcancel : etinst 0 (.var .z) (etshift 1 1 v) = v := etinst_var0_etshift1_gen 0 v
    rw [hcancel] at hstep
    exact .step (Or.inl hstep)
  exact .trans (by simpa [etshift, PolymorphicBetaEtaConfluence.ptshift] using h1) htbeta

/-! ### Rigid-head preservation under `Relation.ReflTransGen EStep` -/

theorem eStep_imp_inv {p q v : ETm} (h : EStep (.imp p q) v) :
    ∃ p' q', v = .imp p' q' ∧ Relation.ReflTransGen EStep p p' ∧ Relation.ReflTransGen EStep q q' := by
  rcases h with hpb | he
  · cases hpb with
    | bin hp hq => exact ⟨_, _, rfl, .single (Or.inl hp), .single (Or.inl hq)⟩
  · cases he with
    | binL hp => exact ⟨_, _, rfl, .single (Or.inr hp), .refl⟩
    | binR hq => exact ⟨_, _, rfl, .refl, .single (Or.inr hq)⟩

theorem star_eStep_imp_inv {p q v : ETm} (h : Relation.ReflTransGen EStep (.imp p q) v) :
    ∃ p' q', v = .imp p' q' ∧ Relation.ReflTransGen EStep p p' ∧ Relation.ReflTransGen EStep q q' := by
  generalize hu : ETm.imp p q = u at h
  induction h generalizing p q with
  | refl => subst hu; exact ⟨p, q, rfl, .refl, .refl⟩
  | tail _ hstep ih =>
    obtain ⟨p1, q1, rfl, hp1, hq1⟩ := ih hu
    obtain ⟨p2, q2, rfl, hp2, hq2⟩ := eStep_imp_inv hstep
    exact ⟨p2, q2, rfl, Relation.ReflTransGen.trans hp1 hp2, Relation.ReflTransGen.trans hq1 hq2⟩

theorem eStep_all_inv {a : Tp} {b v : ETm} (h : EStep (.all a b) v) :
    ∃ b', v = .all a b' ∧ Relation.ReflTransGen EStep b b' := by
  rcases h with hpb | he
  · cases hpb with | bind hb => exact ⟨_, rfl, .single (Or.inl hb)⟩
  · cases he with | bind hb => exact ⟨_, rfl, .single (Or.inr hb)⟩

theorem star_eStep_all_inv {a : Tp} {b v : ETm} (h : Relation.ReflTransGen EStep (.all a b) v) :
    ∃ b', v = .all a b' ∧ Relation.ReflTransGen EStep b b' := by
  generalize hu : ETm.all a b = u at h
  induction h generalizing a b with
  | refl => subst hu; exact ⟨b, rfl, .refl⟩
  | tail _ hstep ih =>
    obtain ⟨b1, rfl, hb1⟩ := ih hu
    obtain ⟨b2, rfl, hb2⟩ := eStep_all_inv hstep
    exact ⟨b2, rfl, Relation.ReflTransGen.trans hb1 hb2⟩

theorem eStep_typeAll_inv {b v : ETm} (h : EStep (.typeAll b) v) :
    ∃ b', v = .typeAll b' ∧ Relation.ReflTransGen EStep b b' := by
  rcases h with hpb | he
  · cases hpb with | tbind hb => exact ⟨_, rfl, .single (Or.inl hb)⟩
  · cases he with | tbind hb => exact ⟨_, rfl, .single (Or.inr hb)⟩

theorem star_eStep_typeAll_inv {b v : ETm} (h : Relation.ReflTransGen EStep (.typeAll b) v) :
    ∃ b', v = .typeAll b' ∧ Relation.ReflTransGen EStep b b' := by
  generalize hu : ETm.typeAll b = u at h
  induction h generalizing b with
  | refl => subst hu; exact ⟨b, rfl, .refl⟩
  | tail _ hstep ih =>
    obtain ⟨b1, rfl, hb1⟩ := ih hu
    obtain ⟨b2, rfl, hb2⟩ := eStep_typeAll_inv hstep
    exact ⟨b2, rfl, Relation.ReflTransGen.trans hb1 hb2⟩

/-- An atomic head in `ETm` (never reduces at the root). -/
def IsEAtom : ETm → Prop
  | .db _ | .atom _ => True
  | _ => False

/-- An atomic head in `Tm` (`.db`, `.prim`, or `.named`). -/
def IsAtomHead : Tm → Prop
  | .db _ | .prim _ | .named _ => True
  | _ => False

theorem isEAtom_erase {h : Tm} (ha : IsAtomHead h) : IsEAtom (erase h) := by
  cases h <;> simp [IsAtomHead, IsEAtom, erase, ETm.named, ETm.prim] at ha ⊢

theorem erase_injective_on_atoms {h1 h2 : Tm}
    (ha1 : IsAtomHead h1) (ha2 : IsAtomHead h2) (heq : erase h1 = erase h2) : h1 = h2 := by
  cases h1 <;> cases h2 <;>
    simp [IsAtomHead, erase, ETm.named, ETm.prim] at ha1 ha2 heq ⊢
  · exact heq
  · exact heq
  · exact heq

/-- Erased spine argument. -/
inductive ESpArg
  | tm (x : ETm)
  | tp (a : Tp)
  deriving DecidableEq

/-- Erase a `Spine` to a list of `ESpArg`. -/
def eraseSpine : Spine → List ESpArg
  | .nil => []
  | .cons (.tm x) rest => .tm (erase x) :: eraseSpine rest
  | .cons (.tp a) rest => .tp a :: eraseSpine rest

/-- Rebuild an `ETm` from head `h` and erased spine `sp`. -/
def eSpRebuild (h : ETm) : List ESpArg → ETm
  | [] => h
  | .tm x :: rest => eSpRebuild (.app h x) rest
  | .tp a :: rest => eSpRebuild (.typeApp h a) rest

theorem erase_spRebuild (h : Tm) (sp : Spine) :
    erase (spRebuildFn h sp) = eSpRebuild (erase h) (eraseSpine sp) := by
  induction sp generalizing h with
  | nil => rfl
  | cons arg rest ih =>
    cases arg with
    | tm x => exact ih (.app h x)
    | tp a => exact ih (.typeApp h a)

/-- Relation lifted pointwise across two erased spines (equal `tp` args, `R`-related `tm` args). -/
inductive ESpRel (R : ETm → ETm → Prop) : List ESpArg → List ESpArg → Prop
  | nil : ESpRel R [] []
  | tm {x y : ETm} {ra rb : List ESpArg} :
      R x y → ESpRel R ra rb → ESpRel R (.tm x :: ra) (.tm y :: rb)
  | tp {a : Tp} {ra rb : List ESpArg} :
      ESpRel R ra rb → ESpRel R (.tp a :: ra) (.tp a :: rb)

theorem eSpRel_refl {R : ETm → ETm → Prop} (hrefl : ∀ x, R x x) :
    ∀ sp, ESpRel R sp sp
  | [] => .nil
  | .tm x :: rest => .tm (hrefl x) (eSpRel_refl hrefl rest)
  | .tp _ :: rest => .tp (eSpRel_refl hrefl rest)

theorem eSpRel_trans {R : ETm → ETm → Prop} (htrans : ∀ {x y z}, R x y → R y z → R x z) :
    ∀ {s1 s2 s3}, ESpRel R s1 s2 → ESpRel R s2 s3 → ESpRel R s1 s3
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .tm h1 hr1, .tm h2 hr2 => .tm (htrans h1 h2) (eSpRel_trans (R := R) htrans hr1 hr2)
  | _, _, _, .tp hr1, .tp hr2 => .tp (eSpRel_trans (R := R) htrans hr1 hr2)

theorem eSpRel_append {R : ETm → ETm → Prop} {s1 s2 t1 t2 : List ESpArg}
    (hs : ESpRel R s1 s2) (ht : ESpRel R t1 t2) : ESpRel R (s1 ++ t1) (s2 ++ t2) := by
  induction hs with
  | nil => exact ht
  | tm hx _ ih => exact .tm hx ih
  | tp _ ih => exact .tp ih

theorem eSpRebuild_append (h : ETm) (s1 s2 : List ESpArg) :
    eSpRebuild h (s1 ++ s2) = eSpRebuild (eSpRebuild h s1) s2 := by
  induction s1 generalizing h with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | tm x => exact ih (.app h x)
    | tp a => exact ih (.typeApp h a)

theorem eSpRebuild_ne_lam {h : ETm} (ha : IsEAtom h) (sp : List ESpArg) (b : ETm) :
    eSpRebuild h sp ≠ .lam b := by
  have hgen : ∀ (u : ETm) (r : List ESpArg), (∀ c, u ≠ .lam c) → eSpRebuild u r ≠ .lam b := by
    intro u r
    induction r generalizing u with
    | nil => intro hl h0; exact hl b h0
    | cons a' r' ihr =>
      intro _
      cases a' with
      | tm y => exact ihr (.app u y) (fun _ h0 => by cases h0)
      | tp a => exact ihr (.typeApp u a) (fun _ h0 => by cases h0)
  exact hgen h sp (by cases h <;> first | exact False.elim ha | (intro _ hc; cases hc))

theorem eSpRebuild_ne_typeLam {h : ETm} (ha : IsEAtom h) (sp : List ESpArg) (b : ETm) :
    eSpRebuild h sp ≠ .typeLam b := by
  have hgen : ∀ (u : ETm) (r : List ESpArg), (∀ c, u ≠ .typeLam c) → eSpRebuild u r ≠ .typeLam b := by
    intro u r
    induction r generalizing u with
    | nil => intro hl h0; exact hl b h0
    | cons a' r' ihr =>
      intro _
      cases a' with
      | tm y => exact ihr (.app u y) (fun _ h0 => by cases h0)
      | tp a => exact ihr (.typeApp u a) (fun _ h0 => by cases h0)
  exact hgen h sp (by cases h <;> first | exact False.elim ha | (intro _ hc; cases hc))

theorem eSpRebuild_ne_imp {h : ETm} (ha : IsEAtom h) (sp : List ESpArg) (p q : ETm) :
    eSpRebuild h sp ≠ .imp p q := by
  have hgen : ∀ (u : ETm) (r : List ESpArg), (∀ p' q', u ≠ .imp p' q') → eSpRebuild u r ≠ .imp p q := by
    intro u r
    induction r generalizing u with
    | nil => intro hl h0; exact hl p q h0
    | cons a' r' ihr =>
      intro _
      cases a' with
      | tm y => exact ihr (.app u y) (fun _ _ h0 => by cases h0)
      | tp a => exact ihr (.typeApp u a) (fun _ _ h0 => by cases h0)
  exact hgen h sp (by cases h <;> first | exact False.elim ha | (intro _ _ hc; cases hc))

theorem eSpRebuild_ne_all {h : ETm} (ha : IsEAtom h) (sp : List ESpArg) (a : Tp) (b : ETm) :
    eSpRebuild h sp ≠ .all a b := by
  have hgen : ∀ (u : ETm) (r : List ESpArg), (∀ a' b', u ≠ .all a' b') → eSpRebuild u r ≠ .all a b := by
    intro u r
    induction r generalizing u with
    | nil => intro hl h0; exact hl a b h0
    | cons a' r' ihr =>
      intro _
      cases a' with
      | tm y => exact ihr (.app u y) (fun _ _ h0 => by cases h0)
      | tp a => exact ihr (.typeApp u a) (fun _ _ h0 => by cases h0)
  exact hgen h sp (by cases h <;> first | exact False.elim ha | (intro _ _ hc; cases hc))

theorem eSpRebuild_ne_typeAll {h : ETm} (ha : IsEAtom h) (sp : List ESpArg) (b : ETm) :
    eSpRebuild h sp ≠ .typeAll b := by
  have hgen : ∀ (u : ETm) (r : List ESpArg), (∀ b', u ≠ .typeAll b') → eSpRebuild u r ≠ .typeAll b := by
    intro u r
    induction r generalizing u with
    | nil => intro hl h0; exact hl b h0
    | cons a' r' ihr =>
      intro _
      cases a' with
      | tm y => exact ihr (.app u y) (fun _ h0 => by cases h0)
      | tp a => exact ihr (.typeApp u a) (fun _ h0 => by cases h0)
  exact hgen h sp (by cases h <;> first | exact False.elim ha | (intro _ hc; cases hc))

/-- Structural injectivity of `eSpRebuild` on atomic heads. -/
theorem eSpRebuild_injective {h1 h2 : ETm} (ha1 : IsEAtom h1) (ha2 : IsEAtom h2)
    {s1 s2 : List ESpArg} (heq : eSpRebuild h1 s1 = eSpRebuild h2 s2) :
    h1 = h2 ∧ s1 = s2 := by
  induction s1 using List.reverseRecOn generalizing s2 with
  | nil =>
    cases s2 using List.reverseRecOn with
    | nil => exact ⟨heq, rfl⟩
    | append_singleton r2 arg2 =>
      rw [eSpRebuild_append] at heq
      cases arg2 with
      | tm x => simp [eSpRebuild] at heq; cases h1 <;> first | exact False.elim ha1 | cases heq
      | tp a => simp [eSpRebuild] at heq; cases h1 <;> first | exact False.elim ha1 | cases heq
  | append_singleton r1 arg1 ih =>
    rw [eSpRebuild_append] at heq
    cases s2 using List.reverseRecOn with
    | nil =>
      cases arg1 with
      | tm x => simp [eSpRebuild] at heq; cases h2 <;> first | exact False.elim ha2 | cases heq
      | tp a => simp [eSpRebuild] at heq; cases h2 <;> first | exact False.elim ha2 | cases heq
    | append_singleton r2 arg2 =>
      rw [eSpRebuild_append] at heq
      cases arg1 <;> cases arg2 <;> simp only [eSpRebuild] at heq
      · injection heq with hf hx
        obtain ⟨hh, hr⟩ := ih hf
        exact ⟨hh, by rw [hr, hx]⟩
      · cases heq
      · cases heq
      · injection heq with hf ha
        obtain ⟨hh, hr⟩ := ih hf
        exact ⟨hh, by rw [hr, ha]⟩

/-- One `EStep` out of an atom-headed spine preserves the head and spine shape. -/
theorem eStep_rigid_inv {h : ETm} (ha : IsEAtom h) (sp : List ESpArg) {v : ETm}
    (hs : EStep (eSpRebuild h sp) v) :
    ∃ sp', v = eSpRebuild h sp' ∧ ESpRel (Relation.ReflTransGen EStep) sp sp' := by
  induction sp using List.reverseRecOn generalizing v with
  | nil =>
    simp only [eSpRebuild] at hs
    rcases hs with hpb | he
    · cases h <;> first | exact False.elim ha | (cases hpb; exact ⟨[], rfl, .nil⟩)
    · cases h <;> first | exact False.elim ha | cases he
  | append_singleton r arg ih =>
    rw [eSpRebuild_append] at hs
    cases arg with
    | tm x =>
      simp only [eSpRebuild] at hs
      rcases hs with hpb | he
      · generalize hu : eSpRebuild h r = u at hpb
        cases hpb with
        | beta _ _ => exact absurd hu (eSpRebuild_ne_lam ha r _)
        | app hf hx =>
          rw [← hu] at hf
          obtain ⟨r', hr', hrel⟩ := ih (Or.inl hf)
          exact ⟨r' ++ [.tm _], by rw [eSpRebuild_append, ← hr']; rfl,
            eSpRel_append hrel (.tm (.single (Or.inl hx)) .nil)⟩
      · cases he with
        | appL hf =>
          obtain ⟨r', hr', hrel⟩ := ih (Or.inr hf)
          exact ⟨r' ++ [.tm x], by rw [eSpRebuild_append, ← hr']; rfl,
            eSpRel_append hrel (.tm .refl .nil)⟩
        | appR hx =>
          exact ⟨r ++ [.tm _], by rw [eSpRebuild_append]; rfl,
            eSpRel_append (eSpRel_refl (fun _ => .refl) r) (.tm (.single (Or.inr hx)) .nil)⟩
    | tp a =>
      simp only [eSpRebuild] at hs
      rcases hs with hpb | he
      · generalize hu : eSpRebuild h r = u at hpb
        cases hpb with
        | tbeta _ => exact absurd hu (eSpRebuild_ne_typeLam ha r _)
        | typeApp hf =>
          rw [← hu] at hf
          obtain ⟨r', hr', hrel⟩ := ih (Or.inl hf)
          exact ⟨r' ++ [.tp a], by rw [eSpRebuild_append, ← hr']; rfl,
            eSpRel_append hrel (.tp .nil)⟩
      · cases he with
        | typeApp hf =>
          obtain ⟨r', hr', hrel⟩ := ih (Or.inr hf)
          exact ⟨r' ++ [.tp a], by rw [eSpRebuild_append, ← hr']; rfl,
            eSpRel_append hrel (.tp .nil)⟩

theorem star_eStep_rigid_inv {h : ETm} (ha : IsEAtom h) (sp : List ESpArg) {v : ETm}
    (hs : Relation.ReflTransGen EStep (eSpRebuild h sp) v) :
    ∃ sp', v = eSpRebuild h sp' ∧ ESpRel (Relation.ReflTransGen EStep) sp sp' := by
  generalize hu : eSpRebuild h sp = u at hs
  induction hs generalizing sp with
  | refl => subst hu; exact ⟨sp, rfl, eSpRel_refl (fun _ => .refl) sp⟩
  | tail _ hstep ih =>
    obtain ⟨sp1, rfl, hrel1⟩ := ih sp hu
    obtain ⟨sp2, rfl, hrel2⟩ := eStep_rigid_inv ha sp1 hstep
    exact ⟨sp2, rfl, eSpRel_trans Relation.ReflTransGen.trans hrel1 hrel2⟩

/-! ### `EConv` rigidity and disjointness consequences -/

theorem eConv_imp_imp_inv {p1 q1 p2 q2 : ETm} (h : EConv (.imp p1 q1) (.imp p2 q2)) :
    EConv p1 p2 ∧ EConv q1 q2 := by
  obtain ⟨c, h1, h2⟩ := eConv_church_rosser h
  obtain ⟨p1', q1', rfl, hp1, hq1⟩ := star_eStep_imp_inv h1
  obtain ⟨p2', q2', heq, hp2, hq2⟩ := star_eStep_imp_inv h2
  injection heq with _ hp hq; subst hp; subst hq
  exact ⟨.trans (eConv_of_star hp1) (.symm (eConv_of_star hp2)),
         .trans (eConv_of_star hq1) (.symm (eConv_of_star hq2))⟩

theorem eConv_all_all_inv {a1 a2 : Tp} {b1 b2 : ETm} (h : EConv (.all a1 b1) (.all a2 b2)) :
    a1 = a2 ∧ EConv b1 b2 := by
  obtain ⟨c, h1, h2⟩ := eConv_church_rosser h
  obtain ⟨b1', rfl, hb1⟩ := star_eStep_all_inv h1
  obtain ⟨b2', heq, hb2⟩ := star_eStep_all_inv h2
  injection heq with _ ha hb; subst ha; subst hb
  exact ⟨rfl, .trans (eConv_of_star hb1) (.symm (eConv_of_star hb2))⟩

theorem eConv_typeAll_typeAll_inv {b1 b2 : ETm} (h : EConv (.typeAll b1) (.typeAll b2)) :
    EConv b1 b2 := by
  obtain ⟨c, h1, h2⟩ := eConv_church_rosser h
  obtain ⟨b1', rfl, hb1⟩ := star_eStep_typeAll_inv h1
  obtain ⟨b2', heq, hb2⟩ := star_eStep_typeAll_inv h2
  injection heq with _ hb; subst hb
  exact .trans (eConv_of_star hb1) (.symm (eConv_of_star hb2))

theorem eConv_imp_not_all {p q b : ETm} {a : Tp} : ¬ EConv (.imp p q) (.all a b) := by
  intro h
  obtain ⟨c, h1, h2⟩ := eConv_church_rosser h
  obtain ⟨_, _, rfl, _, _⟩ := star_eStep_imp_inv h1
  obtain ⟨_, heq, _⟩ := star_eStep_all_inv h2
  cases heq

theorem eConv_imp_not_typeAll {p q b : ETm} : ¬ EConv (.imp p q) (.typeAll b) := by
  intro h
  obtain ⟨c, h1, h2⟩ := eConv_church_rosser h
  obtain ⟨_, _, rfl, _, _⟩ := star_eStep_imp_inv h1
  obtain ⟨_, heq, _⟩ := star_eStep_typeAll_inv h2
  cases heq

theorem eConv_all_not_typeAll {a : Tp} {b1 b2 : ETm} : ¬ EConv (.all a b1) (.typeAll b2) := by
  intro h
  obtain ⟨c, h1, h2⟩ := eConv_church_rosser h
  obtain ⟨_, rfl, _⟩ := star_eStep_all_inv h1
  obtain ⟨_, heq, _⟩ := star_eStep_typeAll_inv h2
  cases heq

theorem eConv_imp_not_rigid {p q h0 : ETm} (ha : IsEAtom h0) (sp : List ESpArg) :
    ¬ EConv (.imp p q) (eSpRebuild h0 sp) := by
  intro h
  obtain ⟨c, h1, h2⟩ := eConv_church_rosser h
  obtain ⟨p', q', rfl, _, _⟩ := star_eStep_imp_inv h1
  obtain ⟨sp', heq, _⟩ := star_eStep_rigid_inv ha sp h2
  exact eSpRebuild_ne_imp ha sp' p' q' heq.symm

theorem eConv_all_not_rigid {a : Tp} {b h0 : ETm} (ha : IsEAtom h0) (sp : List ESpArg) :
    ¬ EConv (.all a b) (eSpRebuild h0 sp) := by
  intro h
  obtain ⟨c, h1, h2⟩ := eConv_church_rosser h
  obtain ⟨b', rfl, _⟩ := star_eStep_all_inv h1
  obtain ⟨sp', heq, _⟩ := star_eStep_rigid_inv ha sp h2
  exact eSpRebuild_ne_all ha sp' a b' heq.symm

theorem eConv_typeAll_not_rigid {b h0 : ETm} (ha : IsEAtom h0) (sp : List ESpArg) :
    ¬ EConv (.typeAll b) (eSpRebuild h0 sp) := by
  intro h
  obtain ⟨c, h1, h2⟩ := eConv_church_rosser h
  obtain ⟨b', rfl, _⟩ := star_eStep_typeAll_inv h1
  obtain ⟨sp', heq, _⟩ := star_eStep_rigid_inv ha sp h2
  exact eSpRebuild_ne_typeAll ha sp' b' heq.symm

private theorem eSpRel_join_eConv {s1 s2 c : List ESpArg}
    (h1 : ESpRel (Relation.ReflTransGen EStep) s1 c) (h2 : ESpRel (Relation.ReflTransGen EStep) s2 c) :
    ESpRel EConv s1 s2 := by
  induction h1 generalizing s2 with
  | nil => cases h2; exact .nil
  | tm hx _ ih =>
    cases h2 with
    | tm hy hr2 => exact .tm (.trans (eConv_of_star hx) (.symm (eConv_of_star hy))) (ih hr2)
  | tp _ ih =>
    cases h2 with
    | tp hr2 => exact .tp (ih hr2)

theorem eConv_rigid_rigid_inv {h1 h2 : ETm} (ha1 : IsEAtom h1) (ha2 : IsEAtom h2)
    {s1 s2 : List ESpArg} (h : EConv (eSpRebuild h1 s1) (eSpRebuild h2 s2)) :
    h1 = h2 ∧ ESpRel EConv s1 s2 := by
  obtain ⟨c, hc1, hc2⟩ := eConv_church_rosser h
  obtain ⟨s1', rfl, hr1⟩ := star_eStep_rigid_inv ha1 s1 hc1
  obtain ⟨s2', heq, hr2⟩ := star_eStep_rigid_inv ha2 s2 hc2
  obtain ⟨hh, hs⟩ := eSpRebuild_injective ha1 ha2 heq
  subst hh; subst hs
  exact ⟨rfl, eSpRel_join_eConv hr1 hr2⟩

/-! ## Section 2: Half 1 — No False Negatives (`convLazy_false_not_econv`) -/

/-- Unified typing predicate for two terms compared by `conv.lazy`: either both well-typed at
the same `Tp`, or both generalized propositions. -/
inductive SameTypedPair (env : TermEnv) (ts : TpList) (a b : Tm) : Prop
  | plain {ty : Tp} : TmPlainInfer env ts a ty → TmPlainInfer env ts b ty → SameTypedPair env ts a b
  | genProp : TmGenProp env ts a → TmGenProp env ts b → SameTypedPair env ts a b

/-- Every `WhnfPeel` + `WhClassOf` yielding `.neu h sp` on a well-typed term has an atomic head
`h` (`.db`, `.prim`, or `.named`). -/
theorem whnfPeel_neu_isAtomHead_plain {env : TermEnv} {ts : TpList} {m : Tm} {sp : Spine}
    {hw : Tm} {spw : Spine} {ty : Tp}
    (hpeel : WhnfPeel m sp (.wh hw spw)) (hc : WhClassOf (.wh hw spw) (.neu hw spw))
    (hi : TmPlainInfer env ts (spRebuildFn hw spw) ty) :
    IsAtomHead hw := by
  -- Extract head type of `hw` from `TmPlainInfer env ts (spRebuildFn hw spw) ty`.
  have hhead : ∀ {h : Tm} {s : Spine} {t : Tp},
      TmPlainInfer env ts (spRebuildFn h s) t →
      (s = .nil ∨
        (∃ x rest, s = .cons (.tm x) rest ∧ ∃ a b, TmPlainInfer env ts h (.arr a b)) ∨
        (∃ a rest, s = .cons (.tp a) rest ∧ ∃ b, TmPlainInfer env ts h (.all b))) := by
    intro h s t hs
    cases s with
    | nil => exact Or.inl rfl
    | cons arg rest =>
      have hprefix : ∀ {u : Tm} {r : Spine} {t0 : Tp},
          TmPlainInfer env ts (spRebuildFn u r) t0 → ∃ t1, TmPlainInfer env ts u t1 := by
        intro u r
        induction r generalizing u with
        | nil => intro t0 hu; exact ⟨t0, hu⟩
        | cons a' r' ihr =>
          intro t0 hu
          cases a' with
          | tm x =>
            obtain ⟨t1, h1⟩ := ihr hu
            cases h1 with | app hf _ => exact ⟨_, hf⟩
          | tp a =>
            obtain ⟨t1, h1⟩ := ihr hu
            cases h1 with | typeApp _ hf => exact ⟨_, hf⟩
      cases arg with
      | tm x =>
        obtain ⟨t1, h1⟩ := hprefix (u := .app h x) (r := rest) hs
        cases h1 with | app hf _ => exact Or.inr (Or.inl ⟨x, rest, rfl, _, _, hf⟩)
      | tp a =>
        obtain ⟨t1, h1⟩ := hprefix (u := .typeApp h a) (r := rest) hs
        cases h1 with | typeApp _ hf => exact Or.inr (Or.inr ⟨a, rest, rfl, _, hf⟩)
  generalize hw_eq : Whnf.wh hw spw = w at hpeel
  induction hpeel with
  | app _ ih => exact ih hw_eq
  | typeApp _ ih => exact ih hw_eq
  | lamBeta _ _ ih => exact ih hw_eq
  | tlamBeta _ _ ih => exact ih hw_eq
  | db | named | prim => cases hw_eq; trivial
  | lamNil => cases hw_eq; cases hc
  | tlamNil => cases hw_eq; cases hc
  | lamTp =>
    cases hw_eq
    rcases hhead hi with h0 | ⟨_, _, h0, _⟩ | ⟨_, _, _, _, hlam⟩
    · cases h0
    · cases h0
    · cases hlam
  | tlamTm =>
    cases hw_eq
    rcases hhead hi with h0 | ⟨_, _, _, _, _, htlam⟩ | ⟨_, _, h0, _⟩
    · cases h0
    · cases htlam
    · cases h0
  | imp =>
    cases hw_eq
    cases spw with
    | nil => cases hc
    | cons arg rest =>
      rcases hhead hi with h0 | ⟨_, _, _, _, _, himp⟩ | ⟨_, _, _, _, himp⟩
      · cases h0
      · cases himp
      · cases himp
  | all =>
    cases hw_eq
    cases spw with
    | nil => cases hc
    | cons arg rest =>
      rcases hhead hi with h0 | ⟨_, _, _, _, _, hall⟩ | ⟨_, _, _, _, hall⟩
      · cases h0
      · cases hall
      · cases hall
  | typeAll =>
    cases hw_eq
    cases spw with
    | nil => cases hc
    | cons arg rest =>
      rcases hhead hi with h0 | ⟨_, _, _, _, _, htall⟩ | ⟨_, _, _, _, htall⟩
      · cases h0
      · cases htall
      · cases htall

theorem whnfPeel_neu_isAtomHead_genProp {env : TermEnv} {ts : TpList} {m : Tm} {sp : Spine}
    {hw : Tm} {spw : Spine}
    (hpeel : WhnfPeel m sp (.wh hw spw)) (hc : WhClassOf (.wh hw spw) (.neu hw spw))
    (hg : TmGenProp env ts (spRebuildFn hw spw)) :
    IsAtomHead hw := by
  cases spw with
  | nil =>
    cases hc with
    | db | named | prim => trivial
    | app =>
      -- `WhnfPeel` never ends with head `.app`.
      generalize hw_eq : Whnf.wh _ Spine.nil = w at hpeel
      induction hpeel with
      | app _ ih => exact ih hw_eq
      | typeApp _ ih => exact ih hw_eq
      | lamBeta _ _ ih => exact ih hw_eq
      | tlamBeta _ _ ih => exact ih hw_eq
      | _ => cases hw_eq
    | typeApp =>
      generalize hw_eq : Whnf.wh _ Spine.nil = w at hpeel
      induction hpeel with
      | app _ ih => exact ih hw_eq
      | typeApp _ ih => exact ih hw_eq
      | lamBeta _ _ ih => exact ih hw_eq
      | tlamBeta _ _ ih => exact ih hw_eq
      | _ => cases hw_eq
  | cons arg rest =>
    have hinf : TmPlainInfer env ts (spRebuildFn hw (.cons arg rest)) .prop := by
      cases arg with
      | tm x =>
        exact tmPlainInfer_of_genProp_spRebuild_nonPropHead
          (m := .app hw x) (s := rest)
          (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h) hg
      | tp a =>
        exact tmPlainInfer_of_genProp_spRebuild_nonPropHead
          (m := .typeApp hw a) (s := rest)
          (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h) hg
    exact whnfPeel_neu_isAtomHead_plain hpeel hc hinf

/-- Every non-`defn` atomic head expands to itself under `TmDeltaTT`. -/
theorem tmDeltaTT_self_of_not_defn {tt : TermTrie} {h : Tm} {info : TermRanked}
    (ha : IsAtomHead h) (hinfo : TmDefInfo tt h info)
    (hnot : ∀ rk a b, info ≠ .defn rk a b) :
    TmDeltaTT tt h h := by
  cases h with
  | db _ => exact .db
  | prim _ => exact .prim
  | named n =>
    cases hinfo with
    | named hg =>
      have hrk := ttGetRanked_iff.mp hg
      cases hget : ttGetFn tt n with
      | absent => exact .named (ttGet_iff.mpr hget.symm) .absent
      | param a => exact .named (ttGet_iff.mpr hget.symm) .param
      | defn a b =>
        obtain ⟨rk, hr⟩ := ttGetFn_def_imp_ttGetRankedFn hget
        rw [hr] at hrk
        exact absurd hrk (hnot rk a b)
  | app _ _ | lam _ _ | imp _ _ | all _ _ | typeApp _ _ | typeLam _ | typeAll _ => cases ha

theorem sameTypedPair_whnfPeel {env : TermEnv} (henv : WellTypedEnv env)
    {ts : TpList} {a b : Tm} {ha hb : Tm} {sa sb : Spine}
    (hpa : WhnfPeel a .nil (.wh ha sa)) (hpb : WhnfPeel b .nil (.wh hb sb))
    (hbca : tmBindClosed a = true) (hbcb : tmBindClosed b = true)
    (htp : SameTypedPair env ts a b) :
    SameTypedPair env ts (spRebuildFn ha sa) (spRebuildFn hb sb) := by
  cases htp with
  | plain hia hib =>
    exact .plain (whnfPeel_preserves_plainInfer henv hpa hbca hia)
                 (whnfPeel_preserves_plainInfer henv hpb hbcb hib)
  | genProp hga hgb =>
    exact .genProp (whnfPeel_preserves_genProp henv hpa hbca hga)
                   (whnfPeel_preserves_genProp henv hpb hbcb hgb)

theorem sameTypedPair_plain_of_atoms {env : TermEnv} {ts : TpList}
    {ha hb : Tm} {sa sb : Spine}
    (haa : IsAtomHead ha) (hab : IsAtomHead hb)
    (htp : SameTypedPair env ts (spRebuildFn ha sa) (spRebuildFn hb sb)) :
    ∃ ty, TmPlainInfer env ts (spRebuildFn ha sa) ty ∧
          TmPlainInfer env ts (spRebuildFn hb sb) ty := by
  cases htp with
  | plain hia hib => exact ⟨_, hia, hib⟩
  | genProp hga hgb =>
    have hna : (∀ p q, ha ≠ .imp p q) ∧ (∀ a b, ha ≠ .all a b) ∧ (∀ b, ha ≠ .typeAll b) := by
      cases ha <;> first
        | exact False.elim haa
        | exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
    have hnb : (∀ p q, hb ≠ .imp p q) ∧ (∀ a b, hb ≠ .all a b) ∧ (∀ b, hb ≠ .typeAll b) := by
      cases hb <;> first
        | exact False.elim hab
        | exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
    exact ⟨.prop,
      tmPlainInfer_of_genProp_spRebuild_nonPropHead hna.1 hna.2.1 hna.2.2 hga,
      tmPlainInfer_of_genProp_spRebuild_nonPropHead hnb.1 hnb.2.1 hnb.2.2 hgb⟩

/-- Well-typed spine argument typing along a shared head type `tyH`. -/
inductive SpineTyped (env : TermEnv) (ts : TpList) : Tp → Spine → Prop
  | nil {ty : Tp} : SpineTyped env ts ty .nil
  | tm {a b : Tp} {x : Tm} {rest : Spine} :
      TmPlainInfer env ts x a → SpineTyped env ts b rest →
      SpineTyped env ts (.arr a b) (.cons (.tm x) rest)
  | tp {a b : Tp} {rest : Spine} :
      tpPlainShape a = true → SpineTyped env ts (tpInst 0 a b) rest →
      SpineTyped env ts (.all b) (.cons (.tp a) rest)

theorem spineTyped_of_spRebuild {env : TermEnv} {ts : TpList} {h : Tm} {sp : Spine} {ty : Tp}
    (hi : TmPlainInfer env ts (spRebuildFn h sp) ty) :
    ∃ tyH, TmPlainInfer env ts h tyH ∧ SpineTyped env ts tyH sp := by
  induction sp generalizing h with
  | nil => exact ⟨ty, hi, .nil⟩
  | cons arg rest ih =>
    cases arg with
    | tm x =>
      obtain ⟨tyH, hfx, hrest⟩ := ih hi
      cases hfx with
      | app hf hx => exact ⟨_, hf, .tm hx hrest⟩
    | tp a =>
      obtain ⟨tyH, hfa, hrest⟩ := ih hi
      cases hfa with
      | typeApp ha hf => exact ⟨_, hf, .tp ha hrest⟩

/-- Unfolding a `defn` head `h = .named n` preserves `SameTypedPair` on the left. -/
theorem sameTypedPair_unfold_left {env : TermEnv} (henv : WellTypedEnv env)
    {ts : TpList} {h : Tm} {sp : Spine} {rk : UNat} {a : Tp} {body rhs : Tm}
    (hinfo : TmDefInfo env.tt h (.defn rk a body))
    (htp : SameTypedPair env ts (spRebuildFn h sp) rhs) :
    SameTypedPair env ts (spRebuildFn body sp) rhs := by
  obtain ⟨n, rfl, hget⟩ := tmDefInfo_def_unfold hinfo
  have ⟨_, _, _, _, _, hinf_b⟩ := henv.defs_ok n a body hget
  have hrep : ∀ {ty0 : Tp}, TmPlainInfer env ts (spRebuildFn (.named n) sp) ty0 →
      TmPlainInfer env ts (spRebuildFn body sp) ty0 := fun hi =>
    tmPlainInfer_spRebuild_replace (fun _ hn => by
      cases hn with
      | named hg0 hi0 =>
        rw [hget] at hg0; subst hg0; cases hi0
        exact tmPlainInfer_append (ts1 := .nil) (ts2 := ts) (tmPlainInfer_of_inferEnv hinf_b)) hi
  cases htp with
  | plain hia hib => exact .plain (hrep hia) hib
  | genProp hga hgb =>
    have hinf_n := tmPlainInfer_of_genProp_spRebuild_named hga
    exact .genProp (.ofInfer (hrep hinf_n)) hgb

theorem sameTypedPair_unfold_right {env : TermEnv} (henv : WellTypedEnv env)
    {ts : TpList} {lhs h : Tm} {sp : Spine} {rk : UNat} {a : Tp} {body : Tm}
    (hinfo : TmDefInfo env.tt h (.defn rk a body))
    (htp : SameTypedPair env ts lhs (spRebuildFn h sp)) :
    SameTypedPair env ts lhs (spRebuildFn body sp) := by
  obtain ⟨n, rfl, hget⟩ := tmDefInfo_def_unfold hinfo
  have ⟨_, _, _, _, _, hinf_b⟩ := henv.defs_ok n a body hget
  have hrep : ∀ {ty0 : Tp}, TmPlainInfer env ts (spRebuildFn (.named n) sp) ty0 →
      TmPlainInfer env ts (spRebuildFn body sp) ty0 := fun hi =>
    tmPlainInfer_spRebuild_replace (fun _ hn => by
      cases hn with
      | named hg0 hi0 =>
        rw [hget] at hg0; subst hg0; cases hi0
        exact tmPlainInfer_append (ts1 := .nil) (ts2 := ts) (tmPlainInfer_of_inferEnv hinf_b)) hi
  cases htp with
  | plain hia hib => exact .plain hia (hrep hib)
  | genProp hga hgb =>
    have hinf_n := tmPlainInfer_of_genProp_spRebuild_named hgb
    exact .genProp hga (.ofInfer (hrep hinf_n))

/-- Predicate asserting that if a `WhClass` is neutral `.neu h s`, then `h` is an atomic head. -/
def WhClassAtom (c : WhClass) : Prop :=
  ∀ {h s}, c = .neu h s → IsAtomHead h

theorem whClass_atom_of_peel {env : TermEnv} {ts : TpList} {m : Tm} {sp : Spine}
    {w : Whnf} {c : WhClass}
    (hpeel : WhnfPeel m sp w) (hc : WhClassOf w c)
    (htp : (∃ ty, TmPlainInfer env ts (whClassToTm c) ty) ∨ TmGenProp env ts (whClassToTm c)) :
    WhClassAtom c := by
  intro h s hceq
  subst hceq
  cases w with
  | wh hw spw =>
    have heq : hw = h ∧ spw = s := by cases hc <;> exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := heq
    rcases htp with ⟨ty, hi⟩ | hg
    · exact whnfPeel_neu_isAtomHead_plain hpeel hc hi
    · exact whnfPeel_neu_isAtomHead_genProp hpeel hc hg

theorem tmDeltaTT_unfold_spRebuild {tt : TermTrie} {h : Tm} {sp : Spine}
    {rk : UNat} {a : Tp} {body d : Tm}
    (hinfo : TmDefInfo tt h (.defn rk a body))
    (hd : TmDeltaTT tt (spRebuildFn h sp) d) :
    TmDeltaTT tt (spRebuildFn body sp) d := by
  obtain ⟨n, rfl, hget⟩ := tmDefInfo_def_unfold hinfo
  exact tmDeltaTT_spRebuild_replace (fun dh hh => (tmDeltaTT_named_unfold hget).mp hh) hd

theorem bindClosed_unfold_spRebuild {env : TermEnv} (henv : WellTypedEnv env)
    {h : Tm} {sp : Spine} {rk : UNat} {a : Tp} {body : Tm}
    (hinfo : TmDefInfo env.tt h (.defn rk a body))
    (hbc : tmBindClosed (spRebuildFn h sp) = true) :
    tmBindClosed (spRebuildFn body sp) = true := by
  obtain ⟨n, rfl, hget⟩ := tmDefInfo_def_unfold hinfo
  have ⟨_, _, _, _, hprot, _⟩ := henv.defs_ok n a body hget
  rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hbc ⊢
  exact ⟨tmBindClosed_of_prot hprot, hbc.2⟩

/-- Helper: `SameTypedPair` rules out mismatched constructor classes (`lam` vs `tlam`/`imp`/`all`/`tall`
and `tlam` vs `imp`/`all`/`tall`). -/
private theorem sameTypedPair_not_lam_tlam {env : TermEnv} {ts : TpList} {ta : Tp} {ba bb : Tm}
    (h : SameTypedPair env ts (.lam ta ba) (.typeLam bb)) : False := by
  cases h with
  | plain hia hib => cases hia; cases hib
  | genProp hga _ => cases hga with | ofInfer hia => cases hia

private theorem sameTypedPair_not_lam_imp {env : TermEnv} {ts : TpList} {ta : Tp} {ba p q : Tm}
    (h : SameTypedPair env ts (.lam ta ba) (.imp p q)) : False := by
  cases h with
  | plain hia hib => cases hia; cases hib
  | genProp hga _ => cases hga with | ofInfer hia => cases hia

private theorem sameTypedPair_not_lam_all {env : TermEnv} {ts : TpList} {ta tb : Tp} {ba bb : Tm}
    (h : SameTypedPair env ts (.lam ta ba) (.all tb bb)) : False := by
  cases h with
  | plain hia hib => cases hia; cases hib
  | genProp hga _ => cases hga with | ofInfer hia => cases hia

private theorem sameTypedPair_not_lam_tall {env : TermEnv} {ts : TpList} {ta : Tp} {ba bb : Tm}
    (h : SameTypedPair env ts (.lam ta ba) (.typeAll bb)) : False := by
  cases h with
  | plain _ hib => cases hib
  | genProp hga _ => cases hga with | ofInfer hia => cases hia

private theorem sameTypedPair_not_tlam_imp {env : TermEnv} {ts : TpList} {ba p q : Tm}
    (h : SameTypedPair env ts (.typeLam ba) (.imp p q)) : False := by
  cases h with
  | plain hia hib => cases hia; cases hib
  | genProp hga _ => cases hga with | ofInfer hia => cases hia

private theorem sameTypedPair_not_tlam_all {env : TermEnv} {ts : TpList} {ba : Tm} {tb : Tp} {bb : Tm}
    (h : SameTypedPair env ts (.typeLam ba) (.all tb bb)) : False := by
  cases h with
  | plain hia hib => cases hia; cases hib
  | genProp hga _ => cases hga with | ofInfer hia => cases hia

private theorem sameTypedPair_not_tlam_tall {env : TermEnv} {ts : TpList} {ba bb : Tm}
    (h : SameTypedPair env ts (.typeLam ba) (.typeAll bb)) : False := by
  cases h with
  | plain _ hib => cases hib
  | genProp hga _ => cases hga with | ofInfer hia => cases hia

private theorem sameTypedPair_symm {env : TermEnv} {ts : TpList} {a b : Tm}
    (h : SameTypedPair env ts a b) : SameTypedPair env ts b a := by
  cases h with
  | plain ha hb => exact .plain hb ha
  | genProp ha hb => exact .genProp hb ha

private theorem sameTypedPair_left_ok {env : TermEnv} {ts : TpList} {a b : Tm}
    (h : SameTypedPair env ts a b) :
    (∃ ty, TmPlainInfer env ts a ty) ∨ TmGenProp env ts a := by
  cases h with
  | plain ha _ => exact Or.inl ⟨_, ha⟩
  | genProp ha _ => exact Or.inr ha

private theorem sameTypedPair_right_ok {env : TermEnv} {ts : TpList} {a b : Tm}
    (h : SameTypedPair env ts a b) :
    (∃ ty, TmPlainInfer env ts b ty) ∨ TmGenProp env ts b :=
  sameTypedPair_left_ok (sameTypedPair_symm h)

/- **Half 1 (No False Negatives)**: if `conv.lazy` returns `.f` on well-typed `tmBindClosed`
terms of the same type (or generalized propositions), then their delta-expansions are NOT
`EConv`-convertible. -/
mutual
  theorem convLazy_false_not_econv {env : TermEnv} (henv : WellTypedEnv env)
      {ts : TpList} {a b : Tm} {r : MBool} (h : ConvLazy env.tt a b r) (hr : r = .f)
      (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
      (htp : SameTypedPair env ts a b)
      {da db : Tm} (hda : TmDeltaTT env.tt a da) (hdb : TmDeltaTT env.tt b db)
      (hec : EConv (erase da) (erase db)) : False := by
    match h with
    | .mk _ hne =>
      exact convLazyNe_false_not_econv henv hne hr hpa hpb htp hda hdb hec
  termination_by structural h

  theorem convLazyNe_false_not_econv {env : TermEnv} (henv : WellTypedEnv env)
      {ts : TpList} {e : MBool} {a b : Tm} {r : MBool} (h : ConvLazyNe env.tt e a b r) (hr : r = .f)
      (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
      (htp : SameTypedPair env ts a b)
      {da db : Tm} (hda : TmDeltaTT env.tt a da) (hdb : TmDeltaTT env.tt b db)
      (hec : EConv (erase da) (erase db)) : False := by
    match h with
    | .eq => cases hr
    | .ne (wa := .wh ha sa) (wb := .wh hb sb) (.mk hpa0) (.mk hpb0) hca hcb hcls =>
      obtain ⟨hpa', da', hda', hconva⟩ := whnfPeel_sound henv.closedProtDefs hpa0 hpa hda
      obtain ⟨hpb', db', hdb', hconvb⟩ := whnfPeel_sound henv.closedProtDefs hpb0 hpb hdb
      have htp' := sameTypedPair_whnfPeel henv hpa0 hpb0 hpa hpb htp
      rw [← whClassOf_tm hca] at hpa' hda' htp'
      rw [← whClassOf_tm hcb] at hpb' hdb' htp'
      have hat_a : WhClassAtom _ := whClass_atom_of_peel hpa0 hca (sameTypedPair_left_ok htp')
      have hat_b : WhClassAtom _ := whClass_atom_of_peel hpb0 hcb (sameTypedPair_right_ok htp')
      exact convCls_false_not_econv henv hcls hr hpa' hpb' htp' hat_a hat_b hda' hdb'
        (.trans (.symm hconva) (.trans hec hconvb))
  termination_by structural h

  theorem convGuard_false_not_econv {env : TermEnv} (henv : WellTypedEnv env)
      {ts : TpList} {e : MBool} {a b : Tm} {r : MBool} (h : ConvGuard env.tt e a b r) (hr : r = .f)
      (he : e = .t)
      (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
      (htp : SameTypedPair env ts a b)
      {da db : Tm} (hda : TmDeltaTT env.tt a da) (hdb : TmDeltaTT env.tt b db)
      (hec : EConv (erase da) (erase db)) : False := by
    match h with
    | .f => cases he
    | .t hl => exact convLazy_false_not_econv henv hl hr hpa hpb htp hda hdb hec
  termination_by structural h

  theorem convCls_false_not_econv {env : TermEnv} (henv : WellTypedEnv env)
      {ts : TpList} {ca cb : WhClass} {r : MBool} (h : ConvCls env.tt ca cb r) (hr : r = .f)
      (hpa : tmBindClosed (whClassToTm ca) = true) (hpb : tmBindClosed (whClassToTm cb) = true)
      (htp : SameTypedPair env ts (whClassToTm ca) (whClassToTm cb))
      (hat_a : WhClassAtom ca) (hat_b : WhClassAtom cb)
      {da db : Tm} (hda : TmDeltaTT env.tt (whClassToTm ca) da)
      (hdb : TmDeltaTT env.tt (whClassToTm cb) db)
      (hec : EConv (erase da) (erase db)) : False := by
    match h with
    | .lamLam (ta := ta) (tb := tb) (ba := ba) (bb := bb) (e := e) hteq hg =>
      cases htp with
      | plain hia hib =>
        cases hia with
        | lam _ hba =>
          cases hib with
          | lam _ hbb =>
            have he : e = MBool.t := by rw [tpEq_iff.mp hteq]; simp
            match hda, hdb with
            | .lam hda', .lam hdb' =>
              exact convGuard_false_not_econv henv hg hr he hpa hpb (.plain hba hbb) hda' hdb'
                (eConv_lam_lam hec)
      | genProp hga _ => cases hga with | ofInfer hia => cases hia
    | .lamTlam => exact sameTypedPair_not_lam_tlam htp
    | .lamImp => exact sameTypedPair_not_lam_imp htp
    | .lamAll => exact sameTypedPair_not_lam_all htp
    | .lamTall => exact sameTypedPair_not_lam_tall htp
    | .lamNeu (ta := ta) (ba := ba) (hb := hb) (sb := sb) (mb := mb) (mb1 := mb1) hreb hsh hl =>
      cases htp with
      | plain hia hib =>
        cases hia with
        | @lam _ _ _ ret _ hba =>
          dsimp only [whClassToTm] at hpb hib hdb
          have hmb : mb = spRebuildFn hb sb := spRebuild_iff.mp hreb
          have hmb1 : mb1 = tmShift 0 1 mb := tmShift_iff.mp hsh
          have hpb' : tmBindClosed (.app mb1 (.db .z)) = true := by
            rw [hmb1, hmb]; simp [tmBindClosed, tmBindClosed_shift hpb]
          have hib' : TmPlainInfer env (.cons ta ts) (.app mb1 (.db .z)) ret := by
            rw [hmb1, hmb]
            exact .app (tmPlainInfer_shift1_zero hib) (.db rfl)
          match hda with
          | .lam (b2 := da') hda' =>
            have hdb' : TmDeltaTT env.tt (.app mb1 (.db .z)) (.app (tmShift 0 1 db) (.db .z)) := by
              rw [hmb1, hmb]; exact .app (tmDeltaTT_shift henv.closedProtDefs hdb) .db
            have hec' : EConv (erase da') (erase (.app (tmShift 0 1 db) (.db .z))) := by
              simpa [erase, erase_shift] using eConv_lam_left hec
            exact convLazy_false_not_econv henv hl hr hpa hpb' (.plain hba hib') hda' hdb' hec'
      | genProp hga _ => cases hga with | ofInfer hia => cases hia
    | .tlamLam => exact sameTypedPair_not_lam_tlam (sameTypedPair_symm htp)
    | .tlamTlam hl =>
      cases htp with
      | plain hia hib =>
        cases hia with
        | typeLam hba =>
          cases hib with
          | typeLam hbb =>
            simp only [whClassToTm, tmBindClosed, Bool.and_eq_true] at hpa hpb
            match hda, hdb with
            | .typeLam hda', .typeLam hdb' =>
              exact convLazy_false_not_econv henv hl hr hpa.2 hpb.2 (.plain hba hbb) hda' hdb'
                (eConv_typeLam_typeLam hec)
      | genProp hga _ => cases hga with | ofInfer hia => cases hia
    | .tlamImp => exact sameTypedPair_not_tlam_imp htp
    | .tlamAll => exact sameTypedPair_not_tlam_all htp
    | .tlamTall => exact sameTypedPair_not_tlam_tall htp
    | .tlamNeu (ba := ba) (hb := hb) (sb := sb) (mb := mb) (mb1 := mb1) hreb htsh hl =>
      cases htp with
      | plain hia hib =>
        cases hia with
        | @typeLam _ _ c hba =>
          dsimp only [whClassToTm] at hpb hib hdb
          have hmb : mb = spRebuildFn hb sb := spRebuild_iff.mp hreb
          have hmb1 : mb1 = tmTShift 0 1 mb := tmTShift_iff.mp htsh
          simp only [whClassToTm, tmBindClosed, Bool.and_eq_true] at hpa
          have hpb' : tmBindClosed (.typeApp mb1 (.var .z)) = true := by
            rw [hmb1, hmb]; simpa [tmBindClosed] using hpb
          have hib' : TmPlainInfer env (tpsShift1Fn ts) (.typeApp mb1 (.var .z)) c := by
            rw [hmb1, hmb]
            have hsh := tmPlainInfer_tshift henv (c := 0) (k := 1) hib
            have hc_eq : tpInst 0 (.var .z) (tpShift 1 1 c) = c := tpInst_var0_tpShift1_gen 0 c
            exact hc_eq ▸ .typeApp rfl (by simpa [tpsShift1Fn, tpShift] using hsh)
          match hda with
          | .typeLam (b2 := da') hda' =>
            have hdb' : TmDeltaTT env.tt (.typeApp mb1 (.var .z)) (.typeApp (tmTShift 0 1 db) (.var .z)) := by
              rw [hmb1, hmb]; exact .typeApp (tmDeltaTT_tshift henv.closedProtDefs hdb)
            have hec' : EConv (erase da') (erase (.typeApp (tmTShift 0 1 db) (.var .z))) := by
              simpa [erase, erase_tshift] using eConv_typeLam_left hec
            exact convLazy_false_not_econv henv hl hr hpa.2 hpb' (.plain hba hib') hda' hdb' hec'
      | genProp hga _ => cases hga with | ofInfer hia => cases hia
    | .impLam => exact sameTypedPair_not_lam_imp (sameTypedPair_symm htp)
    | .impTlam => exact sameTypedPair_not_tlam_imp (sameTypedPair_symm htp)
    | .impImp (p1 := p1) (q1 := q1) (p2 := p2) (q2 := q2) hl hg =>
      simp only [whClassToTm, tmBindClosed, Bool.and_eq_true] at hpa hpb
      match hda, hdb with
      | .imp hdp1 hdq1, .imp hdp2 hdq2 =>
        have ⟨hecp, hecq⟩ := eConv_imp_imp_inv hec
        have ⟨htpp, htpq⟩ : SameTypedPair env ts p1 p2 ∧ SameTypedPair env ts q1 q2 := by
          cases htp with
          | plain hia hib =>
            cases hia with
            | imp hp1 hq1 => cases hib with | imp hp2 hq2 => exact ⟨.plain hp1 hp2, .plain hq1 hq2⟩
          | genProp hga hgb =>
            have ⟨hp1, hq1⟩ := tmGenProp_inv_imp hga
            have ⟨hp2, hq2⟩ := tmGenProp_inv_imp hgb
            exact ⟨.genProp hp1 hp2, .genProp hq1 hq2⟩
        have hl_imp := fun hf => convLazy_false_not_econv henv hl hf hpa.1 hpb.1 htpp hdp1 hdp2 hecp
        match hg with
        | .f => exact hl_imp rfl
        | .t hl2 => exact convLazy_false_not_econv henv hl2 hr hpa.2 hpb.2 htpq hdq1 hdq2 hecq
    | .impAll =>
      match hda, hdb with
      | .imp _ _, .all _ => exact eConv_imp_not_all hec
    | .impTall =>
      match hda, hdb with
      | .imp _ _, .typeAll _ => exact eConv_imp_not_typeAll hec
    | .impNeu hu =>
      exact convUnfoldR_false_not_econv henv hu hr hpa hpb htp hat_a hat_b
        (fun hsp => by
          match hda with
          | .imp _ _ =>
            obtain ⟨h0, s0, ha0, heq⟩ := hsp
            rw [heq] at hec
            exact eConv_imp_not_rigid ha0 s0 hec) hda hdb hec
    | .allLam => exact sameTypedPair_not_lam_all (sameTypedPair_symm htp)
    | .allTlam => exact sameTypedPair_not_tlam_all (sameTypedPair_symm htp)
    | .allImp =>
      match hda, hdb with
      | .all _, .imp _ _ => exact eConv_imp_not_all (.symm hec)
    | .allAll (ta := ta) (tb := tb) (ba := ba) (bb := bb) (e := e) hteq hg =>
      match hda, hdb with
      | .all hda', .all hdb' =>
        have ⟨htab, hecb⟩ := eConv_all_all_inv hec
        subst htab
        have he : e = MBool.t := by rw [tpEq_iff.mp hteq]; simp
        have htp' : SameTypedPair env (.cons ta ts) ba bb := by
          cases htp with
          | plain hia hib =>
            cases hia with | all _ hba => cases hib with | all _ hbb => exact .plain hba hbb
          | genProp hga hgb =>
            exact .genProp (tmGenProp_inv_all hga).2 (tmGenProp_inv_all hgb).2
        exact convGuard_false_not_econv henv hg hr he hpa hpb htp' hda' hdb' hecb
    | .allTall =>
      match hda, hdb with
      | .all _, .typeAll _ => exact eConv_all_not_typeAll hec
    | .allNeu hu =>
      exact convUnfoldR_false_not_econv henv hu hr hpa hpb htp hat_a hat_b
        (fun hsp => by
          match hda with
          | .all _ =>
            obtain ⟨h0, s0, ha0, heq⟩ := hsp
            rw [heq] at hec
            exact eConv_all_not_rigid ha0 s0 hec) hda hdb hec
    | .tallLam => exact sameTypedPair_not_lam_tall (sameTypedPair_symm htp)
    | .tallTlam => exact sameTypedPair_not_tlam_tall (sameTypedPair_symm htp)
    | .tallImp =>
      match hda, hdb with
      | .typeAll _, .imp _ _ => exact eConv_imp_not_typeAll (.symm hec)
    | .tallAll =>
      match hda, hdb with
      | .typeAll _, .all _ => exact eConv_all_not_typeAll (.symm hec)
    | .tallTall hl =>
      simp only [whClassToTm, tmBindClosed, Bool.and_eq_true] at hpa hpb
      match hda, hdb with
      | .typeAll hda', .typeAll hdb' =>
        cases htp with
        | plain hia _ => cases hia
        | genProp hga hgb =>
          exact convLazy_false_not_econv henv hl hr hpa.2 hpb.2
            (.genProp (tmGenProp_inv_typeAll hga) (tmGenProp_inv_typeAll hgb))
            hda' hdb' (eConv_typeAll_typeAll_inv hec)
    | .tallNeu hu =>
      exact convUnfoldR_false_not_econv henv hu hr hpa hpb htp hat_a hat_b
        (fun hsp => by
          match hda with
          | .typeAll _ =>
            obtain ⟨h0, s0, ha0, heq⟩ := hsp
            rw [heq] at hec
            exact eConv_typeAll_not_rigid ha0 s0 hec) hda hdb hec
    | .neuLam (ha := ha) (sa := sa) (tb := tb) (bb := bb) (ma := ma) (ma1 := ma1) hreb hsh hl =>
      cases htp with
      | plain hia hib =>
        cases hib with
        | @lam _ _ _ ret _ hbb =>
          dsimp only [whClassToTm] at hpa hia hda
          have hma : ma = spRebuildFn ha sa := spRebuild_iff.mp hreb
          have hma1 : ma1 = tmShift 0 1 ma := tmShift_iff.mp hsh
          have hpa' : tmBindClosed (.app ma1 (.db .z)) = true := by
            rw [hma1, hma]; simp [tmBindClosed, tmBindClosed_shift hpa]
          have hia' : TmPlainInfer env (.cons tb ts) (.app ma1 (.db .z)) ret := by
            rw [hma1, hma]
            exact .app (tmPlainInfer_shift1_zero hia) (.db rfl)
          match hdb with
          | .lam (b2 := db') hdb' =>
            have hda' : TmDeltaTT env.tt (.app ma1 (.db .z)) (.app (tmShift 0 1 da) (.db .z)) := by
              rw [hma1, hma]; exact .app (tmDeltaTT_shift henv.closedProtDefs hda) .db
            have hec' : EConv (erase (.app (tmShift 0 1 da) (.db .z))) (erase db') := by
              simpa [erase, erase_shift] using eConv_lam_right hec
            exact convLazy_false_not_econv henv hl hr hpa' hpb (.plain hia' hbb) hda' hdb' hec'
      | genProp _ hgb => cases hgb with | ofInfer hib => cases hib
    | .neuTlam (ha := ha) (sa := sa) (bb := bb) (ma := ma) (ma1 := ma1) hreb htsh hl =>
      cases htp with
      | plain hia hib =>
        cases hib with
        | @typeLam _ _ c hbb =>
          dsimp only [whClassToTm] at hpa hia hda
          have hma : ma = spRebuildFn ha sa := spRebuild_iff.mp hreb
          have hma1 : ma1 = tmTShift 0 1 ma := tmTShift_iff.mp htsh
          simp only [whClassToTm, tmBindClosed, Bool.and_eq_true] at hpb
          have hpa' : tmBindClosed (.typeApp ma1 (.var .z)) = true := by
            rw [hma1, hma]; simpa [tmBindClosed] using hpa
          have hia' : TmPlainInfer env (tpsShift1Fn ts) (.typeApp ma1 (.var .z)) c := by
            rw [hma1, hma]
            have hsh := tmPlainInfer_tshift henv (c := 0) (k := 1) hia
            have hc_eq : tpInst 0 (.var .z) (tpShift 1 1 c) = c := tpInst_var0_tpShift1_gen 0 c
            exact hc_eq ▸ .typeApp rfl (by simpa [tpsShift1Fn, tpShift] using hsh)
          match hdb with
          | .typeLam (b2 := db') hdb' =>
            have hda' : TmDeltaTT env.tt (.typeApp ma1 (.var .z)) (.typeApp (tmTShift 0 1 da) (.var .z)) := by
              rw [hma1, hma]; exact .typeApp (tmDeltaTT_tshift henv.closedProtDefs hda)
            have hec' : EConv (erase (.typeApp (tmTShift 0 1 da) (.var .z))) (erase db') := by
              simpa [erase, erase_tshift] using eConv_typeLam_right hec
            exact convLazy_false_not_econv henv hl hr hpa' hpb.2 (.plain hia' hbb) hda' hdb' hec'
      | genProp _ hgb => cases hgb with | ofInfer hib => cases hib
    | .neuImp hu =>
      exact convUnfoldL_false_not_econv henv hu hr hpa hpb htp hat_a hat_b
        (fun hsp => by
          match hdb with
          | .imp _ _ =>
            obtain ⟨h0, s0, ha0, heq⟩ := hsp
            rw [heq] at hec
            exact eConv_imp_not_rigid ha0 s0 (.symm hec)) hda hdb hec
    | .neuAll hu =>
      exact convUnfoldL_false_not_econv henv hu hr hpa hpb htp hat_a hat_b
        (fun hsp => by
          match hdb with
          | .all _ =>
            obtain ⟨h0, s0, ha0, heq⟩ := hsp
            rw [heq] at hec
            exact eConv_all_not_rigid ha0 s0 (.symm hec)) hda hdb hec
    | .neuTall hu =>
      exact convUnfoldL_false_not_econv henv hu hr hpa hpb htp hat_a hat_b
        (fun hsp => by
          match hdb with
          | .typeAll _ =>
            obtain ⟨h0, s0, ha0, heq⟩ := hsp
            rw [heq] at hec
            exact eConv_typeAll_not_rigid ha0 s0 (.symm hec)) hda hdb hec
    | .neuNeu hneu =>
      exact convNeu_false_not_econv henv hneu hr hpa hpb htp (hat_a rfl) (hat_b rfl) hda hdb hec
  termination_by structural h

  theorem convUnfoldR_false_not_econv {env : TermEnv} (henv : WellTypedEnv env)
      {ts : TpList} {ca : WhClass} {hb : Tm} {sb : Spine} {r : MBool}
      (h : ConvUnfoldR env.tt ca hb sb r) (hr : r = .f)
      (hpa : tmBindClosed (whClassToTm ca) = true) (hpb : tmBindClosed (spRebuildFn hb sb) = true)
      (htp : SameTypedPair env ts (whClassToTm ca) (spRebuildFn hb sb))
      (hat_a : WhClassAtom ca) (hat_b : WhClassAtom (.neu hb sb))
      {da db : Tm}
      (hnotRigid : (∃ h0 s0, IsEAtom h0 ∧ erase db = eSpRebuild h0 s0) → False)
      (hda : TmDeltaTT env.tt (whClassToTm ca) da) (hdb : TmDeltaTT env.tt (spRebuildFn hb sb) db)
      (hec : EConv (erase da) (erase db)) : False := by
    match h with
    | .mk hinfo hi =>
      exact convUnfoldRInfo_false_not_econv henv hi hr hinfo hpa hpb htp hat_a (hat_b rfl) hnotRigid hda hdb hec
  termination_by structural h

  theorem convUnfoldRInfo_false_not_econv {env : TermEnv} (henv : WellTypedEnv env)
      {ts : TpList} {ca : WhClass} {hb : Tm} {sb : Spine} {info : TermRanked} {r : MBool}
      (h : ConvUnfoldRInfo env.tt ca sb info r) (hr : r = .f)
      (hinfo : TmDefInfo env.tt hb info)
      (hpa : tmBindClosed (whClassToTm ca) = true) (hpb : tmBindClosed (spRebuildFn hb sb) = true)
      (htp : SameTypedPair env ts (whClassToTm ca) (spRebuildFn hb sb))
      (hat_a : WhClassAtom ca) (hat_b : IsAtomHead hb)
      {da db : Tm}
      (hnotRigid : (∃ h0 s0, IsEAtom h0 ∧ erase db = eSpRebuild h0 s0) → False)
      (hda : TmDeltaTT env.tt (whClassToTm ca) da) (hdb : TmDeltaTT env.tt (spRebuildFn hb sb) db)
      (hec : EConv (erase da) (erase db)) : False := by
    match h with
    | .absent =>
      obtain ⟨dh, dsp, hdh, _, rfl⟩ := tmDeltaTT_spRebuild_iff.mp hdb
      have hh := tmDeltaTT_unique hdh (tmDeltaTT_self_of_not_defn hat_b hinfo (fun _ _ _ hc => by cases hc))
      exact hnotRigid ⟨erase hb, eraseSpine dsp, isEAtom_erase hat_b, by rw [hh]; exact erase_spRebuild hb dsp⟩
    | .param =>
      obtain ⟨dh, dsp, hdh, _, rfl⟩ := tmDeltaTT_spRebuild_iff.mp hdb
      have hh := tmDeltaTT_unique hdh (tmDeltaTT_self_of_not_defn hat_b hinfo (fun _ _ _ hc => by cases hc))
      exact hnotRigid ⟨erase hb, eraseSpine dsp, isEAtom_erase hat_b, by rw [hh]; exact erase_spRebuild hb dsp⟩
    | .defn (wb := .wh hw spw) hpeel hc hcls =>
      have hpb_u := bindClosed_unfold_spRebuild henv hinfo hpb
      have hdb_u := tmDeltaTT_unfold_spRebuild hinfo hdb
      have htp_u := sameTypedPair_unfold_right henv hinfo htp
      obtain ⟨hpb', db', hdb', hconvb⟩ := whnfPeel_sound henv.closedProtDefs hpeel hpb_u hdb_u
      have htp' : SameTypedPair env ts (whClassToTm ca) (spRebuildFn hw spw) := by
        cases htp_u with
        | plain hia hib => exact .plain hia (whnfPeel_preserves_plainInfer henv hpeel hpb_u hib)
        | genProp hga hgb => exact .genProp hga (whnfPeel_preserves_genProp henv hpeel hpb_u hgb)
      rw [← whClassOf_tm hc] at hpb' hdb' htp'
      have hat_b' : WhClassAtom _ := whClass_atom_of_peel hpeel hc (sameTypedPair_right_ok htp')
      exact convCls_false_not_econv henv hcls hr hpa hpb' htp' hat_a hat_b' hda hdb' (.trans hec hconvb)
  termination_by structural h

  theorem convUnfoldL_false_not_econv {env : TermEnv} (henv : WellTypedEnv env)
      {ts : TpList} {ha : Tm} {sa : Spine} {cb : WhClass} {r : MBool}
      (h : ConvUnfoldL env.tt ha sa cb r) (hr : r = .f)
      (hpa : tmBindClosed (spRebuildFn ha sa) = true) (hpb : tmBindClosed (whClassToTm cb) = true)
      (htp : SameTypedPair env ts (spRebuildFn ha sa) (whClassToTm cb))
      (hat_a : WhClassAtom (.neu ha sa)) (hat_b : WhClassAtom cb)
      {da db : Tm}
      (hnotRigid : (∃ h0 s0, IsEAtom h0 ∧ erase da = eSpRebuild h0 s0) → False)
      (hda : TmDeltaTT env.tt (spRebuildFn ha sa) da) (hdb : TmDeltaTT env.tt (whClassToTm cb) db)
      (hec : EConv (erase da) (erase db)) : False := by
    match h with
    | .mk hinfo hi =>
      exact convUnfoldLInfo_false_not_econv henv hi hr hinfo hpa hpb htp (hat_a rfl) hat_b hnotRigid hda hdb hec
  termination_by structural h

  theorem convUnfoldLInfo_false_not_econv {env : TermEnv} (henv : WellTypedEnv env)
      {ts : TpList} {ha : Tm} {sa : Spine} {info : TermRanked} {cb : WhClass} {r : MBool}
      (h : ConvUnfoldLInfo env.tt sa info cb r) (hr : r = .f)
      (hinfo : TmDefInfo env.tt ha info)
      (hpa : tmBindClosed (spRebuildFn ha sa) = true) (hpb : tmBindClosed (whClassToTm cb) = true)
      (htp : SameTypedPair env ts (spRebuildFn ha sa) (whClassToTm cb))
      (hat_a : IsAtomHead ha) (hat_b : WhClassAtom cb)
      {da db : Tm}
      (hnotRigid : (∃ h0 s0, IsEAtom h0 ∧ erase da = eSpRebuild h0 s0) → False)
      (hda : TmDeltaTT env.tt (spRebuildFn ha sa) da) (hdb : TmDeltaTT env.tt (whClassToTm cb) db)
      (hec : EConv (erase da) (erase db)) : False := by
    match h with
    | .absent =>
      obtain ⟨dh, dsp, hdh, _, rfl⟩ := tmDeltaTT_spRebuild_iff.mp hda
      have hh := tmDeltaTT_unique hdh (tmDeltaTT_self_of_not_defn hat_a hinfo (fun _ _ _ hc => by cases hc))
      exact hnotRigid ⟨erase ha, eraseSpine dsp, isEAtom_erase hat_a, by rw [hh]; exact erase_spRebuild ha dsp⟩
    | .param =>
      obtain ⟨dh, dsp, hdh, _, rfl⟩ := tmDeltaTT_spRebuild_iff.mp hda
      have hh := tmDeltaTT_unique hdh (tmDeltaTT_self_of_not_defn hat_a hinfo (fun _ _ _ hc => by cases hc))
      exact hnotRigid ⟨erase ha, eraseSpine dsp, isEAtom_erase hat_a, by rw [hh]; exact erase_spRebuild ha dsp⟩
    | .defn (wa := .wh hw spw) hpeel hc hcls =>
      have hpa_u := bindClosed_unfold_spRebuild henv hinfo hpa
      have hda_u := tmDeltaTT_unfold_spRebuild hinfo hda
      have htp_u := sameTypedPair_unfold_left henv hinfo htp
      obtain ⟨hpa', da', hda', hconva⟩ := whnfPeel_sound henv.closedProtDefs hpeel hpa_u hda_u
      have htp' : SameTypedPair env ts (spRebuildFn hw spw) (whClassToTm cb) := by
        cases htp_u with
        | plain hia hib => exact .plain (whnfPeel_preserves_plainInfer henv hpeel hpa_u hia) hib
        | genProp hga hgb => exact .genProp (whnfPeel_preserves_genProp henv hpeel hpa_u hga) hgb
      rw [← whClassOf_tm hc] at hpa' hda' htp'
      have hat_a' : WhClassAtom _ := whClass_atom_of_peel hpeel hc (sameTypedPair_left_ok htp')
      exact convCls_false_not_econv henv hcls hr hpa' hpb htp' hat_a' hat_b hda' hdb
        (.trans (.symm hconva) hec)
  termination_by structural h

  theorem convNeu_false_not_econv {env : TermEnv} (henv : WellTypedEnv env)
      {ts : TpList} {ha : Tm} {sa : Spine} {hb : Tm} {sb : Spine} {r : MBool}
      (h : ConvNeu env.tt ha sa hb sb r) (hr : r = .f)
      (hpa : tmBindClosed (spRebuildFn ha sa) = true) (hpb : tmBindClosed (spRebuildFn hb sb) = true)
      (htp : SameTypedPair env ts (spRebuildFn ha sa) (spRebuildFn hb sb))
      (hat_a : IsAtomHead ha) (hat_b : IsAtomHead hb)
      {da db : Tm} (hda : TmDeltaTT env.tt (spRebuildFn ha sa) da)
      (hdb : TmDeltaTT env.tt (spRebuildFn hb sb) db)
      (hec : EConv (erase da) (erase db)) : False := by
    match h with
    | .mk hteq hneq =>
      exact convNeuEq_false_not_econv henv hneq hr (tmEq_iff.mp hteq) hpa hpb htp hat_a hat_b hda hdb hec
  termination_by structural h

  theorem convNeuEq_false_not_econv {env : TermEnv} (henv : WellTypedEnv env)
      {ts : TpList} {same : MBool} {ha : Tm} {sa : Spine} {hb : Tm} {sb : Spine} {r : MBool}
      (h : ConvNeuEq env.tt same ha sa hb sb r) (hr : r = .f)
      (hsame : same = if ha = hb then .t else .f)
      (hpa : tmBindClosed (spRebuildFn ha sa) = true) (hpb : tmBindClosed (spRebuildFn hb sb) = true)
      (htp : SameTypedPair env ts (spRebuildFn ha sa) (spRebuildFn hb sb))
      (hat_a : IsAtomHead ha) (hat_b : IsAtomHead hb)
      {da db : Tm} (hda : TmDeltaTT env.tt (spRebuildFn ha sa) da)
      (hdb : TmDeltaTT env.tt (spRebuildFn hb sb) db)
      (hec : EConv (erase da) (erase db)) : False := by
    match h with
    | .t (ok := ok) hsp hsame' =>
      have hab : ha = hb := by
        by_cases h0 : ha = hb
        · exact h0
        · simp [h0] at hsame
      subst hab
      have hsp_imp : ok = .f → ∀ {tyH : Tp} {dsa dsb : Spine},
          spineBindClosed sa = true → spineBindClosed sb = true →
          SpineTyped env ts tyH sa → SpineTyped env ts tyH sb →
          SpineDeltaTT env.tt sa dsa → SpineDeltaTT env.tt sb dsb →
          ESpRel EConv (eraseSpine dsa) (eraseSpine dsb) → False :=
        fun hok {tyH dsa dsb} hsa hsb hta htb hdsa hdsb hrel =>
          convSp_false_not_econv henv hsp hok hsa hsb hta htb hdsa hdsb hrel
      match hsame' with
      | .t => cases hr
      | .f hinfo hsi =>
        exact convNeuSameInfo_false_not_econv henv hsi hr hinfo (hsp_imp rfl)
          hpa hpb htp hat_a hda hdb hec
    | .f hia hib hdiff =>
      have hne : ha ≠ hb := by
        intro heq; simp [heq] at hsame
      exact convNeuDiff_false_not_econv henv hdiff hr hne hia hib hpa hpb htp hat_a hat_b hda hdb hec
  termination_by structural h

  theorem convNeuSameInfo_false_not_econv {env : TermEnv} (henv : WellTypedEnv env)
      {ts : TpList} {ha : Tm} {sa sb : Spine} {info : TermRanked} {r : MBool}
      (h : ConvNeuSameInfo env.tt sa sb info r) (hr : r = .f)
      (hinfo : TmDefInfo env.tt ha info)
      (hsp_imp : ∀ {tyH : Tp} {dsa dsb : Spine},
        spineBindClosed sa = true → spineBindClosed sb = true →
        SpineTyped env ts tyH sa → SpineTyped env ts tyH sb →
        SpineDeltaTT env.tt sa dsa → SpineDeltaTT env.tt sb dsb →
        ESpRel EConv (eraseSpine dsa) (eraseSpine dsb) → False)
      (hpa : tmBindClosed (spRebuildFn ha sa) = true) (hpb : tmBindClosed (spRebuildFn ha sb) = true)
      (htp : SameTypedPair env ts (spRebuildFn ha sa) (spRebuildFn ha sb))
      (hat_a : IsAtomHead ha)
      {da db : Tm} (hda : TmDeltaTT env.tt (spRebuildFn ha sa) da)
      (hdb : TmDeltaTT env.tt (spRebuildFn ha sb) db)
      (hec : EConv (erase da) (erase db)) : False := by
    match h with
    | .absent =>
      obtain ⟨dha, dsa, hdha, hdsa, rfl⟩ := tmDeltaTT_spRebuild_iff.mp hda
      obtain ⟨dhb, dsb, hdhb, hdsb, rfl⟩ := tmDeltaTT_spRebuild_iff.mp hdb
      have hself := tmDeltaTT_self_of_not_defn hat_a hinfo (fun _ _ _ hc => by cases hc)
      have h1 := tmDeltaTT_unique hdha hself
      have h2 := tmDeltaTT_unique hdhb hself
      rw [h1, h2] at hec
      rw [erase_spRebuild, erase_spRebuild] at hec
      have ⟨_, hrel⟩ := eConv_rigid_rigid_inv (isEAtom_erase hat_a) (isEAtom_erase hat_a) hec
      obtain ⟨_, hia, hib⟩ := sameTypedPair_plain_of_atoms hat_a hat_a htp
      obtain ⟨tyH1, hh1, hst1⟩ := spineTyped_of_spRebuild hia
      obtain ⟨tyH2, hh2, hst2⟩ := spineTyped_of_spRebuild hib
      have htyH := tmPlainInfer_unique hh1 hh2; subst htyH
      rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hpa hpb
      exact hsp_imp hpa.2 hpb.2 hst1 hst2 hdsa hdsb hrel
    | .param =>
      obtain ⟨dha, dsa, hdha, hdsa, rfl⟩ := tmDeltaTT_spRebuild_iff.mp hda
      obtain ⟨dhb, dsb, hdhb, hdsb, rfl⟩ := tmDeltaTT_spRebuild_iff.mp hdb
      have hself := tmDeltaTT_self_of_not_defn hat_a hinfo (fun _ _ _ hc => by cases hc)
      have h1 := tmDeltaTT_unique hdha hself
      have h2 := tmDeltaTT_unique hdhb hself
      rw [h1, h2] at hec
      rw [erase_spRebuild, erase_spRebuild] at hec
      have ⟨_, hrel⟩ := eConv_rigid_rigid_inv (isEAtom_erase hat_a) (isEAtom_erase hat_a) hec
      obtain ⟨_, hia, hib⟩ := sameTypedPair_plain_of_atoms hat_a hat_a htp
      obtain ⟨tyH1, hh1, hst1⟩ := spineTyped_of_spRebuild hia
      obtain ⟨tyH2, hh2, hst2⟩ := spineTyped_of_spRebuild hib
      have htyH := tmPlainInfer_unique hh1 hh2; subst htyH
      rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hpa hpb
      exact hsp_imp hpa.2 hpb.2 hst1 hst2 hdsa hdsb hrel
    | .defn (wa := .wh hwa spa) (wb := .wh hwb spb) hpa0 hpb0 hca hcb hcls =>
      have hpa_u := bindClosed_unfold_spRebuild henv hinfo hpa
      have hpb_u := bindClosed_unfold_spRebuild henv hinfo hpb
      have hda_u := tmDeltaTT_unfold_spRebuild hinfo hda
      have hdb_u := tmDeltaTT_unfold_spRebuild hinfo hdb
      have htp_u := sameTypedPair_unfold_right henv hinfo (sameTypedPair_unfold_left henv hinfo htp)
      obtain ⟨hpa', da', hda', hconva⟩ := whnfPeel_sound henv.closedProtDefs hpa0 hpa_u hda_u
      obtain ⟨hpb', db', hdb', hconvb⟩ := whnfPeel_sound henv.closedProtDefs hpb0 hpb_u hdb_u
      have htp' : SameTypedPair env ts (spRebuildFn hwa spa) (spRebuildFn hwb spb) := by
        cases htp_u with
        | plain hia hib =>
          exact .plain (whnfPeel_preserves_plainInfer henv hpa0 hpa_u hia)
                       (whnfPeel_preserves_plainInfer henv hpb0 hpb_u hib)
        | genProp hga hgb =>
          exact .genProp (whnfPeel_preserves_genProp henv hpa0 hpa_u hga)
                         (whnfPeel_preserves_genProp henv hpb0 hpb_u hgb)
      rw [← whClassOf_tm hca] at hpa' hda' htp'
      rw [← whClassOf_tm hcb] at hpb' hdb' htp'
      have hat_a' : WhClassAtom _ := whClass_atom_of_peel hpa0 hca (sameTypedPair_left_ok htp')
      have hat_b' : WhClassAtom _ := whClass_atom_of_peel hpb0 hcb (sameTypedPair_right_ok htp')
      exact convCls_false_not_econv henv hcls hr hpa' hpb' htp' hat_a' hat_b' hda' hdb'
        (.trans (.symm hconva) (.trans hec hconvb))
  termination_by structural h

  theorem convNeuDiff_false_not_econv {env : TermEnv} (henv : WellTypedEnv env)
      {ts : TpList} {ha : Tm} {sa : Spine} {ia : TermRanked}
      {hb : Tm} {sb : Spine} {ib : TermRanked} {r : MBool}
      (h : ConvNeuDiff env.tt ha sa ia hb sb ib r) (hr : r = .f) (hne : ha ≠ hb)
      (hia : TmDefInfo env.tt ha ia) (hib : TmDefInfo env.tt hb ib)
      (hpa : tmBindClosed (spRebuildFn ha sa) = true) (hpb : tmBindClosed (spRebuildFn hb sb) = true)
      (htp : SameTypedPair env ts (spRebuildFn ha sa) (spRebuildFn hb sb))
      (hat_a : IsAtomHead ha) (hat_b : IsAtomHead hb)
      {da db : Tm} (hda : TmDeltaTT env.tt (spRebuildFn ha sa) da)
      (hdb : TmDeltaTT env.tt (spRebuildFn hb sb) db)
      (hec : EConv (erase da) (erase db)) : False := by
    match h with
    | .aa | .ap | .pa | .pp =>
      obtain ⟨dha, dsa, hdha, _, rfl⟩ := tmDeltaTT_spRebuild_iff.mp hda
      obtain ⟨dhb, dsb, hdhb, _, rfl⟩ := tmDeltaTT_spRebuild_iff.mp hdb
      have h1 := tmDeltaTT_unique hdha (tmDeltaTT_self_of_not_defn hat_a hia (fun _ _ _ hc => by cases hc))
      have h2 := tmDeltaTT_unique hdhb (tmDeltaTT_self_of_not_defn hat_b hib (fun _ _ _ hc => by cases hc))
      rw [h1, h2] at hec
      rw [erase_spRebuild, erase_spRebuild] at hec
      have ⟨heq, _⟩ := eConv_rigid_rigid_inv (isEAtom_erase hat_a) (isEAtom_erase hat_b) hec
      exact hne (erase_injective_on_atoms hat_a hat_b heq)
    | .da (wa := .wh hwa spa) hpeel hc hcls | .dp (wa := .wh hwa spa) hpeel hc hcls =>
      have hpa_u := bindClosed_unfold_spRebuild henv hia hpa
      have hda_u := tmDeltaTT_unfold_spRebuild hia hda
      have htp_u := sameTypedPair_unfold_left henv hia htp
      obtain ⟨hpa', da', hda', hconva⟩ := whnfPeel_sound henv.closedProtDefs hpeel hpa_u hda_u
      have htp' : SameTypedPair env ts (spRebuildFn hwa spa) (spRebuildFn hb sb) := by
        cases htp_u with
        | plain hi1 hi2 => exact .plain (whnfPeel_preserves_plainInfer henv hpeel hpa_u hi1) hi2
        | genProp hg1 hg2 => exact .genProp (whnfPeel_preserves_genProp henv hpeel hpa_u hg1) hg2
      rw [← whClassOf_tm hc] at hpa' hda' htp'
      have hat_a' : WhClassAtom _ := whClass_atom_of_peel hpeel hc (sameTypedPair_left_ok htp')
      exact convCls_false_not_econv henv hcls hr hpa' hpb htp' hat_a'
        (fun h0 => by cases h0; exact hat_b) hda' hdb (.trans (.symm hconva) hec)
    | .ad (wb := .wh hwb spb) hpeel hc hcls | .pd (wb := .wh hwb spb) hpeel hc hcls =>
      have hpb_u := bindClosed_unfold_spRebuild henv hib hpb
      have hdb_u := tmDeltaTT_unfold_spRebuild hib hdb
      have htp_u := sameTypedPair_unfold_right henv hib htp
      obtain ⟨hpb', db', hdb', hconvb⟩ := whnfPeel_sound henv.closedProtDefs hpeel hpb_u hdb_u
      have htp' : SameTypedPair env ts (spRebuildFn ha sa) (spRebuildFn hwb spb) := by
        cases htp_u with
        | plain hi1 hi2 => exact .plain hi1 (whnfPeel_preserves_plainInfer henv hpeel hpb_u hi2)
        | genProp hg1 hg2 => exact .genProp hg1 (whnfPeel_preserves_genProp henv hpeel hpb_u hg2)
      rw [← whClassOf_tm hc] at hpb' hdb' htp'
      have hat_b' : WhClassAtom _ := whClass_atom_of_peel hpeel hc (sameTypedPair_right_ok htp')
      exact convCls_false_not_econv henv hcls hr hpa hpb' htp'
        (fun h0 => by cases h0; exact hat_a) hat_b' hda hdb' (.trans hec hconvb)
    | .dd _ hpick =>
      exact convNeuPick_false_not_econv henv hpick hr hia hib hpa hpb htp hat_a hat_b hda hdb hec
  termination_by structural h

  theorem convNeuPick_false_not_econv {env : TermEnv} (henv : WellTypedEnv env)
      {ts : TpList} {ord : Cmp} {ha : Tm} {sa : Spine} {ba hb : Tm} {sb : Spine} {bb : Tm}
      {rka rkb : UNat} {ta tb : Tp} {r : MBool}
      (h : ConvNeuPick env.tt ord ha sa ba hb sb bb r) (hr : r = .f)
      (hia : TmDefInfo env.tt ha (.defn rka ta ba))
      (hib : TmDefInfo env.tt hb (.defn rkb tb bb))
      (hpa : tmBindClosed (spRebuildFn ha sa) = true) (hpb : tmBindClosed (spRebuildFn hb sb) = true)
      (htp : SameTypedPair env ts (spRebuildFn ha sa) (spRebuildFn hb sb))
      (hat_a : IsAtomHead ha) (hat_b : IsAtomHead hb)
      {da db : Tm} (hda : TmDeltaTT env.tt (spRebuildFn ha sa) da)
      (hdb : TmDeltaTT env.tt (spRebuildFn hb sb) db)
      (hec : EConv (erase da) (erase db)) : False := by
    match h with
    | .lt (wb := .wh hwb spb) hpeel hc hcls =>
      have hpb_u := bindClosed_unfold_spRebuild henv hib hpb
      have hdb_u := tmDeltaTT_unfold_spRebuild hib hdb
      have htp_u := sameTypedPair_unfold_right henv hib htp
      obtain ⟨hpb', db', hdb', hconvb⟩ := whnfPeel_sound henv.closedProtDefs hpeel hpb_u hdb_u
      have htp' : SameTypedPair env ts (spRebuildFn ha sa) (spRebuildFn hwb spb) := by
        cases htp_u with
        | plain hi1 hi2 => exact .plain hi1 (whnfPeel_preserves_plainInfer henv hpeel hpb_u hi2)
        | genProp hg1 hg2 => exact .genProp hg1 (whnfPeel_preserves_genProp henv hpeel hpb_u hg2)
      rw [← whClassOf_tm hc] at hpb' hdb' htp'
      have hat_b' : WhClassAtom _ := whClass_atom_of_peel hpeel hc (sameTypedPair_right_ok htp')
      exact convCls_false_not_econv henv hcls hr hpa hpb' htp'
        (fun h0 => by cases h0; exact hat_a) hat_b' hda hdb' (.trans hec hconvb)
    | .eq (wa := .wh hwa spa) hpeel hc hcls | .gt (wa := .wh hwa spa) hpeel hc hcls =>
      have hpa_u := bindClosed_unfold_spRebuild henv hia hpa
      have hda_u := tmDeltaTT_unfold_spRebuild hia hda
      have htp_u := sameTypedPair_unfold_left henv hia htp
      obtain ⟨hpa', da', hda', hconva⟩ := whnfPeel_sound henv.closedProtDefs hpeel hpa_u hda_u
      have htp' : SameTypedPair env ts (spRebuildFn hwa spa) (spRebuildFn hb sb) := by
        cases htp_u with
        | plain hi1 hi2 => exact .plain (whnfPeel_preserves_plainInfer henv hpeel hpa_u hi1) hi2
        | genProp hg1 hg2 => exact .genProp (whnfPeel_preserves_genProp henv hpeel hpa_u hg1) hg2
      rw [← whClassOf_tm hc] at hpa' hda' htp'
      have hat_a' : WhClassAtom _ := whClass_atom_of_peel hpeel hc (sameTypedPair_left_ok htp')
      exact convCls_false_not_econv henv hcls hr hpa' hpb htp' hat_a'
        (fun h0 => by cases h0; exact hat_b) hda' hdb (.trans (.symm hconva) hec)
  termination_by structural h

  theorem convSp_false_not_econv {env : TermEnv} (henv : WellTypedEnv env)
      {ts : TpList} {tyH : Tp} {sa sb : Spine} {r : MBool}
      (h : ConvSp env.tt sa sb r) (hr : r = .f)
      (hsa : spineBindClosed sa = true) (hsb : spineBindClosed sb = true)
      (hta : SpineTyped env ts tyH sa) (htb : SpineTyped env ts tyH sb)
      {dsa dsb : Spine} (hdsa : SpineDeltaTT env.tt sa dsa) (hdsb : SpineDeltaTT env.tt sb dsb)
      (hrel : ESpRel EConv (eraseSpine dsa) (eraseSpine dsb)) : False := by
    match h with
    | .mk _ hne =>
      exact convSpNe_false_not_econv henv hne hr hsa hsb hta htb hdsa hdsb hrel
  termination_by structural h

  theorem convSpNe_false_not_econv {env : TermEnv} (henv : WellTypedEnv env)
      {ts : TpList} {tyH : Tp} {same : MBool} {sa sb : Spine} {r : MBool}
      (h : ConvSpNe env.tt same sa sb r) (hr : r = .f)
      (hsa : spineBindClosed sa = true) (hsb : spineBindClosed sb = true)
      (hta : SpineTyped env ts tyH sa) (htb : SpineTyped env ts tyH sb)
      {dsa dsb : Spine} (hdsa : SpineDeltaTT env.tt sa dsa) (hdsb : SpineDeltaTT env.tt sb dsb)
      (hrel : ESpRel EConv (eraseSpine dsa) (eraseSpine dsb)) : False := by
    match h with
    | .eq | .nn => cases hr
    | .nc =>
      cases hdsa; cases hdsb <;> cases hrel
    | .cn =>
      cases hdsb; cases hdsa <;> cases hrel
    | .tmtp =>
      cases hdsa; cases hdsb; cases hrel
    | .tptm =>
      cases hdsa; cases hdsb; cases hrel
    | .tmtm hl hg =>
      simp only [spineBindClosed, Bool.and_eq_true] at hsa hsb
      cases hta with
      | tm hx hta' =>
        cases htb with
        | tm hy htb' =>
          cases hdsa with
          | tm hdx hdsa' =>
            cases hdsb with
            | tm hdy hdsb' =>
              cases hrel with
              | tm hecxy hrel' =>
                have hl_imp := fun hf =>
                  convLazy_false_not_econv henv hl hf hsa.1 hsb.1 (.plain hx hy) hdx hdy hecxy
                match hg with
                | .f => exact hl_imp rfl
                | .t hsp2 => exact convSp_false_not_econv henv hsp2 hr hsa.2 hsb.2 hta' htb' hdsa' hdsb' hrel'
    | .tptp (a := a) (b := b) (ok := ok) hteq hg =>
      cases hta with
      | tp _ hta' =>
        cases htb with
        | tp _ htb' =>
          cases hdsa with
          | tp hdsa' =>
            cases hdsb with
            | tp hdsb' =>
              cases hrel with
              | tp hrel' =>
                have he : ok = MBool.t := by rw [tpEq_iff.mp hteq]; simp
                exact convSpGuard_false_not_econv henv hg hr he hsa hsb hta' htb' hdsa' hdsb' hrel'
  termination_by structural h

  theorem convSpGuard_false_not_econv {env : TermEnv} (henv : WellTypedEnv env)
      {ts : TpList} {tyH : Tp} {ok : MBool} {sa sb : Spine} {r : MBool}
      (h : ConvSpGuard env.tt ok sa sb r) (hr : r = .f) (hok : ok = .t)
      (hsa : spineBindClosed sa = true) (hsb : spineBindClosed sb = true)
      (hta : SpineTyped env ts tyH sa) (htb : SpineTyped env ts tyH sb)
      {dsa dsb : Spine} (hdsa : SpineDeltaTT env.tt sa dsa) (hdsb : SpineDeltaTT env.tt sb dsb)
      (hrel : ESpRel EConv (eraseSpine dsa) (eraseSpine dsb)) : False := by
    match h with
    | .f => cases hok
    | .t hsp => exact convSp_false_not_econv henv hsp hr hsa hsb hta htb hdsa hdsb hrel
  termination_by structural h
end

/-! ## Section 3: Half 2 — Totality of `whnf.peel` and `conv.lazy` -/

/-! ### 3a. Basic existence, size, head-rank, and HOL spine-bridge helpers -/

theorem whClassOf_exists (w : Whnf) : ∃ c, WhClassOf w c := by
  cases w with
  | wh h sp =>
    cases h with
    | lam _ _ => cases sp with | nil => exact ⟨_, .lam⟩ | cons _ _ => exact ⟨_, .lamSp⟩
    | typeLam _ => cases sp with | nil => exact ⟨_, .tlam⟩ | cons _ _ => exact ⟨_, .tlamSp⟩
    | imp _ _ => cases sp with | nil => exact ⟨_, .imp⟩ | cons _ _ => exact ⟨_, .impSp⟩
    | all _ _ => cases sp with | nil => exact ⟨_, .all⟩ | cons _ _ => exact ⟨_, .allSp⟩
    | typeAll _ => cases sp with | nil => exact ⟨_, .tall⟩ | cons _ _ => exact ⟨_, .tallSp⟩
    | db _ => exact ⟨_, .db⟩
    | named _ => exact ⟨_, .named⟩
    | prim _ => exact ⟨_, .prim⟩
    | app _ _ => exact ⟨_, .app⟩
    | typeApp _ _ => exact ⟨_, .typeApp⟩

theorem tmDefInfo_exists (tt : TermTrie) (h : Tm) : ∃ info, TmDefInfo tt h info := by
  cases h with
  | named n => exact ⟨ttGetRankedFn tt n, .named (ttGetRanked_iff.mpr rfl)⟩
  | db _ => exact ⟨.absent, .db⟩
  | prim _ => exact ⟨.absent, .prim⟩
  | app _ _ => exact ⟨.absent, .app⟩
  | lam _ _ => exact ⟨.absent, .lam⟩
  | imp _ _ => exact ⟨.absent, .imp⟩
  | all _ _ => exact ⟨.absent, .all⟩
  | typeApp _ _ => exact ⟨.absent, .typeApp⟩
  | typeLam _ => exact ⟨.absent, .typeLam⟩
  | typeAll _ => exact ⟨.absent, .typeAll⟩

/-- Syntactic size of a `Spine`, matching `tmSize (spRebuildFn h sp)`. -/
def spineSize : Spine → Nat
  | .nil => 0
  | .cons (.tm x) rest => tmSize x + 1 + spineSize rest
  | .cons (.tp _) rest => 1 + spineSize rest

theorem tmSize_spRebuild (h : Tm) (sp : Spine) :
    tmSize (spRebuildFn h sp) = tmSize h + spineSize sp := by
  induction sp generalizing h with
  | nil => simp [spRebuildFn, spineSize]
  | cons arg rest ih =>
    cases arg with
    | tm x => simp [spRebuildFn, spineSize, ih (.app h x), tmSize]; omega
    | tp a => simp [spRebuildFn, spineSize, ih (.typeApp h a), tmSize]; omega

theorem tmSize_tmTInst (d : Nat) (a : Tp) (m : Tm) :
    tmSize (tmTInst d a m) = tmSize m := by
  induction m generalizing d with
  | db _ | named _ | prim _ => rfl
  | app f x ihf ihx => simp [tmTInst, tmSize, ihf, ihx]
  | lam _ b ih | all _ b ih | typeApp b _ ih => simp [tmTInst, tmSize, ih]
  | typeLam b ih | typeAll b ih => simp [tmTInst, tmSize, ih]
  | imp p q ihp ihq => simp [tmTInst, tmSize, ihp, ihq]

/-- Leftmost application head of a `Tm`. -/
def leftHead : Tm → Tm
  | .app f _ => leftHead f
  | .typeApp f _ => leftHead f
  | m => m

/-- Definition rank of an atomic head (`rk + 1` for a definition of rank `rk`, `0` otherwise). -/
def headRank (tt : TermTrie) : Tm → Nat
  | .named n =>
    match ttGetRankedFn tt n with
    | .defn rk _ _ => rk.toNat + 1
    | _ => 0
  | _ => 0

/-- Definition rank of a `WhClass` (`headRank tt h` for `.neu h sp`, `0` otherwise). -/
def whClassHeadRank (tt : TermTrie) : WhClass → Nat
  | .neu h _ => headRank tt h
  | _ => 0

theorem headRank_leftHead_le_of_defRankLt {tt : TermTrie} {bound : Nat} {m : Tm}
    (h : tmDefRankLt tt bound m) : headRank tt (leftHead m) ≤ bound := by
  induction m with
  | db _ | prim _ | lam _ _ | imp _ _ | all _ _ | typeLam _ | typeAll _ =>
    exact Nat.zero_le _
  | named n =>
    simp only [leftHead, headRank]
    cases hr : ttGetRankedFn tt n with
    | absent | param _ => exact Nat.zero_le _
    | defn rk a b =>
      have := h rk a b hr
      dsimp only
      omega
  | app f _ ihf _ =>
    simp only [tmDefRankLt] at h
    exact ihf h.1
  | typeApp f _ ihf =>
    exact ihf h

theorem whClassHeadRank_le_headRank (tt : TermTrie) {h : Tm} {sp : Spine} {c : WhClass}
    (hc : WhClassOf (.wh h sp) c) : whClassHeadRank tt c ≤ headRank tt h := by
  cases hc <;> simp [whClassHeadRank]

theorem headRank_lt_of_defn_unfold {tt : TermTrie} (hacyc : RankedAcyclic tt)
    {h body : Tm} {rk : UNat} {a : Tp}
    (hinfo : TmDefInfo tt h (.defn rk a body)) :
    headRank tt (leftHead body) < headRank tt h := by
  cases hinfo with
  | @named n _ hg =>
    have hrk := (ttGetRanked_iff.mp hg).symm
    have hle := headRank_leftHead_le_of_defRankLt (hacyc _ rk a body hrk)
    have hhr : headRank tt (.named n) = rk.toNat + 1 := by simp [headRank, hrk]
    omega

/-! ### 3b. HOL `fullEta`, `RenSub`, and spine-reduction helpers -/

private theorem reduces_castTy {Γ : Mettapedia.Logic.HOL.Ctx UNat} {τ₁ τ₂ : Ty UNat}
    (h : τ₁ = τ₂) {s t : Term MegConst Γ τ₁} (hr : Reduces s t) :
    Reduces (castTy h s) (castTy h t) := by
  cases h; exact hr

private theorem fullEta_castTy {Γ : Mettapedia.Logic.HOL.Ctx UNat} {τ₁ τ₂ : Ty UNat}
    (h : τ₁ = τ₂) (t : Term MegConst Γ τ₁) :
    fullEta (castTy h t) = castTy h (fullEta t) := by
  cases h; rfl

private theorem fullEtaNeu_castTy {Γ : Mettapedia.Logic.HOL.Ctx UNat} {τ₁ τ₂ : Ty UNat}
    (h : τ₁ = τ₂) (t : Term MegConst Γ τ₁) :
    fullEtaNeu (castTy h t) = castTy h (fullEtaNeu t) := by
  cases h; rfl

private theorem fullEta_heq {Γ₁ Γ₂ : Mettapedia.Logic.HOL.Ctx UNat} {τ₁ τ₂ : Ty UNat}
    (hΓ : Γ₁ = Γ₂) (hτ : τ₁ = τ₂)
    {t₁ : Term MegConst Γ₁ τ₁} {t₂ : Term MegConst Γ₂ τ₂} (ht : HEq t₁ t₂) :
    HEq (fullEta t₁) (fullEta t₂) := by
  subst hΓ; subst hτ; cases eq_of_heq ht; rfl

private theorem renSub_of_heq {Γ₁ Γ₂ : Mettapedia.Logic.HOL.Ctx UNat} {τ₁ τ₂ : Ty UNat}
    {s₁ : Term MegConst Γ₁ τ₁} {s₂ : Term MegConst Γ₂ τ₂} {node : HolNode UNat MegConst}
    (hΓ : Γ₁ = Γ₂) (hτ : τ₁ = τ₂) (hs : HEq s₁ s₂)
    (hsub : RenSub ⟨Γ₂, τ₂, s₂⟩ node) : RenSub ⟨Γ₁, τ₁, s₁⟩ node := by
  subst hΓ; subst hτ; cases eq_of_heq hs; exact hsub

private theorem renSub_castTy_left' {Γ : Mettapedia.Logic.HOL.Ctx UNat} {τ₁ τ₂ : Ty UNat}
    (h : τ₁ = τ₂) {t : Term MegConst Γ τ₁} {u : HolNode UNat MegConst}
    (hsub : RenSub ⟨Γ, τ₂, castTy h t⟩ u) : RenSub ⟨Γ, τ₁, t⟩ u := by
  cases h; exact hsub

private theorem renSub_lift_reducesPlus {Γ₁ : Mettapedia.Logic.HOL.Ctx UNat} {τ₁ : Ty UNat}
    {s s' : Term MegConst Γ₁ τ₁} {node : HolNode UNat MegConst}
    (hsub : RenSub ⟨Γ₁, τ₁, s⟩ node) (hred : Relation.TransGen Reduces s s') :
    ∃ node', Relation.TransGen (StepOrSub (Base := UNat) (Const := MegConst)) node' node ∧
      RenSub ⟨Γ₁, τ₁, s'⟩ node' := by
  induction hred with
  | single h1 =>
    rcases node with ⟨Γ₂, τ₂, t₂⟩
    obtain ⟨t', hrt, hsub'⟩ := renSub_lift_reduces hsub h1
    exact ⟨⟨Γ₂, τ₂, t'⟩, .single (.beta hrt), hsub'⟩
  | tail _ hstep ih =>
    obtain ⟨⟨Γ₂, τ₂, t₂⟩, htr, hsub1⟩ := ih
    obtain ⟨t', hrt, hsub2⟩ := renSub_lift_reduces hsub1 hstep
    exact ⟨⟨Γ₂, τ₂, t'⟩, .head (.beta hrt) htr, hsub2⟩

private theorem transGen_symPair_left {α : Type*} {R : α → α → Prop} {a' a b : α}
    (h : Relation.TransGen R a' a) : Relation.TransGen (SymPair R) (a', b) (a, b) := by
  induction h with
  | single h1 => exact .single (.left h1)
  | tail _ hs ih => exact .tail ih (.left hs)

private theorem transGen_symPair_right {α : Type*} {R : α → α → Prop} {a b' b : α}
    (h : Relation.TransGen R b' b) : Relation.TransGen (SymPair R) (a, b') (a, b) := by
  induction h with
  | single h1 => exact .single (.right h1)
  | tail _ hs ih => exact .tail ih (.right hs)

private theorem transGen_symPair_both {α : Type*} {R : α → α → Prop} {a' a b' b : α}
    (ha : Relation.TransGen R a' a) (hb : Relation.TransGen R b' b) :
    Relation.TransGen (SymPair R) (a', b') (a, b) :=
  (transGen_symPair_left ha).trans (transGen_symPair_right hb)

private theorem stepOrSub_fullEta_lam_of_renSub {Γ : Mettapedia.Logic.HOL.Ctx UNat} {σ τ : Ty UNat}
    {b : Term MegConst (σ :: Γ) τ} {node : HolNode UNat MegConst}
    (hsub : RenSub ⟨Γ, σ ⇒ τ, fullEta (.lam b)⟩ node) :
    StepOrSub (Base := UNat) (Const := MegConst) ⟨σ :: Γ, τ, fullEta b⟩ node :=
  stepOrSub_of_renSub_immediate_renSub (renSub_refl_id (fullEta b)) (.lam (fullEta b))
    (renSub_trans (simpleEta_renSub (σ ⇒ τ) (.lam (fullEta b))) hsub)

private theorem stepOrSub_fullEta_arr_of_renSub {Γ : Mettapedia.Logic.HOL.Ctx UNat} {σ τ : Ty UNat}
    {t : Term MegConst Γ (σ ⇒ τ)} {node : HolNode UNat MegConst}
    (hsub : RenSub ⟨Γ, σ ⇒ τ, fullEta t⟩ node) :
    StepOrSub (Base := UNat) (Const := MegConst)
      ⟨σ :: Γ, τ, fullEta (.app (weaken t) (.var .vz))⟩ node := by
  rw [fullEta_arr t] at hsub
  exact stepOrSub_of_renSub_immediate_renSub (renSub_refl_id _) (.lam _) hsub

private theorem stepOrSub_fullEta_impLeft_of_renSub {Γ : Mettapedia.Logic.HOL.Ctx UNat}
    {p q : Formula MegConst Γ} {node : HolNode UNat MegConst}
    (hsub : RenSub ⟨Γ, .prop, fullEta (.imp p q)⟩ node) :
    StepOrSub (Base := UNat) (Const := MegConst) ⟨Γ, .prop, fullEta p⟩ node :=
  stepOrSub_of_renSub_immediate_renSub (renSub_refl_id (fullEta p))
    (.impLeft (fullEta p) (fullEta q)) hsub

private theorem stepOrSub_fullEta_impRight_of_renSub {Γ : Mettapedia.Logic.HOL.Ctx UNat}
    {p q : Formula MegConst Γ} {node : HolNode UNat MegConst}
    (hsub : RenSub ⟨Γ, .prop, fullEta (.imp p q)⟩ node) :
    StepOrSub (Base := UNat) (Const := MegConst) ⟨Γ, .prop, fullEta q⟩ node :=
  stepOrSub_of_renSub_immediate_renSub (renSub_refl_id (fullEta q))
    (.impRight (fullEta p) (fullEta q)) hsub

private theorem stepOrSub_fullEta_all_of_renSub {Γ : Mettapedia.Logic.HOL.Ctx UNat} {σ : Ty UNat}
    {b : Formula MegConst (σ :: Γ)} {node : HolNode UNat MegConst}
    (hsub : RenSub ⟨Γ, .prop, fullEta (.all b)⟩ node) :
    StepOrSub (Base := UNat) (Const := MegConst) ⟨σ :: Γ, .prop, fullEta b⟩ node :=
  stepOrSub_of_renSub_immediate_renSub (renSub_refl_id (fullEta b)) (.all (fullEta b)) hsub

theorem toHolTm_spRebuild_reduces {env : TermEnv} {θ : Nat → Ty UNat} {ts : TpList}
    {sp : Spine} {h1 h2 : Tm} {ty tyH : Tp}
    (hbc1 : tmBindClosed (spRebuildFn h1 sp) = true)
    (hbc2 : tmBindClosed (spRebuildFn h2 sp) = true)
    (hi1 : TmPlainInfer env ts (spRebuildFn h1 sp) ty)
    (hi2 : TmPlainInfer env ts (spRebuildFn h2 sp) ty)
    (hh1 : TmPlainInfer env ts h1 tyH) (hh2 : TmPlainInfer env ts h2 tyH)
    (hred : ∀ β, Reduces
      (toHolTm env θ β ts h1 tyH (by rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hbc1; exact hbc1.1) hh1)
      (toHolTm env θ β ts h2 tyH (by rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hbc2; exact hbc2.1) hh2)) :
    ∀ α, Reduces
      (toHolTm env θ α ts (spRebuildFn h1 sp) ty hbc1 hi1)
      (toHolTm env θ α ts (spRebuildFn h2 sp) ty hbc2 hi2) := by
  induction sp generalizing h1 h2 tyH with
  | nil =>
    intro α
    have hty : tyH = ty := tmPlainInfer_unique hh1 hi1
    subst hty
    exact hred α
  | cons arg rest ih =>
    intro α
    cases arg with
    | tm x =>
      have hbc1' : tmBindClosed h1 = true ∧ tmBindClosed x = true ∧ spineBindClosed rest = true := by
        rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hbc1
        simp only [spineBindClosed, Bool.and_eq_true] at hbc1
        exact ⟨hbc1.1, hbc1.2.1, hbc1.2.2⟩
      have hbc2' : tmBindClosed h2 = true ∧ tmBindClosed x = true ∧ spineBindClosed rest = true := by
        rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hbc2
        simp only [spineBindClosed, Bool.and_eq_true] at hbc2
        exact ⟨hbc2.1, hbc2.2.1, hbc2.2.2⟩
      obtain ⟨tyApp, happ1, _⟩ := spineTyped_of_spRebuild (h := .app h1 x) (sp := rest) hi1
      cases happ1 with
      | @app _ _ _ a _ hf1 hx =>
        have htyH : tyH = .arr a tyApp := tmPlainInfer_unique hh1 hf1
        subst htyH
        have happ2 : TmPlainInfer env ts (.app h2 x) tyApp := .app hh2 hx
        refine ih (h1 := .app h1 x) (h2 := .app h2 x) (tyH := tyApp)
          hbc1 hbc2 hi1 hi2 (.app hh1 hx) happ2 (fun β => ?_) α
        rw [toHolTm_app θ β (by simp [tmBindClosed, hbc1'.1, hbc1'.2.1]) hbc1'.1 hbc1'.2.1 (.app hh1 hx) hh1 hx,
            toHolTm_app θ β (by simp [tmBindClosed, hbc2'.1, hbc2'.2.1]) hbc2'.1 hbc2'.2.1 happ2 hh2 hx]
        exact reduces_appFun _ (hred β)
    | tp a =>
      have hbc1' : tmBindClosed h1 = true ∧ spineBindClosed rest = true := by
        rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hbc1
        exact ⟨hbc1.1, hbc1.2⟩
      have hbc2' : tmBindClosed h2 = true ∧ spineBindClosed rest = true := by
        rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hbc2
        exact ⟨hbc2.1, hbc2.2⟩
      obtain ⟨tyApp, hta1, _⟩ := spineTyped_of_spRebuild (h := .typeApp h1 a) (sp := rest) hi1
      cases hta1 with
      | @typeApp _ _ _ b ha hf1 =>
        have htyH : tyH = .all b := tmPlainInfer_unique hh1 hf1
        subst htyH
        have hta2 : TmPlainInfer env ts (.typeApp h2 a) (tpInst 0 a b) := .typeApp ha hh2
        refine ih (h1 := .typeApp h1 a) (h2 := .typeApp h2 a) (tyH := tpInst 0 a b)
          hbc1 hbc2 hi1 hi2 (.typeApp ha hh1) hta2 (fun β => ?_) α
        rw [toHolTm_typeApp θ β hbc1'.1 ha (.typeApp ha hh1) hh1,
            toHolTm_typeApp θ β hbc2'.1 ha hta2 hh2]
        exact reduces_castTy _ (hred (tCons (toHolTp θ defaultArgs a) β))

theorem toHolTm_spRebuild_eq {env : TermEnv} {θ : Nat → Ty UNat} {ts : TpList}
    {sp : Spine} {h1 h2 : Tm} {ty tyH : Tp}
    (hbc1 : tmBindClosed (spRebuildFn h1 sp) = true)
    (hbc2 : tmBindClosed (spRebuildFn h2 sp) = true)
    (hi1 : TmPlainInfer env ts (spRebuildFn h1 sp) ty)
    (hi2 : TmPlainInfer env ts (spRebuildFn h2 sp) ty)
    (hh1 : TmPlainInfer env ts h1 tyH) (hh2 : TmPlainInfer env ts h2 tyH)
    (heq : ∀ β,
      toHolTm env θ β ts h1 tyH (by rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hbc1; exact hbc1.1) hh1 =
      toHolTm env θ β ts h2 tyH (by rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hbc2; exact hbc2.1) hh2) :
    ∀ α,
      toHolTm env θ α ts (spRebuildFn h1 sp) ty hbc1 hi1 =
      toHolTm env θ α ts (spRebuildFn h2 sp) ty hbc2 hi2 := by
  induction sp generalizing h1 h2 tyH with
  | nil =>
    intro α
    have hty : tyH = ty := tmPlainInfer_unique hh1 hi1
    subst hty
    exact heq α
  | cons arg rest ih =>
    intro α
    cases arg with
    | tm x =>
      have hbc1' : tmBindClosed h1 = true ∧ tmBindClosed x = true ∧ spineBindClosed rest = true := by
        rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hbc1
        simp only [spineBindClosed, Bool.and_eq_true] at hbc1
        exact ⟨hbc1.1, hbc1.2.1, hbc1.2.2⟩
      have hbc2' : tmBindClosed h2 = true ∧ tmBindClosed x = true ∧ spineBindClosed rest = true := by
        rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hbc2
        simp only [spineBindClosed, Bool.and_eq_true] at hbc2
        exact ⟨hbc2.1, hbc2.2.1, hbc2.2.2⟩
      obtain ⟨tyApp, happ1, _⟩ := spineTyped_of_spRebuild (h := .app h1 x) (sp := rest) hi1
      cases happ1 with
      | @app _ _ _ a _ hf1 hx =>
        have htyH : tyH = .arr a tyApp := tmPlainInfer_unique hh1 hf1
        subst htyH
        have happ2 : TmPlainInfer env ts (.app h2 x) tyApp := .app hh2 hx
        refine ih (h1 := .app h1 x) (h2 := .app h2 x) (tyH := tyApp)
          hbc1 hbc2 hi1 hi2 (.app hh1 hx) happ2 (fun β => ?_) α
        rw [toHolTm_app θ β (by simp [tmBindClosed, hbc1'.1, hbc1'.2.1]) hbc1'.1 hbc1'.2.1 (.app hh1 hx) hh1 hx,
            toHolTm_app θ β (by simp [tmBindClosed, hbc2'.1, hbc2'.2.1]) hbc2'.1 hbc2'.2.1 happ2 hh2 hx,
            heq β]
    | tp a =>
      have hbc1' : tmBindClosed h1 = true ∧ spineBindClosed rest = true := by
        rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hbc1
        exact ⟨hbc1.1, hbc1.2⟩
      have hbc2' : tmBindClosed h2 = true ∧ spineBindClosed rest = true := by
        rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hbc2
        exact ⟨hbc2.1, hbc2.2⟩
      obtain ⟨tyApp, hta1, _⟩ := spineTyped_of_spRebuild (h := .typeApp h1 a) (sp := rest) hi1
      cases hta1 with
      | @typeApp _ _ _ b ha hf1 =>
        have htyH : tyH = .all b := tmPlainInfer_unique hh1 hf1
        subst htyH
        have hta2 : TmPlainInfer env ts (.typeApp h2 a) (tpInst 0 a b) := .typeApp ha hh2
        refine ih (h1 := .typeApp h1 a) (h2 := .typeApp h2 a) (tyH := tpInst 0 a b)
          hbc1 hbc2 hi1 hi2 (.typeApp ha hh1) hta2 (fun β => ?_) α
        rw [toHolTm_typeApp θ β hbc1'.1 ha (.typeApp ha hh1) hh1,
            toHolTm_typeApp θ β hbc2'.1 ha hta2 hh2,
            heq (tCons (toHolTp θ defaultArgs a) β)]

/-- Type-argument stream accumulated along a `Spine` for `toHolTm`. -/
def spAlpha (θ : Nat → Ty UNat) : Spine → (Nat → Ty UNat) → (Nat → Ty UNat)
  | .nil, α => α
  | .cons (.tm _) rest, α => spAlpha θ rest α
  | .cons (.tp a) rest, α => tCons (toHolTp θ defaultArgs a) (spAlpha θ rest α)

/-- Every `.tm` argument occurring in a spine has its `fullEta` HOL translation strictly
smaller under `StepOrSub` than `node`. -/
def SpineArgsLt (env : TermEnv) (ts : TpList) (θ : Nat → Ty UNat) (node : HolNode UNat MegConst) :
    Spine → Prop
  | .nil => True
  | .cons (.tm x) rest =>
      (∀ (a : Tp) (hbcx : tmBindClosed x = true) (hx : TmPlainInfer env ts x a),
        StepOrSub (Base := UNat) (Const := MegConst)
          ⟨toHolCtx θ ts, toHolTp θ defaultArgs a,
            fullEta (toHolTm env θ defaultArgs ts x a hbcx hx)⟩ node) ∧
      SpineArgsLt env ts θ node rest
  | .cons (.tp _) rest =>
      SpineArgsLt env ts θ node rest

theorem spineArgsLt_of_spRebuild {env : TermEnv} {ts : TpList} {θ : Nat → Ty UNat}
    {node : HolNode UNat MegConst} {sp : Spine} {h : Tm} {ty tyH : Tp}
    (hbc : tmBindClosed (spRebuildFn h sp) = true)
    (hi : TmPlainInfer env ts (spRebuildFn h sp) ty)
    (hh : TmPlainInfer env ts h tyH)
    (hst : SpineTyped env ts tyH sp)
    (α : Nat → Ty UNat)
    (hsub : RenSub ⟨toHolCtx θ ts, toHolTp θ α ty, fullEta (toHolTm env θ α ts (spRebuildFn h sp) ty hbc hi)⟩ node) :
    RenSub ⟨toHolCtx θ ts, toHolTp θ (spAlpha θ sp α) tyH,
      fullEtaNeu (toHolTm env θ (spAlpha θ sp α) ts h tyH
        (by rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hbc; exact hbc.1) hh)⟩ node ∧
    SpineArgsLt env ts θ node sp := by
  induction sp generalizing h tyH α with
  | nil =>
    cases hst with
    | nil =>
      have hty : tyH = ty := tmPlainInfer_unique hh hi
      subst hty
      exact ⟨renSub_trans (renSub_fullEtaNeu_fullEta _) hsub, trivial⟩
  | cons arg rest ih =>
    cases arg with
    | tm x =>
      cases hst with
      | @tm a b _ _ hx hrest =>
        have hbc' : tmBindClosed h = true ∧ tmBindClosed x = true := by
          rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hbc
          simp only [spineBindClosed, Bool.and_eq_true] at hbc
          exact ⟨hbc.1, hbc.2.1⟩
        obtain ⟨hsub_hx, hlt_rest⟩ :=
          ih (h := .app h x) (tyH := b) hbc hi (.app hh hx) hrest α hsub
        rw [toHolTm_app θ (spAlpha θ rest α) (by simp [tmBindClosed, hbc'.1, hbc'.2]) hbc'.1 hbc'.2
              (.app hh hx) hh hx] at hsub_hx
        simp only [fullEtaNeu] at hsub_hx
        refine ⟨renSub_trans (.step (renSub_refl_id _) (.appFun _ _)) hsub_hx, ?_, hlt_rest⟩
        intro a' hbcx hx'
        have ha' : a' = a := tmPlainInfer_unique hx' hx
        subst ha'
        exact stepOrSub_of_renSub_immediate_renSub (renSub_refl_id _) (.appArg _ _) hsub_hx
    | tp a =>
      cases hst with
      | @tp _ b _ ha hrest =>
        have hbc_h : tmBindClosed h = true := by
          rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hbc; exact hbc.1
        obtain ⟨hsub_ha, hlt_rest⟩ :=
          ih (h := .typeApp h a) (tyH := tpInst 0 a b) hbc hi (.typeApp ha hh) hrest α hsub
        rw [toHolTm_typeApp θ (spAlpha θ rest α) hbc_h ha (.typeApp ha hh) hh,
            fullEtaNeu_castTy] at hsub_ha
        exact ⟨renSub_castTy_left' _ hsub_ha, hlt_rest⟩

/-! ### 3c. Totality of `whnf.peel` (`whnfPeel_total`) -/

/-- Outcome of `whnfPeel_total`: either `fullEta ∘ toHolTm` strictly β-reduces, or `toHolTm` is
identical while `tmSize` strictly drops (at least one `tlamBeta`, zero `lamBeta`), or zero β/tβ
steps occurred (`d_out = d_in`, `spRebuildFn hw spw = spRebuildFn m sp`, `hw = leftHead m`). -/
def WhnfPeelOutcome (env : TermEnv) (ts : TpList) (m : Tm) (sp : Spine) (hw : Tm) (spw : Spine)
    (ty : Tp) (d_in d_out : Tm)
    (hdbc_in : tmBindClosed d_in = true) (hdi_in : TmPlainInfer env ts d_in ty)
    (hdbc_out : tmBindClosed d_out = true) (hdi_out : TmPlainInfer env ts d_out ty) : Prop :=
  (∀ θ α, Relation.TransGen Reduces
      (fullEta (toHolTm env θ α ts d_in ty hdbc_in hdi_in))
      (fullEta (toHolTm env θ α ts d_out ty hdbc_out hdi_out))) ∨
  ((∀ θ α, toHolTm env θ α ts d_in ty hdbc_in hdi_in =
      toHolTm env θ α ts d_out ty hdbc_out hdi_out) ∧ tmSize d_out < tmSize d_in) ∨
  (d_out = d_in ∧ spRebuildFn hw spw = spRebuildFn m sp ∧ hw = leftHead m)

private theorem whnfPeel_total_aux {env : TermEnv} (henv : WellTypedEnv env)
    (ts : TpList) (ty : Tp)
    (t₀ : Term MegConst (toHolCtx defaultArgs ts) (toHolTp defaultArgs defaultArgs ty))
    (hacc : Acc (fun later earlier => Reduces earlier later) t₀) :
    ∀ (szD szM : Nat) (m : Tm) (sp : Spine)
      (hbc : tmBindClosed (spRebuildFn m sp) = true)
      (hi : TmPlainInfer env ts (spRebuildFn m sp) ty)
      (d_in : Tm) (hd_in : TmDeltaTT env.tt (spRebuildFn m sp) d_in),
      tmSize d_in ≤ szD →
      tmSize m ≤ szM →
      toHolTm env defaultArgs defaultArgs ts d_in ty
        (tmDeltaTT_bindClosed henv.closedProtDefs hd_in hbc)
        (tmDeltaTT_preserves_plainInfer henv hd_in hi) = t₀ →
      ∃ hw spw, ∃ hpeel : WhnfPeel m sp (.wh hw spw),
        ∃ d_out, ∃ hd_out : TmDeltaTT env.tt (spRebuildFn hw spw) d_out,
          WhnfPeelOutcome env ts m sp hw spw ty d_in d_out
            (tmDeltaTT_bindClosed henv.closedProtDefs hd_in hbc)
            (tmDeltaTT_preserves_plainInfer henv hd_in hi)
            (tmDeltaTT_bindClosed henv.closedProtDefs hd_out
              (whnfPeel_sound henv.closedProtDefs hpeel hbc hd_in).1)
            (tmDeltaTT_preserves_plainInfer henv hd_out
              (whnfPeel_preserves_plainInfer henv hpeel hbc hi)) := by
  induction hacc with
  | intro t₀ _ ih_red =>
    intro szD
    induction szD with
    | zero =>
      intro _ m sp _ _ d_in _ hszD _ _
      cases d_in <;> simp [tmSize] at hszD
    | succ kD ih_szD =>
      intro szM
      induction szM with
      | zero =>
        intro m _ _ _ _ _ _ hszM _
        cases m <;> simp [tmSize] at hszM
      | succ kM ih_szM =>
        intro m sp hbc hi d_in hd_in hszD hszM ht₀
        cases m with
        | app f x =>
          have hszf : tmSize f ≤ kM := by simp only [tmSize] at hszM; omega
          obtain ⟨hw, spw, hpeel, d_out, hd_out, hout⟩ :=
            ih_szM f (.cons (.tm x) sp) hbc hi d_in hd_in hszD hszf ht₀
          exact ⟨hw, spw, .app hpeel, d_out, hd_out, hout⟩
        | typeApp f a =>
          have hszf : tmSize f ≤ kM := by simp only [tmSize] at hszM; omega
          obtain ⟨hw, spw, hpeel, d_out, hd_out, hout⟩ :=
            ih_szM f (.cons (.tp a) sp) hbc hi d_in hd_in hszD hszf ht₀
          exact ⟨hw, spw, .typeApp hpeel, d_out, hd_out, hout⟩
        | lam a b =>
          cases sp with
          | nil => exact ⟨.lam a b, .nil, .lamNil, d_in, hd_in, .inr (.inr ⟨rfl, rfl, rfl⟩)⟩
          | cons arg rest =>
            cases arg with
            | tp t => exact ⟨.lam a b, .cons (.tp t) rest, .lamTp, d_in, hd_in, .inr (.inr ⟨rfl, rfl, rfl⟩)⟩
            | tm x =>
              let m' := tmInst 0 x b
              have hbc_parts : tmBindClosed b = true ∧ tmBindClosed x = true ∧ spineBindClosed rest = true := by
                rw [spRebuildFn, tmBindClosed_spRebuild, Bool.and_eq_true] at hbc
                simp only [tmBindClosed, Bool.and_eq_true] at hbc
                exact ⟨hbc.1.1, hbc.1.2, hbc.2⟩
              have hbc_mid : tmBindClosed (spRebuildFn m' rest) = true := by
                rw [tmBindClosed_spRebuild, Bool.and_eq_true]
                exact ⟨tmBindClosed_inst hbc_parts.2.1 hbc_parts.1, hbc_parts.2.2⟩
              have hi_mid : TmPlainInfer env ts (spRebuildFn m' rest) ty :=
                tmPlainInfer_spRebuild_replace (fun ty0 happ => by
                  cases happ with
                  | app hlam hx =>
                    cases hlam with
                    | lam _ hb => exact tmPlainInfer_inst0 hx hbc_parts.1 hb) hi
              obtain ⟨dhx, drest, hhx, hsp, hd_eq⟩ :=
                (tmDeltaTT_spRebuild_iff (h := .app (.lam a b) x) (sp := rest)).mp hd_in
              cases hhx with
              | @app _ _ _ dx hlam hdx =>
                cases hlam with
                | @lam _ _ db hdb =>
                  let d_mid := spRebuildFn (tmInst 0 dx db) drest
                  have hd_mid : TmDeltaTT env.tt (spRebuildFn m' rest) d_mid :=
                    tmDeltaTT_spRebuild_iff.mpr ⟨tmInst 0 dx db, drest,
                      tmDeltaTT_inst henv.closedProtDefs hdx hdb, hsp, rfl⟩
                  have hdbc_in := tmDeltaTT_bindClosed henv.closedProtDefs hd_in hbc
                  have hdi_in := tmDeltaTT_preserves_plainInfer henv hd_in hi
                  have hdbc_mid := tmDeltaTT_bindClosed henv.closedProtDefs hd_mid hbc_mid
                  have hdi_mid := tmDeltaTT_preserves_plainInfer henv hd_mid hi_mid
                  have hred_all : ∀ θ α, Reduces
                      (toHolTm env θ α ts d_in ty hdbc_in hdi_in)
                      (toHolTm env θ α ts d_mid ty hdbc_mid hdi_mid) := by
                    intro θ α
                    have hdi_in' : TmPlainInfer env ts (spRebuildFn (.app (.lam a db) dx) drest) ty :=
                      hd_eq ▸ hdi_in
                    have hdbc_in' : tmBindClosed (spRebuildFn (.app (.lam a db) dx) drest) = true :=
                      hd_eq ▸ hdbc_in
                    obtain ⟨tyH, hh_in, _⟩ := spineTyped_of_spRebuild hdi_in'
                    cases hh_in with
                    | app hlam_d hx_d =>
                      cases hlam_d with
                      | lam ha_pl hb_d =>
                        have hbc_db : tmBindClosed db = true :=
                          tmDeltaTT_bindClosed henv.closedProtDefs hdb hbc_parts.1
                        have hbc_dx : tmBindClosed dx = true :=
                          tmDeltaTT_bindClosed henv.closedProtDefs hdx hbc_parts.2.1
                        have hh_mid : TmPlainInfer env ts (tmInst 0 dx db) tyH :=
                          tmPlainInfer_inst0 hx_d hbc_db hb_d
                        have hstep := toHolTm_spRebuild_reduces (θ := θ)
                          hdbc_in' hdbc_mid hdi_in' hdi_mid (.app (.lam ha_pl hb_d) hx_d) hh_mid
                          (fun β => by
                            have hbc_lam : tmBindClosed (.lam a db) = true := hbc_db
                            rw [toHolTm_app θ β (by simp [tmBindClosed, hbc_db, hbc_dx]) hbc_lam hbc_dx
                                  (.app (.lam ha_pl hb_d) hx_d) (.lam ha_pl hb_d) hx_d,
                                toHolTm_lam θ β hbc_lam (.lam ha_pl hb_d) hb_d,
                                toHolTm_tmInst0 θ β ts ha_pl dx db tyH hbc_dx hx_d hbc_db hb_d _ hh_mid]
                            exact ⟨.beta _ _⟩) α
                        subst hd_eq
                        exact hstep
                  have hred0 : Reduces t₀ (toHolTm env defaultArgs defaultArgs ts d_mid ty hdbc_mid hdi_mid) :=
                    ht₀ ▸ hred_all defaultArgs defaultArgs
                  obtain ⟨hw, spw, hpeel', d_out, hd_out, hout⟩ :=
                    ih_red _ hred0 (tmSize d_mid) (tmSize m') m' rest hbc_mid hi_mid d_mid hd_mid
                      (Nat.le_refl _) (Nat.le_refl _) rfl
                  refine ⟨hw, spw, .lamBeta (tmInst_iff.mpr rfl) hpeel', d_out, hd_out, .inl (fun θ α => ?_)⟩
                  have h1 := fullEta_of_reduces (hred_all θ α)
                  rcases hout with hbr1 | ⟨hbr2, _⟩ | ⟨hbr3, _, _⟩
                  · exact h1.trans (hbr1 θ α)
                  · rw [← hbr2 θ α]; exact h1
                  · subst hbr3; exact h1
        | typeLam b =>
          cases sp with
          | nil => exact ⟨.typeLam b, .nil, .tlamNil, d_in, hd_in, .inr (.inr ⟨rfl, rfl, rfl⟩)⟩
          | cons arg rest =>
            cases arg with
            | tm x => exact ⟨.typeLam b, .cons (.tm x) rest, .tlamTm, d_in, hd_in, .inr (.inr ⟨rfl, rfl, rfl⟩)⟩
            | tp a =>
              let m' := tmTInst 0 a b
              have hbc_parts : tmFv b = 0 ∧ tmBindClosed b = true ∧ spineBindClosed rest = true := by
                rw [spRebuildFn, tmBindClosed_spRebuild, Bool.and_eq_true] at hbc
                simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq] at hbc
                exact ⟨hbc.1.1, hbc.1.2, hbc.2⟩
              have hbc_mid : tmBindClosed (spRebuildFn m' rest) = true := by
                rw [tmBindClosed_spRebuild, Bool.and_eq_true, tmBindClosed_tinst]
                exact ⟨hbc_parts.2.1, hbc_parts.2.2⟩
              have hi_mid : TmPlainInfer env ts (spRebuildFn m' rest) ty :=
                tmPlainInfer_spRebuild_replace (fun ty0 htapp => by
                  cases htapp with
                  | @typeApp _ _ _ c ha htl =>
                    cases htl with
                    | typeLam hb =>
                      have hb0 : TmPlainInfer env .nil b c :=
                        tmPlainInfer_ctx_agree (fun i hlt => by omega) hb
                      exact tmPlainInfer_append (ts1 := .nil) (ts2 := ts)
                        (tmPlainInfer_tinst henv (d := 0) ha hb0)) hi
              obtain ⟨dha, drest, hha, hsp, hd_eq⟩ :=
                (tmDeltaTT_spRebuild_iff (h := .typeApp (.typeLam b) a) (sp := rest)).mp hd_in
              cases hha with
              | typeApp htl =>
                cases htl with
                | @typeLam _ db hdb =>
                  let d_mid := spRebuildFn (tmTInst 0 a db) drest
                  have hd_mid : TmDeltaTT env.tt (spRebuildFn m' rest) d_mid :=
                    tmDeltaTT_spRebuild_iff.mpr ⟨tmTInst 0 a db, drest,
                      tmDeltaTT_tinst henv.closedProtDefs hdb, hsp, rfl⟩
                  have hdbc_in := tmDeltaTT_bindClosed henv.closedProtDefs hd_in hbc
                  have hdi_in := tmDeltaTT_preserves_plainInfer henv hd_in hi
                  have hdbc_mid := tmDeltaTT_bindClosed henv.closedProtDefs hd_mid hbc_mid
                  have hdi_mid := tmDeltaTT_preserves_plainInfer henv hd_mid hi_mid
                  have heq_all : ∀ θ α,
                      toHolTm env θ α ts d_in ty hdbc_in hdi_in =
                      toHolTm env θ α ts d_mid ty hdbc_mid hdi_mid := by
                    intro θ α
                    have hdi_in' : TmPlainInfer env ts (spRebuildFn (.typeApp (.typeLam db) a) drest) ty :=
                      hd_eq ▸ hdi_in
                    have hdbc_in' : tmBindClosed (spRebuildFn (.typeApp (.typeLam db) a) drest) = true :=
                      hd_eq ▸ hdbc_in
                    obtain ⟨tyH, hh_in, _⟩ := spineTyped_of_spRebuild hdi_in'
                    cases hh_in with
                    | @typeApp _ _ _ c ha htl_d =>
                      cases htl_d with
                      | typeLam hb_d =>
                        have hbc_tl : tmBindClosed (.typeApp (.typeLam db) a) = true := by
                          rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hdbc_in'; exact hdbc_in'.1
                        have hfv_db : tmFv db = 0 := by
                          simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq] at hbc_tl; exact hbc_tl.1
                        have hb0_d : TmPlainInfer env .nil db c :=
                          tmPlainInfer_ctx_agree (fun i hlt => by omega) hb_d
                        have hh_mid : TmPlainInfer env ts (tmTInst 0 a db) (tpInst 0 a c) :=
                          tmPlainInfer_append (ts1 := .nil) (ts2 := ts)
                            (tmPlainInfer_tinst henv (d := 0) ha hb0_d)
                        have hstep := toHolTm_spRebuild_eq (θ := θ)
                          hdbc_in' hdbc_mid hdi_in' hdi_mid (.typeApp ha (.typeLam hb_d)) hh_mid
                          (fun β => toHolTm_tbeta henv θ β ts ha hbc_tl (.typeLam hb_d)
                            (.typeApp ha (.typeLam hb_d)) _ hh_mid) α
                        subst hd_eq
                        exact hstep
                  have hsz_lt : tmSize d_mid < tmSize d_in := by
                    rw [hd_eq, tmSize_spRebuild, tmSize_spRebuild, tmSize_tmTInst]
                    simp only [tmSize]
                    omega
                  have hsz_le : tmSize d_mid ≤ kD := by omega
                  obtain ⟨hw, spw, hpeel', d_out, hd_out, hout⟩ :=
                    ih_szD (tmSize m') m' rest hbc_mid hi_mid d_mid hd_mid hsz_le (Nat.le_refl _)
                      ((heq_all defaultArgs defaultArgs).symm.trans ht₀)
                  refine ⟨hw, spw, .tlamBeta (tmTInst_iff.mpr rfl) hpeel', d_out, hd_out, ?_⟩
                  rcases hout with hbr1 | ⟨hbr2, hsz2⟩ | ⟨hbr3, _, _⟩
                  · exact .inl (fun θ α => by rw [heq_all θ α]; exact hbr1 θ α)
                  · exact .inr (.inl ⟨fun θ α => (heq_all θ α).trans (hbr2 θ α), Nat.lt_trans hsz2 hsz_lt⟩)
                  · subst hbr3
                    exact .inr (.inl ⟨heq_all, hsz_lt⟩)
        | db i => exact ⟨.db i, sp, .db, d_in, hd_in, .inr (.inr ⟨rfl, rfl, rfl⟩)⟩
        | named n => exact ⟨.named n, sp, .named, d_in, hd_in, .inr (.inr ⟨rfl, rfl, rfl⟩)⟩
        | prim i => exact ⟨.prim i, sp, .prim, d_in, hd_in, .inr (.inr ⟨rfl, rfl, rfl⟩)⟩
        | imp p q => exact ⟨.imp p q, sp, .imp, d_in, hd_in, .inr (.inr ⟨rfl, rfl, rfl⟩)⟩
        | all a b => exact ⟨.all a b, sp, .all, d_in, hd_in, .inr (.inr ⟨rfl, rfl, rfl⟩)⟩
        | typeAll b => exact ⟨.typeAll b, sp, .typeAll, d_in, hd_in, .inr (.inr ⟨rfl, rfl, rfl⟩)⟩

/-- Totality of `whnf.peel` on any well-typed `tmBindClosed` term applied to a spine. -/
theorem whnfPeel_total {env : TermEnv} (henv : WellTypedEnv env)
    {ts : TpList} {m : Tm} {sp : Spine} {ty : Tp}
    (hbc : tmBindClosed (spRebuildFn m sp) = true)
    (hi : TmPlainInfer env ts (spRebuildFn m sp) ty)
    {d_in : Tm} (hd_in : TmDeltaTT env.tt (spRebuildFn m sp) d_in) :
    ∃ hw spw, ∃ hpeel : WhnfPeel m sp (.wh hw spw),
      ∃ d_out, ∃ hd_out : TmDeltaTT env.tt (spRebuildFn hw spw) d_out,
        WhnfPeelOutcome env ts m sp hw spw ty d_in d_out
          (tmDeltaTT_bindClosed henv.closedProtDefs hd_in hbc)
          (tmDeltaTT_preserves_plainInfer henv hd_in hi)
          (tmDeltaTT_bindClosed henv.closedProtDefs hd_out
            (whnfPeel_sound henv.closedProtDefs hpeel hbc hd_in).1)
          (tmDeltaTT_preserves_plainInfer henv hd_out
            (whnfPeel_preserves_plainInfer henv hpeel hbc hi)) := by
  let t₀ := toHolTm env defaultArgs defaultArgs ts d_in ty
    (tmDeltaTT_bindClosed henv.closedProtDefs hd_in hbc)
    (tmDeltaTT_preserves_plainInfer henv hd_in hi)
  exact whnfPeel_total_aux henv ts ty t₀ (BetaNormalization.stronglyNormalizing t₀)
    (tmSize d_in) (tmSize m) m sp hbc hi d_in hd_in (Nat.le_refl _) (Nat.le_refl _) rfl

/-! ### 3d. `typeLam` and `typeApp`-`tshift` HOL invariance for `convCls_total_plain` -/

private theorem toHolTm_typeLam_body_heq {env : TermEnv} (θ α : Nat → Ty UNat) {ts : TpList}
    {da' : Tm} {c : Tp}
    (hbc_tl : tmBindClosed (.typeLam da') = true)
    (hi_tl : TmPlainInfer env ts (.typeLam da') (.all c))
    (hbc_b : tmBindClosed da' = true)
    (hi_b : TmPlainInfer env (tpsShift1Fn ts) da' c) :
    HEq (fullEta (toHolTm env (tCons (α 0) θ) (tTail α) (tpsShift1Fn ts) da' c hbc_b hi_b))
        (fullEta (toHolTm env θ α ts (.typeLam da') (.all c) hbc_tl hi_tl)) := by
  have hfv : tmFv da' = 0 := by
    simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq] at hbc_tl; exact hbc_tl.1
  have hb0 : TmPlainInfer env .nil da' c := tmPlainInfer_ctx_agree (fun i hlt => by omega) hi_b
  have hctx : toHolCtx (tCons (α 0) θ) (tpsShift1Fn ts) = toHolCtx θ ts := by
    simpa [tpsShift1Fn, tDrop_zero_one_tCons] using toHolCtx_tshift 0 1 (tCons (α 0) θ) ts
  refine fullEta_heq hctx rfl ?_
  rw [toHolTm_eq_weakenNil (tCons (α 0) θ) (tTail α) (tpsShift1Fn ts) da' c hfv hbc_b hi_b hb0,
      toHolTm_typeLam θ α hbc_tl hbc_b hi_tl hb0]
  exact weakenNil_heq hctx rfl HEq.rfl

private theorem toHolTm_ty_heq {env : TermEnv} (θ α : Nat → Ty UNat) {ts : TpList}
    {m : Tm} {ty₁ ty₂ : Tp} (h : ty₁ = ty₂)
    (hbc : tmBindClosed m = true) (h1 : TmPlainInfer env ts m ty₁) (h2 : TmPlainInfer env ts m ty₂) :
    HEq (toHolTm env θ α ts m ty₁ hbc h1) (toHolTm env θ α ts m ty₂ hbc h2) := by
  subst h; rfl

private theorem toHolTm_alpha_heq {env : TermEnv} (θ : Nat → Ty UNat) {α₁ α₂ : Nat → Ty UNat}
    {ts : TpList} {m : Tm} {ty : Tp} (h : α₁ = α₂)
    (hbc : tmBindClosed m = true) (hi : TmPlainInfer env ts m ty) :
    HEq (toHolTm env θ α₁ ts m ty hbc hi) (toHolTm env θ α₂ ts m ty hbc hi) := by
  subst h; rfl

private theorem toHolTm_typeApp_tshift_var0_heq {env : TermEnv} (henv : WellTypedEnv env)
    (θ α : Nat → Ty UNat) {ts : TpList} {db : Tm} {c : Tp}
    (hbc_b : tmBindClosed db = true)
    (hi_b : TmPlainInfer env ts db (.all c))
    (hbc_ta : tmBindClosed (.typeApp (tmTShift 0 1 db) (.var .z)) = true)
    (hi_ta : TmPlainInfer env (tpsShift1Fn ts) (.typeApp (tmTShift 0 1 db) (.var .z)) c) :
    HEq (fullEta (toHolTm env (tCons (α 0) θ) (tTail α) (tpsShift1Fn ts)
          (.typeApp (tmTShift 0 1 db) (.var .z)) c hbc_ta hi_ta))
        (fullEta (toHolTm env θ α ts db (.all c) hbc_b hi_b)) := by
  have hctx : toHolCtx (tCons (α 0) θ) (tpsShift1Fn ts) = toHolCtx θ ts := by
    simpa [tpsShift1Fn, tDrop_zero_one_tCons] using toHolCtx_tshift 0 1 (tCons (α 0) θ) ts
  refine fullEta_heq hctx rfl ?_
  have hsh_inf : TmPlainInfer env (tpsShift1Fn ts) (tmTShift 0 1 db) (.all (tpShift 1 1 c)) := by
    simpa [tpsShift1Fn, tpShift] using tmPlainInfer_tshift henv (c := 0) (k := 1) hi_b
  have hc_eq : tpInst 0 (.var .z) (tpShift 1 1 c) = c := tpInst_var0_tpShift1_gen 0 c
  have hta_heq := toHolTm_ty_heq (tCons (α 0) θ) (tTail α) hc_eq.symm hbc_ta hi_ta (.typeApp rfl hsh_inf)
  have hbc_sh : tmBindClosed (tmTShift 0 1 db) = true := hbc_ta
  have hshift := toHolTm_tmTShift henv 0 1 (tCons (α 0) θ) α ts db (.all c) hbc_b hi_b hbc_sh hsh_inf
  rw [tDrop_zero_one_tCons] at hshift
  refine hta_heq.trans ?_
  rw [toHolTm_typeApp (tCons (α 0) θ) (tTail α) hbc_sh rfl (.typeApp rfl hsh_inf) hsh_inf]
  refine (castTy_heq _ _).trans ?_
  have hstream : tCons (toHolTp (tCons (α 0) θ) defaultArgs (.var .z)) (tTail α) = α := by
    simpa [toHolTp] using tCons_head_tail α
  exact (toHolTm_alpha_heq (tCons (α 0) θ) hstream hbc_sh hsh_inf).trans hshift

/-! ### 3e. Spine totality helper (`convSp_total`) -/

private theorem convSp_total {env : TermEnv} (henv : WellTypedEnv env)
    {ts : TpList} {θ : Nat → Ty UNat} {nodeA nodeB : HolNode UNat MegConst}
    (ih_pair : ∀ (nA' nB' : HolNode UNat MegConst),
      Relation.TransGen (SymPair (StepOrSub (Base := UNat) (Const := MegConst))) (nA', nB') (nodeA, nodeB) →
      ∀ (ts' : TpList) (a' b' : Tm) (ty' : Tp)
        (hbca' : tmBindClosed a' = true) (hbcb' : tmBindClosed b' = true)
        (hia' : TmPlainInfer env ts' a' ty') (hib' : TmPlainInfer env ts' b' ty')
        (da' db' : Tm) (hda' : TmDeltaTT env.tt a' da') (hdb' : TmDeltaTT env.tt b' db')
        (θ' α' : Nat → Ty UNat),
        RenSub ⟨toHolCtx θ' ts', toHolTp θ' α' ty',
          fullEta (toHolTm env θ' α' ts' da' ty'
            (tmDeltaTT_bindClosed henv.closedProtDefs hda' hbca')
            (tmDeltaTT_preserves_plainInfer henv hda' hia'))⟩ nA' →
        RenSub ⟨toHolCtx θ' ts', toHolTp θ' α' ty',
          fullEta (toHolTm env θ' α' ts' db' ty'
            (tmDeltaTT_bindClosed henv.closedProtDefs hdb' hbcb')
            (tmDeltaTT_preserves_plainInfer henv hdb' hib'))⟩ nB' →
        ∃ r, ConvLazy env.tt a' b' r)
    {tyH : Tp} {sa sb : Spine}
    (hsa : spineBindClosed sa = true) (hsb : spineBindClosed sb = true)
    (hta : SpineTyped env ts tyH sa) (htb : SpineTyped env ts tyH sb)
    {dsa dsb : Spine} (hdsa : SpineDeltaTT env.tt sa dsa) (hdsb : SpineDeltaTT env.tt sb dsb)
    (hlda : SpineArgsLt env ts θ nodeA dsa)
    (hldb : SpineArgsLt env ts θ nodeB dsb) :
    ∃ r, ConvSp env.tt sa sb r := by
  induction sa generalizing tyH sb dsa dsb with
  | nil =>
    cases sb with
    | nil => exact ⟨.t, .mk .nn .eq⟩
    | cons arg rb => exact ⟨.f, .mk .nc .nc⟩
  | cons argA ra ih =>
    by_cases hsame : Spine.cons argA ra = sb
    · exact ⟨.t, .mk (spEq_iff.mpr (by simp [hsame])) .eq⟩
    · have hspeq : SpEq (.cons argA ra) sb .f := spEq_iff.mpr (by simp [hsame])
      cases sb with
      | nil => exact ⟨.f, .mk hspeq .cn⟩
      | cons argB rb =>
        cases argA with
        | tm x =>
          cases argB with
          | tp _ => exact ⟨.f, .mk hspeq .tmtp⟩
          | tm y =>
            simp only [spineBindClosed, Bool.and_eq_true] at hsa hsb
            cases hta with
            | @tm a b _ _ hx hta' =>
              cases htb with
              | tm hy htb' =>
                cases hdsa with
                | tm hdx hdsa' =>
                  cases hdsb with
                  | tm hdy hdsb' =>
                    have hlt_x := hlda.1 a (tmDeltaTT_bindClosed henv.closedProtDefs hdx hsa.1)
                      (tmDeltaTT_preserves_plainInfer henv hdx hx)
                    have hlt_y := hldb.1 a (tmDeltaTT_bindClosed henv.closedProtDefs hdy hsb.1)
                      (tmDeltaTT_preserves_plainInfer henv hdy hy)
                    obtain ⟨ok, hxy⟩ := ih_pair _ _ (.single (.both hlt_x hlt_y))
                      ts x y a hsa.1 hsb.1 hx hy _ _ hdx hdy θ defaultArgs
                      (renSub_refl_id _) (renSub_refl_id _)
                    cases ok with
                    | f => exact ⟨.f, .mk hspeq (.tmtm hxy .f)⟩
                    | t =>
                      obtain ⟨r, hrest⟩ :=
                        ih hsa.2 hsb.2 hta' htb' hdsa' hdsb' hlda.2 hldb.2
                      exact ⟨r, .mk hspeq (.tmtm hxy (.t hrest))⟩
        | tp a =>
          cases argB with
          | tm _ => exact ⟨.f, .mk hspeq .tptm⟩
          | tp b =>
            simp only [spineBindClosed] at hsa hsb
            cases hta with
            | tp _ hta' =>
              cases htb with
              | tp _ htb' =>
                cases hdsa with
                | tp hdsa' =>
                  cases hdsb with
                  | tp hdsb' =>
                    by_cases hab : a = b
                    · subst hab
                      obtain ⟨r, hrest⟩ :=
                        ih (sb := rb) hsa hsb hta' htb' hdsa' hdsb' hlda hldb
                      exact ⟨r, .mk hspeq (.tptp (tpEq_iff.mpr (by simp)) (.t hrest))⟩
                    · exact ⟨.f, .mk hspeq (.tptp (tpEq_iff.mpr (by simp [hab])) .f)⟩

/-! ### 3f. Totality of `conv.lazy` on plain well-typed terms (`convLazy_total_plain`) -/

private theorem convCls_total_plain_aux {env : TermEnv}
    (henv : WellTypedEnv env) (hacyc : RankedAcyclic env.tt)
    (pair : HolNode UNat MegConst × HolNode UNat MegConst)
    (hacc : Acc (Relation.TransGen (SymPair (StepOrSub (Base := UNat) (Const := MegConst)))) pair) :
    ∀ (depth sz rk : Nat) (θ α : Nat → Ty UNat) (ts : TpList) (ty : Tp) (ca cb : WhClass)
      (hbca : tmBindClosed (whClassToTm ca) = true) (hbcb : tmBindClosed (whClassToTm cb) = true)
      (hia : TmPlainInfer env ts (whClassToTm ca) ty) (hib : TmPlainInfer env ts (whClassToTm cb) ty)
      (da db : Tm)
      (hda : TmDeltaTT env.tt (whClassToTm ca) da) (hdb : TmDeltaTT env.tt (whClassToTm cb) db),
      tpAllDepth ty ≤ depth →
      tmSize da + tmSize db ≤ sz →
      whClassHeadRank env.tt ca + whClassHeadRank env.tt cb ≤ rk →
      RenSub ⟨toHolCtx θ ts, toHolTp θ α ty,
        fullEta (toHolTm env θ α ts da ty
          (tmDeltaTT_bindClosed henv.closedProtDefs hda hbca)
          (tmDeltaTT_preserves_plainInfer henv hda hia))⟩ pair.1 →
      RenSub ⟨toHolCtx θ ts, toHolTp θ α ty,
        fullEta (toHolTm env θ α ts db ty
          (tmDeltaTT_bindClosed henv.closedProtDefs hdb hbcb)
          (tmDeltaTT_preserves_plainInfer henv hdb hib))⟩ pair.2 →
      ∃ r, ConvCls env.tt ca cb r := by
  induction hacc with
  | intro pair _ ih_pair =>
    -- From `ih_pair`, derive `convLazy` totality at any strictly smaller `(nA', nB') < pair`.
    have ih_lazy_lt : ∀ (nA' nB' : HolNode UNat MegConst),
        Relation.TransGen (SymPair (StepOrSub (Base := UNat) (Const := MegConst))) (nA', nB') pair →
        ∀ (ts' : TpList) (a' b' : Tm) (ty' : Tp)
          (hbca' : tmBindClosed a' = true) (hbcb' : tmBindClosed b' = true)
          (hia' : TmPlainInfer env ts' a' ty') (hib' : TmPlainInfer env ts' b' ty')
          (da' db' : Tm) (hda' : TmDeltaTT env.tt a' da') (hdb' : TmDeltaTT env.tt b' db')
          (θ' α' : Nat → Ty UNat),
          RenSub ⟨toHolCtx θ' ts', toHolTp θ' α' ty',
            fullEta (toHolTm env θ' α' ts' da' ty'
              (tmDeltaTT_bindClosed henv.closedProtDefs hda' hbca')
              (tmDeltaTT_preserves_plainInfer henv hda' hia'))⟩ nA' →
          RenSub ⟨toHolCtx θ' ts', toHolTp θ' α' ty',
            fullEta (toHolTm env θ' α' ts' db' ty'
              (tmDeltaTT_bindClosed henv.closedProtDefs hdb' hbcb')
              (tmDeltaTT_preserves_plainInfer henv hdb' hib'))⟩ nB' →
          ∃ r, ConvLazy env.tt a' b' r := by
      intro nA' nB' hlt ts' a' b' ty' hbca' hbcb' hia' hib' da' db' hda' hdb' θ' α' hsubA' hsubB'
      by_cases heq : a' = b'
      · exact ⟨.t, .mk (tmEq_iff.mpr (by simp [heq])) .eq⟩
      · obtain ⟨hwa, spa, hpa0, da1, hda1, houtA⟩ := whnfPeel_total (sp := .nil) henv hbca' hia' hda'
        obtain ⟨hwb, spb, hpb0, db1, hdb1, houtB⟩ := whnfPeel_total (sp := .nil) henv hbcb' hib' hdb'
        obtain ⟨ca', hca'⟩ := whClassOf_exists (.wh hwa spa)
        obtain ⟨cb', hcb'⟩ := whClassOf_exists (.wh hwb spb)
        have hpa1 := (whnfPeel_sound henv.closedProtDefs hpa0 hbca' hda').1
        have hpb1 := (whnfPeel_sound henv.closedProtDefs hpb0 hbcb' hdb').1
        have hia1 : TmPlainInfer env ts' (spRebuildFn hwa spa) ty' :=
          whnfPeel_preserves_plainInfer henv hpa0 hbca' hia'
        have hib1 : TmPlainInfer env ts' (spRebuildFn hwb spb) ty' :=
          whnfPeel_preserves_plainInfer henv hpb0 hbcb' hib'
        -- Advance `(nA', nB')` through any `lamBeta` steps performed by `whnfPeel_total`.
        have ⟨nA1, hleA, hsubA1⟩ : ∃ nA1,
            (nA1 = nA' ∨ Relation.TransGen (StepOrSub (Base := UNat) (Const := MegConst)) nA1 nA') ∧
            RenSub ⟨toHolCtx θ' ts', toHolTp θ' α' ty',
              fullEta (toHolTm env θ' α' ts' da1 ty'
                (tmDeltaTT_bindClosed henv.closedProtDefs hda1 hpa1)
                (tmDeltaTT_preserves_plainInfer henv hda1 hia1))⟩ nA1 := by
          rcases houtA with hredA | ⟨heqA, _⟩ | ⟨heqA, _, _⟩
          · obtain ⟨nA1, htr, hsub1⟩ := renSub_lift_reducesPlus hsubA' (hredA θ' α')
            exact ⟨nA1, .inr htr, hsub1⟩
          · exact ⟨nA', .inl rfl, by rw [← heqA θ' α']; exact hsubA'⟩
          · subst heqA; exact ⟨nA', .inl rfl, hsubA'⟩
        have ⟨nB1, hleB, hsubB1⟩ : ∃ nB1,
            (nB1 = nB' ∨ Relation.TransGen (StepOrSub (Base := UNat) (Const := MegConst)) nB1 nB') ∧
            RenSub ⟨toHolCtx θ' ts', toHolTp θ' α' ty',
              fullEta (toHolTm env θ' α' ts' db1 ty'
                (tmDeltaTT_bindClosed henv.closedProtDefs hdb1 hpb1)
                (tmDeltaTT_preserves_plainInfer henv hdb1 hib1))⟩ nB1 := by
          rcases houtB with hredB | ⟨heqB, _⟩ | ⟨heqB, _, _⟩
          · obtain ⟨nB1, htr, hsub1⟩ := renSub_lift_reducesPlus hsubB' (hredB θ' α')
            exact ⟨nB1, .inr htr, hsub1⟩
          · exact ⟨nB', .inl rfl, by rw [← heqB θ' α']; exact hsubB'⟩
          · subst heqB; exact ⟨nB', .inl rfl, hsubB'⟩
        have hlt1 : Relation.TransGen (SymPair (StepOrSub (Base := UNat) (Const := MegConst))) (nA1, nB1) pair := by
          rcases hleA with rfl | htrA
          · rcases hleB with rfl | htrB
            · exact hlt
            · exact (transGen_symPair_right htrB).trans hlt
          · rcases hleB with rfl | htrB
            · exact (transGen_symPair_left htrA).trans hlt
            · exact (transGen_symPair_both htrA htrB).trans hlt
        have hpa1c : tmBindClosed (whClassToTm ca') = true := by rw [whClassOf_tm hca']; exact hpa1
        have hpb1c : tmBindClosed (whClassToTm cb') = true := by rw [whClassOf_tm hcb']; exact hpb1
        have hia1c : TmPlainInfer env ts' (whClassToTm ca') ty' := by rw [whClassOf_tm hca']; exact hia1
        have hib1c : TmPlainInfer env ts' (whClassToTm cb') ty' := by rw [whClassOf_tm hcb']; exact hib1
        have hda1c : TmDeltaTT env.tt (whClassToTm ca') da1 := by rw [whClassOf_tm hca']; exact hda1
        have hdb1c : TmDeltaTT env.tt (whClassToTm cb') db1 := by rw [whClassOf_tm hcb']; exact hdb1
        obtain ⟨r, hcls⟩ := ih_pair (nA1, nB1) hlt1 (tpAllDepth ty') (tmSize da1 + tmSize db1)
          (whClassHeadRank env.tt ca' + whClassHeadRank env.tt cb') θ' α' ts' ty' ca' cb'
          hpa1c hpb1c hia1c hib1c da1 db1 hda1c hdb1c (Nat.le_refl _) (Nat.le_refl _)
          (Nat.le_refl _) hsubA1 hsubB1
        exact ⟨r, .mk (tmEq_iff.mpr (by simp [heq])) (.ne (.mk hpa0) (.mk hpb0) hca' hcb' hcls)⟩
    intro depth
    induction depth using Nat.strongRecOn with
    | ind depth ih_depth =>
      -- From `ih_pair` + `ih_depth`, derive `convLazy` totality when `(nA, nB) = pair` and `tpAllDepth ty' < depth`.
      have ih_lazy_dep : ∀ (ts' : TpList) (a' b' : Tm) (ty' : Tp)
          (hbca' : tmBindClosed a' = true) (hbcb' : tmBindClosed b' = true)
          (hia' : TmPlainInfer env ts' a' ty') (hib' : TmPlainInfer env ts' b' ty')
          (da' db' : Tm) (hda' : TmDeltaTT env.tt a' da') (hdb' : TmDeltaTT env.tt b' db')
          (θ' α' : Nat → Ty UNat),
          tpAllDepth ty' < depth →
          RenSub ⟨toHolCtx θ' ts', toHolTp θ' α' ty',
            fullEta (toHolTm env θ' α' ts' da' ty'
              (tmDeltaTT_bindClosed henv.closedProtDefs hda' hbca')
              (tmDeltaTT_preserves_plainInfer henv hda' hia'))⟩ pair.1 →
          RenSub ⟨toHolCtx θ' ts', toHolTp θ' α' ty',
            fullEta (toHolTm env θ' α' ts' db' ty'
              (tmDeltaTT_bindClosed henv.closedProtDefs hdb' hbcb')
              (tmDeltaTT_preserves_plainInfer henv hdb' hib'))⟩ pair.2 →
          ∃ r, ConvLazy env.tt a' b' r := by
        intro ts' a' b' ty' hbca' hbcb' hia' hib' da' db' hda' hdb' θ' α' hdep_lt hsubA' hsubB'
        by_cases heq : a' = b'
        · exact ⟨.t, .mk (tmEq_iff.mpr (by simp [heq])) .eq⟩
        · obtain ⟨hwa, spa, hpa0, da1, hda1, houtA⟩ := whnfPeel_total (sp := .nil) henv hbca' hia' hda'
          obtain ⟨hwb, spb, hpb0, db1, hdb1, houtB⟩ := whnfPeel_total (sp := .nil) henv hbcb' hib' hdb'
          obtain ⟨ca', hca'⟩ := whClassOf_exists (.wh hwa spa)
          obtain ⟨cb', hcb'⟩ := whClassOf_exists (.wh hwb spb)
          have hpa1 := (whnfPeel_sound henv.closedProtDefs hpa0 hbca' hda').1
          have hpb1 := (whnfPeel_sound henv.closedProtDefs hpb0 hbcb' hdb').1
          have hia1 : TmPlainInfer env ts' (spRebuildFn hwa spa) ty' :=
            whnfPeel_preserves_plainInfer henv hpa0 hbca' hia'
          have hib1 : TmPlainInfer env ts' (spRebuildFn hwb spb) ty' :=
            whnfPeel_preserves_plainInfer henv hpb0 hbcb' hib'
          have ⟨nA1, hleA, hsubA1⟩ : ∃ nA1,
              (nA1 = pair.1 ∨ Relation.TransGen (StepOrSub (Base := UNat) (Const := MegConst)) nA1 pair.1) ∧
              RenSub ⟨toHolCtx θ' ts', toHolTp θ' α' ty',
                fullEta (toHolTm env θ' α' ts' da1 ty'
                  (tmDeltaTT_bindClosed henv.closedProtDefs hda1 hpa1)
                  (tmDeltaTT_preserves_plainInfer henv hda1 hia1))⟩ nA1 := by
            rcases houtA with hredA | ⟨heqA, _⟩ | ⟨heqA, _, _⟩
            · obtain ⟨nA1, htr, hsub1⟩ := renSub_lift_reducesPlus hsubA' (hredA θ' α')
              exact ⟨nA1, .inr htr, hsub1⟩
            · exact ⟨pair.1, .inl rfl, by rw [← heqA θ' α']; exact hsubA'⟩
            · subst heqA; exact ⟨pair.1, .inl rfl, hsubA'⟩
          have ⟨nB1, hleB, hsubB1⟩ : ∃ nB1,
              (nB1 = pair.2 ∨ Relation.TransGen (StepOrSub (Base := UNat) (Const := MegConst)) nB1 pair.2) ∧
              RenSub ⟨toHolCtx θ' ts', toHolTp θ' α' ty',
                fullEta (toHolTm env θ' α' ts' db1 ty'
                  (tmDeltaTT_bindClosed henv.closedProtDefs hdb1 hpb1)
                  (tmDeltaTT_preserves_plainInfer henv hdb1 hib1))⟩ nB1 := by
            rcases houtB with hredB | ⟨heqB, _⟩ | ⟨heqB, _, _⟩
            · obtain ⟨nB1, htr, hsub1⟩ := renSub_lift_reducesPlus hsubB' (hredB θ' α')
              exact ⟨nB1, .inr htr, hsub1⟩
            · exact ⟨pair.2, .inl rfl, by rw [← heqB θ' α']; exact hsubB'⟩
            · subst heqB; exact ⟨pair.2, .inl rfl, hsubB'⟩
          have hpa1c : tmBindClosed (whClassToTm ca') = true := by rw [whClassOf_tm hca']; exact hpa1
          have hpb1c : tmBindClosed (whClassToTm cb') = true := by rw [whClassOf_tm hcb']; exact hpb1
          have hia1c : TmPlainInfer env ts' (whClassToTm ca') ty' := by rw [whClassOf_tm hca']; exact hia1
          have hib1c : TmPlainInfer env ts' (whClassToTm cb') ty' := by rw [whClassOf_tm hcb']; exact hib1
          have hda1c : TmDeltaTT env.tt (whClassToTm ca') da1 := by rw [whClassOf_tm hca']; exact hda1
          have hdb1c : TmDeltaTT env.tt (whClassToTm cb') db1 := by rw [whClassOf_tm hcb']; exact hdb1
          have hcls_ex : ∃ r, ConvCls env.tt ca' cb' r := by
            rcases hleA with rfl | htrA
            · rcases hleB with rfl | htrB
              · exact ih_depth (tpAllDepth ty') hdep_lt (tmSize da1 + tmSize db1)
                  (whClassHeadRank env.tt ca' + whClassHeadRank env.tt cb') θ' α' ts' ty' ca' cb'
                  hpa1c hpb1c hia1c hib1c da1 db1 hda1c hdb1c (Nat.le_refl _) (Nat.le_refl _)
                  (Nat.le_refl _) hsubA1 hsubB1
              · exact ih_pair (pair.1, nB1) (transGen_symPair_right htrB) (tpAllDepth ty')
                  (tmSize da1 + tmSize db1) (whClassHeadRank env.tt ca' + whClassHeadRank env.tt cb')
                  θ' α' ts' ty' ca' cb' hpa1c hpb1c hia1c hib1c da1 db1 hda1c hdb1c
                  (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hsubA1 hsubB1
            · rcases hleB with rfl | htrB
              · exact ih_pair (nA1, pair.2) (transGen_symPair_left htrA) (tpAllDepth ty')
                  (tmSize da1 + tmSize db1) (whClassHeadRank env.tt ca' + whClassHeadRank env.tt cb')
                  θ' α' ts' ty' ca' cb' hpa1c hpb1c hia1c hib1c da1 db1 hda1c hdb1c
                  (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hsubA1 hsubB1
              · exact ih_pair (nA1, nB1) (transGen_symPair_both htrA htrB) (tpAllDepth ty')
                  (tmSize da1 + tmSize db1) (whClassHeadRank env.tt ca' + whClassHeadRank env.tt cb')
                  θ' α' ts' ty' ca' cb' hpa1c hpb1c hia1c hib1c da1 db1 hda1c hdb1c
                  (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hsubA1 hsubB1
          obtain ⟨r, hcls⟩ := hcls_ex
          exact ⟨r, .mk (tmEq_iff.mpr (by simp [heq])) (.ne (.mk hpa0) (.mk hpb0) hca' hcb' hcls)⟩
      intro sz
      induction sz using Nat.strongRecOn with
      | ind sz ih_sz =>
        intro rk
        induction rk using Nat.strongRecOn with
        | ind rk ih_rk =>
          intro θ α ts ty ca cb hbca hbcb hia hib da db hda hdb hdep hsz hrk hsubA hsubB
          -- Helper: unfold a right `.neu hb sb` definition and recurse via `ih_pair`/`ih_sz`/`ih_rk`.
          have unfold_right : ∀ {hb : Tm} {sb : Spine} {rkb : UNat} {tb : Tp} {bb : Tm},
              cb = .neu hb sb → TmDefInfo env.tt hb (.defn rkb tb bb) →
              ∃ wb cb', WhnfPeel bb sb wb ∧ WhClassOf wb cb' ∧ ∃ r, ConvCls env.tt ca cb' r := by
            intro hb sb rkb tb bb hcb_eq hinfoB
            subst hcb_eq
            dsimp only [whClassToTm] at hbcb hib hdb hsubB
            have hpb_u := bindClosed_unfold_spRebuild henv hinfoB hbcb
            have hdb_u := tmDeltaTT_unfold_spRebuild hinfoB hdb
            have hib_u : TmPlainInfer env ts (spRebuildFn bb sb) ty := by
              obtain ⟨n, rfl, hget⟩ := tmDefInfo_def_unfold hinfoB
              have ⟨_, _, _, _, _, hinf_b⟩ := henv.defs_ok n tb bb hget
              exact tmPlainInfer_spRebuild_replace (fun _ hn => by
                cases hn with
                | named hg0 hi0 =>
                  rw [hget] at hg0; subst hg0; cases hi0
                  exact tmPlainInfer_append (ts1 := .nil) (ts2 := ts) (tmPlainInfer_of_inferEnv hinf_b)) hib
            obtain ⟨hwb, spb, hpeelB, db1, hdb1, houtB⟩ := whnfPeel_total henv hpb_u hib_u hdb_u
            obtain ⟨cb', hcb'⟩ := whClassOf_exists (.wh hwb spb)
            have hpb1 := (whnfPeel_sound henv.closedProtDefs hpeelB hpb_u hdb_u).1
            have hib1 : TmPlainInfer env ts (spRebuildFn hwb spb) ty :=
              whnfPeel_preserves_plainInfer henv hpeelB hpb_u hib_u
            have hpb1c : tmBindClosed (whClassToTm cb') = true := by rw [whClassOf_tm hcb']; exact hpb1
            have hib1c : TmPlainInfer env ts (whClassToTm cb') ty := by rw [whClassOf_tm hcb']; exact hib1
            have hdb1c : TmDeltaTT env.tt (whClassToTm cb') db1 := by rw [whClassOf_tm hcb']; exact hdb1
            have hcls_ex : ∃ r, ConvCls env.tt ca cb' r := by
              rcases houtB with hredB | ⟨heqB, hszB⟩ | ⟨heqB, _, hheadB⟩
              · obtain ⟨nB1, htrB, hsubB1⟩ := renSub_lift_reducesPlus hsubB (hredB θ α)
                exact ih_pair (pair.1, nB1) (transGen_symPair_right htrB) (tpAllDepth ty)
                  (tmSize da + tmSize db1) (whClassHeadRank env.tt ca + whClassHeadRank env.tt cb')
                  θ α ts ty ca cb' hbca hpb1c hia hib1c da db1 hda hdb1c
                  (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hsubA hsubB1
              · have hsubB1 : RenSub ⟨toHolCtx θ ts, toHolTp θ α ty,
                    fullEta (toHolTm env θ α ts db1 ty
                      (tmDeltaTT_bindClosed henv.closedProtDefs hdb1c hpb1c)
                      (tmDeltaTT_preserves_plainInfer henv hdb1c hib1c))⟩ pair.2 := by
                  rw [← heqB θ α]; exact hsubB
                exact ih_sz (tmSize da + tmSize db1) (by omega)
                  (whClassHeadRank env.tt ca + whClassHeadRank env.tt cb') θ α ts ty ca cb'
                  hbca hpb1c hia hib1c da db1 hda hdb1c hdep (Nat.le_refl _)
                  (Nat.le_refl _) hsubA hsubB1
              · subst db1
                have hrk_lt : whClassHeadRank env.tt cb' < whClassHeadRank env.tt (.neu hb sb) := by
                  have h1 := whClassHeadRank_le_headRank env.tt hcb'
                  have h2 := headRank_lt_of_defn_unfold hacyc hinfoB
                  rw [hheadB] at h1
                  change whClassHeadRank env.tt cb' < headRank env.tt hb
                  omega
                exact ih_rk (whClassHeadRank env.tt ca + whClassHeadRank env.tt cb') (by omega)
                  θ α ts ty ca cb' hbca hpb1c hia hib1c da db hda hdb1c hdep hsz
                  (Nat.le_refl _) hsubA hsubB
            exact ⟨.wh hwb spb, cb', hpeelB, hcb', hcls_ex⟩
          -- Helper: unfold a left `.neu ha sa` definition and recurse via `ih_pair`/`ih_sz`/`ih_rk`.
          have unfold_left : ∀ {ha : Tm} {sa : Spine} {rka : UNat} {ta : Tp} {ba : Tm},
              ca = .neu ha sa → TmDefInfo env.tt ha (.defn rka ta ba) →
              ∃ wa ca', WhnfPeel ba sa wa ∧ WhClassOf wa ca' ∧ ∃ r, ConvCls env.tt ca' cb r := by
            intro ha sa rka ta ba hca_eq hinfoA
            subst hca_eq
            dsimp only [whClassToTm] at hbca hia hda hsubA
            have hpa_u := bindClosed_unfold_spRebuild henv hinfoA hbca
            have hda_u := tmDeltaTT_unfold_spRebuild hinfoA hda
            have hia_u : TmPlainInfer env ts (spRebuildFn ba sa) ty := by
              obtain ⟨n, rfl, hget⟩ := tmDefInfo_def_unfold hinfoA
              have ⟨_, _, _, _, _, hinf_b⟩ := henv.defs_ok n ta ba hget
              exact tmPlainInfer_spRebuild_replace (fun _ hn => by
                cases hn with
                | named hg0 hi0 =>
                  rw [hget] at hg0; subst hg0; cases hi0
                  exact tmPlainInfer_append (ts1 := .nil) (ts2 := ts) (tmPlainInfer_of_inferEnv hinf_b)) hia
            obtain ⟨hwa, spa, hpeelA, da1, hda1, houtA⟩ := whnfPeel_total henv hpa_u hia_u hda_u
            obtain ⟨ca', hca'⟩ := whClassOf_exists (.wh hwa spa)
            have hpa1 := (whnfPeel_sound henv.closedProtDefs hpeelA hpa_u hda_u).1
            have hia1 : TmPlainInfer env ts (spRebuildFn hwa spa) ty :=
              whnfPeel_preserves_plainInfer henv hpeelA hpa_u hia_u
            have hpa1c : tmBindClosed (whClassToTm ca') = true := by rw [whClassOf_tm hca']; exact hpa1
            have hia1c : TmPlainInfer env ts (whClassToTm ca') ty := by rw [whClassOf_tm hca']; exact hia1
            have hda1c : TmDeltaTT env.tt (whClassToTm ca') da1 := by rw [whClassOf_tm hca']; exact hda1
            have hcls_ex : ∃ r, ConvCls env.tt ca' cb r := by
              rcases houtA with hredA | ⟨heqA, hszA⟩ | ⟨heqA, _, hheadA⟩
              · obtain ⟨nA1, htrA, hsubA1⟩ := renSub_lift_reducesPlus hsubA (hredA θ α)
                exact ih_pair (nA1, pair.2) (transGen_symPair_left htrA) (tpAllDepth ty)
                  (tmSize da1 + tmSize db) (whClassHeadRank env.tt ca' + whClassHeadRank env.tt cb)
                  θ α ts ty ca' cb hpa1c hbcb hia1c hib da1 db hda1c hdb
                  (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hsubA1 hsubB
              · have hsubA1 : RenSub ⟨toHolCtx θ ts, toHolTp θ α ty,
                    fullEta (toHolTm env θ α ts da1 ty
                      (tmDeltaTT_bindClosed henv.closedProtDefs hda1c hpa1c)
                      (tmDeltaTT_preserves_plainInfer henv hda1c hia1c))⟩ pair.1 := by
                  rw [← heqA θ α]; exact hsubA
                exact ih_sz (tmSize da1 + tmSize db) (by omega)
                  (whClassHeadRank env.tt ca' + whClassHeadRank env.tt cb) θ α ts ty ca' cb
                  hpa1c hbcb hia1c hib da1 db hda1c hdb hdep (Nat.le_refl _)
                  (Nat.le_refl _) hsubA1 hsubB
              · subst da1
                have hrk_lt : whClassHeadRank env.tt ca' < whClassHeadRank env.tt (.neu ha sa) := by
                  have h1 := whClassHeadRank_le_headRank env.tt hca'
                  have h2 := headRank_lt_of_defn_unfold hacyc hinfoA
                  rw [hheadA] at h1
                  change whClassHeadRank env.tt ca' < headRank env.tt ha
                  omega
                exact ih_rk (whClassHeadRank env.tt ca' + whClassHeadRank env.tt cb) (by omega)
                  θ α ts ty ca' cb hpa1c hbcb hia1c hib da db hda1c hdb hdep hsz
                  (Nat.le_refl _) hsubA hsubB
            exact ⟨.wh hwa spa, ca', hpeelA, hca', hcls_ex⟩
          -- Main 6×6 case analysis on `(ca, cb)`.
          cases ca with
          | lam ta ba =>
            cases cb with
            | lam tb bb =>
              by_cases htab : ta = tb
              · subst htab
                cases hia with
                | @lam _ _ _ ret ha_pl hba =>
                  cases hib with
                  | lam _ hbb =>
                    cases hda with
                    | lam hda' =>
                      cases hdb with
                      | lam hdb' =>
                        rw [toHolTm_lam θ α _ _ (tmDeltaTT_preserves_plainInfer henv hda' hba)] at hsubA
                        rw [toHolTm_lam θ α _ _ (tmDeltaTT_preserves_plainInfer henv hdb' hbb)] at hsubB
                        have hltA := stepOrSub_fullEta_lam_of_renSub hsubA
                        have hltB := stepOrSub_fullEta_lam_of_renSub hsubB
                        obtain ⟨r, hl⟩ := ih_lazy_lt _ _ (.single (.both hltA hltB))
                          (.cons ta ts) ba bb ret hbca hbcb hba hbb _ _ hda' hdb' θ α
                          (renSub_refl_id _) (renSub_refl_id _)
                        exact ⟨r, .lamLam (tpEq_iff.mpr (by simp)) (.t hl)⟩
              · exact ⟨.f, .lamLam (tpEq_iff.mpr (by simp [htab])) .f⟩
            | tlam _ => exact ⟨.f, .lamTlam⟩
            | imp _ _ => exact ⟨.f, .lamImp⟩
            | all _ _ => exact ⟨.f, .lamAll⟩
            | tall _ => exact ⟨.f, .lamTall⟩
            | neu hb sb =>
              cases hia with
              | @lam _ _ _ ret ha_pl hba =>
                dsimp only [whClassToTm] at hbcb hib hdb hsubB
                cases hda with
                | @lam _ _ da' hda' =>
                  rw [toHolTm_lam θ α _ _ (tmDeltaTT_preserves_plainInfer henv hda' hba)] at hsubA
                  have hltA := stepOrSub_fullEta_lam_of_renSub hsubA
                  let mb := spRebuildFn hb sb
                  let mb1 := tmShift 0 1 mb
                  have hpb' : tmBindClosed (.app mb1 (.db .z)) = true := by
                    simp [mb1, mb, tmBindClosed, tmBindClosed_shift hbcb]
                  have hib' : TmPlainInfer env (.cons ta ts) (.app mb1 (.db .z)) ret :=
                    .app (tmPlainInfer_shift1_zero hib) (.db rfl)
                  have hdb' : TmDeltaTT env.tt (.app mb1 (.db .z)) (.app (tmShift 0 1 db) (.db .z)) :=
                    .app (tmDeltaTT_shift henv.closedProtDefs hdb) .db
                  have hdb_hol : toHolTm env θ α (.cons ta ts) (.app (tmShift 0 1 db) (.db .z)) ret
                      (tmDeltaTT_bindClosed henv.closedProtDefs hdb' hpb')
                      (tmDeltaTT_preserves_plainInfer henv hdb' hib') =
                    .app (weaken (toHolTm env θ α ts db (.arr ta ret)
                      (tmDeltaTT_bindClosed henv.closedProtDefs hdb hbcb)
                      (tmDeltaTT_preserves_plainInfer henv hdb hib))) (.var .vz) := by
                    have hdi_b := tmDeltaTT_preserves_plainInfer henv hdb hib
                    have hdbc_b := tmDeltaTT_bindClosed henv.closedProtDefs hdb hbcb
                    have hdi_sh : TmPlainInfer env (.cons ta ts) (tmShift 0 1 db) (.arr ta ret) :=
                      tmPlainInfer_shift1_zero hdi_b
                    have hdbc_sh : tmBindClosed (tmShift 0 1 db) = true := tmBindClosed_shift hdbc_b
                    rw [toHolTm_app θ α (tmDeltaTT_bindClosed henv.closedProtDefs hdb' hpb') hdbc_sh rfl
                          (tmDeltaTT_preserves_plainInfer henv hdb' hib') hdi_sh (.db rfl),
                        toHolTm_tmShift01 θ α ta ts db (.arr ta ret) hdbc_b hdi_b hdbc_sh hdi_sh]
                    have hdb0 : toHolTm env θ defaultArgs (.cons ta ts) (.db .z) ta rfl (.db rfl) = .var .vz := by
                      simp [toHolTm, ha_pl, toHolVar]
                    rw [hdb0]; rfl
                  have hltB : StepOrSub (Base := UNat) (Const := MegConst)
                      ⟨toHolCtx θ (.cons ta ts), toHolTp θ α ret,
                        fullEta (toHolTm env θ α (.cons ta ts) (.app (tmShift 0 1 db) (.db .z)) ret
                          (tmDeltaTT_bindClosed henv.closedProtDefs hdb' hpb')
                          (tmDeltaTT_preserves_plainInfer henv hdb' hib'))⟩ pair.2 := by
                    rw [hdb_hol]
                    exact stepOrSub_fullEta_arr_of_renSub hsubB
                  obtain ⟨r, hl⟩ := ih_lazy_lt _ _ (.single (.both hltA hltB))
                    (.cons ta ts) ba (.app mb1 (.db .z)) ret hbca hpb' hba hib' _ _ hda' hdb' θ α
                    (renSub_refl_id _) (renSub_refl_id _)
                  exact ⟨r, .lamNeu (spRebuild_iff.mpr rfl) (tmShift_iff.mpr rfl) hl⟩
          | tlam ba =>
            cases cb with
            | lam _ _ => exact ⟨.f, .tlamLam⟩
            | tlam bb =>
              cases hia with
              | @typeLam _ _ c hba =>
                cases hib with
                | typeLam hbb =>
                  simp only [whClassToTm, tmBindClosed, Bool.and_eq_true] at hbca hbcb
                  cases hda with
                  | typeLam hda' =>
                    cases hdb with
                    | typeLam hdb' =>
                      have hctx : toHolCtx (tCons (α 0) θ) (tpsShift1Fn ts) = toHolCtx θ ts := by
                        simpa [tpsShift1Fn, tDrop_zero_one_tCons] using toHolCtx_tshift 0 1 (tCons (α 0) θ) ts
                      have hsubA' := renSub_of_heq hctx rfl
                        (toHolTm_typeLam_body_heq θ α _ _
                          (tmDeltaTT_bindClosed henv.closedProtDefs hda' hbca.2)
                          (tmDeltaTT_preserves_plainInfer henv hda' hba)) hsubA
                      have hsubB' := renSub_of_heq hctx rfl
                        (toHolTm_typeLam_body_heq θ α _ _
                          (tmDeltaTT_bindClosed henv.closedProtDefs hdb' hbcb.2)
                          (tmDeltaTT_preserves_plainInfer henv hdb' hbb)) hsubB
                      have hdep_lt : tpAllDepth c < depth := by simp only [tpAllDepth] at hdep; omega
                      obtain ⟨r, hl⟩ := ih_lazy_dep (tpsShift1Fn ts) ba bb c hbca.2 hbcb.2 hba hbb _ _
                        hda' hdb' (tCons (α 0) θ) (tTail α) hdep_lt hsubA' hsubB'
                      exact ⟨r, .tlamTlam hl⟩
            | imp _ _ => exact ⟨.f, .tlamImp⟩
            | all _ _ => exact ⟨.f, .tlamAll⟩
            | tall _ => exact ⟨.f, .tlamTall⟩
            | neu hb sb =>
              cases hia with
              | @typeLam _ _ c hba =>
                dsimp only [whClassToTm] at hbcb hib hdb hsubB
                simp only [whClassToTm, tmBindClosed, Bool.and_eq_true] at hbca
                cases hda with
                | typeLam hda' =>
                  let mb := spRebuildFn hb sb
                  let mb1 := tmTShift 0 1 mb
                  have hpb' : tmBindClosed (.typeApp mb1 (.var .z)) = true := by
                    simpa [mb1, mb, tmBindClosed] using hbcb
                  have hib' : TmPlainInfer env (tpsShift1Fn ts) (.typeApp mb1 (.var .z)) c := by
                    have hsh := tmPlainInfer_tshift henv (c := 0) (k := 1) hib
                    have hc_eq : tpInst 0 (.var .z) (tpShift 1 1 c) = c := tpInst_var0_tpShift1_gen 0 c
                    exact hc_eq ▸ .typeApp rfl (by simpa [mb1, mb, tpsShift1Fn, tpShift] using hsh)
                  have hdb' : TmDeltaTT env.tt (.typeApp mb1 (.var .z)) (.typeApp (tmTShift 0 1 db) (.var .z)) :=
                    .typeApp (tmDeltaTT_tshift henv.closedProtDefs hdb)
                  have hctx : toHolCtx (tCons (α 0) θ) (tpsShift1Fn ts) = toHolCtx θ ts := by
                    simpa [tpsShift1Fn, tDrop_zero_one_tCons] using toHolCtx_tshift 0 1 (tCons (α 0) θ) ts
                  have hsubA' := renSub_of_heq hctx rfl
                    (toHolTm_typeLam_body_heq θ α _ _
                      (tmDeltaTT_bindClosed henv.closedProtDefs hda' hbca.2)
                      (tmDeltaTT_preserves_plainInfer henv hda' hba)) hsubA
                  have hsubB' := renSub_of_heq hctx rfl
                    (toHolTm_typeApp_tshift_var0_heq henv θ α _ _
                      (tmDeltaTT_bindClosed henv.closedProtDefs hdb' hpb')
                      (tmDeltaTT_preserves_plainInfer henv hdb' hib')) hsubB
                  have hdep_lt : tpAllDepth c < depth := by simp only [tpAllDepth] at hdep; omega
                  obtain ⟨r, hl⟩ := ih_lazy_dep (tpsShift1Fn ts) ba (.typeApp mb1 (.var .z)) c
                    hbca.2 hpb' hba hib' _ _ hda' hdb' (tCons (α 0) θ) (tTail α) hdep_lt hsubA' hsubB'
                  exact ⟨r, .tlamNeu (spRebuild_iff.mpr rfl) (tmTShift_iff.mpr rfl) hl⟩
          | imp p1 q1 =>
            cases cb with
            | lam _ _ => exact ⟨.f, .impLam⟩
            | tlam _ => exact ⟨.f, .impTlam⟩
            | imp p2 q2 =>
              simp only [whClassToTm, tmBindClosed, Bool.and_eq_true] at hbca hbcb
              cases hia with
              | imp hp1 hq1 =>
                cases hib with
                | imp hp2 hq2 =>
                  cases hda with
                  | imp hdp1 hdq1 =>
                    cases hdb with
                    | imp hdp2 hdq2 =>
                      rw [toHolTm_imp θ α _
                            (tmDeltaTT_bindClosed henv.closedProtDefs hdp1 hbca.1)
                            (tmDeltaTT_bindClosed henv.closedProtDefs hdq1 hbca.2) _
                            (tmDeltaTT_preserves_plainInfer henv hdp1 hp1)
                            (tmDeltaTT_preserves_plainInfer henv hdq1 hq1)] at hsubA
                      rw [toHolTm_imp θ α _
                            (tmDeltaTT_bindClosed henv.closedProtDefs hdp2 hbcb.1)
                            (tmDeltaTT_bindClosed henv.closedProtDefs hdq2 hbcb.2) _
                            (tmDeltaTT_preserves_plainInfer henv hdp2 hp2)
                            (tmDeltaTT_preserves_plainInfer henv hdq2 hq2)] at hsubB
                      have hltP1 := stepOrSub_fullEta_impLeft_of_renSub hsubA
                      have hltP2 := stepOrSub_fullEta_impLeft_of_renSub hsubB
                      obtain ⟨ep, hlp⟩ := ih_lazy_lt _ _ (.single (.both hltP1 hltP2))
                        ts p1 p2 .prop hbca.1 hbcb.1 hp1 hp2 _ _ hdp1 hdp2 θ defaultArgs
                        (renSub_refl_id _) (renSub_refl_id _)
                      cases ep with
                      | f => exact ⟨.f, .impImp hlp .f⟩
                      | t =>
                        have hltQ1 := stepOrSub_fullEta_impRight_of_renSub hsubA
                        have hltQ2 := stepOrSub_fullEta_impRight_of_renSub hsubB
                        obtain ⟨rq, hlq⟩ := ih_lazy_lt _ _ (.single (.both hltQ1 hltQ2))
                          ts q1 q2 .prop hbca.2 hbcb.2 hq1 hq2 _ _ hdq1 hdq2 θ defaultArgs
                          (renSub_refl_id _) (renSub_refl_id _)
                        exact ⟨rq, .impImp hlp (.t hlq)⟩
            | all _ _ => exact ⟨.f, .impAll⟩
            | tall _ => exact ⟨.f, .impTall⟩
            | neu hb sb =>
              obtain ⟨infoB, hinfoB⟩ := tmDefInfo_exists env.tt hb
              cases infoB with
              | absent => exact ⟨.f, .impNeu (.mk hinfoB .absent)⟩
              | param _ => exact ⟨.f, .impNeu (.mk hinfoB .param)⟩
              | defn rkb tb bb =>
                obtain ⟨_, _, hpeelB, hcb', r, hcls⟩ := unfold_right rfl hinfoB
                exact ⟨r, .impNeu (.mk hinfoB (.defn hpeelB hcb' hcls))⟩
          | all ta ba =>
            cases cb with
            | lam _ _ => exact ⟨.f, .allLam⟩
            | tlam _ => exact ⟨.f, .allTlam⟩
            | imp _ _ => exact ⟨.f, .allImp⟩
            | all tb bb =>
              by_cases htab : ta = tb
              · subst htab
                cases hia with
                | all _ hba =>
                  cases hib with
                  | all _ hbb =>
                    cases hda with
                    | all hda' =>
                      cases hdb with
                      | all hdb' =>
                        rw [toHolTm_all θ α _ _ (tmDeltaTT_preserves_plainInfer henv hda' hba)] at hsubA
                        rw [toHolTm_all θ α _ _ (tmDeltaTT_preserves_plainInfer henv hdb' hbb)] at hsubB
                        have hltA := stepOrSub_fullEta_all_of_renSub hsubA
                        have hltB := stepOrSub_fullEta_all_of_renSub hsubB
                        obtain ⟨r, hl⟩ := ih_lazy_lt _ _ (.single (.both hltA hltB))
                          (.cons ta ts) ba bb .prop hbca hbcb hba hbb _ _ hda' hdb' θ defaultArgs
                          (renSub_refl_id _) (renSub_refl_id _)
                        exact ⟨r, .allAll (tpEq_iff.mpr (by simp)) (.t hl)⟩
              · exact ⟨.f, .allAll (tpEq_iff.mpr (by simp [htab])) .f⟩
            | tall _ => exact ⟨.f, .allTall⟩
            | neu hb sb =>
              obtain ⟨infoB, hinfoB⟩ := tmDefInfo_exists env.tt hb
              cases infoB with
              | absent => exact ⟨.f, .allNeu (.mk hinfoB .absent)⟩
              | param _ => exact ⟨.f, .allNeu (.mk hinfoB .param)⟩
              | defn rkb tb bb =>
                obtain ⟨_, _, hpeelB, hcb', r, hcls⟩ := unfold_right rfl hinfoB
                exact ⟨r, .allNeu (.mk hinfoB (.defn hpeelB hcb' hcls))⟩
          | tall _ => cases hia
          | neu ha sa =>
            cases cb with
            | lam tb bb =>
              cases hib with
              | @lam _ _ _ ret hb_pl hbb =>
                dsimp only [whClassToTm] at hbca hia hda hsubA
                cases hdb with
                | @lam _ _ db' hdb' =>
                  rw [toHolTm_lam θ α _ _ (tmDeltaTT_preserves_plainInfer henv hdb' hbb)] at hsubB
                  have hltB := stepOrSub_fullEta_lam_of_renSub hsubB
                  let ma := spRebuildFn ha sa
                  let ma1 := tmShift 0 1 ma
                  have hpa' : tmBindClosed (.app ma1 (.db .z)) = true := by
                    simp [ma1, ma, tmBindClosed, tmBindClosed_shift hbca]
                  have hia' : TmPlainInfer env (.cons tb ts) (.app ma1 (.db .z)) ret :=
                    .app (tmPlainInfer_shift1_zero hia) (.db rfl)
                  have hda' : TmDeltaTT env.tt (.app ma1 (.db .z)) (.app (tmShift 0 1 da) (.db .z)) :=
                    .app (tmDeltaTT_shift henv.closedProtDefs hda) .db
                  have hda_hol : toHolTm env θ α (.cons tb ts) (.app (tmShift 0 1 da) (.db .z)) ret
                      (tmDeltaTT_bindClosed henv.closedProtDefs hda' hpa')
                      (tmDeltaTT_preserves_plainInfer henv hda' hia') =
                    .app (weaken (toHolTm env θ α ts da (.arr tb ret)
                      (tmDeltaTT_bindClosed henv.closedProtDefs hda hbca)
                      (tmDeltaTT_preserves_plainInfer henv hda hia))) (.var .vz) := by
                    have hdi_a := tmDeltaTT_preserves_plainInfer henv hda hia
                    have hdbc_a := tmDeltaTT_bindClosed henv.closedProtDefs hda hbca
                    have hdi_sh : TmPlainInfer env (.cons tb ts) (tmShift 0 1 da) (.arr tb ret) :=
                      tmPlainInfer_shift1_zero hdi_a
                    have hdbc_sh : tmBindClosed (tmShift 0 1 da) = true := tmBindClosed_shift hdbc_a
                    rw [toHolTm_app θ α (tmDeltaTT_bindClosed henv.closedProtDefs hda' hpa') hdbc_sh rfl
                          (tmDeltaTT_preserves_plainInfer henv hda' hia') hdi_sh (.db rfl),
                        toHolTm_tmShift01 θ α tb ts da (.arr tb ret) hdbc_a hdi_a hdbc_sh hdi_sh]
                    have hdb0 : toHolTm env θ defaultArgs (.cons tb ts) (.db .z) tb rfl (.db rfl) = .var .vz := by
                      simp [toHolTm, hb_pl, toHolVar]
                    rw [hdb0]; rfl
                  have hltA : StepOrSub (Base := UNat) (Const := MegConst)
                      ⟨toHolCtx θ (.cons tb ts), toHolTp θ α ret,
                        fullEta (toHolTm env θ α (.cons tb ts) (.app (tmShift 0 1 da) (.db .z)) ret
                          (tmDeltaTT_bindClosed henv.closedProtDefs hda' hpa')
                          (tmDeltaTT_preserves_plainInfer henv hda' hia'))⟩ pair.1 := by
                    rw [hda_hol]
                    exact stepOrSub_fullEta_arr_of_renSub hsubA
                  obtain ⟨r, hl⟩ := ih_lazy_lt _ _ (.single (.both hltA hltB))
                    (.cons tb ts) (.app ma1 (.db .z)) bb ret hpa' hbcb hia' hbb _ _ hda' hdb' θ α
                    (renSub_refl_id _) (renSub_refl_id _)
                  exact ⟨r, .neuLam (spRebuild_iff.mpr rfl) (tmShift_iff.mpr rfl) hl⟩
            | tlam bb =>
              cases hib with
              | @typeLam _ _ c hbb =>
                dsimp only [whClassToTm] at hbca hia hda hsubA
                simp only [whClassToTm, tmBindClosed, Bool.and_eq_true] at hbcb
                cases hdb with
                | typeLam hdb' =>
                  let ma := spRebuildFn ha sa
                  let ma1 := tmTShift 0 1 ma
                  have hpa' : tmBindClosed (.typeApp ma1 (.var .z)) = true := by
                    simpa [ma1, ma, tmBindClosed] using hbca
                  have hia' : TmPlainInfer env (tpsShift1Fn ts) (.typeApp ma1 (.var .z)) c := by
                    have hsh := tmPlainInfer_tshift henv (c := 0) (k := 1) hia
                    have hc_eq : tpInst 0 (.var .z) (tpShift 1 1 c) = c := tpInst_var0_tpShift1_gen 0 c
                    exact hc_eq ▸ .typeApp rfl (by simpa [ma1, ma, tpsShift1Fn, tpShift] using hsh)
                  have hda' : TmDeltaTT env.tt (.typeApp ma1 (.var .z)) (.typeApp (tmTShift 0 1 da) (.var .z)) :=
                    .typeApp (tmDeltaTT_tshift henv.closedProtDefs hda)
                  have hctx : toHolCtx (tCons (α 0) θ) (tpsShift1Fn ts) = toHolCtx θ ts := by
                    simpa [tpsShift1Fn, tDrop_zero_one_tCons] using toHolCtx_tshift 0 1 (tCons (α 0) θ) ts
                  have hsubA' := renSub_of_heq hctx rfl
                    (toHolTm_typeApp_tshift_var0_heq henv θ α _ _
                      (tmDeltaTT_bindClosed henv.closedProtDefs hda' hpa')
                      (tmDeltaTT_preserves_plainInfer henv hda' hia')) hsubA
                  have hsubB' := renSub_of_heq hctx rfl
                    (toHolTm_typeLam_body_heq θ α _ _
                      (tmDeltaTT_bindClosed henv.closedProtDefs hdb' hbcb.2)
                      (tmDeltaTT_preserves_plainInfer henv hdb' hbb)) hsubB
                  have hdep_lt : tpAllDepth c < depth := by simp only [tpAllDepth] at hdep; omega
                  obtain ⟨r, hl⟩ := ih_lazy_dep (tpsShift1Fn ts) (.typeApp ma1 (.var .z)) bb c
                    hpa' hbcb.2 hia' hbb _ _ hda' hdb' (tCons (α 0) θ) (tTail α) hdep_lt hsubA' hsubB'
                  exact ⟨r, .neuTlam (spRebuild_iff.mpr rfl) (tmTShift_iff.mpr rfl) hl⟩
            | imp p2 q2 =>
              obtain ⟨infoA, hinfoA⟩ := tmDefInfo_exists env.tt ha
              cases infoA with
              | absent => exact ⟨.f, .neuImp (.mk hinfoA .absent)⟩
              | param _ => exact ⟨.f, .neuImp (.mk hinfoA .param)⟩
              | defn rka ta ba =>
                obtain ⟨_, _, hpeelA, hca', r, hcls⟩ := unfold_left rfl hinfoA
                exact ⟨r, .neuImp (.mk hinfoA (.defn hpeelA hca' hcls))⟩
            | all tb bb =>
              obtain ⟨infoA, hinfoA⟩ := tmDefInfo_exists env.tt ha
              cases infoA with
              | absent => exact ⟨.f, .neuAll (.mk hinfoA .absent)⟩
              | param _ => exact ⟨.f, .neuAll (.mk hinfoA .param)⟩
              | defn rka ta ba =>
                obtain ⟨_, _, hpeelA, hca', r, hcls⟩ := unfold_left rfl hinfoA
                exact ⟨r, .neuAll (.mk hinfoA (.defn hpeelA hca' hcls))⟩
            | tall _ => cases hib
            | neu hb sb =>
              dsimp only [whClassToTm] at hbca hbcb hia hib hda hdb hsubA hsubB
              by_cases hhab : ha = hb
              · subst hhab
                obtain ⟨tyH1, hh1, hst1⟩ := spineTyped_of_spRebuild hia
                obtain ⟨tyH2, hh2, hst2⟩ := spineTyped_of_spRebuild hib
                have htyH := tmPlainInfer_unique hh1 hh2; subst htyH
                obtain ⟨dha, dsa, hdha, hdsa, hda_eq⟩ := tmDeltaTT_spRebuild_iff.mp hda
                obtain ⟨dhb, dsb, hdhb, hdsb, hdb_eq⟩ := tmDeltaTT_spRebuild_iff.mp hdb
                have hdi_a := tmDeltaTT_preserves_plainInfer henv hda hia
                have hdi_b := tmDeltaTT_preserves_plainInfer henv hdb hib
                have hdbc_a := tmDeltaTT_bindClosed henv.closedProtDefs hda hbca
                have hdbc_b := tmDeltaTT_bindClosed henv.closedProtDefs hdb hbcb
                have hd_hi_a : TmPlainInfer env ts (spRebuildFn dha dsa) ty := hda_eq ▸ hdi_a
                have hd_hi_b : TmPlainInfer env ts (spRebuildFn dhb dsb) ty := hdb_eq ▸ hdi_b
                have hd_bc_a : tmBindClosed (spRebuildFn dha dsa) = true := hda_eq ▸ hdbc_a
                have hd_bc_b : tmBindClosed (spRebuildFn dhb dsb) = true := hdb_eq ▸ hdbc_b
                obtain ⟨tyHd1, hhd1, hstd1⟩ := spineTyped_of_spRebuild hd_hi_a
                obtain ⟨tyHd2, hhd2, hstd2⟩ := spineTyped_of_spRebuild hd_hi_b
                have htyHd1 : tyHd1 = tyH1 :=
                  tmPlainInfer_unique hhd1 (tmDeltaTT_preserves_plainInfer henv hdha hh1)
                have htyHd2 : tyHd2 = tyH1 :=
                  tmPlainInfer_unique hhd2 (tmDeltaTT_preserves_plainInfer henv hdhb hh2)
                subst htyHd1; subst htyHd2
                have hsubA_sp : RenSub ⟨toHolCtx θ ts, toHolTp θ α ty,
                    fullEta (toHolTm env θ α ts (spRebuildFn dha dsa) ty hd_bc_a hd_hi_a)⟩ pair.1 := by
                  subst hda_eq; exact hsubA
                have hsubB_sp : RenSub ⟨toHolCtx θ ts, toHolTp θ α ty,
                    fullEta (toHolTm env θ α ts (spRebuildFn dhb dsb) ty hd_bc_b hd_hi_b)⟩ pair.2 := by
                  subst hdb_eq; exact hsubB
                have hlda := (spineArgsLt_of_spRebuild hd_bc_a hd_hi_a hhd1 hstd1 α hsubA_sp).2
                have hldb := (spineArgsLt_of_spRebuild hd_bc_b hd_hi_b hhd2 hstd2 α hsubB_sp).2
                have hsa_bc : spineBindClosed sa = true := by
                  rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hbca; exact hbca.2
                have hsb_bc : spineBindClosed sb = true := by
                  rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hbcb; exact hbcb.2
                obtain ⟨ok, hsp⟩ := convSp_total henv ih_lazy_lt hsa_bc hsb_bc hst1 hst2 hdsa hdsb
                  hlda hldb
                cases ok with
                | t => exact ⟨.t, .neuNeu (.mk (tmEq_iff.mpr (by simp)) (.t hsp .t))⟩
                | f =>
                  obtain ⟨info, hinfo⟩ := tmDefInfo_exists env.tt ha
                  cases info with
                  | absent =>
                    exact ⟨.f, .neuNeu (.mk (tmEq_iff.mpr (by simp)) (.t hsp (.f hinfo .absent)))⟩
                  | param _ =>
                    exact ⟨.f, .neuNeu (.mk (tmEq_iff.mpr (by simp)) (.t hsp (.f hinfo .param)))⟩
                  | defn rka ta body =>
                    -- Both sides unfold the same definition `ha = .named n` and peel!
                    have hpa_u := bindClosed_unfold_spRebuild henv hinfo hbca
                    have hpb_u := bindClosed_unfold_spRebuild henv hinfo hbcb
                    have hda_u := tmDeltaTT_unfold_spRebuild hinfo hda
                    have hdb_u := tmDeltaTT_unfold_spRebuild hinfo hdb
                    obtain ⟨n, rfl, hget⟩ := tmDefInfo_def_unfold hinfo
                    have ⟨_, _, _, _, _, hinf_b⟩ := henv.defs_ok n ta body hget
                    have hrep_body : ∀ {s : Spine}, TmPlainInfer env ts (spRebuildFn (.named n) s) ty →
                        TmPlainInfer env ts (spRebuildFn body s) ty := fun hi =>
                      tmPlainInfer_spRebuild_replace (fun _ hn => by
                        cases hn with
                        | named hg0 hi0 =>
                          rw [hget] at hg0; subst hg0; cases hi0
                          exact tmPlainInfer_append (ts1 := .nil) (ts2 := ts)
                            (tmPlainInfer_of_inferEnv hinf_b)) hi
                    have hia_u := hrep_body hia
                    have hib_u := hrep_body hib
                    obtain ⟨hwa, spa, hpeelA, da1, hda1, houtA⟩ := whnfPeel_total henv hpa_u hia_u hda_u
                    obtain ⟨hwb, spb, hpeelB, db1, hdb1, houtB⟩ := whnfPeel_total henv hpb_u hib_u hdb_u
                    obtain ⟨ca', hca'⟩ := whClassOf_exists (.wh hwa spa)
                    obtain ⟨cb', hcb'⟩ := whClassOf_exists (.wh hwb spb)
                    have hpa1 := (whnfPeel_sound henv.closedProtDefs hpeelA hpa_u hda_u).1
                    have hpb1 := (whnfPeel_sound henv.closedProtDefs hpeelB hpb_u hdb_u).1
                    have hia1 : TmPlainInfer env ts (spRebuildFn hwa spa) ty :=
                      whnfPeel_preserves_plainInfer henv hpeelA hpa_u hia_u
                    have hib1 : TmPlainInfer env ts (spRebuildFn hwb spb) ty :=
                      whnfPeel_preserves_plainInfer henv hpeelB hpb_u hib_u
                    have hpa1c : tmBindClosed (whClassToTm ca') = true := by rw [whClassOf_tm hca']; exact hpa1
                    have hpb1c : tmBindClosed (whClassToTm cb') = true := by rw [whClassOf_tm hcb']; exact hpb1
                    have hia1c : TmPlainInfer env ts (whClassToTm ca') ty := by rw [whClassOf_tm hca']; exact hia1
                    have hib1c : TmPlainInfer env ts (whClassToTm cb') ty := by rw [whClassOf_tm hcb']; exact hib1
                    have hda1c : TmDeltaTT env.tt (whClassToTm ca') da1 := by rw [whClassOf_tm hca']; exact hda1
                    have hdb1c : TmDeltaTT env.tt (whClassToTm cb') db1 := by rw [whClassOf_tm hcb']; exact hdb1
                    have hcls_ex : ∃ r, ConvCls env.tt ca' cb' r := by
                      -- Case split on whether either side took a `lamBeta`, else `tlamBeta`, else head-rank drop.
                      have ⟨nA1, hleA, hsubA1⟩ : ∃ nA1,
                          (nA1 = pair.1 ∨ Relation.TransGen (StepOrSub (Base := UNat) (Const := MegConst)) nA1 pair.1) ∧
                          RenSub ⟨toHolCtx θ ts, toHolTp θ α ty,
                            fullEta (toHolTm env θ α ts da1 ty
                              (tmDeltaTT_bindClosed henv.closedProtDefs hda1c hpa1c)
                              (tmDeltaTT_preserves_plainInfer henv hda1c hia1c))⟩ nA1 := by
                        rcases houtA with hredA | ⟨heqA, _⟩ | ⟨heqA, _, _⟩
                        · obtain ⟨nA1, htr, hsub1⟩ := renSub_lift_reducesPlus hsubA (hredA θ α)
                          exact ⟨nA1, .inr htr, hsub1⟩
                        · exact ⟨pair.1, .inl rfl, by rw [← heqA θ α]; exact hsubA⟩
                        · subst heqA; exact ⟨pair.1, .inl rfl, hsubA⟩
                      have ⟨nB1, hleB, hsubB1⟩ : ∃ nB1,
                          (nB1 = pair.2 ∨ Relation.TransGen (StepOrSub (Base := UNat) (Const := MegConst)) nB1 pair.2) ∧
                          RenSub ⟨toHolCtx θ ts, toHolTp θ α ty,
                            fullEta (toHolTm env θ α ts db1 ty
                              (tmDeltaTT_bindClosed henv.closedProtDefs hdb1c hpb1c)
                              (tmDeltaTT_preserves_plainInfer henv hdb1c hib1c))⟩ nB1 := by
                        rcases houtB with hredB | ⟨heqB, _⟩ | ⟨heqB, _, _⟩
                        · obtain ⟨nB1, htr, hsub1⟩ := renSub_lift_reducesPlus hsubB (hredB θ α)
                          exact ⟨nB1, .inr htr, hsub1⟩
                        · exact ⟨pair.2, .inl rfl, by rw [← heqB θ α]; exact hsubB⟩
                        · subst heqB; exact ⟨pair.2, .inl rfl, hsubB⟩
                      rcases hleA with rfl | htrA
                      · rcases hleB with rfl | htrB
                        · -- Neither side did a `lamBeta`: check `tmSize` vs `headRank`.
                          rcases houtA with hredA | ⟨_, hszA⟩ | ⟨heqA, _, hheadA⟩
                          · obtain ⟨nA1, htrA, hsubA1'⟩ := renSub_lift_reducesPlus hsubA (hredA θ α)
                            exact ih_pair (nA1, pair.2) (transGen_symPair_left htrA) (tpAllDepth ty)
                              (tmSize da1 + tmSize db1)
                              (whClassHeadRank env.tt ca' + whClassHeadRank env.tt cb')
                              θ α ts ty ca' cb' hpa1c hpb1c hia1c hib1c
                              da1 db1 hda1c hdb1c (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
                              hsubA1' hsubB1
                          · rcases houtB with hredB | ⟨_, hszB⟩ | ⟨heqB, _, _⟩
                            · obtain ⟨nB1, htrB, hsubB1'⟩ := renSub_lift_reducesPlus hsubB (hredB θ α)
                              exact ih_pair (pair.1, nB1) (transGen_symPair_right htrB) (tpAllDepth ty)
                                (tmSize da1 + tmSize db1)
                                (whClassHeadRank env.tt ca' + whClassHeadRank env.tt cb')
                                θ α ts ty ca' cb' hpa1c hpb1c hia1c hib1c
                                da1 db1 hda1c hdb1c (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
                                hsubA1 hsubB1'
                            · exact ih_sz (tmSize da1 + tmSize db1) (by omega)
                                (whClassHeadRank env.tt ca' + whClassHeadRank env.tt cb')
                                θ α ts ty ca' cb' hpa1c hpb1c hia1c hib1c
                                da1 db1 hda1c hdb1c hdep (Nat.le_refl _) (Nat.le_refl _) hsubA1 hsubB1
                            · subst db1
                              exact ih_sz (tmSize da1 + tmSize db) (by omega)
                                (whClassHeadRank env.tt ca' + whClassHeadRank env.tt cb')
                                θ α ts ty ca' cb' hpa1c hpb1c hia1c hib1c
                                da1 db hda1c hdb1c hdep (Nat.le_refl _) (Nat.le_refl _) hsubA1 hsubB1
                          · subst da1
                            rcases houtB with hredB | ⟨_, hszB⟩ | ⟨heqB, _, hheadB⟩
                            · obtain ⟨nB1, htrB, hsubB1'⟩ := renSub_lift_reducesPlus hsubB (hredB θ α)
                              exact ih_pair (pair.1, nB1) (transGen_symPair_right htrB) (tpAllDepth ty)
                                (tmSize da + tmSize db1)
                                (whClassHeadRank env.tt ca' + whClassHeadRank env.tt cb')
                                θ α ts ty ca' cb' hpa1c hpb1c hia1c hib1c
                                da db1 hda1c hdb1c (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
                                hsubA1 hsubB1'
                            · exact ih_sz (tmSize da + tmSize db1) (by omega)
                                (whClassHeadRank env.tt ca' + whClassHeadRank env.tt cb')
                                θ α ts ty ca' cb' hpa1c hpb1c hia1c hib1c
                                da db1 hda1c hdb1c hdep (Nat.le_refl _) (Nat.le_refl _) hsubA1 hsubB1
                            · subst db1
                              have hrkA : whClassHeadRank env.tt ca' < headRank env.tt (.named n) := by
                                have h1 := whClassHeadRank_le_headRank env.tt hca'
                                have h2 := headRank_lt_of_defn_unfold hacyc hinfo
                                rw [hheadA] at h1; omega
                              have hrkB : whClassHeadRank env.tt cb' < headRank env.tt (.named n) := by
                                have h1 := whClassHeadRank_le_headRank env.tt hcb'
                                have h2 := headRank_lt_of_defn_unfold hacyc hinfo
                                rw [hheadB] at h1; omega
                              exact ih_rk (whClassHeadRank env.tt ca' + whClassHeadRank env.tt cb')
                                (by simp only [whClassHeadRank] at hrk; omega)
                                θ α ts ty ca' cb' hpa1c hpb1c hia1c hib1c
                                da db hda1c hdb1c hdep hsz (Nat.le_refl _) hsubA1 hsubB1
                        · exact ih_pair (pair.1, nB1) (transGen_symPair_right htrB) (tpAllDepth ty)
                            (tmSize da1 + tmSize db1)
                            (whClassHeadRank env.tt ca' + whClassHeadRank env.tt cb')
                            θ α ts ty ca' cb' hpa1c hpb1c hia1c hib1c
                            da1 db1 hda1c hdb1c (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
                            hsubA1 hsubB1
                      · rcases hleB with rfl | htrB
                        · exact ih_pair (nA1, pair.2) (transGen_symPair_left htrA) (tpAllDepth ty)
                            (tmSize da1 + tmSize db1)
                            (whClassHeadRank env.tt ca' + whClassHeadRank env.tt cb')
                            θ α ts ty ca' cb' hpa1c hpb1c hia1c hib1c
                            da1 db1 hda1c hdb1c (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
                            hsubA1 hsubB1
                        · exact ih_pair (nA1, nB1) (transGen_symPair_both htrA htrB) (tpAllDepth ty)
                            (tmSize da1 + tmSize db1)
                            (whClassHeadRank env.tt ca' + whClassHeadRank env.tt cb')
                            θ α ts ty ca' cb' hpa1c hpb1c hia1c hib1c
                            da1 db1 hda1c hdb1c (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
                            hsubA1 hsubB1
                    obtain ⟨r, hcls⟩ := hcls_ex
                    exact ⟨r, .neuNeu (.mk (tmEq_iff.mpr (by simp))
                      (.t hsp (.f hinfo (.defn hpeelA hpeelB hca' hcb' hcls))))⟩
              · -- Different heads `ha ≠ hb`: inspect `TmDefInfo` for both and unfold whichever is a defn.
                have hneq_tm := (tmEq_iff (a := ha) (b := hb) (r := .f)).mpr (by simp [hhab])
                obtain ⟨ia, hia_info⟩ := tmDefInfo_exists env.tt ha
                obtain ⟨ib, hib_info⟩ := tmDefInfo_exists env.tt hb
                cases ia with
                | absent =>
                  cases ib with
                  | absent => exact ⟨.f, .neuNeu (.mk hneq_tm (.f hia_info hib_info .aa))⟩
                  | param _ => exact ⟨.f, .neuNeu (.mk hneq_tm (.f hia_info hib_info .ap))⟩
                  | defn rkb tb bb =>
                    obtain ⟨_, _, hpeelB, hcb', r, hcls⟩ := unfold_right rfl hib_info
                    exact ⟨r, .neuNeu (.mk hneq_tm (.f hia_info hib_info (.ad hpeelB hcb' hcls)))⟩
                | param _ =>
                  cases ib with
                  | absent => exact ⟨.f, .neuNeu (.mk hneq_tm (.f hia_info hib_info .pa))⟩
                  | param _ => exact ⟨.f, .neuNeu (.mk hneq_tm (.f hia_info hib_info .pp))⟩
                  | defn rkb tb bb =>
                    obtain ⟨_, _, hpeelB, hcb', r, hcls⟩ := unfold_right rfl hib_info
                    exact ⟨r, .neuNeu (.mk hneq_tm (.f hia_info hib_info (.pd hpeelB hcb' hcls)))⟩
                | defn rka ta ba =>
                  cases ib with
                  | absent =>
                    obtain ⟨_, _, hpeelA, hca', r, hcls⟩ := unfold_left rfl hia_info
                    exact ⟨r, .neuNeu (.mk hneq_tm (.f hia_info hib_info (.da hpeelA hca' hcls)))⟩
                  | param _ =>
                    obtain ⟨_, _, hpeelA, hca', r, hcls⟩ := unfold_left rfl hia_info
                    exact ⟨r, .neuNeu (.mk hneq_tm (.f hia_info hib_info (.dp hpeelA hca' hcls)))⟩
                  | defn rkb tb bb =>
                    have hcmp : NatCmp rka rkb (RuleModuleBindings.cmpOfOrdering (compare rka.toNat rkb.toNat)) :=
                      natCmp_iff.mpr rfl
                    cases hord : RuleModuleBindings.cmpOfOrdering (compare rka.toNat rkb.toNat) with
                    | lt =>
                      rw [hord] at hcmp
                      obtain ⟨_, _, hpeelB, hcb', r, hcls⟩ := unfold_right rfl hib_info
                      exact ⟨r, .neuNeu (.mk hneq_tm (.f hia_info hib_info (.dd hcmp (.lt hpeelB hcb' hcls))))⟩
                    | eq =>
                      rw [hord] at hcmp
                      obtain ⟨_, _, hpeelA, hca', r, hcls⟩ := unfold_left rfl hia_info
                      exact ⟨r, .neuNeu (.mk hneq_tm (.f hia_info hib_info (.dd hcmp (.eq hpeelA hca' hcls))))⟩
                    | gt =>
                      rw [hord] at hcmp
                      obtain ⟨_, _, hpeelA, hca', r, hcls⟩ := unfold_left rfl hia_info
                      exact ⟨r, .neuNeu (.mk hneq_tm (.f hia_info hib_info (.dd hcmp (.gt hpeelA hca' hcls))))⟩

/-- **Half 2a (Plain Totality)**: `conv.lazy` always terminates with a boolean result on any pair of
well-typed `tmBindClosed` terms of the same type in a well-typed ranked-acyclic theory. -/
theorem convLazy_total_plain {env : TermEnv}
    (henv : WellTypedEnv env) (hacyc : RankedAcyclic env.tt)
    {ts : TpList} {a b : Tm} {ty : Tp}
    (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
    (hia : TmPlainInfer env ts a ty) (hib : TmPlainInfer env ts b ty) :
    ∃ r, ConvLazy env.tt a b r := by
  by_cases heq : a = b
  · exact ⟨.t, .mk (tmEq_iff.mpr (by simp [heq])) .eq⟩
  · obtain ⟨da0, hda0⟩ := tmDeltaTT_exists_of_rankedAcyclic hacyc a
    obtain ⟨db0, hdb0⟩ := tmDeltaTT_exists_of_rankedAcyclic hacyc b
    obtain ⟨hwa, spa, hpa0, da, hda, _⟩ := whnfPeel_total (sp := .nil) henv hpa hia hda0
    obtain ⟨hwb, spb, hpb0, db, hdb, _⟩ := whnfPeel_total (sp := .nil) henv hpb hib hdb0
    obtain ⟨ca, hca⟩ := whClassOf_exists (.wh hwa spa)
    obtain ⟨cb, hcb⟩ := whClassOf_exists (.wh hwb spb)
    have hpa1 := (whnfPeel_sound henv.closedProtDefs hpa0 hpa hda0).1
    have hpb1 := (whnfPeel_sound henv.closedProtDefs hpb0 hpb hdb0).1
    have hia1 : TmPlainInfer env ts (spRebuildFn hwa spa) ty :=
      whnfPeel_preserves_plainInfer henv hpa0 hpa hia
    have hib1 : TmPlainInfer env ts (spRebuildFn hwb spb) ty :=
      whnfPeel_preserves_plainInfer henv hpb0 hpb hib
    rw [← whClassOf_tm hca] at hpa1 hia1 hda
    rw [← whClassOf_tm hcb] at hpb1 hib1 hdb
    let tA := fullEta (toHolTm env defaultArgs defaultArgs ts da ty
      (tmDeltaTT_bindClosed henv.closedProtDefs hda hpa1)
      (tmDeltaTT_preserves_plainInfer henv hda hia1))
    let tB := fullEta (toHolTm env defaultArgs defaultArgs ts db ty
      (tmDeltaTT_bindClosed henv.closedProtDefs hdb hpb1)
      (tmDeltaTT_preserves_plainInfer henv hdb hib1))
    have hacc := (acc_stepOrSub_pair ⟨toHolCtx defaultArgs ts, toHolTp defaultArgs defaultArgs ty, tA⟩
      ⟨toHolCtx defaultArgs ts, toHolTp defaultArgs defaultArgs ty, tB⟩).transGen
    obtain ⟨r, hcls⟩ := convCls_total_plain_aux henv hacyc _ hacc (tpAllDepth ty)
      (tmSize da + tmSize db) (whClassHeadRank env.tt ca + whClassHeadRank env.tt cb)
      defaultArgs defaultArgs ts ty ca cb hpa1 hpb1 hia1 hib1 da db hda hdb
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (renSub_refl_id _) (renSub_refl_id _)
    exact ⟨r, .mk (tmEq_iff.mpr (by simp [heq])) (.ne (.mk hpa0) (.mk hpb0) hca hcb hcls)⟩

/-! ### 3g. Totality of `conv.lazy` on generalized propositions (`convLazy_total_genProp`) -/

/-- Single-side unfolding totality when left is a fixed outer proposition constructor
(`.imp`, `.all`, or `.tall`) and right is a plain `.prop`-typed `WhClass`. -/
private theorem convCls_total_gpL {env : TermEnv}
    (henv : WellTypedEnv env) (hacyc : RankedAcyclic env.tt)
    {ts : TpList} (ca : WhClass)
    (hca_imp : ∀ p1 q1 p2 q2, ca = .imp p1 q1 →
      tmBindClosed p2 = true → tmBindClosed q2 = true →
      TmPlainInfer env ts p2 .prop → TmPlainInfer env ts q2 .prop →
      (∃ r, ConvLazy env.tt p1 p2 r) ∧ (∃ r, ConvLazy env.tt q1 q2 r))
    (hca_all : ∀ ta ba bb, ca = .all ta ba →
      tmBindClosed bb = true → TmPlainInfer env (.cons ta ts) bb .prop →
      ∃ r, ConvLazy env.tt ba bb r)
    (hca_head : (∃ p q, ca = .imp p q) ∨ (∃ ta ba, ca = .all ta ba) ∨ (∃ ba, ca = .tall ba))
    (nodeB : HolNode UNat MegConst)
    (haccB : Acc (Relation.TransGen (StepOrSub (Base := UNat) (Const := MegConst))) nodeB) :
    ∀ (szB rkB : Nat) (cb : WhClass)
      (hbcb : tmBindClosed (whClassToTm cb) = true)
      (hib : TmPlainInfer env ts (whClassToTm cb) .prop)
      (db : Tm) (hdb : TmDeltaTT env.tt (whClassToTm cb) db),
      tmSize db ≤ szB →
      whClassHeadRank env.tt cb ≤ rkB →
      RenSub ⟨toHolCtx defaultArgs ts, .prop,
        fullEta (toHolTm env defaultArgs defaultArgs ts db .prop
          (tmDeltaTT_bindClosed henv.closedProtDefs hdb hbcb)
          (tmDeltaTT_preserves_plainInfer henv hdb hib))⟩ nodeB →
      ∃ r, ConvCls env.tt ca cb r := by
  induction haccB with
  | intro nodeB _ ih_node =>
    intro szB
    induction szB using Nat.strongRecOn with
    | ind szB ih_sz =>
      intro rkB
      induction rkB using Nat.strongRecOn with
      | ind rkB ih_rk =>
        intro cb hbcb hib db hdb hszB hrkB hsubB
        cases cb with
        | lam _ _ => cases hib
        | tlam _ => cases hib
        | tall _ => cases hib
        | imp p2 q2 =>
          simp only [whClassToTm, tmBindClosed, Bool.and_eq_true] at hbcb
          cases hib with
          | imp hp2 hq2 =>
            rcases hca_head with ⟨p1, q1, rfl⟩ | ⟨ta, ba, rfl⟩ | ⟨ba, rfl⟩
            · obtain ⟨⟨ep, hlp⟩, ⟨rq, hlq⟩⟩ := hca_imp p1 q1 p2 q2 rfl hbcb.1 hbcb.2 hp2 hq2
              cases ep with
              | f => exact ⟨.f, .impImp hlp .f⟩
              | t => exact ⟨rq, .impImp hlp (.t hlq)⟩
            · exact ⟨.f, .allImp⟩
            · exact ⟨.f, .tallImp⟩
        | all tb bb =>
          cases hib with
          | all _ hbb =>
            rcases hca_head with ⟨p1, q1, rfl⟩ | ⟨ta, ba, rfl⟩ | ⟨ba, rfl⟩
            · exact ⟨.f, .impAll⟩
            · by_cases htab : ta = tb
              · subst htab
                obtain ⟨r, hl⟩ := hca_all ta ba bb rfl hbcb hbb
                exact ⟨r, .allAll (tpEq_iff.mpr (by simp)) (.t hl)⟩
              · exact ⟨.f, .allAll (tpEq_iff.mpr (by simp [htab])) .f⟩
            · exact ⟨.f, .tallAll⟩
        | neu hb sb =>
          dsimp only [whClassToTm] at hbcb hib hdb hsubB
          obtain ⟨infoB, hinfoB⟩ := tmDefInfo_exists env.tt hb
          have hunf : ∃ r, ConvUnfoldR env.tt ca hb sb r := by
            cases infoB with
            | absent => exact ⟨.f, .mk hinfoB .absent⟩
            | param _ => exact ⟨.f, .mk hinfoB .param⟩
            | defn rkb tb bb =>
              have hpb_u := bindClosed_unfold_spRebuild henv hinfoB hbcb
              have hdb_u := tmDeltaTT_unfold_spRebuild hinfoB hdb
              obtain ⟨n, rfl, hget⟩ := tmDefInfo_def_unfold hinfoB
              have ⟨_, _, _, _, _, hinf_b⟩ := henv.defs_ok n tb bb hget
              have hib_u : TmPlainInfer env ts (spRebuildFn bb sb) .prop :=
                tmPlainInfer_spRebuild_replace (fun _ hn => by
                  cases hn with
                  | named hg0 hi0 =>
                    rw [hget] at hg0; subst hg0; cases hi0
                    exact tmPlainInfer_append (ts1 := .nil) (ts2 := ts)
                      (tmPlainInfer_of_inferEnv hinf_b)) hib
              obtain ⟨hwb, spb, hpeelB, db1, hdb1, houtB⟩ := whnfPeel_total henv hpb_u hib_u hdb_u
              obtain ⟨cb', hcb'⟩ := whClassOf_exists (.wh hwb spb)
              have hpb1 := (whnfPeel_sound henv.closedProtDefs hpeelB hpb_u hdb_u).1
              have hib1 : TmPlainInfer env ts (spRebuildFn hwb spb) .prop :=
                whnfPeel_preserves_plainInfer henv hpeelB hpb_u hib_u
              have hpb1c : tmBindClosed (whClassToTm cb') = true := by rw [whClassOf_tm hcb']; exact hpb1
              have hib1c : TmPlainInfer env ts (whClassToTm cb') .prop := by rw [whClassOf_tm hcb']; exact hib1
              have hdb1c : TmDeltaTT env.tt (whClassToTm cb') db1 := by rw [whClassOf_tm hcb']; exact hdb1
              have hcls_ex : ∃ r, ConvCls env.tt ca cb' r := by
                rcases houtB with hredB | ⟨heqB, hsz1⟩ | ⟨heqB, _, hheadB⟩
                · obtain ⟨nB1, htrB, hsubB1⟩ := renSub_lift_reducesPlus hsubB (hredB defaultArgs defaultArgs)
                  exact ih_node nB1 htrB (tmSize db1) (whClassHeadRank env.tt cb') cb' hpb1c hib1c
                    db1 hdb1c (Nat.le_refl _) (Nat.le_refl _) hsubB1
                · have hsubB1 : RenSub ⟨toHolCtx defaultArgs ts, .prop,
                      fullEta (toHolTm env defaultArgs defaultArgs ts db1 .prop
                        (tmDeltaTT_bindClosed henv.closedProtDefs hdb1c hpb1c)
                        (tmDeltaTT_preserves_plainInfer henv hdb1c hib1c))⟩ nodeB := by
                    rw [← heqB defaultArgs defaultArgs]; exact hsubB
                  exact ih_sz (tmSize db1) (by omega) (whClassHeadRank env.tt cb') cb' hpb1c hib1c
                    db1 hdb1c (Nat.le_refl _) (Nat.le_refl _) hsubB1
                · subst db1
                  have hrk_lt : whClassHeadRank env.tt cb' < headRank env.tt (.named n) := by
                    have h1 := whClassHeadRank_le_headRank env.tt hcb'
                    have h2 := headRank_lt_of_defn_unfold hacyc hinfoB
                    rw [hheadB] at h1; omega
                  exact ih_rk (whClassHeadRank env.tt cb') (by simp only [whClassHeadRank] at hrkB; omega)
                    cb' hpb1c hib1c db hdb1c hszB (Nat.le_refl _) hsubB
              obtain ⟨r, hcls⟩ := hcls_ex
              exact ⟨r, .mk hinfoB (.defn hpeelB hcb' hcls)⟩
          obtain ⟨r, hu⟩ := hunf
          rcases hca_head with ⟨p1, q1, rfl⟩ | ⟨ta, ba, rfl⟩ | ⟨ba, rfl⟩
          · exact ⟨r, .impNeu hu⟩
          · exact ⟨r, .allNeu hu⟩
          · exact ⟨r, .tallNeu hu⟩

/-- Mirror of `convCls_total_gpL`: right is a fixed outer proposition constructor
(`.imp`, `.all`, or `.tall`) and left is a plain `.prop`-typed `WhClass`. -/
private theorem convCls_total_gpR {env : TermEnv}
    (henv : WellTypedEnv env) (hacyc : RankedAcyclic env.tt)
    {ts : TpList} (cb : WhClass)
    (hcb_imp : ∀ p1 q1 p2 q2, cb = .imp p2 q2 →
      tmBindClosed p1 = true → tmBindClosed q1 = true →
      TmPlainInfer env ts p1 .prop → TmPlainInfer env ts q1 .prop →
      (∃ r, ConvLazy env.tt p1 p2 r) ∧ (∃ r, ConvLazy env.tt q1 q2 r))
    (hcb_all : ∀ tb ba bb, cb = .all tb bb →
      tmBindClosed ba = true → TmPlainInfer env (.cons tb ts) ba .prop →
      ∃ r, ConvLazy env.tt ba bb r)
    (hcb_head : (∃ p q, cb = .imp p q) ∨ (∃ tb bb, cb = .all tb bb) ∨ (∃ bb, cb = .tall bb))
    (nodeA : HolNode UNat MegConst)
    (haccA : Acc (Relation.TransGen (StepOrSub (Base := UNat) (Const := MegConst))) nodeA) :
    ∀ (szA rkA : Nat) (ca : WhClass)
      (hbca : tmBindClosed (whClassToTm ca) = true)
      (hia : TmPlainInfer env ts (whClassToTm ca) .prop)
      (da : Tm) (hda : TmDeltaTT env.tt (whClassToTm ca) da),
      tmSize da ≤ szA →
      whClassHeadRank env.tt ca ≤ rkA →
      RenSub ⟨toHolCtx defaultArgs ts, .prop,
        fullEta (toHolTm env defaultArgs defaultArgs ts da .prop
          (tmDeltaTT_bindClosed henv.closedProtDefs hda hbca)
          (tmDeltaTT_preserves_plainInfer henv hda hia))⟩ nodeA →
      ∃ r, ConvCls env.tt ca cb r := by
  induction haccA with
  | intro nodeA _ ih_node =>
    intro szA
    induction szA using Nat.strongRecOn with
    | ind szA ih_sz =>
      intro rkA
      induction rkA using Nat.strongRecOn with
      | ind rkA ih_rk =>
        intro ca hbca hia da hda hszA hrkA hsubA
        cases ca with
        | lam _ _ => cases hia
        | tlam _ => cases hia
        | tall _ => cases hia
        | imp p1 q1 =>
          simp only [whClassToTm, tmBindClosed, Bool.and_eq_true] at hbca
          cases hia with
          | imp hp1 hq1 =>
            rcases hcb_head with ⟨p2, q2, rfl⟩ | ⟨tb, bb, rfl⟩ | ⟨bb, rfl⟩
            · obtain ⟨⟨ep, hlp⟩, ⟨rq, hlq⟩⟩ := hcb_imp p1 q1 p2 q2 rfl hbca.1 hbca.2 hp1 hq1
              cases ep with
              | f => exact ⟨.f, .impImp hlp .f⟩
              | t => exact ⟨rq, .impImp hlp (.t hlq)⟩
            · exact ⟨.f, .impAll⟩
            · exact ⟨.f, .impTall⟩
        | all ta ba =>
          cases hia with
          | all _ hba =>
            rcases hcb_head with ⟨p2, q2, rfl⟩ | ⟨tb, bb, rfl⟩ | ⟨bb, rfl⟩
            · exact ⟨.f, .allImp⟩
            · by_cases htab : ta = tb
              · subst htab
                obtain ⟨r, hl⟩ := hcb_all ta ba bb rfl hbca hba
                exact ⟨r, .allAll (tpEq_iff.mpr (by simp)) (.t hl)⟩
              · exact ⟨.f, .allAll (tpEq_iff.mpr (by simp [htab])) .f⟩
            · exact ⟨.f, .allTall⟩
        | neu ha sa =>
          dsimp only [whClassToTm] at hbca hia hda hsubA
          obtain ⟨infoA, hinfoA⟩ := tmDefInfo_exists env.tt ha
          have hunf : ∃ r, ConvUnfoldL env.tt ha sa cb r := by
            cases infoA with
            | absent => exact ⟨.f, .mk hinfoA .absent⟩
            | param _ => exact ⟨.f, .mk hinfoA .param⟩
            | defn rka ta ba =>
              have hpa_u := bindClosed_unfold_spRebuild henv hinfoA hbca
              have hda_u := tmDeltaTT_unfold_spRebuild hinfoA hda
              obtain ⟨n, rfl, hget⟩ := tmDefInfo_def_unfold hinfoA
              have ⟨_, _, _, _, _, hinf_b⟩ := henv.defs_ok n ta ba hget
              have hia_u : TmPlainInfer env ts (spRebuildFn ba sa) .prop :=
                tmPlainInfer_spRebuild_replace (fun _ hn => by
                  cases hn with
                  | named hg0 hi0 =>
                    rw [hget] at hg0; subst hg0; cases hi0
                    exact tmPlainInfer_append (ts1 := .nil) (ts2 := ts)
                      (tmPlainInfer_of_inferEnv hinf_b)) hia
              obtain ⟨hwa, spa, hpeelA, da1, hda1, houtA⟩ := whnfPeel_total henv hpa_u hia_u hda_u
              obtain ⟨ca', hca'⟩ := whClassOf_exists (.wh hwa spa)
              have hpa1 := (whnfPeel_sound henv.closedProtDefs hpeelA hpa_u hda_u).1
              have hia1 : TmPlainInfer env ts (spRebuildFn hwa spa) .prop :=
                whnfPeel_preserves_plainInfer henv hpeelA hpa_u hia_u
              have hpa1c : tmBindClosed (whClassToTm ca') = true := by rw [whClassOf_tm hca']; exact hpa1
              have hia1c : TmPlainInfer env ts (whClassToTm ca') .prop := by rw [whClassOf_tm hca']; exact hia1
              have hda1c : TmDeltaTT env.tt (whClassToTm ca') da1 := by rw [whClassOf_tm hca']; exact hda1
              have hcls_ex : ∃ r, ConvCls env.tt ca' cb r := by
                rcases houtA with hredA | ⟨heqA, hsz1⟩ | ⟨heqA, _, hheadA⟩
                · obtain ⟨nA1, htrA, hsubA1⟩ := renSub_lift_reducesPlus hsubA (hredA defaultArgs defaultArgs)
                  exact ih_node nA1 htrA (tmSize da1) (whClassHeadRank env.tt ca') ca' hpa1c hia1c
                    da1 hda1c (Nat.le_refl _) (Nat.le_refl _) hsubA1
                · have hsubA1 : RenSub ⟨toHolCtx defaultArgs ts, .prop,
                      fullEta (toHolTm env defaultArgs defaultArgs ts da1 .prop
                        (tmDeltaTT_bindClosed henv.closedProtDefs hda1c hpa1c)
                        (tmDeltaTT_preserves_plainInfer henv hda1c hia1c))⟩ nodeA := by
                    rw [← heqA defaultArgs defaultArgs]; exact hsubA
                  exact ih_sz (tmSize da1) (by omega) (whClassHeadRank env.tt ca') ca' hpa1c hia1c
                    da1 hda1c (Nat.le_refl _) (Nat.le_refl _) hsubA1
                · subst da1
                  have hrk_lt : whClassHeadRank env.tt ca' < headRank env.tt (.named n) := by
                    have h1 := whClassHeadRank_le_headRank env.tt hca'
                    have h2 := headRank_lt_of_defn_unfold hacyc hinfoA
                    rw [hheadA] at h1; omega
                  exact ih_rk (whClassHeadRank env.tt ca') (by simp only [whClassHeadRank] at hrkA; omega)
                    ca' hpa1c hia1c da hda1c hszA (Nat.le_refl _) hsubA
              obtain ⟨r, hcls⟩ := hcls_ex
              exact ⟨r, .mk hinfoA (.defn hpeelA hca' hcls)⟩
          obtain ⟨r, hu⟩ := hunf
          rcases hcb_head with ⟨p2, q2, rfl⟩ | ⟨tb, bb, rfl⟩ | ⟨bb, rfl⟩
          · exact ⟨r, .neuImp hu⟩
          · exact ⟨r, .neuAll hu⟩
          · exact ⟨r, .neuTall hu⟩

/-- **Half 2b (Generalized Proposition Totality)**: `conv.lazy` always terminates with a boolean
result on any pair of `tmBindClosed` generalized propositions in a well-typed ranked-acyclic
theory. -/
theorem convLazy_total_genProp {env : TermEnv}
    (henv : WellTypedEnv env) (hacyc : RankedAcyclic env.tt) :
    ∀ {ts : TpList} {a b : Tm},
      tmBindClosed a = true → tmBindClosed b = true →
      TmGenProp env ts a → TmGenProp env ts b →
      ∃ r, ConvLazy env.tt a b r := by
  intro ts a b hpa hpb hga hgb
  induction hga generalizing b with
  | @ofInfer _ a hia =>
    induction hgb generalizing a hpa with
    | ofInfer hib => exact convLazy_total_plain henv hacyc hpa hpb hia hib
    | @typeAll _ bb hbb _ =>
      by_cases heq : a = .typeAll bb
      · subst heq; exact ⟨.t, .mk (tmEq_iff.mpr (by simp)) .eq⟩
      · have hneq := (tmEq_iff (a := a) (b := .typeAll bb) (r := .f)).mpr (by simp [heq])
        obtain ⟨da0, hda0⟩ := tmDeltaTT_exists_of_rankedAcyclic hacyc a
        obtain ⟨hwa, spa, hpa0, da, hda, _⟩ := whnfPeel_total (sp := .nil) henv hpa hia hda0
        obtain ⟨ca, hca⟩ := whClassOf_exists (.wh hwa spa)
        have hpa1 := (whnfPeel_sound henv.closedProtDefs hpa0 hpa hda0).1
        have hia1 : TmPlainInfer env _ (spRebuildFn hwa spa) .prop :=
          whnfPeel_preserves_plainInfer henv hpa0 hpa hia
        rw [← whClassOf_tm hca] at hpa1 hia1 hda
        let tA := fullEta (toHolTm env defaultArgs defaultArgs _ da .prop
          (tmDeltaTT_bindClosed henv.closedProtDefs hda hpa1)
          (tmDeltaTT_preserves_plainInfer henv hda hia1))
        obtain ⟨r, hcls⟩ := convCls_total_gpR henv hacyc (.tall bb)
          (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (.inr (.inr ⟨bb, rfl⟩))
          ⟨toHolCtx defaultArgs _, .prop, tA⟩ (acc_stepOrSub tA).transGen
          (tmSize da) (whClassHeadRank env.tt ca) ca hpa1 hia1 da hda
          (Nat.le_refl _) (Nat.le_refl _) (renSub_refl_id _)
        exact ⟨r, .mk hneq (.ne (.mk hpa0) (.mk .typeAll) hca .tall hcls)⟩
    | @imp _ p2 q2 hp2 hq2 ihp2 ihq2 =>
      by_cases heq : a = .imp p2 q2
      · subst heq; exact ⟨.t, .mk (tmEq_iff.mpr (by simp)) .eq⟩
      · have hneq := (tmEq_iff (a := a) (b := .imp p2 q2) (r := .f)).mpr (by simp [heq])
        simp only [tmBindClosed, Bool.and_eq_true] at hpb
        obtain ⟨da0, hda0⟩ := tmDeltaTT_exists_of_rankedAcyclic hacyc a
        obtain ⟨hwa, spa, hpa0, da, hda, _⟩ := whnfPeel_total (sp := .nil) henv hpa hia hda0
        obtain ⟨ca, hca⟩ := whClassOf_exists (.wh hwa spa)
        have hpa1 := (whnfPeel_sound henv.closedProtDefs hpa0 hpa hda0).1
        have hia1 : TmPlainInfer env _ (spRebuildFn hwa spa) .prop :=
          whnfPeel_preserves_plainInfer henv hpa0 hpa hia
        rw [← whClassOf_tm hca] at hpa1 hia1 hda
        let tA := fullEta (toHolTm env defaultArgs defaultArgs _ da .prop
          (tmDeltaTT_bindClosed henv.closedProtDefs hda hpa1)
          (tmDeltaTT_preserves_plainInfer henv hda hia1))
        obtain ⟨r, hcls⟩ := convCls_total_gpR henv hacyc (.imp p2 q2)
          (fun p1 q1 _ _ h hbp1 hbq1 hip1 hiq1 => by
            cases h
            exact ⟨ihp2 hip1 hbp1 hpb.1, ihq2 hiq1 hbq1 hpb.2⟩)
          (fun _ _ _ h => by cases h) (.inl ⟨p2, q2, rfl⟩)
          ⟨toHolCtx defaultArgs _, .prop, tA⟩ (acc_stepOrSub tA).transGen
          (tmSize da) (whClassHeadRank env.tt ca) ca hpa1 hia1 da hda
          (Nat.le_refl _) (Nat.le_refl _) (renSub_refl_id _)
        exact ⟨r, .mk hneq (.ne (.mk hpa0) (.mk .imp) hca .imp hcls)⟩
    | @all _ tb bb _ hbb ihbb =>
      by_cases heq : a = .all tb bb
      · subst heq; exact ⟨.t, .mk (tmEq_iff.mpr (by simp)) .eq⟩
      · have hneq := (tmEq_iff (a := a) (b := .all tb bb) (r := .f)).mpr (by simp [heq])
        simp only [tmBindClosed] at hpb
        obtain ⟨da0, hda0⟩ := tmDeltaTT_exists_of_rankedAcyclic hacyc a
        obtain ⟨hwa, spa, hpa0, da, hda, _⟩ := whnfPeel_total (sp := .nil) henv hpa hia hda0
        obtain ⟨ca, hca⟩ := whClassOf_exists (.wh hwa spa)
        have hpa1 := (whnfPeel_sound henv.closedProtDefs hpa0 hpa hda0).1
        have hia1 : TmPlainInfer env _ (spRebuildFn hwa spa) .prop :=
          whnfPeel_preserves_plainInfer henv hpa0 hpa hia
        rw [← whClassOf_tm hca] at hpa1 hia1 hda
        let tA := fullEta (toHolTm env defaultArgs defaultArgs _ da .prop
          (tmDeltaTT_bindClosed henv.closedProtDefs hda hpa1)
          (tmDeltaTT_preserves_plainInfer henv hda hia1))
        obtain ⟨r, hcls⟩ := convCls_total_gpR henv hacyc (.all tb bb)
          (fun _ _ _ _ h => by cases h)
          (fun _ ba _ h hba hiba => by
            cases h
            exact ihbb hiba hba hpb)
          (.inr (.inl ⟨tb, bb, rfl⟩))
          ⟨toHolCtx defaultArgs _, .prop, tA⟩ (acc_stepOrSub tA).transGen
          (tmSize da) (whClassHeadRank env.tt ca) ca hpa1 hia1 da hda
          (Nat.le_refl _) (Nat.le_refl _) (renSub_refl_id _)
        exact ⟨r, .mk hneq (.ne (.mk hpa0) (.mk .all) hca .all hcls)⟩
  | @typeAll _ ba hba ihba =>
    by_cases heq : Tm.typeAll ba = b
    · subst heq; exact ⟨.t, .mk (tmEq_iff.mpr (by simp)) .eq⟩
    · have hneq := (tmEq_iff (a := .typeAll ba) (b := b) (r := .f)).mpr (by simp [heq])
      simp only [tmBindClosed, Bool.and_eq_true] at hpa
      cases hgb with
      | ofInfer hib =>
        obtain ⟨db0, hdb0⟩ := tmDeltaTT_exists_of_rankedAcyclic hacyc b
        obtain ⟨hwb, spb, hpb0, db, hdb, _⟩ := whnfPeel_total (sp := .nil) henv hpb hib hdb0
        obtain ⟨cb, hcb⟩ := whClassOf_exists (.wh hwb spb)
        have hpb1 := (whnfPeel_sound henv.closedProtDefs hpb0 hpb hdb0).1
        have hib1 : TmPlainInfer env _ (spRebuildFn hwb spb) .prop :=
          whnfPeel_preserves_plainInfer henv hpb0 hpb hib
        rw [← whClassOf_tm hcb] at hpb1 hib1 hdb
        let tB := fullEta (toHolTm env defaultArgs defaultArgs _ db .prop
          (tmDeltaTT_bindClosed henv.closedProtDefs hdb hpb1)
          (tmDeltaTT_preserves_plainInfer henv hdb hib1))
        obtain ⟨r, hcls⟩ := convCls_total_gpL henv hacyc (.tall ba)
          (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (.inr (.inr ⟨ba, rfl⟩))
          ⟨toHolCtx defaultArgs _, .prop, tB⟩ (acc_stepOrSub tB).transGen
          (tmSize db) (whClassHeadRank env.tt cb) cb hpb1 hib1 db hdb
          (Nat.le_refl _) (Nat.le_refl _) (renSub_refl_id _)
        exact ⟨r, .mk hneq (.ne (.mk .typeAll) (.mk hpb0) .tall hcb hcls)⟩
      | @typeAll _ bb hbb =>
        simp only [tmBindClosed, Bool.and_eq_true] at hpb
        obtain ⟨r, hl⟩ := ihba hpa.2 hpb.2 hbb
        exact ⟨r, .mk hneq (.ne (.mk .typeAll) (.mk .typeAll) .tall .tall (.tallTall hl))⟩
      | imp _ _ => exact ⟨.f, .mk hneq (.ne (.mk .typeAll) (.mk .imp) .tall .imp .tallImp)⟩
      | all _ _ => exact ⟨.f, .mk hneq (.ne (.mk .typeAll) (.mk .all) .tall .all .tallAll)⟩
  | @imp _ p1 q1 hp1 hq1 ihp1 ihq1 =>
    by_cases heq : Tm.imp p1 q1 = b
    · subst heq; exact ⟨.t, .mk (tmEq_iff.mpr (by simp)) .eq⟩
    · have hneq := (tmEq_iff (a := .imp p1 q1) (b := b) (r := .f)).mpr (by simp [heq])
      simp only [tmBindClosed, Bool.and_eq_true] at hpa
      cases hgb with
      | ofInfer hib =>
        obtain ⟨db0, hdb0⟩ := tmDeltaTT_exists_of_rankedAcyclic hacyc b
        obtain ⟨hwb, spb, hpb0, db, hdb, _⟩ := whnfPeel_total (sp := .nil) henv hpb hib hdb0
        obtain ⟨cb, hcb⟩ := whClassOf_exists (.wh hwb spb)
        have hpb1 := (whnfPeel_sound henv.closedProtDefs hpb0 hpb hdb0).1
        have hib1 : TmPlainInfer env _ (spRebuildFn hwb spb) .prop :=
          whnfPeel_preserves_plainInfer henv hpb0 hpb hib
        rw [← whClassOf_tm hcb] at hpb1 hib1 hdb
        let tB := fullEta (toHolTm env defaultArgs defaultArgs _ db .prop
          (tmDeltaTT_bindClosed henv.closedProtDefs hdb hpb1)
          (tmDeltaTT_preserves_plainInfer henv hdb hib1))
        obtain ⟨r, hcls⟩ := convCls_total_gpL henv hacyc (.imp p1 q1)
          (fun _ _ p2 q2 h hbp2 hbq2 hip2 hiq2 => by
            cases h
            exact ⟨ihp1 hpa.1 hbp2 (.ofInfer hip2), ihq1 hpa.2 hbq2 (.ofInfer hiq2)⟩)
          (fun _ _ _ h => by cases h) (.inl ⟨p1, q1, rfl⟩)
          ⟨toHolCtx defaultArgs _, .prop, tB⟩ (acc_stepOrSub tB).transGen
          (tmSize db) (whClassHeadRank env.tt cb) cb hpb1 hib1 db hdb
          (Nat.le_refl _) (Nat.le_refl _) (renSub_refl_id _)
        exact ⟨r, .mk hneq (.ne (.mk .imp) (.mk hpb0) .imp hcb hcls)⟩
      | typeAll _ => exact ⟨.f, .mk hneq (.ne (.mk .imp) (.mk .typeAll) .imp .tall .impTall)⟩
      | @imp _ p2 q2 hp2 hq2 =>
        simp only [tmBindClosed, Bool.and_eq_true] at hpb
        obtain ⟨ep, hlp⟩ := ihp1 hpa.1 hpb.1 hp2
        cases ep with
        | f => exact ⟨.f, .mk hneq (.ne (.mk .imp) (.mk .imp) .imp .imp (.impImp hlp .f))⟩
        | t =>
          obtain ⟨rq, hlq⟩ := ihq1 hpa.2 hpb.2 hq2
          exact ⟨rq, .mk hneq (.ne (.mk .imp) (.mk .imp) .imp .imp (.impImp hlp (.t hlq)))⟩
      | all _ _ => exact ⟨.f, .mk hneq (.ne (.mk .imp) (.mk .all) .imp .all .impAll)⟩
  | @all _ ta ba _ hba ihba =>
    by_cases heq : Tm.all ta ba = b
    · subst heq; exact ⟨.t, .mk (tmEq_iff.mpr (by simp)) .eq⟩
    · have hneq := (tmEq_iff (a := .all ta ba) (b := b) (r := .f)).mpr (by simp [heq])
      simp only [tmBindClosed] at hpa
      cases hgb with
      | ofInfer hib =>
        obtain ⟨db0, hdb0⟩ := tmDeltaTT_exists_of_rankedAcyclic hacyc b
        obtain ⟨hwb, spb, hpb0, db, hdb, _⟩ := whnfPeel_total (sp := .nil) henv hpb hib hdb0
        obtain ⟨cb, hcb⟩ := whClassOf_exists (.wh hwb spb)
        have hpb1 := (whnfPeel_sound henv.closedProtDefs hpb0 hpb hdb0).1
        have hib1 : TmPlainInfer env _ (spRebuildFn hwb spb) .prop :=
          whnfPeel_preserves_plainInfer henv hpb0 hpb hib
        rw [← whClassOf_tm hcb] at hpb1 hib1 hdb
        let tB := fullEta (toHolTm env defaultArgs defaultArgs _ db .prop
          (tmDeltaTT_bindClosed henv.closedProtDefs hdb hpb1)
          (tmDeltaTT_preserves_plainInfer henv hdb hib1))
        obtain ⟨r, hcls⟩ := convCls_total_gpL henv hacyc (.all ta ba)
          (fun _ _ _ _ h => by cases h)
          (fun _ _ bb h hbb hibb => by
            cases h
            exact ihba hpa hbb (.ofInfer hibb))
          (.inr (.inl ⟨ta, ba, rfl⟩))
          ⟨toHolCtx defaultArgs _, .prop, tB⟩ (acc_stepOrSub tB).transGen
          (tmSize db) (whClassHeadRank env.tt cb) cb hpb1 hib1 db hdb
          (Nat.le_refl _) (Nat.le_refl _) (renSub_refl_id _)
        exact ⟨r, .mk hneq (.ne (.mk .all) (.mk hpb0) .all hcb hcls)⟩
      | typeAll _ => exact ⟨.f, .mk hneq (.ne (.mk .all) (.mk .typeAll) .all .tall .allTall)⟩
      | imp _ _ => exact ⟨.f, .mk hneq (.ne (.mk .all) (.mk .imp) .all .imp .allImp)⟩
      | @all _ tb bb _ hbb =>
        simp only [tmBindClosed] at hpb
        by_cases htab : ta = tb
        · subst htab
          obtain ⟨r, hl⟩ := ihba hpa hpb hbb
          exact ⟨r, .mk hneq (.ne (.mk .all) (.mk .all) .all .all
            (.allAll (tpEq_iff.mpr (by simp)) (.t hl)))⟩
        · exact ⟨.f, .mk hneq (.ne (.mk .all) (.mk .all) .all .all
            (.allAll (tpEq_iff.mpr (by simp [htab])) .f))⟩

/-! ## Section 4: Step 2b Headline Theorems, Examples & Axiom Audit -/

/-- **Step 2b Headline Theorem 1 (Completeness on Plain Typed Terms)**:
No convertible pair of well-typed `tmBindClosed` terms is ever refused by `conv.lazy`: if `a` and
`b` share a `β η δ` normal form `x` under `tm.norm.tt`, then `ConvLazy env.tt a b .t`. -/
theorem convLazy_complete_plain {env : TermEnv}
    (henv : WellTypedEnv env) (hacyc : RankedAcyclic env.tt)
    {ts : TpList} {a b : Tm} {ty : Tp}
    (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
    (hia : TmPlainInfer env ts a ty) (hib : TmPlainInfer env ts b ty)
    {x : Tm} (hna : TmNormTT env.tt a x) (hnb : TmNormTT env.tt b x) :
    ConvLazy env.tt a b .t := by
  obtain ⟨r, hr⟩ := convLazy_total_plain henv hacyc hpa hpb hia hib
  cases r with
  | t => exact hr
  | f =>
    cases hna with
    | mk hda hnfa =>
      cases hnb with
      | mk hdb hnfb =>
        have h1 := (tmNf_props hnfa (tmDeltaTT_bindClosed henv.closedProtDefs hda hpa)).2.2.2
        have h2 := (tmNf_props hnfb (tmDeltaTT_bindClosed henv.closedProtDefs hdb hpb)).2.2.2
        have hec : EConv (erase _) (erase _) :=
          .trans (eConv_of_star h1) (.symm (eConv_of_star h2))
        exact False.elim (convLazy_false_not_econv henv hr rfl hpa hpb (.plain hia hib) hda hdb hec)

/-- **Step 2b Headline Theorem 2 (Exact Equivalence on Plain Typed Terms)**:
On well-typed `tmBindClosed` terms of the same type in a plain context, `conv.lazy` accepts `(a, b)`
if and only if they have the same `β η δ` normal form under `tm.norm.tt`. -/
theorem convLazy_iff_normEq_plain {env : TermEnv}
    (henv : WellTypedEnv env) (hacyc : RankedAcyclic env.tt)
    {ts : TpList} (hctx : PlainCtx ts) {a b : Tm} {ty : Tp}
    (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
    (hia : TmPlainInfer env ts a ty) (hib : TmPlainInfer env ts b ty) :
    ConvLazy env.tt a b .t ↔ ∃ x, TmNormTT env.tt a x ∧ TmNormTT env.tt b x := by
  constructor
  · intro hconv
    have hnorm := normalizingGenEnv_of_wellTyped henv hacyc
    obtain ⟨xa, hna⟩ := hnorm.norm_infer ts a ty hpa hia
    obtain ⟨xb, hnb⟩ := hnorm.norm_infer ts b ty hpb hib
    have hxy := convLazy_refines_convNormalForms_plain henv hctx hpa hpb hia hib hconv hna hnb
    subst hxy
    exact ⟨xa, hna, hnb⟩
  · rintro ⟨x, hna, hnb⟩
    exact convLazy_complete_plain henv hacyc hpa hpb hia hib hna hnb

/-- **Step 2b Headline Theorem 3 (Completeness on Generalized Propositions)**:
No convertible pair of `tmBindClosed` generalized propositions (including outer `typeAll`) is ever
refused by `conv.lazy`. -/
theorem convLazy_complete_genProp {env : TermEnv}
    (henv : WellTypedEnv env) (hacyc : RankedAcyclic env.tt)
    {ts : TpList} {a b : Tm}
    (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
    (hga : TmGenProp env ts a) (hgb : TmGenProp env ts b)
    {x : Tm} (hna : TmNormTT env.tt a x) (hnb : TmNormTT env.tt b x) :
    ConvLazy env.tt a b .t := by
  obtain ⟨r, hr⟩ := convLazy_total_genProp henv hacyc hpa hpb hga hgb
  cases r with
  | t => exact hr
  | f =>
    cases hna with
    | mk hda hnfa =>
      cases hnb with
      | mk hdb hnfb =>
        have h1 := (tmNf_props hnfa (tmDeltaTT_bindClosed henv.closedProtDefs hda hpa)).2.2.2
        have h2 := (tmNf_props hnfb (tmDeltaTT_bindClosed henv.closedProtDefs hdb hpb)).2.2.2
        have hec : EConv (erase _) (erase _) :=
          .trans (eConv_of_star h1) (.symm (eConv_of_star h2))
        exact False.elim (convLazy_false_not_econv henv hr rfl hpa hpb (.genProp hga hgb) hda hdb hec)

/-- **Step 2b Headline Theorem 4 (Exact Equivalence on Generalized Propositions)**:
On `tmBindClosed` generalized propositions in a plain context, `conv.lazy` accepts `(a, b)` if and
only if they have the same `β η δ` normal form under `tm.norm.tt`. -/
theorem convLazy_iff_normEq_genProp {env : TermEnv}
    (henv : WellTypedEnv env) (hacyc : RankedAcyclic env.tt)
    {ts : TpList} (hctx : PlainCtx ts) {a b : Tm}
    (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
    (hga : TmGenProp env ts a) (hgb : TmGenProp env ts b) :
    ConvLazy env.tt a b .t ↔ ∃ x, TmNormTT env.tt a x ∧ TmNormTT env.tt b x := by
  constructor
  · intro hconv
    have hnorm := normalizingGenEnv_of_wellTyped henv hacyc
    obtain ⟨xa, hna⟩ := hnorm.norm_genProp ts a hpa hga
    obtain ⟨xb, hnb⟩ := hnorm.norm_genProp ts b hpb hgb
    have hxy := convLazy_refines_convNormalForms_genProp henv hctx hpa hpb hga hgb hconv hna hnb
    subst hxy
    exact ⟨xa, hna, hnb⟩
  · rintro ⟨x, hna, hnb⟩
    exact convLazy_complete_genProp henv hacyc hpa hpb hga hgb hna hnb

/-- Convenience corollary for `TmInferEnv` + `tmProt` (matching `convLazy_refines_convNormalForms`). -/
theorem convLazy_complete {env : TermEnv}
    (henv : WellTypedEnv env) (hacyc : RankedAcyclic env.tt)
    {d : UNat} {ts : TpList} {a b : Tm} {ty : Tp}
    (hpa : tmProt a = true) (hpb : tmProt b = true)
    (hia : TmInferEnv env d ts a ty) (hib : TmInferEnv env d ts b ty)
    {x : Tm} (hna : TmNormTT env.tt a x) (hnb : TmNormTT env.tt b x) :
    ConvLazy env.tt a b .t :=
  convLazy_complete_plain henv hacyc (tmBindClosed_of_prot hpa) (tmBindClosed_of_prot hpb)
    (tmPlainInfer_of_inferEnv hia) (tmPlainInfer_of_inferEnv hib) hna hnb

/-- Convenience corollary for `TmIsPropEnv` + `tmProt` (matching `convLazy_refines_convNormalForms_prop`). -/
theorem convLazy_complete_prop {env : TermEnv}
    (henv : WellTypedEnv env) (hacyc : RankedAcyclic env.tt)
    {d : UNat} {ts : TpList} {a b : Tm}
    (hpa : tmProt a = true) (hpb : tmProt b = true)
    (hia : TmIsPropEnv env d ts a) (hib : TmIsPropEnv env d ts b)
    {x : Tm} (hna : TmNormTT env.tt a x) (hnb : TmNormTT env.tt b x) :
    ConvLazy env.tt a b .t :=
  convLazy_complete_genProp henv hacyc (tmBindClosed_of_prot hpa) (tmBindClosed_of_prot hpb)
    (tmGenProp_of_isPropEnv hia) (tmGenProp_of_isPropEnv hib) hna hnb

/-! ### Positive and Negative Examples -/

section Examples

private def emptyEnv : TermEnv := ⟨.nil, .nil⟩

private theorem emptyEnv_wellTyped : WellTypedEnv emptyEnv where
  prims_closed _ _ h := by cases h
  params_closed _ _ h := by cases h
  defs_ok _ _ _ h := by cases h

private theorem emptyEnv_rankedAcyclic : RankedAcyclic emptyEnv.tt :=
  fun _ _ _ _ h => by cases h

/-- Positive example 1: `conv.lazy` accepts β-convertible well-typed terms
`(λx : prop. x) p` and `p` via `convLazy_complete_plain`. -/
example : ConvLazy emptyEnv.tt (.app (.lam .prop (.db .z)) (.db .z)) (.db .z) .t := by
  let ts : TpList := .cons .prop .nil
  have hia : TmPlainInfer emptyEnv ts (.app (.lam .prop (.db .z)) (.db .z)) .prop :=
    .app (.lam rfl (.db rfl)) (.db rfl)
  have hib : TmPlainInfer emptyEnv ts (.db .z) .prop := .db rfl
  have hna : TmNormTT emptyEnv.tt (.app (.lam .prop (.db .z)) (.db .z)) (.db .z) :=
    .mk (.app (.lam .db) .db) (.app (.lam .db .db) .db (.beta (tmInst_iff.mpr rfl) .db))
  have hnb : TmNormTT emptyEnv.tt (.db .z) (.db .z) := .mk .db .db
  exact convLazy_complete_plain emptyEnv_wellTyped emptyEnv_rankedAcyclic rfl rfl hia hib hna hnb

/-- Positive example 2: `conv.lazy` accepts η-convertible well-typed terms
`λx : prop. f x` and `f` (for `f : prop → prop`) via `convLazy_complete_plain`. -/
example : ConvLazy emptyEnv.tt (.lam .prop (.app (.db (.s .z)) (.db .z))) (.db .z) .t := by
  let ts : TpList := .cons (.arr .prop .prop) .nil
  have hia : TmPlainInfer emptyEnv ts (.lam .prop (.app (.db (.s .z)) (.db .z))) (.arr .prop .prop) :=
    .lam rfl (.app (.db rfl) (.db rfl))
  have hib : TmPlainInfer emptyEnv ts (.db .z) (.arr .prop .prop) := .db rfl
  have hna : TmNormTT emptyEnv.tt (.lam .prop (.app (.db (.s .z)) (.db .z))) (.db .z) :=
    .mk (.lam (.app .db .db))
      (.lam (.app .db .db .db) (.app (.eta (tmFree_iff.mpr rfl)
        (by
          have ⟨r, hr⟩ := tmDown_exists_of_free_false (.db (.s .z)) .z rfl
          have hsh := tmDown_sound hr
          have hreq : r = .db .z := by
            cases r with
            | db i =>
              cases i with
              | z => rfl
              | s k =>
                have hnat := congrArg UNat.toNat (by simpa [tmShift] using hsh)
                simp [UNat.toNat_ofNat] at hnat
            | _ => cases hsh
          exact hreq ▸ hr))))
  have hnb : TmNormTT emptyEnv.tt (.db .z) (.db .z) := .mk .db .db
  exact convLazy_complete_plain emptyEnv_wellTyped emptyEnv_rankedAcyclic rfl rfl hia hib hna hnb

/-- Negative example: `conv.lazy` refuses two distinct bound variables `db 0` and `db 1`
(neither `ConvLazy ... .t` holds, and `conv.lazy` returns `.f`). -/
example : ¬ ConvLazy emptyEnv.tt (.db .z) (.db (.s .z)) .t := by
  intro hconv
  let ts : TpList := .cons .prop (.cons .prop .nil)
  have hctx : PlainCtx ts := plainCtx_cons rfl (plainCtx_cons rfl plainCtx_nil)
  have hia : TmPlainInfer emptyEnv ts (.db .z) .prop := .db rfl
  have hib : TmPlainInfer emptyEnv ts (.db (.s .z)) .prop := .db rfl
  obtain ⟨x, hna, hnb⟩ :=
    (convLazy_iff_normEq_plain emptyEnv_wellTyped emptyEnv_rankedAcyclic hctx rfl rfl hia hib).mp hconv
  cases hna with
  | mk hda hnfa =>
    cases hda; cases hnfa
    cases hnb with
    | mk hdb hnfb =>
      cases hdb; cases hnfb

end Examples

/-! ### Axiom audit for Step 2b headline theorems -/

#print axioms convLazy_complete_plain
#print axioms convLazy_iff_normEq_plain
#print axioms convLazy_complete_genProp
#print axioms convLazy_iff_normEq_genProp
#print axioms convLazy_complete
#print axioms convLazy_complete_prop

end Mettapedia.Languages.Megalodon.RuleModuleLazyConvComplete
