module

public import Mettapedia.Languages.Lean.Spec.ShapeLogRelCore
public import Mettapedia.Languages.Lean.Spec.NatIffInversion
public import Mettapedia.Languages.Lean.Spec.Versions.Quotient
public import Mettapedia.Languages.Lean.Spec.Versions.HistoryControls

/-!
# Quotient shape algebra, `QuotLE`, and `QuotStructTheory`

Pure-`Spec` algebraic core for active `.v438` quotients (`quotEqn` active under
`Revision.quotSort .v438 u = .max (.succ .zero) u`, inactive `Eq.iota`, parameterized by
`natOn : Bool` for both `natOn = false` and `natOn = true`):

1. **Disjoint-tag quotient encoding inside `NatShapeLattice.WShape`** (zero changes to
   `ShapeS`):
   - `encQuot a := WShape.forallE WShape.nat ((single zero nat) ⊔ (single (succ bot) a))`
   - `encQuotMk x := WShape.lam ((single zero zero) ⊔ (single (succ bot) x))`
   - Typing, monotonicity, `Detects` (never `Prop`), strict sub-`encQuot` / sub-`encQuotMk`
     approximant invariants, `quotLiftBound`, and the `.v438`-vs-`.v436` separator.
2. **Stratified constant predicates `QuotBaseConst`, `QuotExtra`, `QuotConst (natOn : Bool)`
   and `QuotLE (natOn : Bool) := LE_InterpWith (QuotConst natOn)`**:
   - Downward closure (`mono`), `compat_join` (via `TShape.compat_of_isPiAt` at depths 2, 3, 6),
     level congruence, malformed-uvar & non-quotient rejection, all 9 pure-`Spec`
     `UniverseObservation.Graph` laws, realization (`quot_realize`, `quotMk_realize`,
     `quotLift_realize`), application inversion, and `quotEqn_sound`.
3. **`QuotStructTheory (natOn : Bool) (t : Theory)`**:
   - Pure-`Spec` axiom-declaration closure (`QuotStructTheory.declare`), quotient installation
     builders (`of_addQuotient_prop`, `of_addQuotient_largeNat`), and concrete positive
     controls `smallEqQuotTheory := Revision.addQuotient (Revision.signature .empty eqNew)`
     (strictly distinct from `HistoryControls.quot`, with inactive `Eq.iota`),
     `smallEqQuotSoundTheory`, and `largeNatSmallEqQuotTheory`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.QuotShapeAlgebra

open Mettapedia.Languages.Lean.Spec.NatWeakHead
open Mettapedia.Languages.Lean.Spec.NatShapeLattice
open LE_InterpWith (InterpTypedWith FitsWith)
open Mettapedia.Languages.Lean.Spec.ShapeLogRelCore
open Mettapedia.Languages.Lean.Spec.InertShapeInversion
open Mettapedia.Languages.Lean.Spec.NatIffInversion
open Revision (Theory Derives Grows)
open Lean4Lean (VLevel)
open _root_.Lean (Name DefinitionSafety)

/-! ## 1. Disjoint-tag quotient encoding (`encQuot`, `encQuotMk`, `quotLiftBound`) -/

theorem zero_not_le_succ_bot {n : Nat} :
    ¬ (WShape.zero (n := n) ≤ WShape.succ WShape.bot) := fun h => by
  cases h

theorem succ_bot_not_le_zero {n : Nat} :
    ¬ (WShape.succ (WShape.bot (n := n)) ≤ WShape.zero) := fun h => by
  cases h

theorem zero_not_compat_succ_bot {n : Nat} :
    ¬ (WShape.zero (n := n)).Compat (WShape.succ WShape.bot) := by
  intro h
  have hj1 : WShape.zero (n := n) ≤ (WShape.zero (n := n)).join (WShape.succ WShape.bot) h :=
    WShape.join_le_l h
  have hj2 : WShape.succ (WShape.bot (n := n)) ≤ (WShape.zero (n := n)).join (WShape.succ WShape.bot) h :=
    WShape.join_le_r h
  rcases (WShape.zero (n := n)).join (WShape.succ WShape.bot) h with ⟨s, ws⟩
  cases s with
  | zero => exact succ_bot_not_le_zero (n := n) hj2
  | succ _ => exact zero_not_le_succ_bot (n := n) hj1
  | bot | sort _ | nat | forallE _ _ | lam _ => cases hj1

theorem single_zero_compat_succ_bot {n : Nat} (y₁ y₂ : WShape (n + 1)) :
    (WShapeFun.single (WShape.zero (n := n)) y₁).Compat
      (WShapeFun.single (WShape.succ WShape.bot) y₂) := by
  refine WShapeFun.compat_single_iff.2 fun a b hab hax => ?_
  have hnz : ¬ ((WShape.zero (n := n)).1 ≤ Shape.bot) := fun h => by cases h
  change (a.1, b.1) ∈ ShapeFun.single (WShape.zero (n := n)).1 y₁.1 at hab
  unfold ShapeFun.single at hab
  simp only [hnz, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
  rcases hab with ⟨_, hb⟩ | ⟨ha, _⟩
  · have hb' : b = WShape.bot := Subtype.ext hb
    subst hb'
    exact y₂.compat_refl.mono WShape.bot_le (WShape.le_refl _)
  · have ha' : a = WShape.zero := Subtype.ext ha
    subst ha'
    exact (zero_not_compat_succ_bot hax).elim

/-- Function graph for `encQuot a`: maps `zero ↦ nat` and `succ bot ↦ a.lift (n + 1)`. -/
def encQuotFun {n : Nat} (a : WShape n) : WShapeFun (n + 1) :=
  (WShapeFun.single WShape.zero WShape.nat).join
    (WShapeFun.single (WShape.succ WShape.bot) (a.lift (n + 1) (Nat.le_succ n)))
    (single_zero_compat_succ_bot _ _)

/-- Finite-shape encoding of `Quot.{u} α r` at rank `n + 2` for `a : WShape n`. -/
def encQuot {n : Nat} (a : WShape n) : WShape (n + 2) :=
  WShape.forallE WShape.nat (encQuotFun a)

/-- `TShape`-level encoding of `Quot.{u} α r`. -/
def encQuotT (a : TShape) : TShape :=
  (encQuot a.2).T

/-- Function graph for `encQuotMk x`: maps `zero ↦ zero` and `succ bot ↦ x.lift (n + 1)`. -/
def encQuotMkFun {n : Nat} (x : WShape n) : WShapeFun (n + 1) :=
  (WShapeFun.single WShape.zero WShape.zero).join
    (WShapeFun.single (WShape.succ WShape.bot) (x.lift (n + 1) (Nat.le_succ n)))
    (single_zero_compat_succ_bot _ _)

private theorem WShape.eq_nat_of_ge {n : Nat} {x : WShape n} (h : WShape.nat ≤ x) :
    x = WShape.nat := by
  rcases x with ⟨s, ws⟩
  cases n with
  | zero => cases s <;> first | rfl | cases h
  | succ _ => cases s <;> first | rfl | cases h

private theorem WShape.eq_zero_of_ge {n : Nat} {x : WShape (n + 1)} (h : WShape.zero ≤ x) :
    x = WShape.zero := by
  rcases x with ⟨s, ws⟩
  cases s <;> first | rfl | cases h

theorem encQuotFun_app_zero {n : Nat} (a : WShape n) :
    (encQuotFun a).app WShape.zero = WShape.nat := by
  apply WShape.eq_nat_of_ge
  have h1 := WShapeFun.app_mono_l (WShapeFun.join_le_l
    (single_zero_compat_succ_bot (n := n) WShape.nat (a.lift (n + 1) (Nat.le_succ n)))) WShape.zero
  rwa [WShapeFun.app_single_ge (WShape.le_refl _)] at h1

theorem le_encQuotFun_app_succ {n : Nat} (a k : WShape n) :
    a.lift (n + 1) (Nat.le_succ n) ≤ (encQuotFun a).app (WShape.succ k) := by
  have h1 := WShapeFun.app_mono_l (WShapeFun.join_le_r
    (single_zero_compat_succ_bot (n := n) WShape.nat (a.lift (n + 1) (Nat.le_succ n)))) (WShape.succ k)
  have hge : WShape.succ (WShape.bot (n := n)) ≤ WShape.succ k := WShape.bot_le
  rwa [WShapeFun.app_single_ge hge] at h1

theorem encQuotFun_app_succ_le {n : Nat} (a k : WShape n) :
    (encQuotFun a).app (WShape.succ k) ≤ a.lift (n + 1) (Nat.le_succ n) := by
  have hnz : ¬ (WShape.zero (n := n) ≤ WShape.succ k) := fun h => by cases h
  have hge : WShape.succ (WShape.bot (n := n)) ≤ WShape.succ k := WShape.bot_le
  refine WShape.le_trans (WShapeFun.app_join_le _ (WShape.succ k)) (WShape.join_lub _ ?_ ?_)
  · rw [WShapeFun.app_single_not_ge hnz]; exact WShape.bot_le
  · rw [WShapeFun.app_single_ge hge]; exact WShape.le_refl _

theorem le_encQuotFun_app_succ_bot {n : Nat} (a : WShape n) :
    a.lift (n + 1) (Nat.le_succ n) ≤ (encQuotFun a).app (WShape.succ WShape.bot) :=
  le_encQuotFun_app_succ a WShape.bot

theorem encQuotFun_app_succ_bot_le {n : Nat} (a : WShape n) :
    (encQuotFun a).app (WShape.succ WShape.bot) ≤ a.lift (n + 1) (Nat.le_succ n) :=
  encQuotFun_app_succ_le a WShape.bot

theorem encQuotFun_app_bot {n : Nat} (a : WShape n) :
    (encQuotFun a).app WShape.bot = WShape.bot := by
  have hnz1 : ¬ (WShape.zero (n := n) ≤ WShape.bot) := fun h => by cases h
  have hnz2 : ¬ (WShape.succ (WShape.bot (n := n)) ≤ WShape.bot) := fun h => by cases h
  refine WShape.le_bot.1 (WShape.le_trans (WShapeFun.app_join_le _ WShape.bot) (WShape.join_lub _ ?_ ?_))
  · rw [WShapeFun.app_single_not_ge hnz1]; exact WShape.le_refl _
  · rw [WShapeFun.app_single_not_ge hnz2]; exact WShape.le_refl _

theorem encQuot_quotField_le {n : Nat} (a : WShape n) :
    quotField (encQuotFun a) ≤ a.lift (n + 1) (Nat.le_succ n) :=
  encQuotFun_app_succ_bot_le a

theorem le_encQuot_quotField {n : Nat} (a : WShape n) :
    a.lift (n + 1) (Nat.le_succ n) ≤ quotField (encQuotFun a) :=
  le_encQuotFun_app_succ_bot a

theorem encQuotMkFun_app_zero {n : Nat} (x : WShape n) :
    (encQuotMkFun x).app WShape.zero = WShape.zero := by
  apply WShape.eq_zero_of_ge
  have h1 := WShapeFun.app_mono_l (WShapeFun.join_le_l
    (single_zero_compat_succ_bot (n := n) WShape.zero (x.lift (n + 1) (Nat.le_succ n)))) WShape.zero
  rwa [WShapeFun.app_single_ge (WShape.le_refl _)] at h1

theorem le_encQuotMkFun_app_succ {n : Nat} (x k : WShape n) :
    x.lift (n + 1) (Nat.le_succ n) ≤ (encQuotMkFun x).app (WShape.succ k) := by
  have h1 := WShapeFun.app_mono_l (WShapeFun.join_le_r
    (single_zero_compat_succ_bot (n := n) WShape.zero (x.lift (n + 1) (Nat.le_succ n)))) (WShape.succ k)
  have hge : WShape.succ (WShape.bot (n := n)) ≤ WShape.succ k := WShape.bot_le
  rwa [WShapeFun.app_single_ge hge] at h1

theorem encQuotMkFun_app_succ_le {n : Nat} (x k : WShape n) :
    (encQuotMkFun x).app (WShape.succ k) ≤ x.lift (n + 1) (Nat.le_succ n) := by
  have hnz : ¬ (WShape.zero (n := n) ≤ WShape.succ k) := fun h => by cases h
  have hge : WShape.succ (WShape.bot (n := n)) ≤ WShape.succ k := WShape.bot_le
  refine WShape.le_trans (WShapeFun.app_join_le _ (WShape.succ k)) (WShape.join_lub _ ?_ ?_)
  · rw [WShapeFun.app_single_not_ge hnz]; exact WShape.bot_le
  · rw [WShapeFun.app_single_ge hge]; exact WShape.le_refl _

theorem le_encQuotMkFun_app_succ_bot {n : Nat} (x : WShape n) :
    x.lift (n + 1) (Nat.le_succ n) ≤ (encQuotMkFun x).app (WShape.succ WShape.bot) :=
  le_encQuotMkFun_app_succ x WShape.bot

theorem encQuotMkFun_app_succ_bot_le {n : Nat} (x : WShape n) :
    (encQuotMkFun x).app (WShape.succ WShape.bot) ≤ x.lift (n + 1) (Nat.le_succ n) :=
  encQuotMkFun_app_succ_le x WShape.bot

theorem encQuotMkFun_app_bot {n : Nat} (x : WShape n) :
    (encQuotMkFun x).app WShape.bot = WShape.bot := by
  have hnz1 : ¬ (WShape.zero (n := n) ≤ WShape.bot) := fun h => by cases h
  have hnz2 : ¬ (WShape.succ (WShape.bot (n := n)) ≤ WShape.bot) := fun h => by cases h
  refine WShape.le_bot.1 (WShape.le_trans (WShapeFun.app_join_le _ WShape.bot) (WShape.join_lub _ ?_ ?_))
  · rw [WShapeFun.app_single_not_ge hnz1]; exact WShape.le_refl _
  · rw [WShapeFun.app_single_not_ge hnz2]; exact WShape.le_refl _

theorem encQuotMk_quotField_le {n : Nat} (x : WShape n) :
    quotField (encQuotMkFun x) ≤ x.lift (n + 1) (Nat.le_succ n) :=
  encQuotMkFun_app_succ_bot_le x

theorem le_encQuotMk_quotField {n : Nat} (x : WShape n) :
    x.lift (n + 1) (Nat.le_succ n) ≤ quotField (encQuotMkFun x) :=
  le_encQuotMkFun_app_succ_bot x

theorem encQuotMkFun_nonZero {n : Nat} (x : WShape n) :
    ShapeFun.NonZero (encQuotMkFun x).1 := by
  obtain ⟨x0, y0, hm0, _, heq0, _⟩ := (encQuotMkFun x).2.app_spec (WShape.zero (n := n)).2
  have hy0 : y0 = (WShape.zero (n := n)).1 := heq0.symm.trans (congrArg Subtype.val (encQuotMkFun_app_zero x))
  refine ⟨(x0, y0), hm0, ?_⟩
  rw [hy0]; intro h; cases h

/-- Finite-shape encoding of `Quot.mk.{u} α r a` at rank `n + 2` for `x : WShape n`. -/
def encQuotMk {n : Nat} (x : WShape n) : WShape (n + 2) :=
  WShape.lam (encQuotMkFun x) (encQuotMkFun_nonZero x)

/-- `TShape`-level encoding of `Quot.mk.{u} α r a`. -/
def encQuotMkT (x : TShape) : TShape :=
  (encQuotMk x.2).T

theorem encQuotMk_bot_gt_bot {n : Nat} :
    ¬ (encQuotMk (WShape.bot (n := n)) ≤ WShape.bot) := fun h => by cases h

private theorem encQuotFun_hasDom {n : Nat} (a : WShape n) :
    WShape.HasDom (encQuotFun a) WShape.nat :=
  WShape.HasDom.mono_r (WShape.join_lub _ (WShape.le_refl _) (WShape.le_refl _)) WShape.HasType.nat_type
    (WShape.HasDom.join _ (WShape.compat_refl _)
      (WShape.HasDom.single WShape.HasType.zero_nat)
      (WShape.HasDom.single (WShape.HasType.succ_nat.2 (WShape.HasType.bot_iff.2 WShape.HasType.nat_type))))

private theorem encQuotMkFun_hasDom {n : Nat} (x : WShape n) :
    WShape.HasDom (encQuotMkFun x) WShape.nat :=
  WShape.HasDom.mono_r (WShape.join_lub _ (WShape.le_refl _) (WShape.le_refl _)) WShape.HasType.nat_type
    (WShape.HasDom.join _ (WShape.compat_refl _)
      (WShape.HasDom.single WShape.HasType.zero_nat)
      (WShape.HasDom.single (WShape.HasType.succ_nat.2 (WShape.HasType.bot_iff.2 WShape.HasType.nat_type))))

private theorem wshape_hasType_mono_equiv {n : Nat} {m₁ m₂ a : WShape n}
    (h1 : m₁ ≤ m₂) (h2 : m₂ ≤ m₁) (ht : m₁.HasType a) : m₂.HasType a :=
  Shape.HasType.mono_equiv m₁.2 m₂.2 a.2 h1 h2 ht

/-- Law 1a: `encQuot a : Type` iff `a : Type`. -/
theorem encQuot_hasType_type_iff {n : Nat} {a : WShape n} :
    (encQuot a).HasType WShape.type ↔ a.HasType WShape.type := by
  constructor
  · intro h
    have hp := Shape.HasType.forallE_sort_iff.1 h
    have h1 := WShape.HasTypePi.app hp (WShape.succ WShape.bot)
    have h2 : (a.lift (n + 1) (Nat.le_succ n)).HasType WShape.type :=
      wshape_hasType_mono_equiv (encQuotFun_app_succ_bot_le a) (le_encQuotFun_app_succ_bot a) h1
    rw [WShape.type, ← WShape.lift_sort (n := n) (m := n + 1) (Nat.le_succ n)] at h2
    exact (WShape.HasType.lift_iff (Nat.le_succ n)).1 h2
  · intro ha
    refine Shape.HasType.forallE_sort_iff.2 ?_
    refine WShape.HasTypePi.of_forall (encQuotFun_hasDom a) fun z hz => ?_
    rcases WShape.HasType.nat_cases hz with rfl | rfl | ⟨k, rfl, _⟩
    · rw [encQuotFun_app_bot]; exact WShape.HasType.bot_sort
    · rw [encQuotFun_app_zero]; exact WShape.HasType.nat_type
    · have ha1 : (a.lift (n + 1) (Nat.le_succ n)).HasType WShape.type := by
        rw [WShape.type, ← WShape.lift_sort (n := n) (m := n + 1) (Nat.le_succ n)]
        exact (WShape.HasType.lift_iff (Nat.le_succ n)).2 ha
      exact wshape_hasType_mono_equiv (le_encQuotFun_app_succ a k) (encQuotFun_app_succ_le a k) ha1

/-- Law 1b: `encQuot a` is never in `Prop` (even for `a = bot` or `a = sort false`). -/
theorem encQuot_not_prop {n : Nat} (a : WShape n) :
    ¬ (encQuot a).HasType (WShape.sort false) := by
  intro h
  have hp := Shape.HasType.forallE_sort_iff.1 h
  have h1 := WShape.HasTypePi.app hp WShape.zero
  rw [encQuotFun_app_zero] at h1
  cases h1

/-- Pure-`Spec` `UniverseObservation.Detects` witness for `encQuot a`. -/
theorem encQuot_detects {n : Nat} {a : WShape n} (ha : a.HasType WShape.type) :
    (encQuot a).HasType WShape.type ∧ ¬ (encQuot a).HasType (WShape.sort false) :=
  ⟨encQuot_hasType_type_iff.2 ha, encQuot_not_prop a⟩

/-- Law 2: exact element typing for `encQuotMk x` in `encQuot a`. -/
theorem encQuotMk_hasType_encQuot_iff {n : Nat} {x a : WShape n} :
    (encQuotMk x).HasType (encQuot a) ↔ a.HasType WShape.type ∧ x.HasType a := by
  constructor
  · intro h
    have ha : a.HasType WShape.type := encQuot_hasType_type_iff.1 h.isType
    have ha1 : (a.lift (n + 1) (Nat.le_succ n)).HasType WShape.type := by
      rw [WShape.type, ← WShape.lift_sort (n := n) (m := n + 1) (Nat.le_succ n)]
      exact (WShape.HasType.lift_iff (Nat.le_succ n)).2 ha
    have hl := Shape.HasType.lam_forallE_iff.1 h
    have h1 := WShape.HasTypeLam.app hl (WShape.succ WShape.bot)
    have h2 : (x.lift (n + 1) (Nat.le_succ n)).HasType ((encQuotFun a).app (WShape.succ WShape.bot)) :=
      wshape_hasType_mono_equiv (encQuotMkFun_app_succ_bot_le x) (le_encQuotMkFun_app_succ_bot x) h1
    have h3 : (x.lift (n + 1) (Nat.le_succ n)).HasType (a.lift (n + 1) (Nat.le_succ n)) :=
      WShape.HasType.mono_r (encQuotFun_app_succ_bot_le a) ha1 h2
    exact ⟨ha, (WShape.HasType.lift_iff (Nat.le_succ n)).1 h3⟩
  · rintro ⟨ha, hx⟩
    refine Shape.HasType.lam_forallE_iff.2 ?_
    refine WShape.HasTypeLam.of_forall (encQuotMkFun_hasDom x) (encQuotFun_hasDom a) fun z hz => ?_
    rcases WShape.HasType.nat_cases hz with rfl | rfl | ⟨k, rfl, _⟩
    · rw [encQuotMkFun_app_bot, encQuotFun_app_bot]
      exact WShape.HasType.bot_iff.2 WShape.HasType.bot_sort
    · rw [encQuotMkFun_app_zero, encQuotFun_app_zero]
      exact WShape.HasType.zero_nat
    · have ha_k : ((encQuotFun a).app (WShape.succ k)).HasType WShape.type :=
        WShape.HasTypePi.app (Shape.HasType.forallE_sort_iff.1 (encQuot_hasType_type_iff.2 ha)) (WShape.succ k)
      have hx1 : (x.lift (n + 1) (Nat.le_succ n)).HasType (a.lift (n + 1) (Nat.le_succ n)) :=
        (WShape.HasType.lift_iff (Nat.le_succ n)).2 hx
      have hx2 : (x.lift (n + 1) (Nat.le_succ n)).HasType ((encQuotFun a).app (WShape.succ k)) :=
        WShape.HasType.mono_r (le_encQuotFun_app_succ a k) ha_k hx1
      exact wshape_hasType_mono_equiv (le_encQuotMkFun_app_succ x k) (encQuotMkFun_app_succ_le x k) hx2

theorem encQuotFun_mono {n : Nat} {a b : WShape n} (hle : a ≤ b) :
    encQuotFun a ≤ encQuotFun b := by
  refine WShapeFun.join_lub _
    (WShapeFun.join_le_l _)
    (WShapeFun.le_trans ?_ (WShapeFun.join_le_r _))
  refine WShapeFun.single_le_iff.2 ?_
  rw [WShapeFun.app_single_ge (WShape.le_refl _)]
  exact (WShape.lift_le_lift (Nat.le_succ n)).2 hle

theorem encQuot_mono {n : Nat} {a b : WShape n} (hle : a ≤ b) :
    encQuot a ≤ encQuot b :=
  Bool.and_eq_true_iff.2 ⟨WShape.le_refl _, encQuotFun_mono hle⟩

private theorem wshapeFun_lift_join_le {n m : Nat} {f g : WShapeFun n} {h : WShapeFun m}
    (hc : f.Compat g) (hle : n ≤ m) (h1 : f.lift m hle ≤ h) (h2 : g.lift m hle ≤ h) :
    (f.join g hc).lift m hle ≤ h := by
  refine ShapeFun.LE.iff.2 fun a b hm => ?_
  obtain ⟨⟨a0, b0⟩, hm0, hpair⟩ := List.mem_map.1 hm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  obtain ⟨p, hp, q, hq, hcpq, heq⟩ := ShapeFun.mem_join.1 hm0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  let k := p.1.join q.1
  have hwk : k.WF := (f.2.2 p hp).1.join_wf (g.2.2 q hq).1 hcpq
  obtain ⟨a1, b1, hma1, ha1k, heq1, _⟩ := f.2.app_spec hwk
  obtain ⟨a2, b2, hma2, ha2k, heq2, _⟩ := g.2.app_spec hwk
  obtain ⟨x1, y1, hm1, hx1, hy1⟩ :=
    ShapeFun.LE.iff.1 h1 (a1.lift m) (b1.lift m) (List.mem_map.2 ⟨(a1, b1), hma1, rfl⟩)
  obtain ⟨x2, y2, hm2, hx2, hy2⟩ :=
    ShapeFun.LE.iff.1 h2 (a2.lift m) (b2.lift m) (List.mem_map.2 ⟨(a2, b2), hma2, rfl⟩)
  have hwkL : (k.lift m).WF := (WShape.lift m ⟨k, hwk⟩ hle).2
  have hx1k : x1 ≤ k.lift m := Shape.le_trans hx1 ((Shape.lift_le_lift hle).2 ha1k)
  have hx2k : x2 ≤ k.lift m := Shape.le_trans hx2 ((Shape.lift_le_lift hle).2 ha2k)
  have hcx : x1.Compat x2 := hwkL.compat_refl.mono hx1k hx2k
  obtain ⟨r0, hr0, hr0_ge, hr0_le⟩ := (h.2.1.2 (x1, y1) hm1 (x2, y2) hm2).1 hcx
  have hwx1 := (h.2.2 (x1, y1) hm1).1
  have hwx2 := (h.2.2 (x2, y2) hm2).1
  have hwb1L : (b1.lift m).WF := (WShape.lift m ⟨b1, (f.2.2 (a1, b1) hma1).2⟩ hle).2
  have hwb2L : (b2.lift m).WF := (WShape.lift m ⟨b2, (g.2.2 (a2, b2) hma2).2⟩ hle).2
  have hwr0 := (h.2.2 r0 hr0).2
  have hxr : r0.1 ≤ k.lift m :=
    Shape.le_trans hr0_le (hwx1.join_lub hwx2 hwkL hcx hx1k hx2k)
  have hy1r : y1 ≤ r0.2 := (h.2.1.2 (x1, y1) hm1 r0 hr0).2 (Shape.le_trans (hwx1.join_le_l hwx2 hcx) hr0_ge)
  have hy2r : y2 ≤ r0.2 := (h.2.1.2 (x2, y2) hm2 r0 hr0).2 (Shape.le_trans (hwx1.join_le_r hwx2 hcx) hr0_ge)
  have hca : a1.Compat a2 := hwk.compat_refl.mono ha1k ha2k
  have hcbL : (b1.lift m).Compat (b2.lift m) :=
    (Shape.Compat.lift hle).2 (ShapeFun.Compat.iff.1 hc a1 b1 hma1 a2 b2 hma2 hca)
  have hyr : ((f.1.app k).join (g.1.app k)).lift m ≤ r0.2 := by
    rw [heq1, heq2, Shape.lift_join hle]
    exact hwb1L.join_lub hwb2L hwr0 hcbL (Shape.le_trans hy1 hy1r) (Shape.le_trans hy2 hy2r)
  exact ⟨r0.1, r0.2, hr0, hxr, hyr⟩

theorem encQuotFun_lift_le {n m : Nat} (a : WShape n) (hle : n ≤ m) :
    (encQuotFun a).lift (m + 1) (Nat.succ_le_succ hle) ≤ encQuotFun (a.lift m hle) := by
  refine wshapeFun_lift_join_le _ (Nat.succ_le_succ hle) ?_ ?_
  · rw [WShapeFun.lift_single, WShape.lift_zero, WShape.lift_nat]
    exact WShapeFun.join_le_l _
  · rw [WShapeFun.lift_single, WShape.lift_succ hle, WShape.lift_bot hle, WShape.lift_lift,
      ← WShape.lift_lift hle (Nat.le_succ m)]
    exact WShapeFun.join_le_r _

theorem le_encQuotFun_lift {n m : Nat} (a : WShape n) (hle : n ≤ m) :
    encQuotFun (a.lift m hle) ≤ (encQuotFun a).lift (m + 1) (Nat.succ_le_succ hle) := by
  refine WShapeFun.join_lub _ ?_ ?_
  · have h := (WShapeFun.lift_le_lift (Nat.succ_le_succ hle)).2 (WShapeFun.join_le_l
      (single_zero_compat_succ_bot (n := n) WShape.nat (a.lift (n + 1) (Nat.le_succ n))))
    rwa [WShapeFun.lift_single, WShape.lift_zero, WShape.lift_nat] at h
  · have h := (WShapeFun.lift_le_lift (Nat.succ_le_succ hle)).2 (WShapeFun.join_le_r
      (single_zero_compat_succ_bot (n := n) WShape.nat (a.lift (n + 1) (Nat.le_succ n))))
    rwa [WShapeFun.lift_single, WShape.lift_succ hle, WShape.lift_bot hle, WShape.lift_lift,
      ← WShape.lift_lift hle (Nat.le_succ m)] at h

theorem encQuot_lift_le {n m : Nat} (a : WShape n) (hle : n ≤ m) :
    (encQuot a).lift (m + 2) (Nat.succ_le_succ (Nat.succ_le_succ hle)) ≤ encQuot (a.lift m hle) := by
  dsimp only [encQuot]
  rw [WShape.lift_forallE (Nat.succ_le_succ hle), WShape.lift_nat]
  exact Bool.and_eq_true_iff.2 ⟨WShape.le_refl _, encQuotFun_lift_le a hle⟩

theorem le_encQuot_lift {n m : Nat} (a : WShape n) (hle : n ≤ m) :
    encQuot (a.lift m hle) ≤ (encQuot a).lift (m + 2) (Nat.succ_le_succ (Nat.succ_le_succ hle)) := by
  dsimp only [encQuot]
  rw [WShape.lift_forallE (Nat.succ_le_succ hle), WShape.lift_nat]
  exact Bool.and_eq_true_iff.2 ⟨WShape.le_refl _, le_encQuotFun_lift a hle⟩

theorem encQuotT_mono {a b : TShape} (hle : a ≤ b) : encQuotT a ≤ encQuotT b := by
  let K := max a.1 b.1
  have ha : a.1 ≤ K := Nat.le_max_left _ _
  have hb : b.1 ≤ K := Nat.le_max_right _ _
  have hK : a.2.lift K ha ≤ b.2.lift K hb := (TShape.LE.def ha hb).1 hle
  refine (TShape.LE.def (Nat.succ_le_succ (Nat.succ_le_succ ha))
    (Nat.succ_le_succ (Nat.succ_le_succ hb))).2 ?_
  dsimp only [encQuotT, WShape.T]
  exact WShape.le_trans (encQuot_lift_le a.2 ha)
    (WShape.le_trans (encQuot_mono hK) (le_encQuot_lift b.2 hb))

theorem encQuotT_compat {a b : TShape} (hc : a.Compat b) : (encQuotT a).Compat (encQuotT b) :=
  (TShape.compat_refl (encQuotT (TShape.join a b hc))).mono
    (encQuotT_mono (TShape.join_le_l hc)) (encQuotT_mono (TShape.join_le_r hc))

theorem encQuotT_hasType_type_iff {a : TShape} :
    (encQuotT a).HasType TShape.type ↔ a.HasType TShape.type := by
  constructor
  · intro h
    have h1 := (TShape.HasType.def (Nat.le_refl (a.1 + 2)) (Nat.zero_le (a.1 + 2))).1 h
    dsimp only [encQuotT, WShape.T, TShape.type, TShape.sort] at h1
    rw [WShape.lift_self, WShape.lift_sort] at h1
    have h2 : a.2.HasType WShape.type := encQuot_hasType_type_iff.1 h1
    exact (TShape.HasType.def (Nat.le_refl a.1) (Nat.zero_le a.1)).2 (by
      dsimp only [TShape.type, TShape.sort]; rw [WShape.lift_self, WShape.lift_sort]; exact h2)
  · intro h
    have h1 := (TShape.HasType.def (Nat.le_refl a.1) (Nat.zero_le a.1)).1 h
    dsimp only [TShape.type, TShape.sort] at h1
    rw [WShape.lift_self, WShape.lift_sort] at h1
    have h2 := encQuot_hasType_type_iff.2 h1
    exact (TShape.HasType.def (Nat.le_refl (a.1 + 2)) (Nat.zero_le (a.1 + 2))).2 (by
      dsimp only [encQuotT, WShape.T, TShape.type, TShape.sort]
      rw [WShape.lift_self, WShape.lift_sort]; exact h2)

theorem encQuotT_not_prop (a : TShape) : ¬ (encQuotT a).HasType (TShape.sort false) := by
  intro h
  have h1 := (TShape.HasType.def (Nat.le_refl (a.1 + 2)) (Nat.zero_le (a.1 + 2))).1 h
  dsimp only [encQuotT, WShape.T, TShape.sort] at h1
  rw [WShape.lift_self, WShape.lift_sort] at h1
  exact encQuot_not_prop a.2 h1

theorem encQuotMkFun_mono {n : Nat} {x y : WShape n} (hle : x ≤ y) :
    encQuotMkFun x ≤ encQuotMkFun y := by
  refine WShapeFun.join_lub _
    (WShapeFun.join_le_l _)
    (WShapeFun.le_trans ?_ (WShapeFun.join_le_r _))
  refine WShapeFun.single_le_iff.2 ?_
  rw [WShapeFun.app_single_ge (WShape.le_refl _)]
  exact (WShape.lift_le_lift (Nat.le_succ n)).2 hle

theorem encQuotMk_mono {n : Nat} {x y : WShape n} (hle : x ≤ y) :
    encQuotMk x ≤ encQuotMk y :=
  encQuotMkFun_mono hle

theorem encQuotMkFun_lift_le {n m : Nat} (x : WShape n) (hle : n ≤ m) :
    (encQuotMkFun x).lift (m + 1) (Nat.succ_le_succ hle) ≤ encQuotMkFun (x.lift m hle) := by
  refine wshapeFun_lift_join_le _ (Nat.succ_le_succ hle) ?_ ?_
  · rw [WShapeFun.lift_single, WShape.lift_zero]
    exact WShapeFun.join_le_l _
  · rw [WShapeFun.lift_single, WShape.lift_succ hle, WShape.lift_bot hle, WShape.lift_lift,
      ← WShape.lift_lift hle (Nat.le_succ m)]
    exact WShapeFun.join_le_r _

theorem le_encQuotMkFun_lift {n m : Nat} (x : WShape n) (hle : n ≤ m) :
    encQuotMkFun (x.lift m hle) ≤ (encQuotMkFun x).lift (m + 1) (Nat.succ_le_succ hle) := by
  refine WShapeFun.join_lub _ ?_ ?_
  · have h := (WShapeFun.lift_le_lift (Nat.succ_le_succ hle)).2 (WShapeFun.join_le_l
      (single_zero_compat_succ_bot (n := n) WShape.zero (x.lift (n + 1) (Nat.le_succ n))))
    rwa [WShapeFun.lift_single, WShape.lift_zero] at h
  · have h := (WShapeFun.lift_le_lift (Nat.succ_le_succ hle)).2 (WShapeFun.join_le_r
      (single_zero_compat_succ_bot (n := n) WShape.zero (x.lift (n + 1) (Nat.le_succ n))))
    rwa [WShapeFun.lift_single, WShape.lift_succ hle, WShape.lift_bot hle, WShape.lift_lift,
      ← WShape.lift_lift hle (Nat.le_succ m)] at h

theorem encQuotMk_lift_le {n m : Nat} (x : WShape n) (hle : n ≤ m) :
    (encQuotMk x).lift (m + 2) (Nat.succ_le_succ (Nat.succ_le_succ hle)) ≤ encQuotMk (x.lift m hle) :=
  encQuotMkFun_lift_le x hle

theorem le_encQuotMk_lift {n m : Nat} (x : WShape n) (hle : n ≤ m) :
    encQuotMk (x.lift m hle) ≤ (encQuotMk x).lift (m + 2) (Nat.succ_le_succ (Nat.succ_le_succ hle)) :=
  le_encQuotMkFun_lift x hle

theorem encQuotMkT_mono {x y : TShape} (hle : x ≤ y) : encQuotMkT x ≤ encQuotMkT y := by
  let K := max x.1 y.1
  have hx : x.1 ≤ K := Nat.le_max_left _ _
  have hy : y.1 ≤ K := Nat.le_max_right _ _
  have hK : x.2.lift K hx ≤ y.2.lift K hy := (TShape.LE.def hx hy).1 hle
  refine (TShape.LE.def (Nat.succ_le_succ (Nat.succ_le_succ hx))
    (Nat.succ_le_succ (Nat.succ_le_succ hy))).2 ?_
  dsimp only [encQuotMkT, WShape.T]
  exact WShape.le_trans (encQuotMk_lift_le x.2 hx)
    (WShape.le_trans (encQuotMk_mono hK) (le_encQuotMk_lift y.2 hy))

theorem encQuotMkT_hasType_encQuotT_iff {x a : TShape} :
    (encQuotMkT x).HasType (encQuotT a) ↔ a.HasType TShape.type ∧ x.HasType a := by
  let K := max x.1 a.1
  have hx : x.1 ≤ K := Nat.le_max_left _ _
  have ha : a.1 ≤ K := Nat.le_max_right _ _
  have hK2x : x.1 + 2 ≤ K + 2 := Nat.succ_le_succ (Nat.succ_le_succ hx)
  have hK2a : a.1 + 2 ≤ K + 2 := Nat.succ_le_succ (Nat.succ_le_succ ha)
  rw [TShape.HasType.def hK2x hK2a]
  dsimp only [encQuotMkT, encQuotT, WShape.T]
  constructor
  · intro h
    have hq_ty : (encQuot (a.2.lift K ha)).HasType WShape.type :=
      wshape_hasType_mono_equiv (encQuot_lift_le a.2 ha) (le_encQuot_lift a.2 ha) h.isType
    have h1 := wshape_hasType_mono_equiv (encQuotMk_lift_le x.2 hx) (le_encQuotMk_lift x.2 hx) h
    have h2 := WShape.HasType.mono_r (encQuot_lift_le a.2 ha) hq_ty h1
    obtain ⟨haT, hxa⟩ := encQuotMk_hasType_encQuot_iff.1 h2
    refine ⟨(TShape.HasType.def ha (Nat.zero_le K)).2 (by
      dsimp only [TShape.type, TShape.sort]; rwa [WShape.lift_sort]),
      (TShape.HasType.def hx ha).2 hxa⟩
  · rintro ⟨haT, hxa⟩
    have ha1 := (TShape.HasType.def ha (Nat.zero_le K)).1 haT
    dsimp only [TShape.type, TShape.sort] at ha1; rw [WShape.lift_sort] at ha1
    have h1 := encQuotMk_hasType_encQuot_iff.2 ⟨ha1, (TShape.HasType.def hx ha).1 hxa⟩
    have hq_ty : ((encQuot a.2).lift (K + 2) hK2a).HasType WShape.type :=
      wshape_hasType_mono_equiv (le_encQuot_lift a.2 ha) (encQuot_lift_le a.2 ha) (encQuot_hasType_type_iff.2 ha1)
    have h2 := WShape.HasType.mono_r (le_encQuot_lift a.2 ha) hq_ty h1
    exact wshape_hasType_mono_equiv (le_encQuotMk_lift x.2 hx) (encQuotMk_lift_le x.2 hx) h2

/-- Strict sub-`encQuotT` approximant invariant at arbitrary rank `n`. -/
theorem le_encQuotT_inv {n : Nat} {a : WShape n} {ma : TShape}
    (hle : a.T ≤ encQuotT ma) :
    a = WShape.bot ∨
    ∃ (k : Nat) (hk : n = k + 1) (b : WShape k) (f : WShapeFun k),
      (hk ▸ a : WShape (k + 1)) = WShape.forallE b f ∧
      b ≤ WShape.nat ∧ f.app WShape.bot = WShape.bot ∧ (quotField f).T ≤ ma := by
  cases n with
  | zero =>
    left
    have hK := (TShape.LE.def (Nat.zero_le (ma.1 + 2)) (Nat.le_refl (ma.1 + 2))).1 hle
    dsimp only [encQuotT, WShape.T] at hK
    rw [WShape.lift_self] at hK
    rcases a with ⟨sa, wa⟩
    cases sa with
    | bot => rfl
    | sort _ | nat => cases hK
  | succ k =>
    rcases a with ⟨sa, wa⟩
    cases sa with
    | bot => exact Or.inl rfl
    | forallE sb sf =>
      right
      let b : WShape k := ⟨sb, wa.1⟩
      let f : WShapeFun k := ⟨sf, wa.2⟩
      refine ⟨k, rfl, b, f, rfl, ?_, ?_, ?_⟩
      · let K := max k (ma.1 + 1)
        have hk : k ≤ K := Nat.le_max_left _ _
        have hm : ma.1 + 1 ≤ K := Nat.le_max_right _ _
        have hK := (TShape.LE.def (Nat.succ_le_succ hk) (Nat.succ_le_succ hm)).1 hle
        change (WShape.forallE b f).lift (K + 1) (Nat.succ_le_succ hk) ≤
          (WShape.forallE WShape.nat (encQuotFun ma.2)).lift (K + 1) (Nat.succ_le_succ hm) at hK
        rw [WShape.lift_forallE hk, WShape.lift_forallE hm, WShape.lift_nat] at hK
        have hbK : b.lift K hk ≤ WShape.nat := (Bool.and_eq_true_iff.1 hK).1
        rw [← WShape.lift_nat (n := k) (m := K) hk] at hbK
        exact (WShape.lift_le_lift hk).1 hbK
      · let K := max k (ma.1 + 1)
        have hk : k ≤ K := Nat.le_max_left _ _
        have hm : ma.1 + 1 ≤ K := Nat.le_max_right _ _
        have hK := (TShape.LE.def (Nat.succ_le_succ hk) (Nat.succ_le_succ hm)).1 hle
        change (WShape.forallE b f).lift (K + 1) (Nat.succ_le_succ hk) ≤
          (WShape.forallE WShape.nat (encQuotFun ma.2)).lift (K + 1) (Nat.succ_le_succ hm) at hK
        rw [WShape.lift_forallE hk, WShape.lift_forallE hm] at hK
        have hfK : f.lift K hk ≤ (encQuotFun ma.2).lift K hm := (Bool.and_eq_true_iff.1 hK).2
        have hbotK : (f.lift K hk).app WShape.bot ≤ ((encQuotFun ma.2).lift K hm).app WShape.bot :=
          WShapeFun.app_mono_l hfK WShape.bot
        rw [WShapeFun.lift_app_bot f hk, WShapeFun.lift_app_bot (encQuotFun ma.2) hm,
          encQuotFun_app_bot, WShape.lift_bot hm] at hbotK
        exact (WShape.lift_eq_bot_iff hk).1 (WShape.le_bot.1 hbotK)
      · let K := max k (ma.1 + 1)
        have hk : k ≤ K := Nat.le_max_left _ _
        have hm : ma.1 + 1 ≤ K := Nat.le_max_right _ _
        have hK := (TShape.LE.def (Nat.succ_le_succ hk) (Nat.succ_le_succ hm)).1 hle
        change (WShape.forallE b f).lift (K + 1) (Nat.succ_le_succ hk) ≤
          (WShape.forallE WShape.nat (encQuotFun ma.2)).lift (K + 1) (Nat.succ_le_succ hm) at hK
        rw [WShape.lift_forallE hk, WShape.lift_forallE hm] at hK
        have hfK : f.lift K hk ≤ (encQuotFun ma.2).lift K hm := (Bool.and_eq_true_iff.1 hK).2
        have hf_bot : f.app WShape.bot = WShape.bot := by
          have hbotK := WShapeFun.app_mono_l hfK WShape.bot
          rw [WShapeFun.lift_app_bot f hk, WShapeFun.lift_app_bot (encQuotFun ma.2) hm,
            encQuotFun_app_bot, WShape.lift_bot hm] at hbotK
          exact (WShape.lift_eq_bot_iff hk).1 (WShape.le_bot.1 hbotK)
        have hqf := quotField_mono hfK
        rw [quotField_lift_of_app_bot f hk hf_bot,
          quotField_lift_of_app_bot (encQuotFun ma.2) hm (encQuotFun_app_bot ma.2)] at hqf
        have hqf2 : (quotField f).lift K hk ≤ ma.2.lift K (Nat.le_trans (Nat.le_succ ma.1) hm) :=
          WShape.le_trans hqf (by
            have h1 := (WShape.lift_le_lift hm).2 (encQuot_quotField_le ma.2)
            rwa [WShape.lift_lift] at h1)
        exact (TShape.LE.def hk (Nat.le_trans (Nat.le_succ ma.1) hm)).2 hqf2
    | sort _ | nat | zero | succ _ | lam _ =>
      exfalso
      let K' := max k (ma.1 + 1)
      have hk : k ≤ K' := Nat.le_max_left _ _
      have hm : ma.1 + 1 ≤ K' := Nat.le_max_right _ _
      have hK := (TShape.LE.def (Nat.succ_le_succ hk) (Nat.succ_le_succ hm)).1 hle
      dsimp only [encQuotT, encQuot, WShape.T] at hK
      cases hK

/-- Strict sub-`encQuotMkT` approximant invariant for `WShape.lam g hnz`. -/
theorem le_encQuotMkT_inv {k : Nat} {g : WShapeFun k} {hnz : ShapeFun.NonZero g.1} {mx : TShape}
    (hle : (WShape.lam g hnz).T ≤ encQuotMkT mx) :
    g.app WShape.bot = WShape.bot ∧ (quotField g).T ≤ mx := by
  let K := max k (mx.1 + 1)
  have hk : k ≤ K := Nat.le_max_left _ _
  have hm : mx.1 + 1 ≤ K := Nat.le_max_right _ _
  have hK := (TShape.LE.def (Nat.succ_le_succ hk) (Nat.succ_le_succ hm)).1 hle
  dsimp only [encQuotMkT, encQuotMk, WShape.T] at hK
  have hgK : g.lift K hk ≤ (encQuotMkFun mx.2).lift K hm := hK
  have hg_bot : g.app WShape.bot = WShape.bot := by
    have hbotK := WShapeFun.app_mono_l hgK WShape.bot
    rw [WShapeFun.lift_app_bot g hk, WShapeFun.lift_app_bot (encQuotMkFun mx.2) hm,
      encQuotMkFun_app_bot, WShape.lift_bot hm] at hbotK
    exact (WShape.lift_eq_bot_iff hk).1 (WShape.le_bot.1 hbotK)
  have hqf := quotField_mono hgK
  rw [quotField_lift_of_app_bot g hk hg_bot,
    quotField_lift_of_app_bot (encQuotMkFun mx.2) hm (encQuotMkFun_app_bot mx.2)] at hqf
  have hqf2 : (quotField g).lift K hk ≤ mx.2.lift K (Nat.le_trans (Nat.le_succ mx.1) hm) :=
    WShape.le_trans hqf (by
      have h1 := (WShape.lift_le_lift hm).2 (encQuotMk_quotField_le mx.2)
      rwa [WShape.lift_lift] at h1)
  exact ⟨hg_bot, (TShape.LE.def hk (Nat.le_trans (Nat.le_succ mx.1) hm)).2 hqf2⟩

/-- Unconditional rank-indexed payload argument: `bot` at rank `0`, `succ bot` at rank `k + 1`. -/
def quotArg0 : (n : Nat) → WShape n
  | 0 => WShape.bot
  | k + 1 => quotArg k

/-- Unconditional payload projection for `WShapeFun n`: `g.app (quotArg0 n)`. -/
def quotPayload {n : Nat} (g : WShapeFun n) : WShape n :=
  g.app (quotArg0 n)

theorem quotPayload_eq_quotField {n : Nat} (g : WShapeFun n) (hb : g.app WShape.bot = WShape.bot) :
    quotPayload g = quotField g := by
  cases n with
  | zero => exact hb
  | succ k => rfl

theorem quotPayload_mono {n : Nat} {g₁ g₂ : WShapeFun n} (hle : g₁ ≤ g₂) :
    quotPayload g₁ ≤ quotPayload g₂ :=
  WShapeFun.app_mono_l hle (quotArg0 n)

private theorem shape0_le_antisymm {a b : Shape 0} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  cases a with
  | bot => cases b <;> first | rfl | cases h2
  | nat => cases b <;> first | rfl | cases h1
  | sort r₁ =>
    cases b with
    | sort r₂ => cases r₁ <;> cases r₂ <;> first | rfl | cases h1
    | bot => cases h1
    | nat => cases h1

theorem quotPayload_lift {n m : Nat} (g : WShapeFun n) (hle : n ≤ m) :
    quotPayload (g.lift m hle) = (quotPayload g).lift m hle := by
  cases n with
  | zero =>
    cases m with
    | zero => rw [WShapeFun.lift_self, WShape.lift_self]
    | succ k =>
      dsimp only [quotPayload, quotArg0]
      obtain ⟨xL, yL, hmL, hxL, heqL, hmaxL⟩ := (g.lift (k + 1) hle).2.app_spec (quotArg k).2
      obtain ⟨⟨x0, y0⟩, hm0, hpair⟩ := List.mem_map.1 hmL
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      cases x0 with
      | bot =>
        have hy_le : y0 ≤ (g.app WShape.bot).1 := g.2.app_of_mem hm0
        have hy_ge : (g.app WShape.bot).1 ≤ y0 := by
          obtain ⟨xb, yb, hmb, hxb, heqb, _⟩ := g.2.app_spec (WShape.bot (n := 0)).2
          have hxb_eq : xb = Shape.bot := Shape.le_bot.1 hxb
          subst hxb_eq
          have hmemL : ((Shape.bot (n := 0)).lift (k + 1), yb.lift (k + 1)) ∈ (g.lift (k + 1) hle).1 :=
            List.mem_map.2 ⟨(Shape.bot, yb), hmb, rfl⟩
          have hle_b : (Shape.bot (n := 0)).lift (k + 1) ≤ (quotArg k).1 := by
            rw [Shape.lift_bot]; exact Shape.bot_le
          have hmax : yb.lift (k + 1) ≤ y0.lift (k + 1) :=
            (hmaxL ((Shape.bot (n := 0)).lift (k + 1), yb.lift (k + 1)) hmemL hle_b).2
          rw [← heqb] at hmax
          exact (Shape.lift_le_lift (n := 0) (m := k + 1) hle).1 hmax
        have hy_eq : y0 = (g.app WShape.bot).1 := shape0_le_antisymm hy_le hy_ge
        exact Subtype.ext (heqL.trans (congrArg (Shape.lift (k + 1)) hy_eq))
      | sort _ => cases hxL
      | nat => cases hxL
  | succ r =>
    cases m with
    | zero => omega
    | succ m' =>
      exact lift_app_quotArg g (Nat.le_of_succ_le_succ hle)

/-- Output shape bound for `Quot.lift.{u,v} α r β f h q`: `TShape.app mf (quotPayload mg).T`
when `mq` is a lambda shape `⟨k + 1, lam mg⟩`, and `TShape.bot` otherwise. -/
def quotLiftBound (mf mq : TShape) : TShape :=
  match mq with
  | ⟨0, _⟩ => TShape.bot
  | ⟨k + 1, ⟨.lam mg, hwf⟩⟩ => TShape.app mf (quotPayload (⟨mg, hwf.1⟩ : WShapeFun k)).T
  | ⟨_ + 1, ⟨_, _⟩⟩ => TShape.bot

theorem quotLiftBound_bot_l (mq : TShape) : quotLiftBound TShape.bot mq ≤ TShape.bot := by
  rcases mq with ⟨n, ⟨s, ws⟩⟩
  cases n with
  | zero => exact TShape.le_refl _
  | succ k =>
    cases s with
    | lam mg =>
      dsimp only [quotLiftBound]
      rw [TShape.app_bot_l]; exact TShape.le_refl _
    | _ => exact TShape.le_refl _

theorem quotLiftBound_bot_r (mf : TShape) : quotLiftBound mf TShape.bot ≤ TShape.bot :=
  TShape.le_refl _

theorem quotLiftBound_of_le_bot {mf mq : TShape} (hb : mq ≤ TShape.bot) :
    quotLiftBound mf mq ≤ TShape.bot := by
  rcases mq with ⟨n, w⟩
  have hw : w = WShape.bot := TShape.le_bot.1 hb
  subst hw
  cases n with
  | zero => exact TShape.le_refl _
  | succ k => exact TShape.le_refl _

theorem quotLiftBound_mono {mf₁ mf₂ mq₁ mq₂ : TShape}
    (hf : mf₁ ≤ mf₂) (hq : mq₁ ≤ mq₂) :
    quotLiftBound mf₁ mq₁ ≤ quotLiftBound mf₂ mq₂ := by
  rcases mq₁ with ⟨n₁, ⟨s₁, ws₁⟩⟩
  cases n₁ with
  | zero => exact TShape.bot_le _
  | succ k₁ =>
    cases s₁ with
    | lam g₁ =>
      rcases mq₂ with ⟨n₂, ⟨s₂, ws₂⟩⟩
      cases n₂ with
      | zero =>
        exfalso
        have hK := (TShape.LE.def (Nat.le_refl (k₁ + 1)) (Nat.zero_le (k₁ + 1))).1 hq
        dsimp only [WShape.T] at hK; rw [WShape.lift_self] at hK
        cases s₂ <;> cases hK
      | succ k₂ =>
        cases s₂ with
        | lam g₂ =>
          dsimp only [quotLiftBound]
          refine TShape.app_mono hf ?_
          let K := max k₁ k₂
          have h1 : k₁ ≤ K := Nat.le_max_left _ _
          have h2 : k₂ ≤ K := Nat.le_max_right _ _
          let gf₁ : WShapeFun k₁ := ⟨g₁, ws₁.1⟩
          let gf₂ : WShapeFun k₂ := ⟨g₂, ws₂.1⟩
          have hK0 := (TShape.LE.def (Nat.succ_le_succ h1) (Nat.succ_le_succ h2)).1 hq
          have hK : gf₁.lift K h1 ≤ gf₂.lift K h2 := hK0
          have hqK := quotPayload_mono hK
          rw [quotPayload_lift gf₁ h1, quotPayload_lift gf₂ h2] at hqK
          exact (TShape.LE.def h1 h2).2 hqK
        | _ =>
          exfalso
          let K' := max k₁ k₂
          have hK := (TShape.LE.def (Nat.succ_le_succ (Nat.le_max_left k₁ k₂))
            (Nat.succ_le_succ (Nat.le_max_right k₁ k₂))).1 hq
          cases hK
    | _ => exact TShape.bot_le _

theorem quotLiftBound_compat {mf₁ mf₂ mq₁ mq₂ : TShape}
    (hf : mf₁.Compat mf₂) (hq : mq₁.Compat mq₂) :
    (quotLiftBound mf₁ mq₁).Compat (quotLiftBound mf₂ mq₂) :=
  (TShape.compat_refl (quotLiftBound (TShape.join mf₁ mf₂ hf) (TShape.join mq₁ mq₂ hq))).mono
    (quotLiftBound_mono (TShape.join_le_l hf) (TShape.join_le_l hq))
    (quotLiftBound_mono (TShape.join_le_r hf) (TShape.join_le_r hq))

theorem quotLiftBound_encQuotMkT_le (mf mx : TShape) :
    quotLiftBound mf (encQuotMkT mx) ≤ TShape.app mf mx := by
  dsimp only [encQuotMkT, encQuotMk, quotLiftBound, quotPayload, quotArg0]
  change TShape.app mf ((encQuotMkFun mx.2).app (WShape.succ WShape.bot)).T ≤ TShape.app mf mx
  exact TShape.app_mono (TShape.le_refl mf)
    (TShape.le_trans (WShape.le_to_T (encQuotMkFun_app_succ_bot_le mx.2))
      (TShape.lift_eqv (Nat.le_succ mx.1)).2)

theorem le_quotLiftBound_encQuotMkT (mf mx : TShape) :
    TShape.app mf mx ≤ quotLiftBound mf (encQuotMkT mx) := by
  dsimp only [encQuotMkT, encQuotMk, quotLiftBound, quotPayload, quotArg0]
  change TShape.app mf mx ≤ TShape.app mf ((encQuotMkFun mx.2).app (WShape.succ WShape.bot)).T
  exact TShape.app_mono (TShape.le_refl mf)
    (TShape.le_trans (TShape.lift_eqv (Nat.le_succ mx.1)).1
      (WShape.le_to_T (le_encQuotMkFun_app_succ_bot mx.2)))

/-- Positive separation witness: for `f = fun _ => Nat`, `quotLiftBound mf (encQuotMk bot)`
reaches `TShape.nat` while `quotLiftBound mf bot ≤ bot`. -/
theorem quotLiftBound_encQuotMk_bot_constNat :
    let mf : TShape := (WShape.lam' (WShapeFun.single (WShape.bot (n := 0)) WShape.nat)).T
    TShape.nat ≤ quotLiftBound mf (encQuotMkT TShape.bot) ∧
    quotLiftBound mf TShape.bot ≤ TShape.bot := by
  intro mf
  refine ⟨?_, quotLiftBound_bot_r mf⟩
  refine TShape.le_trans ?_ (le_quotLiftBound_encQuotMkT mf TShape.bot)
  exact TShape.le_trans (TShape.le_refl _) (TShape.le_app_lam'_single (n := 0) (x := WShape.bot) (v := WShape.nat))

/-- Law 6a: under `.v438`, `Revision.quotSort .v438 u` is never zero for any `u`. -/
theorem v438_quotSort_nonZero (u : VLevel) :
    vlevelNonZero (Revision.quotSort .v438 u) = true := by
  refine vlevelNonZero_eq_true.2 fun h => ?_
  have hev := congrFun h []
  simp [Revision.quotSort, VLevel.eval] at hev

/-- Law 6b (`.v438` vs `.v436` negative control): under `.v436` at `u = 0`,
`quotSort .v436 0 = 0` (`Prop`), where `encQuot bot` fails typing and `proofIrrel`
collapses `Quot.mk` to free variables. -/
theorem v436_quotSort_zero_fails_encQuot :
    vlevelNonZero (Revision.quotSort .v436 .zero) = false ∧
    ¬ (encQuot (WShape.bot (n := 0))).HasType
      (WShape.sort (vlevelNonZero (Revision.quotSort .v436 .zero))) := by
  have hz : vlevelNonZero (Revision.quotSort .v436 .zero) = false := vlevelNonZero_zero
  exact ⟨hz, by rw [hz]; exact encQuot_not_prop (WShape.bot (n := 0))⟩

/-! ## 2. Stratified constant predicates `QuotBaseConst`, `QuotExtra`, `QuotConst`, and `QuotLE` -/

/-- Empty constant predicate (pure `Pi`/`Sort`/`lam`/`app`/`bvar` interpretation). -/
abbrev PureConst : TShape → Name → List VLevel → Prop := fun _ _ _ => False

/-- Pure constant-free finite-shape interpretation. -/
abbrev PureLE : Valuation → TShape → Expr → Prop := LE_InterpWith PureConst

theorem PureConst.mono ⦃m₁ m₂ : TShape⦄ ⦃c : Name⦄ ⦃ls : List VLevel⦄
    (_ : m₁ ≤ m₂) (h : PureConst m₂ c ls) : PureConst m₁ c ls := h.elim

theorem PureConst.compat_join ⦃m₁ m₂ : TShape⦄ ⦃c : Name⦄ ⦃ls : List VLevel⦄
    (h1 : PureConst m₁ c ls) (_ : PureConst m₂ c ls) :
    ∃ hc : m₁.Compat m₂, TShape.join m₁ m₂ hc ≤ TShape.bot ∨ PureConst (TShape.join m₁ m₂ hc) c ls :=
  h1.elim

theorem PureLE.compat_join {ρ₁ ρ₂ : Valuation} {m₁ m₂ : TShape} {e : Expr}
    (hρ : ρ₁.LE ρ₂) (h1 : PureLE ρ₁ m₁ e) (h2 : PureLE ρ₂ m₂ e) :
    ∃ hc : m₁.Compat m₂, PureLE ρ₂ (TShape.join m₁ m₂ hc) e :=
  LE_InterpWith.compat_join PureConst.mono PureConst.compat_join hρ h1 h2

/-- Functional bound for `Quot.{u}`: `app (app m mα) mr ≤ encQuotT mα`. -/
def QuotConstFun (m : TShape) : Prop :=
  ∀ mα mr : TShape, TShape.app (TShape.app m mα) mr ≤ encQuotT mα

theorem QuotConstFun.mono {m₁ m₂ : TShape} (hle : m₁ ≤ m₂) (h : QuotConstFun m₂) :
    QuotConstFun m₁ := fun mα mr =>
  TShape.le_trans (TShape.app_mono (TShape.app_mono hle (TShape.le_refl _)) (TShape.le_refl _)) (h mα mr)

/-- Functional bound for `Quot.mk.{u}`: `app (app (app m mα) mr) mx ≤ encQuotMkT mx`. -/
def QuotMkFun (m : TShape) : Prop :=
  ∀ mα mr mx : TShape, TShape.app (TShape.app (TShape.app m mα) mr) mx ≤ encQuotMkT mx

theorem QuotMkFun.mono {m₁ m₂ : TShape} (hle : m₁ ≤ m₂) (h : QuotMkFun m₂) :
    QuotMkFun m₁ := fun mα mr mx =>
  TShape.le_trans
    (TShape.app_mono (TShape.app_mono (TShape.app_mono hle (TShape.le_refl _)) (TShape.le_refl _))
      (TShape.le_refl _))
    (h mα mr mx)

/-- Functional bound for `Quot.lift.{u,v}`:
`app6 m mα mr mβ mf mh mq ≤ quotLiftBound mf mq`. -/
def QuotLiftFun (m : TShape) : Prop :=
  ∀ mα mr mβ mf mh mq : TShape,
    TShape.app (TShape.app (TShape.app (TShape.app (TShape.app (TShape.app m mα) mr) mβ) mf) mh) mq ≤
      quotLiftBound mf mq

theorem QuotLiftFun.mono {m₁ m₂ : TShape} (hle : m₁ ≤ m₂) (h : QuotLiftFun m₂) :
    QuotLiftFun m₁ := fun mα mr mβ mf mh mq =>
  TShape.le_trans
    (TShape.app_mono (TShape.app_mono (TShape.app_mono (TShape.app_mono
      (TShape.app_mono (TShape.app_mono hle (TShape.le_refl _)) (TShape.le_refl _))
      (TShape.le_refl _)) (TShape.le_refl _)) (TShape.le_refl _)) (TShape.le_refl _))
    (h mα mr mβ mf mh mq)

/-- Level-0 quotient constant predicate: `Quot.{u}` only (its type has no constants). -/
inductive QuotBaseConst : TShape → Name → List VLevel → Prop where
  | quot {m m' a : TShape} {u : VLevel} :
      m ≤ m' → m'.HasType a →
      PureLE Valuation.nil a ((Revision.quotientType .v438).instL [u]) →
      QuotConstFun m' →
      QuotBaseConst m quotName [u]

/-- Level-0 quotient interpretation (`Quot` only; used to type `Quot.mk` and `Quot.lift`). -/
abbrev QuotBaseLE : Valuation → TShape → Expr → Prop := LE_InterpWith QuotBaseConst

theorem QuotBaseConst.mono ⦃m₁ m₂ : TShape⦄ ⦃c : Name⦄ ⦃ls : List VLevel⦄
    (hle : m₁ ≤ m₂) (h : QuotBaseConst m₂ c ls) : QuotBaseConst m₁ c ls := by
  cases h with
  | quot hm' ht ha hf => exact .quot (TShape.le_trans hle hm') ht ha hf

theorem PureLE.quotientType_isPiAt2 {u : VLevel} {ρ : Valuation} {a : TShape}
    (h : PureLE ρ a ((Revision.quotientType .v438).instL [u])) : TShape.IsPiAt 2 a := by
  unfold Revision.quotientType at h
  simp only [Expr.instL] at h
  exact LE_InterpWith.isPiAt_forallE PureConst.mono (d := 1)
    (fun h1 => LE_InterpWith.isPiAt_forallE PureConst.mono (d := 0) (fun _ => trivial) h1) h

theorem QuotBaseConst.compat_join ⦃m₁ m₂ : TShape⦄ ⦃c : Name⦄ ⦃ls : List VLevel⦄
    (h1 : QuotBaseConst m₁ c ls) (h2 : QuotBaseConst m₂ c ls) :
    ∃ hc : m₁.Compat m₂, TShape.join m₁ m₂ hc ≤ TShape.bot ∨ QuotBaseConst (TShape.join m₁ m₂ hc) c ls := by
  cases h1 with
  | @quot m₁' a₁ u hm₁ ht₁ ha₁ hf₁ =>
    cases h2 with
    | @quot m₂' a₂ _ hm₂ ht₂ ha₂ hf₂ =>
      have hc' : m₁'.Compat m₂' :=
        TShape.compat_of_isPiAt (d := 2)
          (PureLE.quotientType_isPiAt2 ha₁) (PureLE.quotientType_isPiAt2 ha₂) ht₁ ht₂ fun xs hlen => by
            rcases xs with _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩ <;> simp at hlen
            exact (TShape.compat_refl (encQuotT x₁)).mono (hf₁ x₁ x₂) (hf₂ x₁ x₂)
      have hc : m₁.Compat m₂ := hc'.mono hm₁ hm₂
      obtain ⟨hca, haj⟩ := PureLE.compat_join (Valuation.LE.refl Valuation.nil) ha₁ ha₂
      refine ⟨hc, Or.inr (.quot
        (TShape.join_lub hc (TShape.le_trans hm₁ (TShape.join_le_l hc')) (TShape.le_trans hm₂ (TShape.join_le_r hc')))
        (TShape.HasType.join hc' hca ht₁ ht₂) haj fun mα mr => ?_)⟩
      have h1' : TShape.app (TShape.join m₁' m₂' hc') mα ≤
          TShape.join (TShape.app m₁' mα) (TShape.app m₂' mα) (TShape.app_compat hc') :=
        TShape.app_join_le hc'
      have h2' : TShape.app (TShape.app (TShape.join m₁' m₂' hc') mα) mr ≤
          TShape.join (TShape.app (TShape.app m₁' mα) mr) (TShape.app (TShape.app m₂' mα) mr)
            (TShape.app_compat (TShape.app_compat hc')) :=
        TShape.le_trans (TShape.app_mono h1' (TShape.le_refl mr)) (TShape.app_join_le _)
      exact TShape.le_trans h2' (TShape.join_lub _ (hf₁ mα mr) (hf₂ mα mr))

theorem QuotBaseLE.compat_join {ρ₁ ρ₂ : Valuation} {m₁ m₂ : TShape} {e : Expr}
    (hρ : ρ₁.LE ρ₂) (h1 : QuotBaseLE ρ₁ m₁ e) (h2 : QuotBaseLE ρ₂ m₂ e) :
    ∃ hc : m₁.Compat m₂, QuotBaseLE ρ₂ (TShape.join m₁ m₂ hc) e :=
  LE_InterpWith.compat_join QuotBaseConst.mono QuotBaseConst.compat_join hρ h1 h2

theorem QuotBaseLE.quotMkType_isPiAt3 {u : VLevel} {ρ : Valuation} {a : TShape}
    (h : QuotBaseLE ρ a (canonicalQuotMkType.instL [u])) : TShape.IsPiAt 3 a := by
  unfold canonicalQuotMkType at h
  simp only [Expr.instL] at h
  exact LE_InterpWith.isPiAt_forallE QuotBaseConst.mono (d := 2)
    (fun h1 => LE_InterpWith.isPiAt_forallE QuotBaseConst.mono (d := 1)
      (fun h2 => LE_InterpWith.isPiAt_forallE QuotBaseConst.mono (d := 0)
        (fun _ => trivial) h2) h1) h

theorem QuotBaseLE.quotLiftType_isPiAt6 {u v : VLevel} {ρ : Valuation} {a : TShape}
    (h : QuotBaseLE ρ a (canonicalQuotLiftType.instL [u, v])) : TShape.IsPiAt 6 a := by
  unfold canonicalQuotLiftType at h
  simp only [Expr.instL] at h
  exact LE_InterpWith.isPiAt_forallE QuotBaseConst.mono (d := 5)
    (fun h1 => LE_InterpWith.isPiAt_forallE QuotBaseConst.mono (d := 4)
      (fun h2 => LE_InterpWith.isPiAt_forallE QuotBaseConst.mono (d := 3)
        (fun h3 => LE_InterpWith.isPiAt_forallE QuotBaseConst.mono (d := 2)
          (fun h4 => LE_InterpWith.isPiAt_forallE QuotBaseConst.mono (d := 1)
            (fun h5 => LE_InterpWith.isPiAt_forallE QuotBaseConst.mono (d := 0)
              (fun _ => trivial) h5) h4) h3) h2) h1) h

/-- Full quotient constant predicate (`Quot`, `Quot.mk`, `Quot.lift`). `Quot.ind` and
`Quot.sound` are inert `Prop`-valued constants (`⊥`) and need no constructor. -/
inductive QuotExtra : TShape → Name → List VLevel → Prop where
  | quot {m m' a : TShape} {u : VLevel} :
      m ≤ m' → m'.HasType a →
      PureLE Valuation.nil a ((Revision.quotientType .v438).instL [u]) →
      QuotConstFun m' →
      QuotExtra m quotName [u]
  | quotMk {m m' a : TShape} {u : VLevel} :
      m ≤ m' → m'.HasType a →
      QuotBaseLE Valuation.nil a (canonicalQuotMkType.instL [u]) →
      QuotMkFun m' →
      QuotExtra m quotMkName [u]
  | quotLift {m m' a : TShape} {u v : VLevel} :
      m ≤ m' → m'.HasType a →
      QuotBaseLE Valuation.nil a (canonicalQuotLiftType.instL [u, v]) →
      QuotLiftFun m' →
      QuotExtra m quotLiftName [u, v]

theorem QuotExtra.mono ⦃m₁ m₂ : TShape⦄ ⦃c : Name⦄ ⦃ls : List VLevel⦄
    (hle : m₁ ≤ m₂) (h : QuotExtra m₂ c ls) : QuotExtra m₁ c ls := by
  cases h with
  | quot hm' ht ha hf => exact .quot (TShape.le_trans hle hm') ht ha hf
  | quotMk hm' ht ha hf => exact .quotMk (TShape.le_trans hle hm') ht ha hf
  | quotLift hm' ht ha hf => exact .quotLift (TShape.le_trans hle hm') ht ha hf

private theorem quot_names_ne_1 : quotName ≠ quotMkName := by
  simp [quotName, quotMkName]
private theorem quot_names_ne_2 : quotName ≠ quotLiftName := by
  simp [quotName, quotLiftName]
private theorem quot_names_ne_3 : quotMkName ≠ quotLiftName := by
  simp [quotMkName, quotLiftName]

theorem QuotExtra.compat_join ⦃m₁ m₂ : TShape⦄ ⦃c : Name⦄ ⦃ls : List VLevel⦄
    (h1 : QuotExtra m₁ c ls) (h2 : QuotExtra m₂ c ls) :
    ∃ hc : m₁.Compat m₂, TShape.join m₁ m₂ hc ≤ TShape.bot ∨ QuotExtra (TShape.join m₁ m₂ hc) c ls := by
  cases h1 with
  | @quot m₁' a₁ u hm₁ ht₁ ha₁ hf₁ =>
    generalize hcn : quotName = cn at h2
    cases h2 with
    | @quot m₂' a₂ _ hm₂ ht₂ ha₂ hf₂ =>
      have ⟨hc, hres⟩ := QuotBaseConst.compat_join (.quot hm₁ ht₁ ha₁ hf₁) (.quot hm₂ ht₂ ha₂ hf₂)
      refine ⟨hc, hres.imp id fun hb => ?_⟩
      cases hb with | quot hm' ht ha hf => exact .quot hm' ht ha hf
    | quotMk _ _ _ _ => exact absurd hcn quot_names_ne_1
  | @quotMk m₁' a₁ u hm₁ ht₁ ha₁ hf₁ =>
    generalize hcn : quotMkName = cn at h2
    cases h2 with
    | quot _ _ _ _ => exact absurd hcn.symm quot_names_ne_1
    | @quotMk m₂' a₂ _ hm₂ ht₂ ha₂ hf₂ =>
      have hc' : m₁'.Compat m₂' :=
        TShape.compat_of_isPiAt (d := 3)
          (QuotBaseLE.quotMkType_isPiAt3 ha₁) (QuotBaseLE.quotMkType_isPiAt3 ha₂) ht₁ ht₂ fun xs hlen => by
            rcases xs with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | _⟩⟩⟩ <;> simp at hlen
            exact (TShape.compat_refl (encQuotMkT x₃)).mono (hf₁ x₁ x₂ x₃) (hf₂ x₁ x₂ x₃)
      have hc : m₁.Compat m₂ := hc'.mono hm₁ hm₂
      obtain ⟨hca, haj⟩ := QuotBaseLE.compat_join (Valuation.LE.refl Valuation.nil) ha₁ ha₂
      refine ⟨hc, Or.inr (.quotMk
        (TShape.join_lub hc (TShape.le_trans hm₁ (TShape.join_le_l hc')) (TShape.le_trans hm₂ (TShape.join_le_r hc')))
        (TShape.HasType.join hc' hca ht₁ ht₂) haj fun mα mr mx => ?_)⟩
      have h1' := TShape.app_join_le (a := mα) hc'
      have h2' := TShape.le_trans (TShape.app_mono h1' (TShape.le_refl mr)) (TShape.app_join_le _)
      have h3' := TShape.le_trans (TShape.app_mono h2' (TShape.le_refl mx)) (TShape.app_join_le _)
      exact TShape.le_trans h3' (TShape.join_lub _ (hf₁ mα mr mx) (hf₂ mα mr mx))
  | @quotLift m₁' a₁ u v hm₁ ht₁ ha₁ hf₁ =>
    generalize hcn : quotLiftName = cn at h2
    cases h2 with
    | @quotLift m₂' a₂ _ _ hm₂ ht₂ ha₂ hf₂ =>
      have hc' : m₁'.Compat m₂' :=
        TShape.compat_of_isPiAt (d := 6)
          (QuotBaseLE.quotLiftType_isPiAt6 ha₁) (QuotBaseLE.quotLiftType_isPiAt6 ha₂) ht₁ ht₂ fun xs hlen => by
            rcases xs with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, _ | ⟨x₅, _ | ⟨x₆, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
            exact (TShape.compat_refl (quotLiftBound x₄ x₆)).mono
              (hf₁ x₁ x₂ x₃ x₄ x₅ x₆) (hf₂ x₁ x₂ x₃ x₄ x₅ x₆)
      have hc : m₁.Compat m₂ := hc'.mono hm₁ hm₂
      obtain ⟨hca, haj⟩ := QuotBaseLE.compat_join (Valuation.LE.refl Valuation.nil) ha₁ ha₂
      refine ⟨hc, Or.inr (.quotLift
        (TShape.join_lub hc (TShape.le_trans hm₁ (TShape.join_le_l hc')) (TShape.le_trans hm₂ (TShape.join_le_r hc')))
        (TShape.HasType.join hc' hca ht₁ ht₂) haj fun mα mr mβ mf mh mq => ?_)⟩
      have h1' := TShape.app_join_le (a := mα) hc'
      have h2' := TShape.le_trans (TShape.app_mono h1' (TShape.le_refl mr)) (TShape.app_join_le _)
      have h3' := TShape.le_trans (TShape.app_mono h2' (TShape.le_refl mβ)) (TShape.app_join_le _)
      have h4' := TShape.le_trans (TShape.app_mono h3' (TShape.le_refl mf)) (TShape.app_join_le _)
      have h5' := TShape.le_trans (TShape.app_mono h4' (TShape.le_refl mh)) (TShape.app_join_le _)
      have h6' := TShape.le_trans (TShape.app_mono h5' (TShape.le_refl mq)) (TShape.app_join_le _)
      exact TShape.le_trans h6' (TShape.join_lub _ (hf₁ mα mr mβ mf mh mq) (hf₂ mα mr mβ mf mh mq))

/-- Rejection of malformed universe-parameter arities and non-quotient constants. -/
theorem QuotExtra.disjoint_nat {m : TShape} {c : Name} {ls : List VLevel}
    (hq : QuotExtra m c ls) (hn : NatConstFull m c ls) : False := by
  generalize hcn : c = cn at hn
  generalize hls : ls = ls' at hn
  cases hq <;> cases hn <;> simp [quotName, quotMkName, quotLiftName, natName, natZeroName,
    natSuccName, natRecName, Lean4Lean.recName] at hcn hls

theorem QuotExtra.rejects_nonQuot {m : TShape} {c : Name} {ls : List VLevel}
    (h1 : c ≠ quotName) (h2 : c ≠ quotMkName) (h3 : c ≠ quotLiftName)
    (hq : QuotExtra m c ls) : False := by
  cases hq with
  | quot _ _ _ _ => exact h1 rfl
  | quotMk _ _ _ _ => exact h2 rfl
  | quotLift _ _ _ _ => exact h3 rfl

theorem QuotExtra.rejects_malformed_uvars {m : TShape} {c : Name} {ls : List VLevel}
    (hq : QuotExtra m c ls) :
    (c = quotName → ls.length = 1) ∧
    (c = quotMkName → ls.length = 1) ∧
    (c = quotLiftName → ls.length = 2) := by
  cases hq with
  | quot _ _ _ _ => exact ⟨fun _ => rfl, fun h => absurd h quot_names_ne_1, fun h => absurd h quot_names_ne_2⟩
  | quotMk _ _ _ _ => exact ⟨fun h => absurd h.symm quot_names_ne_1, fun _ => rfl, fun h => absurd h quot_names_ne_3⟩
  | quotLift _ _ _ _ => exact ⟨fun h => absurd h.symm quot_names_ne_2, fun h => absurd h.symm quot_names_ne_3, fun _ => rfl⟩

/-- Combined constant predicate parameterized by `natOn : Bool`:
- `natOn = false`: `Quot`, `Quot.mk`, `Quot.lift` only (`QuotPropStructTheory`);
- `natOn = true`: `Nat`, `Nat.zero`, `Nat.succ`, `Nat.rec` plus `Quot`, `Quot.mk`, `Quot.lift`
  (`LargeNatQuotPropStructTheory`). -/
def QuotConst (natOn : Bool) (m : TShape) (c : Name) (ls : List VLevel) : Prop :=
  if natOn then NatConstFull m c ls ∨ QuotExtra m c ls else QuotExtra m c ls

theorem QuotConst.mono {natOn : Bool} ⦃m₁ m₂ : TShape⦄ ⦃c : Name⦄ ⦃ls : List VLevel⦄
    (hle : m₁ ≤ m₂) (h : QuotConst natOn m₂ c ls) : QuotConst natOn m₁ c ls := by
  cases natOn with
  | false => exact QuotExtra.mono hle h
  | true => exact h.imp (NatConstFull.mono hle) (QuotExtra.mono hle)

theorem QuotConst.compat_join {natOn : Bool} ⦃m₁ m₂ : TShape⦄ ⦃c : Name⦄ ⦃ls : List VLevel⦄
    (h1 : QuotConst natOn m₁ c ls) (h2 : QuotConst natOn m₂ c ls) :
    ∃ hc : m₁.Compat m₂, TShape.join m₁ m₂ hc ≤ TShape.bot ∨ QuotConst natOn (TShape.join m₁ m₂ hc) c ls := by
  cases natOn with
  | false => exact QuotExtra.compat_join h1 h2
  | true =>
    rcases h1 with hn1 | hq1
    · rcases h2 with hn2 | hq2
      · obtain ⟨hc, hres⟩ := NatConstFull.compat_join hn1 hn2
        exact ⟨hc, hres.imp id Or.inl⟩
      · exfalso
        generalize hcn : c = cn at hq2
        generalize hls : ls = ls' at hq2
        cases hn1 <;> cases hq2 <;> simp [quotName, quotMkName, quotLiftName, natName,
          natZeroName, natSuccName, natRecName, Lean4Lean.recName] at hcn hls
    · rcases h2 with hn2 | hq2
      · exfalso
        generalize hcn : c = cn at hq1
        generalize hls : ls = ls' at hq1
        cases hn2 <;> cases hq1 <;> simp [quotName, quotMkName, quotLiftName, natName,
          natZeroName, natSuccName, natRecName, Lean4Lean.recName] at hcn hls
      · obtain ⟨hc, hres⟩ := QuotExtra.compat_join hq1 hq2
        exact ⟨hc, hres.imp id Or.inr⟩

theorem QuotConst.nat_iff {m : TShape} {c : Name} {ls : List VLevel}
    (h : c = natName ∨ c = natZeroName ∨ c = natSuccName ∨ c = natRecName) :
    QuotConst true m c ls ↔ NatConstFull m c ls := by
  constructor
  · rintro (hn | hq)
    · exact hn
    · exfalso
      cases hq <;> rcases h with h' | h' | h' | h' <;>
        simp [quotName, quotMkName, quotLiftName, natName, natZeroName, natSuccName,
          natRecName, Lean4Lean.recName] at h'
  · exact Or.inl

theorem QuotConst.quot_iff {natOn : Bool} {m : TShape} {c : Name} {ls : List VLevel}
    (h : c = quotName ∨ c = quotMkName ∨ c = quotLiftName) :
    QuotConst natOn m c ls ↔ QuotExtra m c ls := by
  cases natOn with
  | false => exact Iff.rfl
  | true =>
    constructor
    · rintro (hn | hq)
      · exfalso
        cases hn <;> rcases h with h' | h' | h' <;>
          simp [quotName, quotMkName, quotLiftName, natName, natZeroName, natSuccName,
            natRecName, Lean4Lean.recName] at h'
      · exact hq
    · exact Or.inr

/-- The active `.v438` quotient finite-shape interpretation, parameterized by `natOn : Bool`. -/
abbrev QuotLE (natOn : Bool) : Valuation → TShape → Expr → Prop :=
  LE_InterpWith (QuotConst natOn)

/-- Relational typing witness over `QuotLE natOn`. -/
abbrev QuotTyped (natOn : Bool) : Valuation → TShape → Expr → Expr → Prop :=
  InterpTypedWith (QuotConst natOn)

/-- Context fitting predicate over `QuotLE natOn`. -/
abbrev QuotFits (natOn : Bool) : List LocalDecl → Valuation → Prop :=
  FitsWith (QuotConst natOn)

theorem PureLE.to_quotBaseLE {ρ : Valuation} {m : TShape} {e : Expr}
    (h : PureLE ρ m e) : QuotBaseLE ρ m e :=
  LE_InterpWith.mono_Const (fun hc => hc.elim) h

theorem QuotBaseLE.to_quotLE {natOn : Bool} {ρ : Valuation} {m : TShape} {e : Expr}
    (h : QuotBaseLE ρ m e) : QuotLE natOn ρ m e :=
  LE_InterpWith.mono_Const (fun hc => by
    cases hc with
    | quot hm' ht ha hf =>
      exact (QuotConst.quot_iff (Or.inl rfl)).2 (.quot hm' ht ha hf)) h

/-! ### Level-equivalence congruence for `Quot`, `Quot.mk`, `Quot.lift` types -/

theorem PureLE.quotientType_congr {u₁ u₂ : VLevel} (hu : u₁ ≈ u₂) {ρ : Valuation} {a : TShape} :
    PureLE ρ a ((Revision.quotientType .v438).instL [u₁]) ↔
    PureLE ρ a ((Revision.quotientType .v438).instL [u₂]) := by
  have hsort : ∀ {ρ' : Valuation} {m : TShape}, PureLE ρ' m (.sort u₁) ↔ PureLE ρ' m (.sort u₂) := by
    intro ρ' m
    have hnz : vlevelNonZero u₁ = vlevelNonZero u₂ := vlevelNonZero_congr hu
    constructor <;> intro hs
    · exact .sort (hnz ▸ LE_InterpWith.sort_le hs)
    · exact .sort (hnz.symm ▸ LE_InterpWith.sort_le hs)
  have hqsort : ∀ {ρ' : Valuation} {m : TShape},
      PureLE ρ' m (.sort (Revision.quotSort .v438 u₁)) ↔
      PureLE ρ' m (.sort (Revision.quotSort .v438 u₂)) := by
    intro ρ' m
    constructor <;> intro hs
    · have h := LE_InterpWith.sort_le hs
      rw [v438_quotSort_nonZero u₁] at h
      exact .sort (by rw [v438_quotSort_nonZero u₂]; exact h)
    · have h := LE_InterpWith.sort_le hs
      rw [v438_quotSort_nonZero u₂] at h
      exact .sort (by rw [v438_quotSort_nonZero u₁]; exact h)
  unfold Revision.quotientType
  simp only [Expr.instL, VLevel.inst, Revision.quotSort_inst]
  constructor <;> (
    intro h; cases h with
    | bot hb => exact .bot hb
    | forallE hb hb' hd hbody hle =>
      refine .forallE (by first | exact hsort.1 hb | exact hsort.2 hb)
        (by first | exact hsort.1 hb' | exact hsort.2 hb') hd (fun x hx => ?_) hle
      have h1 := hbody x hx
      cases h1 with
      | bot hb1 => exact .bot hb1
      | forallE hb1 hb1' hd1 hbody1 hle1 =>
        exact .forallE hb1 hb1' hd1 (fun y hy => by
          first | exact hqsort.1 (hbody1 y hy) | exact hqsort.2 (hbody1 y hy)) hle1)

theorem QuotBaseConst.quot_congr {u₁ u₂ : VLevel} (hu : u₁ ≈ u₂) {m : TShape} :
    QuotBaseConst m quotName [u₁] ↔ QuotBaseConst m quotName [u₂] := by
  constructor <;> (intro h; cases h with
    | quot hm' ht ha hf =>
      exact .quot hm' ht (by first | exact (PureLE.quotientType_congr hu).1 ha | exact (PureLE.quotientType_congr hu).2 ha) hf)

theorem QuotBaseLE.quot_app2_congr {u₁ u₂ : VLevel} (hu : u₁ ≈ u₂) {ρ : Valuation} {m : TShape} {α r : Expr} :
    QuotBaseLE ρ m (.app (.app (.const quotName [u₁]) α) r) ↔
    QuotBaseLE ρ m (.app (.app (.const quotName [u₂]) α) r) := by
  have h1 : ∀ {ρ' m'}, QuotBaseLE ρ' m' (.const quotName [u₁]) ↔ QuotBaseLE ρ' m' (.const quotName [u₂]) := by
    intro ρ' m'
    constructor <;> (intro h; cases h with
      | bot hb => exact .bot hb
      | const hc => exact .const (by first | exact (QuotBaseConst.quot_congr hu).1 hc | exact (QuotBaseConst.quot_congr hu).2 hc))
  have h2 : ∀ {ρ' m'}, QuotBaseLE ρ' m' (.app (.const quotName [u₁]) α) ↔ QuotBaseLE ρ' m' (.app (.const quotName [u₂]) α) := by
    intro ρ' m'
    constructor <;> (intro h; cases h with
      | bot hb => exact .bot hb
      | app hf ha hle => exact .app (by first | exact h1.1 hf | exact h1.2 hf) ha hle)
  constructor <;> (intro h; cases h with
    | bot hb => exact .bot hb
    | app hf ha hle => exact .app (by first | exact h2.1 hf | exact h2.2 hf) ha hle)

theorem QuotBaseLE.quotMkType_congr {u₁ u₂ : VLevel} (hu : u₁ ≈ u₂) {ρ : Valuation} {a : TShape} :
    QuotBaseLE ρ a (canonicalQuotMkType.instL [u₁]) ↔
    QuotBaseLE ρ a (canonicalQuotMkType.instL [u₂]) := by
  have hsort : ∀ {ρ' : Valuation} {m : TShape}, QuotBaseLE ρ' m (.sort u₁) ↔ QuotBaseLE ρ' m (.sort u₂) := by
    intro ρ' m
    have hnz : vlevelNonZero u₁ = vlevelNonZero u₂ := vlevelNonZero_congr hu
    constructor <;> intro hs
    · exact .sort (hnz ▸ LE_InterpWith.sort_le hs)
    · exact .sort (hnz.symm ▸ LE_InterpWith.sort_le hs)
  unfold canonicalQuotMkType
  simp only [Expr.instL, VLevel.inst]
  constructor <;> (
    intro h; cases h with
    | bot hb => exact .bot hb
    | forallE hb hb' hd hbody hle =>
      refine .forallE (by first | exact hsort.1 hb | exact hsort.2 hb)
        (by first | exact hsort.1 hb' | exact hsort.2 hb') hd (fun x hx => ?_) hle
      cases hbody x hx with
      | bot hb1 => exact .bot hb1
      | forallE hb1 hb1' hd1 hbody1 hle1 =>
        refine .forallE hb1 hb1' hd1 (fun y hy => ?_) hle1
        cases hbody1 y hy with
        | bot hb2 => exact .bot hb2
        | forallE hb2 hb2' hd2 hbody2 hle2 =>
          exact .forallE hb2 hb2' hd2 (fun z hz => by
            first | exact (QuotBaseLE.quot_app2_congr hu).1 (hbody2 z hz)
                  | exact (QuotBaseLE.quot_app2_congr hu).2 (hbody2 z hz)) hle2)

theorem QuotBaseLE.quotLiftType_congr {u₁ u₂ v₁ v₂ : VLevel} (hu : u₁ ≈ u₂) (hv : v₁ ≈ v₂)
    {ρ : Valuation} {a : TShape} :
    QuotBaseLE ρ a (canonicalQuotLiftType.instL [u₁, v₁]) ↔
    QuotBaseLE ρ a (canonicalQuotLiftType.instL [u₂, v₂]) := by
  have hsort_u : ∀ {ρ' : Valuation} {m : TShape}, QuotBaseLE ρ' m (.sort u₁) ↔ QuotBaseLE ρ' m (.sort u₂) := by
    intro ρ' m
    have hnz : vlevelNonZero u₁ = vlevelNonZero u₂ := vlevelNonZero_congr hu
    constructor <;> intro hs
    · exact .sort (hnz ▸ LE_InterpWith.sort_le hs)
    · exact .sort (hnz.symm ▸ LE_InterpWith.sort_le hs)
  have hsort_v : ∀ {ρ' : Valuation} {m : TShape}, QuotBaseLE ρ' m (.sort v₁) ↔ QuotBaseLE ρ' m (.sort v₂) := by
    intro ρ' m
    have hnz : vlevelNonZero v₁ = vlevelNonZero v₂ := vlevelNonZero_congr hv
    constructor <;> intro hs
    · exact .sort (hnz ▸ LE_InterpWith.sort_le hs)
    · exact .sort (hnz.symm ▸ LE_InterpWith.sort_le hs)
  have heq_bot : ∀ {ρ' : Valuation} {m : TShape} {l : VLevel} {A B C : Expr},
      QuotBaseLE ρ' m (.app (.app (.app (.const eqName [l]) A) B) C) → m ≤ TShape.bot := by
    intro ρ' m l A B C h
    have hno : ∀ m', ¬ QuotBaseConst m' eqName [l] := fun _ hc => by
      generalize hcn : eqName = cn at hc
      cases hc; simp [eqName, quotName] at hcn
    exact LE_InterpWith.appN_const_bot hno [A, B, C] h
  have hinv : ∀ {ρ' : Valuation} {m : TShape},
      QuotBaseLE ρ' m (.forallE (.bvar 3) (.forallE (.bvar 4)
        (.forallE (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))
          (.app (.app (.app (.const eqName [v₁]) (.bvar 4)) (.app (.bvar 3) (.bvar 2)))
            (.app (.bvar 3) (.bvar 1)))))) ↔
      QuotBaseLE ρ' m (.forallE (.bvar 3) (.forallE (.bvar 4)
        (.forallE (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))
          (.app (.app (.app (.const eqName [v₂]) (.bvar 4)) (.app (.bvar 3) (.bvar 2)))
            (.app (.bvar 3) (.bvar 1)))))) := by
    intro ρ' m
    constructor <;> (
      intro h; cases h with
      | bot hb => exact .bot hb
      | forallE hb1 hb1' hd1 h1 hle1 =>
        refine .forallE hb1 hb1' hd1 (fun x1 hx1 => ?_) hle1
        cases h1 x1 hx1 with
        | bot hb => exact .bot hb
        | forallE hb2 hb2' hd2 h2 hle2 =>
          refine .forallE hb2 hb2' hd2 (fun x2 hx2 => ?_) hle2
          cases h2 x2 hx2 with
          | bot hb => exact .bot hb
          | forallE hb3 hb3' hd3 h3 hle3 =>
            exact .forallE hb3 hb3' hd3 (fun x3 hx3 => .bot (heq_bot (h3 x3 hx3))) hle3)
  unfold canonicalQuotLiftType
  simp only [Expr.instL, VLevel.inst]
  constructor <;> (
    intro h; cases h with
    | bot hb => exact .bot hb
    | forallE hb1 hb1' hd1 h1 hle1 =>
      refine .forallE (by first | exact hsort_u.1 hb1 | exact hsort_u.2 hb1)
        (by first | exact hsort_u.1 hb1' | exact hsort_u.2 hb1') hd1 (fun x1 hx1 => ?_) hle1
      cases h1 x1 hx1 with
      | bot hb => exact .bot hb
      | forallE hb2 hb2' hd2 h2 hle2 =>
        refine .forallE hb2 hb2' hd2 (fun x2 hx2 => ?_) hle2
        cases h2 x2 hx2 with
        | bot hb => exact .bot hb
        | forallE hb3 hb3' hd3 h3 hle3 =>
          refine .forallE (by first | exact hsort_v.1 hb3 | exact hsort_v.2 hb3)
            (by first | exact hsort_v.1 hb3' | exact hsort_v.2 hb3') hd3 (fun x3 hx3 => ?_) hle3
          cases h3 x3 hx3 with
          | bot hb => exact .bot hb
          | forallE hb4 hb4' hd4 h4 hle4 =>
            refine .forallE hb4 hb4' hd4 (fun x4 hx4 => ?_) hle4
            cases h4 x4 hx4 with
            | bot hb => exact .bot hb
            | forallE hb5 hb5' hd5 h5 hle5 =>
              refine .forallE (by first | exact hinv.1 hb5 | exact hinv.2 hb5)
                (by first | exact hinv.1 hb5' | exact hinv.2 hb5') hd5 (fun x5 hx5 => ?_) hle5
              cases h5 x5 hx5 with
              | bot hb => exact .bot hb
              | forallE hb6 hb6' hd6 h6 hle6 =>
                exact .forallE
                  (by first | exact (QuotBaseLE.quot_app2_congr hu).1 hb6 | exact (QuotBaseLE.quot_app2_congr hu).2 hb6)
                  (by first | exact (QuotBaseLE.quot_app2_congr hu).1 hb6' | exact (QuotBaseLE.quot_app2_congr hu).2 hb6')
                  hd6 h6 hle6)

theorem QuotExtra.quot_congr {u₁ u₂ : VLevel} (hu : u₁ ≈ u₂) {m : TShape} :
    QuotExtra m quotName [u₁] ↔ QuotExtra m quotName [u₂] := by
  constructor <;> (
    intro h
    generalize hcn : quotName = cn at h
    cases h with
    | quot hm' ht ha hf =>
      exact .quot hm' ht (by first | exact (PureLE.quotientType_congr hu).1 ha | exact (PureLE.quotientType_congr hu).2 ha) hf
    | quotMk _ _ _ _ => exact absurd hcn quot_names_ne_1)

theorem QuotExtra.quotMk_congr {u₁ u₂ : VLevel} (hu : u₁ ≈ u₂) {m : TShape} :
    QuotExtra m quotMkName [u₁] ↔ QuotExtra m quotMkName [u₂] := by
  constructor <;> (
    intro h
    generalize hcn : quotMkName = cn at h
    cases h with
    | quot _ _ _ _ => exact absurd hcn.symm quot_names_ne_1
    | quotMk hm' ht ha hf =>
      exact .quotMk hm' ht (by first | exact (QuotBaseLE.quotMkType_congr hu).1 ha | exact (QuotBaseLE.quotMkType_congr hu).2 ha) hf)

theorem QuotExtra.quotLift_congr {u₁ u₂ v₁ v₂ : VLevel} (hu : u₁ ≈ u₂) (hv : v₁ ≈ v₂) {m : TShape} :
    QuotExtra m quotLiftName [u₁, v₁] ↔ QuotExtra m quotLiftName [u₂, v₂] := by
  constructor <;> (
    intro h
    generalize hcn : quotLiftName = cn at h
    cases h with
    | quotLift hm' ht ha hf =>
      exact .quotLift hm' ht (by first | exact (QuotBaseLE.quotLiftType_congr hu hv).1 ha | exact (QuotBaseLE.quotLiftType_congr hu hv).2 ha) hf)

/-! ### All 9 pure-`Spec` `UniverseObservation.Graph` laws for `QuotLE natOn` -/

theorem QuotLE.graph_lower {natOn : Bool} {ρ : Valuation} {m n : TShape} {x : Expr}
    (hle : m ≤ n) (h : QuotLE natOn ρ n x) : QuotLE natOn ρ m x :=
  LE_InterpWith.mono QuotConst.mono hle h

theorem QuotLE.graph_raise {natOn : Bool} {ρ σ : Valuation} {m : TShape} {x : Expr}
    (hρ : ρ.LE σ) (h : QuotLE natOn ρ m x) : QuotLE natOn σ m x :=
  LE_InterpWith.mono_l hρ h

theorem QuotLE.graph_sort {natOn : Bool} (ρ : Valuation) (l : VLevel) :
    QuotLE natOn ρ (TShape.sort (vlevelNonZero l)) (.sort l) :=
  .sort (TShape.le_refl _)

theorem QuotLE.graph_bound {natOn : Bool} {ρ : Valuation} {m : TShape} {l : VLevel}
    (h : QuotLE natOn ρ m (.sort l)) : m ≤ TShape.sort (vlevelNonZero l) :=
  LE_InterpWith.sort_le h

theorem QuotLE.graph_input {natOn : Bool} {ρ : Valuation} {m : TShape} {B v : Expr}
    (h : QuotLE natOn ρ m (B.inst v)) :
    ∃ x, QuotLE natOn (ρ.push x) m B ∧ QuotLE natOn ρ x v :=
  (LE_InterpWith.inst_iff QuotConst.mono QuotConst.compat_join).1 h

theorem QuotLE.graph_single {natOn : Bool} {ρ : Valuation} {n : Nat}
    {a x m : WShape n} {A B : Expr}
    (ha : QuotLE natOn ρ a.T A) (hx : x.HasType a)
    (hm : QuotLE natOn (ρ.push x.T) m.T B) :
    QuotLE natOn ρ (WShape.forallE a (WShapeFun.single x m)).T (.forallE A B) :=
  LE_InterpWith.forallE_single ha hx hm

theorem QuotLE.graph_head {natOn : Bool} {ρ : Valuation} {A B : Expr} {m : WShape 0}
    (h : QuotLE natOn ρ m.T (.forallE A B)) : m = WShape.bot :=
  LE_InterpWith.forallE_shape_cases0 h

theorem QuotLE.graph_next {natOn : Bool} {ρ : Valuation} {A B : Expr} {n : Nat}
    {m : WShape (n + 1)} (h : QuotLE natOn ρ m.T (.forallE A B)) (hm : m.HasType WShape.type) :
    m = WShape.bot ∨ ∃ d f, m = WShape.forallE d f ∧ WShape.HasTypePi f d true :=
  LE_InterpWith.forallE_shape_casesS h hm

theorem QuotLE.graph_openProduct {natOn : Bool} {ρ : Valuation} {n : Nat}
    {a : WShape n} {f : WShapeFun n} {A B : Expr}
    (h : QuotLE natOn ρ (WShape.forallE a f).T (.forallE A B)) :
    QuotLE natOn ρ a.T A ∧ ∀ x : WShape n, QuotLE natOn (ρ.push x.T) (f.app x).T B :=
  LE_InterpWith.forallE_inv' QuotConst.mono h

/-! ### Application inversion, realization, and `quotEqn_sound` -/

theorem QuotLE.quot_fun {natOn : Bool} {ρ : Valuation} {u : VLevel} {m : TShape}
    (h : QuotLE natOn ρ m (.const quotName [u])) : QuotConstFun m := by
  generalize he : Expr.const quotName [u] = e at h
  cases h with
  | bot hb =>
    intro mα mr
    have h1 := TShape.app_mono hb (TShape.le_refl mα); rw [TShape.app_bot_l] at h1
    have h2 := TShape.app_mono h1 (TShape.le_refl mr); rw [TShape.app_bot_l] at h2
    exact TShape.le_trans h2 (TShape.bot_le _)
  | const hc =>
    obtain ⟨rfl, rfl⟩ := Expr.const.inj he
    have hc' := (QuotConst.quot_iff (Or.inl rfl)).1 hc
    generalize hcn : quotName = cn at hc'
    cases hc' with
    | quot hm' _ _ hf => exact hf.mono hm'
    | quotMk _ _ _ _ => exact absurd hcn quot_names_ne_1
  | bvar _ | sort _ | app _ _ _ | lam _ _ _ _ | forallE _ _ _ _ _ => cases he

theorem QuotLE.quotMk_fun {natOn : Bool} {ρ : Valuation} {u : VLevel} {m : TShape}
    (h : QuotLE natOn ρ m (.const quotMkName [u])) : QuotMkFun m := by
  generalize he : Expr.const quotMkName [u] = e at h
  cases h with
  | bot hb =>
    intro mα mr mx
    have h1 := TShape.app_mono hb (TShape.le_refl mα); rw [TShape.app_bot_l] at h1
    have h2 := TShape.app_mono h1 (TShape.le_refl mr); rw [TShape.app_bot_l] at h2
    have h3 := TShape.app_mono h2 (TShape.le_refl mx); rw [TShape.app_bot_l] at h3
    exact TShape.le_trans h3 (TShape.bot_le _)
  | const hc =>
    obtain ⟨rfl, rfl⟩ := Expr.const.inj he
    have hc' := (QuotConst.quot_iff (Or.inr (Or.inl rfl))).1 hc
    generalize hcn : quotMkName = cn at hc'
    cases hc' with
    | quotMk hm' _ _ hf => exact hf.mono hm'
    | quot _ _ _ _ => exact absurd hcn.symm quot_names_ne_1
  | bvar _ | sort _ | app _ _ _ | lam _ _ _ _ | forallE _ _ _ _ _ => cases he

theorem QuotLE.quotLift_fun {natOn : Bool} {ρ : Valuation} {u v : VLevel} {m : TShape}
    (h : QuotLE natOn ρ m (.const quotLiftName [u, v])) : QuotLiftFun m := by
  generalize he : Expr.const quotLiftName [u, v] = e at h
  cases h with
  | bot hb =>
    intro mα mr mβ mf mh mq
    have h1 := TShape.app_mono hb (TShape.le_refl mα); rw [TShape.app_bot_l] at h1
    have h2 := TShape.app_mono h1 (TShape.le_refl mr); rw [TShape.app_bot_l] at h2
    have h3 := TShape.app_mono h2 (TShape.le_refl mβ); rw [TShape.app_bot_l] at h3
    have h4 := TShape.app_mono h3 (TShape.le_refl mf); rw [TShape.app_bot_l] at h4
    have h5 := TShape.app_mono h4 (TShape.le_refl mh); rw [TShape.app_bot_l] at h5
    have h6 := TShape.app_mono h5 (TShape.le_refl mq); rw [TShape.app_bot_l] at h6
    exact TShape.le_trans h6 (TShape.bot_le _)
  | const hc =>
    obtain ⟨rfl, rfl⟩ := Expr.const.inj he
    have hc' := (QuotConst.quot_iff (Or.inr (Or.inr rfl))).1 hc
    generalize hcn : quotLiftName = cn at hc'
    cases hc' with
    | quotLift hm' _ _ hf => exact hf.mono hm'
  | bvar _ | sort _ | app _ _ _ | lam _ _ _ _ | forallE _ _ _ _ _ => cases he

theorem QuotLE.quot_app2_inv {natOn : Bool} {ρ : Valuation} {u : VLevel} {m : TShape} {α r : Expr}
    (h : QuotLE natOn ρ m (.app (.app (.const quotName [u]) α) r)) :
    m ≤ TShape.bot ∨ ∃ mα, QuotLE natOn ρ mα α ∧ m ≤ encQuotT mα := by
  have app_bot : ∀ {f a : TShape}, f ≤ TShape.bot → TShape.app f a ≤ TShape.bot := fun {f a} hf => by
    have := TShape.app_mono hf (TShape.le_refl a); rwa [TShape.app_bot_l] at this
  cases h with
  | bot hb => exact Or.inl hb
  | app h1 hr h2 =>
    cases h1 with
    | bot hb => exact Or.inl (TShape.le_trans h2 (app_bot hb))
    | app h0 hα h1le =>
      have hfun := QuotLE.quot_fun h0
      refine Or.inr ⟨_, hα, TShape.le_trans h2 (TShape.le_trans
        (TShape.app_mono h1le (TShape.le_refl _)) (hfun _ _))⟩

theorem QuotLE.quotMk_app3_inv {natOn : Bool} {ρ : Valuation} {u : VLevel} {m : TShape} {α r a : Expr}
    (h : QuotLE natOn ρ m (.app (.app (.app (.const quotMkName [u]) α) r) a)) :
    m ≤ TShape.bot ∨ ∃ ma, QuotLE natOn ρ ma a ∧ m ≤ encQuotMkT ma := by
  have app_bot : ∀ {f a : TShape}, f ≤ TShape.bot → TShape.app f a ≤ TShape.bot := fun {f a} hf => by
    have := TShape.app_mono hf (TShape.le_refl a); rwa [TShape.app_bot_l] at this
  cases h with
  | bot hb => exact Or.inl hb
  | app h2 ha h3 =>
    cases h2 with
    | bot hb => exact Or.inl (TShape.le_trans h3 (app_bot hb))
    | app h1 hr h2le =>
      cases h1 with
      | bot hb => exact Or.inl (TShape.le_trans h3 (app_bot (TShape.le_trans h2le (app_bot hb))))
      | app h0 hα h1le =>
        have hfun := QuotLE.quotMk_fun h0
        refine Or.inr ⟨_, ha, TShape.le_trans h3 (TShape.le_trans
          (TShape.app_mono (TShape.le_trans h2le (TShape.app_mono h1le (TShape.le_refl _)))
            (TShape.le_refl _)) (hfun _ _ _))⟩

theorem QuotLE.quotLift_app6_inv {natOn : Bool} {ρ : Valuation} {u v : VLevel} {m : TShape}
    {α r β f h q : Expr}
    (hm : QuotLE natOn ρ m
      (.app (.app (.app (.app (.app (.app (.const quotLiftName [u, v]) α) r) β) f) h) q)) :
    m ≤ TShape.bot ∨
    ∃ mf mq, QuotLE natOn ρ mf f ∧ QuotLE natOn ρ mq q ∧ m ≤ quotLiftBound mf mq := by
  have app_bot : ∀ {f a : TShape}, f ≤ TShape.bot → TShape.app f a ≤ TShape.bot := fun {f a} hf => by
    have := TShape.app_mono hf (TShape.le_refl a); rwa [TShape.app_bot_l] at this
  cases hm with
  | bot hb => exact Or.inl hb
  | app h5 hq h6 =>
    cases h5 with
    | bot hb => exact Or.inl (TShape.le_trans h6 (app_bot hb))
    | app h4 hh h5le =>
      cases h4 with
      | bot hb => exact Or.inl (TShape.le_trans h6 (app_bot (TShape.le_trans h5le (app_bot hb))))
      | app h3 hf h4le =>
        cases h3 with
        | bot hb =>
          exact Or.inl (TShape.le_trans h6 (app_bot (TShape.le_trans h5le
            (app_bot (TShape.le_trans h4le (app_bot hb))))))
        | app h2 hβ h3le =>
          cases h2 with
          | bot hb =>
            exact Or.inl (TShape.le_trans h6 (app_bot (TShape.le_trans h5le
              (app_bot (TShape.le_trans h4le (app_bot (TShape.le_trans h3le (app_bot hb))))))))
          | app h1 hr h2le =>
            cases h1 with
            | bot hb =>
              exact Or.inl (TShape.le_trans h6 (app_bot (TShape.le_trans h5le
                (app_bot (TShape.le_trans h4le (app_bot (TShape.le_trans h3le
                  (app_bot (TShape.le_trans h2le (app_bot hb))))))))))
            | app h0 hα h1le =>
              have hfun := QuotLE.quotLift_fun h0
              have hle_all := TShape.le_trans h6 (TShape.app_mono
                (TShape.le_trans h5le (TShape.app_mono
                  (TShape.le_trans h4le (TShape.app_mono
                    (TShape.le_trans h3le (TShape.app_mono
                      (TShape.le_trans h2le (TShape.app_mono h1le (TShape.le_refl _)))
                      (TShape.le_refl _)))
                    (TShape.le_refl _)))
                  (TShape.le_refl _)))
                (TShape.le_refl _))
              exact Or.inr ⟨_, _, hf, hq, TShape.le_trans hle_all (hfun _ _ _ _ _ _)⟩

private theorem wbot_le_bot {n : Nat} : (WShape.bot (n := n)).T ≤ TShape.bot :=
  (TShape.LE.def (Nat.le_refl n) (Nat.zero_le n)).2 (by
    dsimp only [TShape.bot, WShape.T]; rw [WShape.lift_self, WShape.lift_bot]; exact WShape.le_refl _)

private theorem wbot_le {n : Nat} (x : TShape) : (WShape.bot (n := n)).T ≤ x :=
  TShape.le_trans wbot_le_bot (TShape.bot_le x)

private theorem wsort_le_sort {n : Nat} {r : Bool} : (WShape.sort (n := n) r).T ≤ TShape.sort r :=
  (TShape.LE.def (Nat.le_refl n) (Nat.zero_le n)).2 (by
    dsimp only [TShape.sort, WShape.T]; rw [WShape.lift_self, WShape.lift_sort]; exact WShape.le_refl _)

/-- Realization of `Quot.{u}` at any `mα : aα ≤ ⟦Sort u⟧`, reaching `encQuotT mα`. -/
theorem quot_realize {u : VLevel} {aα mα : TShape}
    (haα : PureLE Valuation.nil aα (.sort u)) (hmα : mα.HasType aα) (mr : TShape) :
    ∃ f_q : TShape,
      QuotBaseLE Valuation.nil f_q (.const quotName [u]) ∧
      encQuotT mα ≤ TShape.app (TShape.app f_q mα) mr := by
  have hmα_ty : mα.HasType TShape.type :=
    (TShape.HasType.mono_r (LE_InterpWith.sort_le haα) TShape.HasType.sort_type hmα).toType
  let K := max (mα.1 + 2) aα.1
  have hmα2K : mα.1 + 2 ≤ K := Nat.le_max_left _ _
  have hmαK : mα.1 ≤ K := Nat.le_trans (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)) hmα2K
  have haαK : aα.1 ≤ K := Nat.le_max_right _ _
  -- Rank K
  let qW : WShape K := (encQuot mα.2).lift K hmα2K
  have hqW_ty : qW.HasType WShape.type := by
    have h0 := encQuot_hasType_type_iff.2 ((TShape.HasType.def (Nat.le_refl mα.1) (Nat.zero_le mα.1)).1 hmα_ty |>
      fun h => by dsimp only [TShape.type, TShape.sort] at h; rwa [WShape.lift_self, WShape.lift_sort] at h)
    simpa [WShape.type, WShape.lift_sort] using (WShape.HasType.lift_iff hmα2K).2 h0
  -- Rank K + 1 (binder r : α → α → Prop, approximated by bot)
  let v1 : WShape (K + 1) := WShape.lam' (WShapeFun.single WShape.bot qW)
  let t1 : WShape (K + 1) := WShape.forallE WShape.bot (WShapeFun.single WShape.bot WShape.type)
  have hv1 : v1.HasType t1 :=
    WShape.HasType.lam'_single (WShape.HasType.bot_iff.2 WShape.HasType.bot_sort) hqW_ty
  have ht1 : PureLE (Valuation.nil.push mα) t1.T
      (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
        (.sort (Revision.quotSort .v438 u))) :=
    LE_InterpWith.forallE_single (.bot wbot_le_bot)
      (WShape.HasType.bot_iff.2 WShape.HasType.bot_sort)
      (.sort (by rw [v438_quotSort_nonZero]; exact wsort_le_sort))
  -- Rank K + 2 (binder α : Sort u)
  let mαW1 : WShape (K + 1) := mα.2.lift (K + 1) (Nat.le_trans hmαK (Nat.le_succ K))
  let aαW1 : WShape (K + 1) := aα.2.lift (K + 1) (Nat.le_trans haαK (Nat.le_succ K))
  have hmαW1 : mαW1.HasType aαW1 := (TShape.HasType.def _ _).1 hmα
  let v2 : WShape (K + 2) := WShape.lam' (WShapeFun.single mαW1 v1)
  let t2 : WShape (K + 2) := WShape.forallE aαW1 (WShapeFun.single mαW1 t1)
  have hv2 : v2.HasType t2 := WShape.HasType.lam'_single hmαW1 hv1
  have ht2 : PureLE Valuation.nil t2.T ((Revision.quotientType .v438).instL [u]) := by
    unfold Revision.quotientType
    simp only [Expr.instL, VLevel.inst, Revision.quotSort_inst]
    exact LE_InterpWith.forallE_single (haα.mono PureConst.mono (TShape.lift_eqv _).2) hmαW1
      (ht1.mono_l ((Valuation.LE.refl _).push (TShape.lift_eqv _).1))
  have hfun : QuotConstFun v2.T := by
    intro xα xr
    by_cases h1 : mαW1.T ≤ xα
    · have ha1 : TShape.app v2.T xα ≤ v1.T := (TShape.app_lam'_single_le xα).1 h1
      have ha2 : TShape.app (TShape.app v2.T xα) xr ≤ qW.T :=
        TShape.le_trans (TShape.app_mono ha1 (TShape.le_refl xr))
          ((TShape.app_lam'_single_le xr).1 (wbot_le xr))
      have hq_le : qW.T ≤ encQuotT mα := (TShape.lift_eqv hmα2K).2
      have hm_le : mα ≤ xα := TShape.le_trans (TShape.lift_eqv _).1 h1
      exact TShape.le_trans ha2 (TShape.le_trans hq_le (encQuotT_mono hm_le))
    · have ha1 : TShape.app v2.T xα ≤ TShape.bot := (TShape.app_lam'_single_le xα).2 h1
      have ha2 := TShape.app_mono ha1 (TShape.le_refl xr); rw [TShape.app_bot_l] at ha2
      exact TShape.le_trans ha2 (TShape.bot_le _)
  have hge : encQuotT mα ≤ TShape.app (TShape.app v2.T mα) mr := by
    have h1 : v1.T ≤ TShape.app v2.T mα :=
      TShape.le_trans TShape.le_app_lam'_single (TShape.app_mono (TShape.le_refl _) (TShape.lift_eqv _).2)
    have h2 : qW.T ≤ TShape.app (TShape.app v2.T mα) mr :=
      TShape.le_trans TShape.le_app_lam'_single (TShape.app_mono h1 (wbot_le mr))
    exact TShape.le_trans (TShape.lift_eqv hmα2K).1 h2
  exact ⟨v2.T, .const (.quot (TShape.le_refl _) (TShape.HasType.T_iff.2 hv2) ht2 hfun), hge⟩

/-- Realization of `Quot.mk.{u}` at any `mα : aα ≤ ⟦Sort u⟧` and `ma : mα`, reaching `encQuotMkT ma`. -/
theorem quotMk_realize {u : VLevel} {aα mα ma : TShape}
    (haα : PureLE Valuation.nil aα (.sort u)) (hmα : mα.HasType aα)
    (hma : ma.HasType mα) (mr : TShape) :
    ∃ f_mk : TShape,
      QuotExtra f_mk quotMkName [u] ∧
      encQuotMkT ma ≤ TShape.app (TShape.app (TShape.app f_mk mα) mr) ma := by
  have hmα_ty : mα.HasType TShape.type :=
    (TShape.HasType.mono_r (LE_InterpWith.sort_le haα) TShape.HasType.sort_type hmα).toType
  let K := max (max (mα.1 + 2) (ma.1 + 2)) aα.1
  have hmα2K : mα.1 + 2 ≤ K := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hma2K : ma.1 + 2 ≤ K := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hmαK : mα.1 ≤ K := Nat.le_trans (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)) hmα2K
  have hmaK : ma.1 ≤ K := Nat.le_trans (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)) hma2K
  have haαK : aα.1 ≤ K := Nat.le_max_right _ _
  -- Rank K
  let maW : WShape K := ma.2.lift K hmaK
  let mαW : WShape K := mα.2.lift K hmαK
  let mkW : WShape K := (encQuotMk ma.2).lift K hma2K
  let qW : WShape K := (encQuot mα.2).lift K hmα2K
  have hmaW : maW.HasType mαW := (TShape.HasType.def hmaK hmαK).1 hma
  have hmkW : mkW.HasType qW := (TShape.HasType.def hma2K hmα2K).1
    (encQuotMkT_hasType_encQuotT_iff.2 ⟨hmα_ty, hma⟩)
  -- Rank K + 1 (binder a : α)
  let v1 : WShape (K + 1) := WShape.lam' (WShapeFun.single maW mkW)
  let t1 : WShape (K + 1) := WShape.forallE mαW (WShapeFun.single maW qW)
  have hv1 : v1.HasType t1 := WShape.HasType.lam'_single hmaW hmkW
  obtain ⟨fq, hfq, hfq_ge⟩ := quot_realize haα hmα TShape.bot
  have ht1 : QuotBaseLE ((Valuation.nil.push mα).push TShape.bot) t1.T
      (.forallE (.bvar 1) (.app (.app (.const quotName [u]) (.bvar 2)) (.bvar 1))) := by
    refine LE_InterpWith.forallE_single (.bvar (TShape.lift_eqv hmαK).2) hmaW ?_
    have hfq' : QuotBaseLE (((Valuation.nil.push mα).push TShape.bot).push maW.T) fq (.const quotName [u]) :=
      (LE_InterpWith.closed_iff (e := .const quotName [u]) trivial).1 hfq
    exact .app (.app hfq' (.bvar (TShape.le_refl mα)) (TShape.le_refl _))
      (.bvar (TShape.le_refl TShape.bot)) (TShape.le_trans (TShape.lift_eqv hmα2K).2 hfq_ge)
  -- Rank K + 2 (binder r : α → α → Prop, approximated by bot)
  let v2 : WShape (K + 2) := WShape.lam' (WShapeFun.single WShape.bot v1)
  let t2 : WShape (K + 2) := WShape.forallE WShape.bot (WShapeFun.single WShape.bot t1)
  have hv2 : v2.HasType t2 :=
    WShape.HasType.lam'_single (WShape.HasType.bot_iff.2 WShape.HasType.bot_sort) hv1
  have ht2 : QuotBaseLE (Valuation.nil.push mα) t2.T
      (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
        (.forallE (.bvar 1) (.app (.app (.const quotName [u]) (.bvar 2)) (.bvar 1)))) :=
    LE_InterpWith.forallE_single (.bot wbot_le_bot)
      (WShape.HasType.bot_iff.2 WShape.HasType.bot_sort)
      (ht1.mono_l ((Valuation.LE.refl _).push (TShape.bot_le _)))
  -- Rank K + 3 (binder α : Sort u)
  let mαW2 : WShape (K + 2) := mα.2.lift (K + 2) (Nat.le_trans hmαK (Nat.le_trans (Nat.le_succ K) (Nat.le_succ _)))
  let aαW2 : WShape (K + 2) := aα.2.lift (K + 2) (Nat.le_trans haαK (Nat.le_trans (Nat.le_succ K) (Nat.le_succ _)))
  have hmαW2 : mαW2.HasType aαW2 := (TShape.HasType.def _ _).1 hmα
  let v3 : WShape (K + 3) := WShape.lam' (WShapeFun.single mαW2 v2)
  let t3 : WShape (K + 3) := WShape.forallE aαW2 (WShapeFun.single mαW2 t2)
  have hv3 : v3.HasType t3 := WShape.HasType.lam'_single hmαW2 hv2
  have ht3 : QuotBaseLE Valuation.nil t3.T (canonicalQuotMkType.instL [u]) := by
    unfold canonicalQuotMkType
    simp only [Expr.instL, VLevel.inst]
    exact LE_InterpWith.forallE_single (haα.to_quotBaseLE.mono QuotBaseConst.mono (TShape.lift_eqv _).2) hmαW2
      (ht2.mono_l ((Valuation.LE.refl _).push (TShape.lift_eqv _).1))
  have hfun : QuotMkFun v3.T := by
    intro xα xr xa
    by_cases h1 : mαW2.T ≤ xα
    · have ha1 : TShape.app v3.T xα ≤ v2.T := (TShape.app_lam'_single_le xα).1 h1
      have ha2 : TShape.app (TShape.app v3.T xα) xr ≤ v1.T :=
        TShape.le_trans (TShape.app_mono ha1 (TShape.le_refl xr))
          ((TShape.app_lam'_single_le xr).1 (wbot_le xr))
      by_cases h3 : maW.T ≤ xa
      · have ha3 : TShape.app (TShape.app (TShape.app v3.T xα) xr) xa ≤ mkW.T :=
          TShape.le_trans (TShape.app_mono ha2 (TShape.le_refl xa)) ((TShape.app_lam'_single_le xa).1 h3)
        exact TShape.le_trans ha3
          (TShape.le_trans (TShape.lift_eqv hma2K).2
            (encQuotMkT_mono (TShape.le_trans (TShape.lift_eqv hmaK).1 h3)))
      · have ha3 : TShape.app (TShape.app (TShape.app v3.T xα) xr) xa ≤ TShape.bot :=
          TShape.le_trans (TShape.app_mono ha2 (TShape.le_refl xa)) ((TShape.app_lam'_single_le xa).2 h3)
        exact TShape.le_trans ha3 (TShape.bot_le _)
    · have ha1 : TShape.app v3.T xα ≤ TShape.bot := (TShape.app_lam'_single_le xα).2 h1
      have ha2 := TShape.app_mono ha1 (TShape.le_refl xr); rw [TShape.app_bot_l] at ha2
      have ha3 := TShape.app_mono ha2 (TShape.le_refl xa); rw [TShape.app_bot_l] at ha3
      exact TShape.le_trans ha3 (TShape.bot_le _)
  have hge : encQuotMkT ma ≤ TShape.app (TShape.app (TShape.app v3.T mα) mr) ma := by
    have h1 : v2.T ≤ TShape.app v3.T mα :=
      TShape.le_trans TShape.le_app_lam'_single (TShape.app_mono (TShape.le_refl _) (TShape.lift_eqv _).2)
    have h2 : v1.T ≤ TShape.app (TShape.app v3.T mα) mr :=
      TShape.le_trans TShape.le_app_lam'_single (TShape.app_mono h1 (wbot_le mr))
    have h3 : mkW.T ≤ TShape.app (TShape.app (TShape.app v3.T mα) mr) ma :=
      TShape.le_trans TShape.le_app_lam'_single (TShape.app_mono h2 (TShape.lift_eqv hmaK).2)
    exact TShape.le_trans (TShape.lift_eqv hma2K).1 h3
  exact ⟨v3.T, .quotMk (TShape.le_refl _) (TShape.HasType.T_iff.2 hv3) ht3 hfun, hge⟩

/-- Helper: typing `TShape.app mf mx : mβ` when `mf : af ≤ ⟦α → β⟧` and `mβ : Type`. -/
theorem app_arrow_typed {natOn : Bool} {ρ : Valuation} {mα mβ af mf : TShape}
    (hmβ_ty : mβ.HasType TShape.type)
    (haf : QuotLE natOn (((ρ.push mα).push TShape.bot).push mβ) af (.forallE (.bvar 2) (.bvar 1)))
    (hmf : mf.HasType af) (mx : TShape) :
    (TShape.app mf mx).HasType mβ := by
  by_cases hmb : mf ≤ TShape.bot
  · have h1 := TShape.app_mono hmb (TShape.le_refl mx); rw [TShape.app_bot_l] at h1
    exact TShape.HasType.mono_equiv (TShape.bot_le _) h1 (TShape.HasType.bot_iff.2 hmβ_ty)
  · rcases af with ⟨na, wa⟩
    cases na with
    | zero =>
      have hab : wa = WShape.bot := LE_InterpWith.forallE_shape_cases0 haf
      subst hab; exact absurd (hmf.bot_r wbot_le_bot) hmb
    | succ k =>
      rcases LE_InterpWith.forallE_shape_casesS haf (by
        have h := (TShape.HasType.def (Nat.le_refl (k + 1)) (Nat.zero_le (k + 1))).1 hmf.isType
        dsimp only [TShape.type, TShape.sort] at h; rwa [WShape.lift_self, WShape.lift_sort] at h) with rfl | ⟨d, f, rfl, _⟩
      · exact absurd (hmf.bot_r wbot_le_bot) hmb
      · rcases TShape.HasType.forallE_inv hmf with hfb | ⟨ng, g, hnz, rfl, hlam⟩
        · exact absurd hfb hmb
        · let K := max (max ng k) mx.1
          have hng : ng ≤ K := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
          have hk : k ≤ K := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
          have hmx : mx.1 ≤ K := Nat.le_max_right _ _
          have hmax : max ng k ≤ K := Nat.le_max_left _ _
          have hlamK : WShape.HasTypeLam (g.lift K hng) (d.lift K hk) (f.lift K hk) := by
            have h := (Shape.HasType.lift_iff (n := max ng k + 1) (m := K + 1)
              (x := ShapeS.lam (g.lift (max ng k) (Nat.le_max_left _ _)).1)
              (a := ShapeS.forallE (d.lift (max ng k) (Nat.le_max_right _ _)).1
                (f.lift (max ng k) (Nat.le_max_right _ _)).1)
              (Nat.succ_le_succ hmax)).2 (Shape.HasType.lam_forallE_iff.2 hlam)
            have h' := Shape.HasType.lam_forallE_iff.1 h
            have hgK : ShapeFun.lift (Shape.lift K) (g.lift (max ng k) (Nat.le_max_left _ _)).1 =
                (g.lift K hng).1 := congrArg Subtype.val (WShapeFun.lift_lift (Nat.le_max_left _ _) hmax)
            have hdK : (d.lift (max ng k) (Nat.le_max_right _ _)).1.lift K =
                (d.lift K hk).1 := congrArg Subtype.val (WShape.lift_lift (Nat.le_max_right _ _) hmax)
            have hfK : ShapeFun.lift (Shape.lift K) (f.lift (max ng k) (Nat.le_max_right _ _)).1 =
                (f.lift K hk).1 := congrArg Subtype.val (WShapeFun.lift_lift (Nat.le_max_right _ _) hmax)
            rwa [hgK, hdK, hfK] at h'
          let mxK : WShape K := mx.2.lift K hmx
          have happ_ht : ((g.lift K hng).app mxK).T.HasType ((f.lift K hk).app mxK).T :=
            TShape.HasType.T_iff.2 (WShape.HasType.app_lam hlamK mxK)
          have hf_le_mβ : ((f.lift K hk).app mxK).T ≤ mβ := by
            obtain ⟨x0, y0, hm0, _, heq0, _⟩ := (f.lift K hk).2.app_spec mxK.2
            obtain ⟨⟨ox, oy⟩, hom, hpair⟩ := List.mem_map.1 hm0
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
            have hwo := f.2.2 (ox, oy) hom
            let oxw : WShape k := ⟨ox, hwo.1⟩
            let oyw : WShape k := ⟨oy, hwo.2⟩
            have heq' : (f.lift K hk).app mxK = oyw.lift K hk := Subtype.ext heq0
            rw [heq']
            have h2 := LE_InterpWith.bvar_iff.1 ((LE_InterpWith.forallE_inv' QuotConst.mono haf).2 oxw)
            exact TShape.le_trans (TShape.lift_eqv hk).2
              (TShape.le_trans (WShape.le_to_T (WShapeFun.app_of_mem (x := oxw) (y := oyw) hom)) h2)
          have happ_eqv := TShape.app_lam_eqv (g.lift K hng) ((WShapeFun.nonZero_lift_iff hng).2 hnz) mxK
          have hglift := TShape.lift_eqv (x := WShape.lam g hnz) (Nat.succ_le_succ hng)
          have happ_le : TShape.app (WShape.lam g hnz).T mx ≤ ((g.lift K hng).app mxK).T :=
            TShape.le_trans (TShape.app_mono hglift.1 (TShape.lift_eqv hmx).1) happ_eqv.1
          have happ_ge : ((g.lift K hng).app mxK).T ≤ TShape.app (WShape.lam g hnz).T mx :=
            TShape.le_trans happ_eqv.2 (TShape.app_mono hglift.2 (TShape.lift_eqv hmx).2)
          exact TShape.HasType.mono_equiv happ_ge happ_le (TShape.HasType.mono_r hf_le_mβ hmβ_ty happ_ht)

/-- Realization of `Quot.lift.{u,v}` at well-typed arguments `(mα, mr, mβ, mf, mh, mq)`
where `mq = encQuotMkT ma`, reaching `TShape.app mf ma`. -/
theorem quotLift_realize {u v : VLevel}
    {aα mα aβ mβ af mf ma : TShape} (mr mh : TShape)
    (haα : PureLE Valuation.nil aα (.sort u)) (hmα : mα.HasType aα)
    (haβ : PureLE Valuation.nil aβ (.sort v)) (hmβ : mβ.HasType aβ)
    (haf : PureLE (((Valuation.nil.push mα).push TShape.bot).push mβ) af (.forallE (.bvar 2) (.bvar 1)))
    (hmf : mf.HasType af) (hma : ma.HasType mα) :
    ∃ f_lift : TShape,
      QuotExtra f_lift quotLiftName [u, v] ∧
      TShape.app mf ma ≤
        TShape.app (TShape.app (TShape.app (TShape.app (TShape.app (TShape.app f_lift mα) mr) mβ) mf) mh)
          (encQuotMkT ma) := by
  have hmα_ty : mα.HasType TShape.type :=
    (TShape.HasType.mono_r (LE_InterpWith.sort_le haα) TShape.HasType.sort_type hmα).toType
  have hmβ_ty : mβ.HasType TShape.type :=
    (TShape.HasType.mono_r (LE_InterpWith.sort_le haβ) TShape.HasType.sort_type hmβ).toType
  have haf_q : QuotLE false (((Valuation.nil.push mα).push TShape.bot).push mβ) af (.forallE (.bvar 2) (.bvar 1)) :=
    haf.to_quotBaseLE.to_quotLE
  let r := TShape.app mf ma
  have hr_ty : r.HasType mβ := app_arrow_typed hmβ_ty haf_q hmf ma
  let mq := encQuotMkT ma
  let aq := encQuotT mα
  have hmq_ty : mq.HasType aq := encQuotMkT_hasType_encQuotT_iff.2 ⟨hmα_ty, hma⟩
  let K0 := max (max mα.1 aα.1) (max mβ.1 aβ.1)
  let K1 := max (max mf.1 af.1) (max (max mq.1 aq.1) r.1)
  let K := max K0 K1
  have hK0 : K0 ≤ K := Nat.le_max_left _ _
  have hK1 : K1 ≤ K := Nat.le_max_right _ _
  have hmαK : mα.1 ≤ K := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hK0
  have haαK : aα.1 ≤ K := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hK0
  have hmβK : mβ.1 ≤ K := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hK0
  have haβK : aβ.1 ≤ K := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hK0
  have hmfK : mf.1 ≤ K := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hK1
  have hafK : af.1 ≤ K := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hK1
  have hmqK : mq.1 ≤ K := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))) hK1
  have haqK : aq.1 ≤ K := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))) hK1
  have hrK : r.1 ≤ K := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hK1
  -- Rank K
  let mqW : WShape K := mq.2.lift K hmqK
  let aqW : WShape K := aq.2.lift K haqK
  let rW : WShape K := r.2.lift K hrK
  let mβW : WShape K := mβ.2.lift K hmβK
  have hmqW : mqW.HasType aqW := (TShape.HasType.def hmqK haqK).1 hmq_ty
  have hrW : rW.HasType mβW := (TShape.HasType.def hrK hmβK).1 hr_ty
  -- Rank K + 1 (binder q : Quot.{u} α r)
  let v1 : WShape (K + 1) := WShape.lam' (WShapeFun.single mqW rW)
  let t1 : WShape (K + 1) := WShape.forallE aqW (WShapeFun.single mqW mβW)
  have hv1 : v1.HasType t1 := WShape.HasType.lam'_single hmqW hrW
  obtain ⟨fq, hfq, hfq_ge⟩ := quot_realize haα hmα TShape.bot
  have ht1 : QuotBaseLE (((((Valuation.nil.push mα).push TShape.bot).push mβ).push mf).push TShape.bot) t1.T
      (.forallE (.app (.app (.const quotName [u]) (.bvar 4)) (.bvar 3)) (.bvar 3)) := by
    refine LE_InterpWith.forallE_single ?_ hmqW (.bvar (TShape.lift_eqv hmβK).2)
    have hfq' : QuotBaseLE (((((Valuation.nil.push mα).push TShape.bot).push mβ).push mf).push TShape.bot)
        fq (.const quotName [u]) :=
      (LE_InterpWith.closed_iff (e := .const quotName [u]) trivial).1 hfq
    exact .app (.app hfq' (.bvar (TShape.le_refl mα)) (TShape.le_refl _))
      (.bvar (TShape.le_refl TShape.bot)) (TShape.le_trans (TShape.lift_eqv haqK).2 hfq_ge)
  -- Rank K + 2 (binder h : invTy, approximated by bot)
  let v2 : WShape (K + 2) := WShape.lam' (WShapeFun.single WShape.bot v1)
  let t2 : WShape (K + 2) := WShape.forallE WShape.bot (WShapeFun.single WShape.bot t1)
  have hv2 : v2.HasType t2 :=
    WShape.HasType.lam'_single (WShape.HasType.bot_iff.2 WShape.HasType.bot_sort) hv1
  let invTy : Expr :=
    .forallE (.bvar 3)
      (.forallE (.bvar 4)
        (.forallE (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))
          (.app (.app (.app (.const eqName [v]) (.bvar 4)) (.app (.bvar 3) (.bvar 2)))
            (.app (.bvar 3) (.bvar 1)))))
  have ht2 : QuotBaseLE ((((Valuation.nil.push mα).push TShape.bot).push mβ).push mf) t2.T
      (.forallE invTy (.forallE (.app (.app (.const quotName [u]) (.bvar 4)) (.bvar 3)) (.bvar 3))) :=
    LE_InterpWith.forallE_single (.bot wbot_le_bot)
      (WShape.HasType.bot_iff.2 WShape.HasType.bot_sort)
      (ht1.mono_l ((Valuation.LE.refl _).push (TShape.bot_le _)))
  -- Rank K + 3 (binder f : α → β)
  let mfW2 : WShape (K + 2) := mf.2.lift (K + 2) (Nat.le_trans hmfK (by omega))
  let afW2 : WShape (K + 2) := af.2.lift (K + 2) (Nat.le_trans hafK (by omega))
  have hmfW2 : mfW2.HasType afW2 := (TShape.HasType.def _ _).1 hmf
  let v3 : WShape (K + 3) := WShape.lam' (WShapeFun.single mfW2 v2)
  let t3 : WShape (K + 3) := WShape.forallE afW2 (WShapeFun.single mfW2 t2)
  have hv3 : v3.HasType t3 := WShape.HasType.lam'_single hmfW2 hv2
  have ht3 : QuotBaseLE (((Valuation.nil.push mα).push TShape.bot).push mβ) t3.T
      (.forallE (.forallE (.bvar 2) (.bvar 1))
        (.forallE invTy (.forallE (.app (.app (.const quotName [u]) (.bvar 4)) (.bvar 3)) (.bvar 3)))) :=
    LE_InterpWith.forallE_single (haf.to_quotBaseLE.mono QuotBaseConst.mono (TShape.lift_eqv _).2) hmfW2
      (ht2.mono_l ((Valuation.LE.refl _).push (TShape.lift_eqv _).1))
  -- Rank K + 4 (binder β : Sort v)
  let mβW3 : WShape (K + 3) := mβ.2.lift (K + 3) (Nat.le_trans hmβK (by omega))
  let aβW3 : WShape (K + 3) := aβ.2.lift (K + 3) (Nat.le_trans haβK (by omega))
  have hmβW3 : mβW3.HasType aβW3 := (TShape.HasType.def _ _).1 hmβ
  let v4 : WShape (K + 4) := WShape.lam' (WShapeFun.single mβW3 v3)
  let t4 : WShape (K + 4) := WShape.forallE aβW3 (WShapeFun.single mβW3 t3)
  have hv4 : v4.HasType t4 := WShape.HasType.lam'_single hmβW3 hv3
  have ht4 : QuotBaseLE ((Valuation.nil.push mα).push TShape.bot) t4.T
      (.forallE (.sort v)
        (.forallE (.forallE (.bvar 2) (.bvar 1))
          (.forallE invTy (.forallE (.app (.app (.const quotName [u]) (.bvar 4)) (.bvar 3)) (.bvar 3))))) :=
    LE_InterpWith.forallE_single
      ((LE_InterpWith.closed_iff (e := .sort v) trivial).1 haβ.to_quotBaseLE |>.mono QuotBaseConst.mono (TShape.lift_eqv _).2)
      hmβW3 (ht3.mono_l ((Valuation.LE.refl _).push (TShape.lift_eqv _).1))
  -- Rank K + 5 (binder r : α → α → Prop, approximated by bot)
  let v5 : WShape (K + 5) := WShape.lam' (WShapeFun.single WShape.bot v4)
  let t5 : WShape (K + 5) := WShape.forallE WShape.bot (WShapeFun.single WShape.bot t4)
  have hv5 : v5.HasType t5 :=
    WShape.HasType.lam'_single (WShape.HasType.bot_iff.2 WShape.HasType.bot_sort) hv4
  have ht5 : QuotBaseLE (Valuation.nil.push mα) t5.T
      (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
        (.forallE (.sort v)
          (.forallE (.forallE (.bvar 2) (.bvar 1))
            (.forallE invTy (.forallE (.app (.app (.const quotName [u]) (.bvar 4)) (.bvar 3)) (.bvar 3)))))) :=
    LE_InterpWith.forallE_single (.bot wbot_le_bot)
      (WShape.HasType.bot_iff.2 WShape.HasType.bot_sort)
      (ht4.mono_l ((Valuation.LE.refl _).push (TShape.bot_le _)))
  -- Rank K + 6 (binder α : Sort u)
  let mαW5 : WShape (K + 5) := mα.2.lift (K + 5) (Nat.le_trans hmαK (by omega))
  let aαW5 : WShape (K + 5) := aα.2.lift (K + 5) (Nat.le_trans haαK (by omega))
  have hmαW5 : mαW5.HasType aαW5 := (TShape.HasType.def _ _).1 hmα
  let v6 : WShape (K + 6) := WShape.lam' (WShapeFun.single mαW5 v5)
  let t6 : WShape (K + 6) := WShape.forallE aαW5 (WShapeFun.single mαW5 t5)
  have hv6 : v6.HasType t6 := WShape.HasType.lam'_single hmαW5 hv5
  have ht6 : QuotBaseLE Valuation.nil t6.T (canonicalQuotLiftType.instL [u, v]) := by
    unfold canonicalQuotLiftType
    simp only [Expr.instL, VLevel.inst]
    exact LE_InterpWith.forallE_single (haα.to_quotBaseLE.mono QuotBaseConst.mono (TShape.lift_eqv _).2) hmαW5
      (ht5.mono_l ((Valuation.LE.refl _).push (TShape.lift_eqv _).1))
  have hfun : QuotLiftFun v6.T := by
    intro xα xr xβ xf xh xq
    have ab : ∀ {g a : TShape}, g ≤ TShape.bot → TShape.app g a ≤ TShape.bot := fun {g a} hg => by
      have := TShape.app_mono hg (TShape.le_refl a); rwa [TShape.app_bot_l] at this
    by_cases h1 : mαW5.T ≤ xα
    · have ha1 : TShape.app v6.T xα ≤ v5.T := (TShape.app_lam'_single_le xα).1 h1
      have ha2 : TShape.app (TShape.app v6.T xα) xr ≤ v4.T :=
        TShape.le_trans (TShape.app_mono ha1 (TShape.le_refl xr))
          ((TShape.app_lam'_single_le xr).1 (wbot_le xr))
      by_cases h3 : mβW3.T ≤ xβ
      · have ha3 : TShape.app (TShape.app (TShape.app v6.T xα) xr) xβ ≤ v3.T :=
          TShape.le_trans (TShape.app_mono ha2 (TShape.le_refl xβ)) ((TShape.app_lam'_single_le xβ).1 h3)
        by_cases h4 : mfW2.T ≤ xf
        · have ha4 : TShape.app (TShape.app (TShape.app (TShape.app v6.T xα) xr) xβ) xf ≤ v2.T :=
            TShape.le_trans (TShape.app_mono ha3 (TShape.le_refl xf)) ((TShape.app_lam'_single_le xf).1 h4)
          have ha5 : TShape.app (TShape.app (TShape.app (TShape.app (TShape.app v6.T xα) xr) xβ) xf) xh ≤ v1.T :=
            TShape.le_trans (TShape.app_mono ha4 (TShape.le_refl xh))
              ((TShape.app_lam'_single_le xh).1 (wbot_le xh))
          by_cases h6 : mqW.T ≤ xq
          · have ha6 : TShape.app (TShape.app (TShape.app (TShape.app (TShape.app (TShape.app v6.T xα) xr) xβ) xf) xh) xq ≤ rW.T :=
              TShape.le_trans (TShape.app_mono ha5 (TShape.le_refl xq)) ((TShape.app_lam'_single_le xq).1 h6)
            have hmf_le : mf ≤ xf := TShape.le_trans (TShape.lift_eqv _).1 h4
            have hmq_le : encQuotMkT ma ≤ xq := TShape.le_trans (TShape.lift_eqv hmqK).1 h6
            exact TShape.le_trans ha6 (TShape.le_trans (TShape.lift_eqv hrK).2
              (TShape.le_trans (le_quotLiftBound_encQuotMkT mf ma) (quotLiftBound_mono hmf_le hmq_le)))
          · exact TShape.le_trans (TShape.le_trans (TShape.app_mono ha5 (TShape.le_refl xq))
              ((TShape.app_lam'_single_le xq).2 h6)) (TShape.bot_le _)
        · exact TShape.le_trans (ab (ab (TShape.le_trans (TShape.app_mono ha3 (TShape.le_refl xf))
            ((TShape.app_lam'_single_le xf).2 h4)))) (TShape.bot_le _)
      · exact TShape.le_trans (ab (ab (ab (TShape.le_trans (TShape.app_mono ha2 (TShape.le_refl xβ))
          ((TShape.app_lam'_single_le xβ).2 h3))))) (TShape.bot_le _)
    · exact TShape.le_trans (ab (ab (ab (ab (ab ((TShape.app_lam'_single_le xα).2 h1)))))) (TShape.bot_le _)
  have hge : TShape.app mf ma ≤
      TShape.app (TShape.app (TShape.app (TShape.app (TShape.app (TShape.app v6.T mα) mr) mβ) mf) mh)
        (encQuotMkT ma) := by
    have h1 : v5.T ≤ TShape.app v6.T mα :=
      TShape.le_trans TShape.le_app_lam'_single (TShape.app_mono (TShape.le_refl _) (TShape.lift_eqv _).2)
    have h2 : v4.T ≤ TShape.app (TShape.app v6.T mα) mr :=
      TShape.le_trans TShape.le_app_lam'_single (TShape.app_mono h1 (wbot_le mr))
    have h3 : v3.T ≤ TShape.app (TShape.app (TShape.app v6.T mα) mr) mβ :=
      TShape.le_trans TShape.le_app_lam'_single (TShape.app_mono h2 (TShape.lift_eqv _).2)
    have h4 : v2.T ≤ TShape.app (TShape.app (TShape.app (TShape.app v6.T mα) mr) mβ) mf :=
      TShape.le_trans TShape.le_app_lam'_single (TShape.app_mono h3 (TShape.lift_eqv _).2)
    have h5 : v1.T ≤ TShape.app (TShape.app (TShape.app (TShape.app (TShape.app v6.T mα) mr) mβ) mf) mh :=
      TShape.le_trans TShape.le_app_lam'_single (TShape.app_mono h4 (wbot_le mh))
    have h6 : rW.T ≤ TShape.app (TShape.app (TShape.app (TShape.app (TShape.app (TShape.app v6.T mα) mr) mβ) mf) mh) mq :=
      TShape.le_trans TShape.le_app_lam'_single (TShape.app_mono h5 (TShape.lift_eqv hmqK).2)
    exact TShape.le_trans (TShape.lift_eqv hrK).1 h6
  exact ⟨v6.T, .quotLift (TShape.le_refl _) (TShape.HasType.T_iff.2 hv6) ht6 hfun, hge⟩

/-- Pointwise body-equivalence lift for `LE_InterpWith.lam`. -/
theorem LE_InterpWith.lam_iff_of_body {Const : TShape → Name → List VLevel → Prop}
    {ρ : Valuation} {A B₁ B₂ : Expr}
    (h : ∀ {a x : TShape}, LE_InterpWith Const ρ a A → x.HasType a →
      ∀ {m : TShape}, LE_InterpWith Const (ρ.push x) m B₁ ↔ LE_InterpWith Const (ρ.push x) m B₂) :
    ∀ {m : TShape}, LE_InterpWith Const ρ m (.lam A B₁) ↔ LE_InterpWith Const ρ m (.lam A B₂) := by
  intro m
  constructor <;> (
    intro hm; cases hm with
    | bot hb => exact .bot hb
    | lam ha hd hbody hle =>
      exact .lam ha hd (fun x hx => by
        first | exact (h ha (TShape.HasType.T_iff.2 hx)).1 (hbody x hx)
              | exact (h ha (TShape.HasType.T_iff.2 hx)).2 (hbody x hx)) hle)

/-- Pure expressions (no constants) have identical `LE_InterpWith` for every constant predicate. -/
def NoConst : Expr → Prop
  | .bvar _ | .sort _ | .lit _ => True
  | .const _ _ => False
  | .app f a => NoConst f ∧ NoConst a
  | .lam A b => NoConst A ∧ NoConst b
  | .forallE A B => NoConst A ∧ NoConst B
  | .letE A v b => NoConst A ∧ NoConst v ∧ NoConst b
  | .proj _ _ e => NoConst e

theorem LE_InterpWith.to_pureLE {Const : TShape → Name → List VLevel → Prop}
    {ρ : Valuation} {m : TShape} {e : Expr}
    (hnc : NoConst e) (h : LE_InterpWith Const ρ m e) : PureLE ρ m e := by
  induction h with
  | bot hb => exact .bot hb
  | bvar hb => exact .bvar hb
  | sort hb => exact .sort hb
  | const _ => exact hnc.elim
  | app _ _ hb ihf iha => exact .app (ihf hnc.1) (iha hnc.2) hb
  | lam _ hd _ hle iha ihb => exact .lam (iha hnc.1) hd (fun x hx => ihb x hx hnc.2) hle
  | forallE _ _ hd _ hle ihb ihb' ihbody =>
    exact .forallE (ihb hnc.1) (ihb' hnc.1) hd (fun x hx => ihbody x hx hnc.2) hle

/-- Soundness of `quotEqn` in `QuotLE natOn` for both `natOn = false` and `natOn = true`. -/
theorem quotEqn_sound {natOn : Bool} {u v : VLevel} {ρ : Valuation} {m : TShape} :
    (QuotLE natOn ρ m (quotEqn.lhs.instL [u, v]) ↔ QuotLE natOn ρ m (quotEqn.rhs.instL [u, v])) ∧
    (QuotLE natOn ρ m (quotEqn.lhs.instL [u, v]) →
      QuotTyped natOn ρ m (quotEqn.lhs.instL [u, v]) (quotEqn.type.instL [u, v])) := by
  have hiff : ∀ {m' : TShape},
      QuotLE natOn ρ m' (quotEqn.lhs.instL [u, v]) ↔ QuotLE natOn ρ m' (quotEqn.rhs.instL [u, v]) := by
    unfold quotEqn quotTel quotLiftRedex Expr.lamTel
    simp only [Expr.instL, VLevel.inst]
    refine LE_InterpWith.lam_iff_of_body fun {aα mα} haα hmα =>
      LE_InterpWith.lam_iff_of_body fun {ar mr} _ _ =>
        LE_InterpWith.lam_iff_of_body fun {aβ mβ} haβ hmβ =>
          LE_InterpWith.lam_iff_of_body fun {af mf} haf hmf =>
            LE_InterpWith.lam_iff_of_body fun {ah mh} _ _ =>
              LE_InterpWith.lam_iff_of_body fun {aa ma} haa hma {m'} => ?_
    constructor
    · intro hlhs
      rcases QuotLE.quotLift_app6_inv hlhs with hb | ⟨mf', mq', hmf', hmq', hle⟩
      · exact .bot hb
      · rcases QuotLE.quotMk_app3_inv hmq' with hqb | ⟨ma', hma', hqle⟩
        · exact .bot (TShape.le_trans hle (quotLiftBound_of_le_bot hqb))
        · have hle' : m' ≤ TShape.app mf' ma' :=
            TShape.le_trans hle (TShape.le_trans (quotLiftBound_mono (TShape.le_refl mf') hqle)
              (quotLiftBound_encQuotMkT_le mf' ma'))
          exact .app hmf' hma' hle'
    · intro hrhs
      cases hrhs with
      | bot hb => exact .bot hb
      | app hf ha hm'le =>
        have haα0 : PureLE Valuation.nil aα (.sort u) :=
          (LE_InterpWith.closed_iff (e := .sort u) trivial).1 (LE_InterpWith.to_pureLE trivial haα)
        have haβ0 : PureLE Valuation.nil aβ (.sort v) :=
          (LE_InterpWith.closed_iff (e := .sort v) trivial).1 (LE_InterpWith.to_pureLE trivial haβ)
        have hmα_ty : mα.HasType TShape.type :=
          (TShape.HasType.mono_r (LE_InterpWith.sort_le haα0) TShape.HasType.sort_type hmα).toType
        have hma_α : ma.HasType mα :=
          TShape.HasType.mono_r (LE_InterpWith.bvar_iff.1 haa) hmα_ty hma
        have haf0 : PureLE (((Valuation.nil.push mα).push TShape.bot).push mβ) af (.forallE (.bvar 2) (.bvar 1)) := by
          have hp : PureLE (((ρ.push mα).push mr).push mβ) af (.forallE (.bvar 2) (.bvar 1)) :=
            LE_InterpWith.to_pureLE (by show True ∧ True; exact ⟨trivial, trivial⟩) haf
          cases hp with
          | bot hb => exact .bot hb
          | forallE hb hb' hd hbody hle =>
            exact .forallE
              (.bvar (show _ ≤ mα from LE_InterpWith.bvar_iff.1 hb))
              (.bvar (show _ ≤ mα from LE_InterpWith.bvar_iff.1 hb')) hd
              (fun x hx => .bvar (show _ ≤ mβ from LE_InterpWith.bvar_iff.1 (hbody x hx))) hle
        obtain ⟨f_mk, hf_mk, hge_mk⟩ := quotMk_realize haα0 hmα hma_α mr
        obtain ⟨f_lift, hf_lift, hge_lift⟩ := quotLift_realize mr mh haα0 hmα haβ0 hmβ haf0 hmf hma_α
        let ρ6 := (((((ρ.push mα).push mr).push mβ).push mf).push mh).push ma
        have hfm_le : _ ≤ mf := LE_InterpWith.bvar_iff.1 hf
        have hma_le : _ ≤ ma := LE_InterpWith.bvar_iff.1 ha
        have hm'_to_app : m' ≤ TShape.app mf ma :=
          TShape.le_trans hm'le (TShape.app_mono hfm_le hma_le)
        have hmk_le : QuotLE natOn ρ6 (encQuotMkT ma)
            (.app (.app (.app (.const quotMkName [u]) (.bvar 5)) (.bvar 4)) (.bvar 0)) :=
          .app (.app (.app (.const ((QuotConst.quot_iff (Or.inr (Or.inl rfl))).2 hf_mk))
            (.bvar (TShape.le_refl mα)) (TShape.le_refl _))
            (.bvar (TShape.le_refl mr)) (TShape.le_refl _))
            (.bvar (TShape.le_refl ma)) hge_mk
        exact .app (.app (.app (.app (.app (.app
          (.const ((QuotConst.quot_iff (Or.inr (Or.inr rfl))).2 hf_lift))
          (.bvar (TShape.le_refl mα)) (TShape.le_refl _))
          (.bvar (TShape.le_refl mr)) (TShape.le_refl _))
          (.bvar (TShape.le_refl mβ)) (TShape.le_refl _))
          (.bvar (TShape.le_refl mf)) (TShape.le_refl _))
          (.bvar (TShape.le_refl mh)) (TShape.le_refl _))
          hmk_le (TShape.le_trans hm'_to_app hge_lift)
  refine ⟨hiff, fun hm => ?_⟩
  have htrhs : QuotTyped natOn ρ m (quotEqn.rhs.instL [u, v]) (quotEqn.type.instL [u, v]) := by
    unfold quotEqn quotTel Expr.lamTel Expr.forallTel
    simp only [Expr.instL, VLevel.inst]
    refine LE_InterpWith.sound_lam QuotConst.mono QuotConst.compat_join (fun {aα mα} haα hmα {e1} he1 =>
      LE_InterpWith.sound_lam QuotConst.mono QuotConst.compat_join (fun {ar mr} har hmr {e2} he2 =>
        LE_InterpWith.sound_lam QuotConst.mono QuotConst.compat_join (fun {aβ mβ} haβ hmβ {e3} he3 =>
          LE_InterpWith.sound_lam QuotConst.mono QuotConst.compat_join (fun {af mf} haf hmf {e4} he4 =>
            LE_InterpWith.sound_lam QuotConst.mono QuotConst.compat_join (fun {ah mh} hah hmh {e5} he5 =>
              LE_InterpWith.sound_lam QuotConst.mono QuotConst.compat_join (fun {aa ma} haa hma {e6} he6 => ?_) he5) he4) he3) he2) he1)
      (hiff.1 hm)
    have happ := LE_InterpWith.sound_app QuotConst.mono
      (F := .bvar 2) (X := .bvar 0) (A := .bvar 5) (B := .bvar 4)
      (fun {k} hk => ⟨mf, af, LE_InterpWith.bvar_iff.1 hk, .bvar (TShape.le_refl mf), by
        have hw1 := haf.weak (x := mf)
        have hw2 := hw1.weak (x := mh)
        have hw3 := hw2.weak (x := ma)
        simpa [Expr.instL, Expr.lift, Expr.liftN, Expr.liftN_bvar] using hw3, hmf⟩)
      he6
    simpa [Expr.instL, Expr.inst, Expr.instVar] using happ
  obtain ⟨m', a, hm', hm'r, ha, ht⟩ := htrhs
  exact ⟨m', a, hm', hiff.2 hm'r, ha, ht⟩

/-! ## 3. `QuotStructTheory`, `declare` (`extend`), installation builders, and positive controls -/

/-- Structural criterion for a `.v438` theory `t` with active `quotEqn` (`Revision.Installed .v438 t.env`),
inactive `Eq.iota`, no `delta` definitions, and optional large `Nat` (`natOn = true`),
whose remaining constants are ranked-formed and whose projecting single-constructor structures
have `Prop`-typed fields. -/
structure QuotStructTheory (natOn : Bool) (t : Theory) : Prop where
  revision : t.revision = .v438
  quot_installed : Revision.Installed .v438 t.env
  eq_safe : ∀ ⦃nP nI nN all c isRec isRefl isUnsafe⦄,
    t.visible.lookup eqName =
      some (.inductInfo eqName 1 canonicalEqType nP nI nN all [c] isRec isRefl isUnsafe) →
    isUnsafe = false
  grows_nat : natOn = true → Grows natTheory t
  closed : EnvClosed t.visible t.equations
  no_delta : ∀ ⦃c ci⦄, t.visible.lookup c = some ci → ci.deltaValue? = none
  equations_iff : ∀ df, t.equations df ↔
    df = quotEqn ∨ (natOn = true ∧ (df = natRecZeroEq ∨ df = natRecSuccEq))
  ranked : ∃ rank : Name → Nat, ∃ bound : Nat,
    (∀ ⦃c ci⦄, t.visible.lookup c = some ci → rank c < bound) ∧
    (∀ ⦃c ci U ls⦄,
      t.visible.lookup c = some ci →
      constAllowed .safe ci →
      (∀ l ∈ ls, l.WF U) →
      ls.length = ci.uvars →
      c ≠ quotName → c ≠ quotMkName → c ≠ quotLiftName → c ≠ quotIndName →
      (natOn = true → c ≠ natName ∧ c ≠ natZeroName ∧ c ≠ natSuccName ∧ c ≠ natRecName) →
      ∃ u, Derives (belowTheory t rank (rank c)) U .safe []
        (ci.type.instL ls) (ci.type.instL ls) (.sort u)) ∧
    (∀ ⦃tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor U ls i⦄
      {ΔC : List Expr} {BC : Expr},
      t.allow Features.projections tn = true →
      t.visible.lookup tn =
        some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd) →
      t.visible.lookup ctorNm =
        some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor) →
      (hΔC : ΔC.length = nP + nF) →
      (hi : i < nF) →
      (∀ l ∈ ls, l.WF U) →
      ls.length = ctorU →
      (Expr.forallTel ΔC BC).LevelWF ctorU ∧
      Derives (belowTheory t rank (rank ctorNm)) U .safe
        (telPrefix (ΔC.map (·.instL ls)) (nP + i))
        ((ΔC[nP + i]'(by omega)).instL ls)
        ((ΔC[nP + i]'(by omega)).instL ls)
        (.sort .zero))

/-- Active `.v438` quotient + `Prop`-field structures (inactive `Eq.iota`, no large `Nat`). -/
abbrev QuotPropStructTheory (t : Theory) : Prop := QuotStructTheory false t

/-- Active `.v438` quotient + large `Nat` + `Prop`-field structures (inactive `Eq.iota`). -/
abbrev LargeNatQuotPropStructTheory (t : Theory) : Prop := QuotStructTheory true t

namespace QuotStructTheory

variable {natOn : Bool} {t : Theory}

theorem lookup_visible_of_env (ht : QuotStructTheory natOn t) {c : Name} {ci : ConstInfo}
    (h : t.env.lookup c = some ci) : t.visible.lookup c = some ci.hideProof := by
  rw [Theory.visible, ht.revision]
  exact Env.lookup_hideProofs h

theorem lookup_quot (ht : QuotStructTheory natOn t) :
    t.visible.lookup quotName = some (.quotInfo quotName 1 (Revision.quotientType .v438) .type) :=
  ht.lookup_visible_of_env (ht.quot_installed.2.2 _ List.mem_cons_self)

theorem lookup_quotMk (ht : QuotStructTheory natOn t) :
    t.visible.lookup quotMkName = some (.quotInfo quotMkName 1 canonicalQuotMkType .ctor) :=
  ht.lookup_visible_of_env (ht.quot_installed.2.2 _ (List.mem_cons_of_mem _ List.mem_cons_self))

theorem lookup_quotLift (ht : QuotStructTheory natOn t) :
    t.visible.lookup quotLiftName = some (.quotInfo quotLiftName 2 canonicalQuotLiftType .lift) :=
  ht.lookup_visible_of_env (ht.quot_installed.2.2 _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

theorem lookup_quotInd (ht : QuotStructTheory natOn t) :
    t.visible.lookup quotIndName = some (.quotInfo quotIndName 1 canonicalQuotIndType .ind) :=
  ht.lookup_visible_of_env (ht.quot_installed.2.2 _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))

theorem lookup_eq (ht : QuotStructTheory natOn t) :
    ∃ nP nI nN all c isRec isRefl,
      t.visible.lookup eqName =
        some (.inductInfo eqName 1 canonicalEqType nP nI nN all [c] isRec isRefl false) := by
  obtain ⟨nP, nI, nN, all, c, isRec, isRefl, isUnsafe, hEq, _⟩ := ht.quot_installed.2.1
  have hvis := ht.lookup_visible_of_env hEq
  have hsafe : isUnsafe = false := ht.eq_safe hvis
  subst hsafe
  exact ⟨nP, nI, nN, all, c, isRec, isRefl, hvis⟩

theorem quotEqn_active (ht : QuotStructTheory natOn t) : t.equations quotEqn :=
  (ht.equations_iff quotEqn).2 (Or.inl rfl)

theorem single_ctor_nonQuot (ht : QuotStructTheory natOn t)
    {tn indU T nP nI nN allNms isRec isRefl uInd ctorNm}
    (hl : t.visible.lookup tn =
      some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd)) :
    tn ≠ quotName ∧ tn ≠ quotMkName ∧ tn ≠ quotLiftName ∧ tn ≠ quotIndName := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl; cases Option.some.inj (hl.symm.trans ht.lookup_quot)
  · rintro rfl; cases Option.some.inj (hl.symm.trans ht.lookup_quotMk)
  · rintro rfl; cases Option.some.inj (hl.symm.trans ht.lookup_quotLift)
  · rintro rfl; cases Option.some.inj (hl.symm.trans ht.lookup_quotInd)

theorem single_ctor_const_bot (ht : QuotStructTheory natOn t)
    {tn indU T nP nI nN allNms isRec isRefl uInd ctorNm m ls}
    (hl : t.visible.lookup tn =
      some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd))
    (hc : QuotConst natOn m tn ls) : m ≤ TShape.bot := by
  obtain ⟨hq1, hq2, hq3, _⟩ := ht.single_ctor_nonQuot hl
  cases natOn with
  | false => exact (QuotExtra.rejects_nonQuot hq1 hq2 hq3 hc).elim
  | true =>
    rcases hc with hn | hq
    · have hgn := ht.grows_nat rfl
      cases hn with
      | natConst _ =>
        cases Option.some.inj (hl.symm.trans (hgn.visible.lookup natTheory_lookup_nat))
      | natZero _ =>
        cases Option.some.inj (hl.symm.trans (hgn.visible.lookup natTheory_lookup_zero))
      | natSucc _ _ _ =>
        cases Option.some.inj (hl.symm.trans (hgn.visible.lookup natTheory_lookup_succ))
      | natRec _ _ _ _ =>
        cases Option.some.inj (hl.symm.trans (hgn.visible.lookup natTheory_lookup_rec))
    · exact (QuotExtra.rejects_nonQuot hq1 hq2 hq3 hq).elim

theorem grows_below_bound (ht : QuotStructTheory natOn t)
    {rank : Name → Nat} {bound : Nat}
    (hb : ∀ ⦃c ci⦄, t.visible.lookup c = some ci → rank c < bound) :
    Grows t (belowTheory t rank bound) where
  revision := rfl
  projection := rfl
  names := {
    lookup := by
      intro c raw hit
      have hvis : t.visible.lookup c = some raw.hideProof := ht.lookup_visible_of_env hit
      have hlt : rank c < bound := hb hvis
      change (if decide (rank c < bound) then t.env.lookup c else none) = some raw
      simp [hlt, hit]
    quotInit := id
  }
  features _ _ h := h
  equations _ _ h := h

/-- Pure-`Spec` `InversionModel.extend` obligation: `QuotStructTheory natOn` is closed under
appending any fresh safe axiom whose level-instantiated type is formed in `t`. -/
public theorem declare (ht : QuotStructTheory natOn t)
    (hvalid : t.Valid) {n : Name} {k : Nat} {T : Expr}
    (hfree : t.env.lookup n = none) (hcl : T.ClosedN 0)
    (hformed : ∀ ⦃U⦄ ⦃ls : List VLevel⦄, (∀ l ∈ ls, l.WF U) → ls.length = k →
      ∃ u, Derives t U .safe [] (T.instL ls) (T.instL ls) (.sort u)) :
    QuotStructTheory natOn (t.append [.axiomInfo n k T false]) := by
  let t' := t.append [.axiomInfo n k T false]
  have hgrow : Grows t t' :=
    Theory.grows_append (by simp [ConstInfo.name, hfree]) (by simp)
  have hvalid' : t'.Valid := by
    refine hvalid.append (by simp [ConstInfo.name, hfree]) (by simp) fun ci hmem => ?_
    obtain rfl := List.mem_singleton.mp hmem
    exact ⟨hcl, by nofun⟩
  have hvis_cases : ∀ ⦃c ci⦄, t'.visible.lookup c = some ci →
      (c = n ∧ ci = .axiomInfo n k T false) ∨ t.visible.lookup c = some ci := by
    intro c ci hit
    rw [Theory.visible, hvalid'.revision] at hit
    change (Option.map ConstInfo.hideProof (t'.env.lookup c)) = some ci at hit
    have hext : t'.env.lookup c = if c = n then some (.axiomInfo n k T false) else t.env.lookup c := rfl
    rw [hext] at hit
    by_cases hcn : c = n
    · subst hcn
      simp only [↓reduceIte, Option.map_some] at hit
      exact Or.inl ⟨rfl, (Option.some.inj hit).symm⟩
    · simp only [hcn, ↓reduceIte] at hit
      exact Or.inr (by rw [Theory.visible, ht.revision]; exact hit)
  have hno_delta : ∀ ⦃c ci⦄, t'.visible.lookup c = some ci → ci.deltaValue? = none := by
    intro c ci hit
    rcases hvis_cases hit with ⟨_, rfl⟩ | hprior
    · rfl
    · exact ht.no_delta hprior
  have heqns_iff : ∀ df, t'.equations df ↔
      df = quotEqn ∨ (natOn = true ∧ (df = natRecZeroEq ∨ df = natRecSuccEq)) := by
    intro df
    have hsame : t'.equations df ↔ t.equations df := by
      constructor
      · rintro ⟨o, hreg, hact⟩
        refine ⟨o, hreg, ?_⟩
        cases o with
        | legacy => exact hact
        | quotient =>
          exact ⟨hact.1, by rw [ht.revision]; exact ht.quot_installed, hact.2.2⟩
        | recursor rnm => exact hact
      · exact hgrow.laws
    exact hsame.trans (ht.equations_iff df)
  obtain ⟨rank, bound, hbound, htypes, hfields⟩ := ht.ranked
  let rank' : Name → Nat := fun c => if c == n then bound else rank c
  have hrank_old : ∀ ⦃c ci⦄, t.visible.lookup c = some ci → rank' c = rank c := by
    intro c ci hit
    have hne : c ≠ n := by
      intro hcn
      rw [hcn, Theory.visible, ht.revision] at hit
      change (t.env.lookup n).map ConstInfo.hideProof = some ci at hit
      rw [hfree] at hit; cases hit
    simp [rank', hne]
  have hgrow_below_old : ∀ (r : Nat), r ≤ bound → Grows (belowTheory t rank r) (belowTheory t' rank' r) := by
    intro r hr
    refine {
      revision := hgrow.revision
      projection := hgrow.projection
      features := hgrow.features
      equations := hgrow.equations
      names := {
        lookup := by
          intro c info hit
          change (if decide (rank c < r) then t.env.lookup c else none) = some info at hit
          split at hit
          next hlt =>
            have hvis := ht.lookup_visible_of_env hit
            change (if decide (rank' c < r) then t'.env.lookup c else none) = some info
            rw [hrank_old hvis]
            simpa only [hlt, ite_true] using hgrow.names.lookup hit
          next => cases hit
        quotInit := hgrow.names.quotInit
      }
    }
  have hgrow_t_below_bound : Grows t (belowTheory t' rank' bound) := {
    revision := hgrow.revision
    projection := hgrow.projection
    features := hgrow.features
    equations := hgrow.equations
    names := {
      lookup := by
        intro c info hit
        have hvis := ht.lookup_visible_of_env hit
        have hlt : rank c < bound := hbound hvis
        change (if decide (rank' c < bound) then t'.env.lookup c else none) = some info
        rw [hrank_old hvis]
        simp only [hlt, decide_true, ↓reduceIte]
        exact hgrow.names.lookup hit
      quotInit := hgrow.names.quotInit
    }
  }
  refine ⟨hvalid'.revision, ht.quot_installed.mono hgrow.names, ?_, fun hn => (ht.grows_nat hn).trans hgrow,
    hvalid'.hidden, hno_delta, heqns_iff, rank', bound + 1, ?_, ?_, ?_⟩
  · intro nP nI nN all c isRec isRefl isUnsafe hit
    rcases hvis_cases hit with ⟨_, hbad⟩ | hprior
    · cases hbad
    · exact ht.eq_safe hprior
  · intro c ci hit
    rcases hvis_cases hit with ⟨hcn, _⟩ | hprior
    · rw [hcn]; simp [rank']
    · rw [hrank_old hprior]; exact Nat.lt_succ_of_lt (hbound hprior)
  · intro c ci U ls hit hsafe hwf hlen hq1 hq2 hq3 hq4 hnat
    rcases hvis_cases hit with ⟨hcn, rfl⟩ | hprior
    · obtain ⟨u, hu⟩ := hformed hwf hlen
      have hrn : rank' c = bound := by rw [hcn]; simp [rank']
      rw [hrn]
      exact ⟨u, hu.weakenTheory hgrow_t_below_bound⟩
    · obtain ⟨u, hu⟩ := htypes hprior hsafe hwf hlen hq1 hq2 hq3 hq4 hnat
      rw [hrank_old hprior]
      exact ⟨u, hu.weakenTheory (hgrow_below_old (rank c) (Nat.le_of_lt (hbound hprior)))⟩
  · intro tn indU T' nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor U ls i ΔC BC
      grant hl hlc hΔC hi hwf hlen
    have hl_old : t.visible.lookup tn =
        some (.inductInfo tn indU T' nP nI nN allNms [ctorNm] isRec isRefl uInd) := by
      rcases hvis_cases hl with ⟨_, hbad⟩ | hprior
      · cases hbad
      · exact hprior
    have hlc_old : t.visible.lookup ctorNm =
        some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor) := by
      rcases hvis_cases hlc with ⟨_, hbad⟩ | hprior
      · cases hbad
      · exact hprior
    obtain ⟨hlwf, hfield⟩ := hfields grant hl_old hlc_old hΔC hi hwf hlen
    rw [hrank_old hlc_old]
    exact ⟨hlwf, hfield.weakenTheory (hgrow_below_old (rank ctorNm) (Nat.le_of_lt (hbound hlc_old)))⟩

end QuotStructTheory

/-! ### Pure-`Spec` quotient installation builders & concrete positive controls -/

private theorem env_hideProofs_foldl_extend (cs : List ConstInfo) (E : Env)
    (hcs : ∀ ci ∈ cs, ci.hideProof = ci) :
    (cs.foldl Env.extend E).hideProofs = cs.foldl Env.extend E.hideProofs := by
  induction cs generalizing E with
  | nil => rfl
  | cons ci cs ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun x hx => hcs x (List.mem_cons_of_mem _ hx))]
    congr 1
    have hci : ci.hideProof = ci := hcs ci List.mem_cons_self
    cases E with
    | mk lk qi =>
      dsimp only [Env.hideProofs, Env.extend]
      congr 1
      funext n
      by_cases h : n = ci.name
      · simp [h, hci]
      · simp [h]

private theorem env_hideProofs_install_v438 (E : Env) :
    (Revision.install .v438 E).hideProofs = Revision.install .v438 E.hideProofs := by
  unfold Revision.install
  cases E with
  | mk lk qi =>
    have hfold := env_hideProofs_foldl_extend (Revision.quotientConstants .v438) ⟨lk, qi⟩ (fun ci hci => by
      simp only [Revision.quotientConstants, quotInfos, List.tail_cons, List.mem_cons,
        List.mem_nil_iff, or_false] at hci
      rcases hci with rfl | rfl | rfl | rfl <;> rfl)
    have hlk := congrArg Env.lookup hfold
    dsimp only [Env.hideProofs] at hlk ⊢
    congr 1

/-- Installing `.v438` quotients on top of any `PropStructTheory t₀` that is `Ready .v438`
yields a `QuotPropStructTheory (Revision.addQuotient t₀)`. -/
public theorem quotPropStruct_of_addQuotient {t₀ : Theory}
    (ht₀ : PropStructTheory t₀) (hready : Revision.Ready .v438 t₀.env)
    (heq_safe : ∀ ⦃nP nI nN all c isRec isRefl isUnsafe⦄,
      t₀.visible.lookup eqName =
        some (.inductInfo eqName 1 canonicalEqType nP nI nN all [c] isRec isRefl isUnsafe) →
      isUnsafe = false) :
    QuotPropStructTheory (Revision.addQuotient t₀) := by
  let t := Revision.addQuotient t₀
  have hrev : t.revision = .v438 := ht₀.revision
  have hgrow : Grows t₀ t := {
    revision := rfl
    projection := rfl
    names := by
      change t₀.env.LE (t₀.revision.install t₀.env)
      rw [ht₀.revision]; exact hready.grows
    features _ _ h := h
    equations _ _ h := Or.inl h
  }
  have hinst : Revision.Installed .v438 t.env := by
    change Revision.Installed .v438 (t₀.revision.install t₀.env)
    rw [ht₀.revision]; exact hready.installed
  have hvis_eq : ∀ c, t.visible.lookup c =
      (Revision.install .v438 t₀.env).hideProofs.lookup c := by
    intro c
    rw [Theory.visible, hrev]
    change ((t₀.revision.install t₀.env).hideProofs).lookup c = _
    rw [ht₀.revision]
  have heqns_iff : ∀ df, t.equations df ↔ df = quotEqn ∨ (false = true ∧ (df = natRecZeroEq ∨ df = natRecSuccEq)) := by
    intro df
    constructor
    · rintro ⟨o, hreg, hact⟩
      rcases hreg with h0 | ⟨rfl, hmem⟩
      · cases o with
        | legacy => exact (ht₀.no_equations df ⟨.legacy, h0, hact⟩).elim
        | quotient => exact Or.inl hact.2.2
        | recursor rnm => exact (ht₀.no_equations df ⟨.recursor rnm, h0, hact⟩).elim
      · exact Or.inl (List.mem_singleton.1 hmem)
    · rintro (rfl | ⟨h, _⟩)
      · refine ⟨.quotient, Or.inr ⟨rfl, List.mem_cons_self⟩, ?_⟩
        change t.revision = .v438 ∧ t.revision.Installed t.env ∧ quotEqn = quotEqn
        rw [hrev]; exact ⟨rfl, hinst, rfl⟩
      · cases h
  have hhide_inst : (Revision.install .v438 t₀.env).hideProofs = Revision.install .v438 t₀.visible := by
    rw [Theory.visible, ht₀.revision]; exact env_hideProofs_install_v438 t₀.env
  have hclosed : EnvClosed t.visible t.equations := by
    have h1 := Revision.installed_closed .v438 t₀.visible ht₀.closed
    refine ⟨fun hit => ?_, fun hit hval => ?_, fun law => ?_⟩
    · rw [hvis_eq, hhide_inst] at hit; exact h1.type_closed hit
    · rw [hvis_eq, hhide_inst] at hit; exact h1.value_closed hit hval
    · rcases (heqns_iff _).1 law with rfl | ⟨h, _⟩
      · exact quotEqn_closed
      · cases h
  have hvis_cases : ∀ ⦃c ci⦄, t.visible.lookup c = some ci →
      (c = quotName ∨ c = quotMkName ∨ c = quotLiftName ∨ c = quotIndName) ∨
      t₀.visible.lookup c = some ci := by
    intro c ci hit
    by_cases hq : c = quotName ∨ c = quotMkName ∨ c = quotLiftName ∨ c = quotIndName
    · exact Or.inl hq
    · right
      have hne : ∀ ci' ∈ Revision.quotientConstants .v438, c ≠ ci'.name := by
        intro ci' hmem
        simp only [Revision.quotientConstants, quotInfos, List.tail_cons, List.mem_cons,
          List.mem_nil_iff, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl <;>
          simp only [ConstInfo.name] <;>
          intro heq <;> exact hq (by simp [heq])
      rw [hvis_eq] at hit
      have hl : (Revision.install .v438 t₀.env).lookup c = t₀.env.lookup c := by
        unfold Revision.install
        change ((Revision.quotientConstants .v438).foldl Env.extend t₀.env).lookup c = t₀.env.lookup c
        exact Env.lookup_foldl_extend_of_not_mem (fun hmem => by
          obtain ⟨ci', hci', hname⟩ := List.mem_map.1 hmem
          exact hne ci' hci' hname.symm)
      rw [Theory.visible, ht₀.revision]
      change (t₀.env.lookup c).map ConstInfo.hideProof = some ci
      rw [← hl]; exact hit
  have hno_delta : ∀ ⦃c ci⦄, t.visible.lookup c = some ci → ci.deltaValue? = none := by
    intro c ci hit
    rcases hvis_cases hit with (rfl | rfl | rfl | rfl) | h0
    · have h1 := Option.some.inj (hit.symm.trans (by
        rw [Theory.visible, hrev]
        exact Env.lookup_hideProofs (hinst.2.2 _ List.mem_cons_self)))
      subst h1; rfl
    · have h1 := Option.some.inj (hit.symm.trans (by
        rw [Theory.visible, hrev]
        exact Env.lookup_hideProofs (hinst.2.2 _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      subst h1; rfl
    · have h1 := Option.some.inj (hit.symm.trans (by
        rw [Theory.visible, hrev]
        exact Env.lookup_hideProofs (hinst.2.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
      subst h1; rfl
    · have h1 := Option.some.inj (hit.symm.trans (by
        rw [Theory.visible, hrev]
        exact Env.lookup_hideProofs (hinst.2.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
      subst h1; rfl
    · exact ht₀.no_delta h0
  obtain ⟨r₀, bound₀, hb₀, htypes₀, hfields₀⟩ := ht₀.ranked
  let rank : Name → Nat := fun c => if isQuotFamily c then bound₀ else r₀ c
  have hrank_old : ∀ ⦃c ci⦄, t₀.visible.lookup c = some ci → rank c = r₀ c := by
    intro c ci hit
    have hnq : isQuotFamily c = false := by
      cases hq : isQuotFamily c
      · rfl
      · exfalso
        have hmem : ∃ ci' ∈ Revision.quotientConstants .v438, ci'.name = c := by
          simp only [isQuotFamily, Bool.or_eq_true, beq_iff_eq] at hq
          rcases hq with ((rfl | rfl) | rfl) | rfl
          · exact ⟨_, List.mem_cons_self, rfl⟩
          · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
          · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩
          · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩
        obtain ⟨ci', hci', rfl⟩ := hmem
        have hnone := hready.2.2 ci' hci'
        rw [Theory.visible, ht₀.revision] at hit
        change (t₀.env.lookup ci'.name).map ConstInfo.hideProof = some ci at hit
        rw [hnone] at hit; cases hit
    simp [rank, hnq]
  have hgrow_below : ∀ k, Grows (belowTheory t₀ r₀ k) (belowTheory t rank k) := fun k => {
    revision := hgrow.revision
    projection := hgrow.projection
    features := hgrow.features
    equations := hgrow.equations
    names := {
      lookup := by
        intro c info hit
        change (if decide (r₀ c < k) then t₀.env.lookup c else none) = some info at hit
        split at hit
        next hlt =>
          have hvis : t₀.visible.lookup c = some info.hideProof := by
            rw [Theory.visible, ht₀.revision]; exact Env.lookup_hideProofs hit
          change (if decide (rank c < k) then t.env.lookup c else none) = some info
          rw [hrank_old hvis]
          simpa only [hlt, ite_true] using hgrow.names.lookup hit
        next => cases hit
      quotInit := hgrow.names.quotInit
    }
  }
  refine ⟨hrev, hinst, ?_, (fun h => by cases h), hclosed, hno_delta, heqns_iff, rank, bound₀ + 1, ?_, ?_, ?_⟩
  · intro nP nI nN all c isRec isRefl isUnsafe hit
    rcases hvis_cases hit with (h | h | h | h) | h0
    · cases Option.some.inj (hit.symm.trans (by rw [h, Theory.visible, hrev]; exact Env.lookup_hideProofs (hinst.2.2 _ List.mem_cons_self)))
    · cases Option.some.inj (hit.symm.trans (by rw [h, Theory.visible, hrev]; exact Env.lookup_hideProofs (hinst.2.2 _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    · cases Option.some.inj (hit.symm.trans (by rw [h, Theory.visible, hrev]; exact Env.lookup_hideProofs (hinst.2.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    · cases Option.some.inj (hit.symm.trans (by rw [h, Theory.visible, hrev]; exact Env.lookup_hideProofs (hinst.2.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
    · exact heq_safe h0
  · intro c ci hit
    rcases hvis_cases hit with (rfl | rfl | rfl | rfl) | h0
    · simp [rank, isQuotFamily]
    · simp [rank, isQuotFamily]
    · simp [rank, isQuotFamily]
    · simp [rank, isQuotFamily]
    · rw [hrank_old h0]; exact Nat.lt_succ_of_lt (hb₀ h0)
  · intro c ci U ls hit hsafe hwf hlen hq1 hq2 hq3 hq4 _
    rcases hvis_cases hit with (rfl | rfl | rfl | rfl) | h0
    · exact absurd rfl hq1
    · exact absurd rfl hq2
    · exact absurd rfl hq3
    · exact absurd rfl hq4
    · obtain ⟨u, hu⟩ := htypes₀ h0 hsafe hwf hlen
      rw [hrank_old h0]
      exact ⟨u, hu.weakenTheory (hgrow_below (r₀ c))⟩
  · intro tn indU T' nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor U ls i ΔC BC
      grant hl hlc hΔC hi hwf hlen
    have hl0 : t₀.visible.lookup tn =
        some (.inductInfo tn indU T' nP nI nN allNms [ctorNm] isRec isRefl uInd) := by
      rcases hvis_cases hl with (rfl | rfl | rfl | rfl) | h0
      · cases Option.some.inj (hl.symm.trans (by rw [Theory.visible, hrev]; exact Env.lookup_hideProofs (hinst.2.2 _ List.mem_cons_self)))
      · cases Option.some.inj (hl.symm.trans (by rw [Theory.visible, hrev]; exact Env.lookup_hideProofs (hinst.2.2 _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      · cases Option.some.inj (hl.symm.trans (by rw [Theory.visible, hrev]; exact Env.lookup_hideProofs (hinst.2.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
      · cases Option.some.inj (hl.symm.trans (by rw [Theory.visible, hrev]; exact Env.lookup_hideProofs (hinst.2.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
      · exact h0
    have hlc0 : t₀.visible.lookup ctorNm =
        some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor) := by
      rcases hvis_cases hlc with (rfl | rfl | rfl | rfl) | h0
      · cases Option.some.inj (hlc.symm.trans (by rw [Theory.visible, hrev]; exact Env.lookup_hideProofs (hinst.2.2 _ List.mem_cons_self)))
      · cases Option.some.inj (hlc.symm.trans (by rw [Theory.visible, hrev]; exact Env.lookup_hideProofs (hinst.2.2 _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      · cases Option.some.inj (hlc.symm.trans (by rw [Theory.visible, hrev]; exact Env.lookup_hideProofs (hinst.2.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
      · cases Option.some.inj (hlc.symm.trans (by rw [Theory.visible, hrev]; exact Env.lookup_hideProofs (hinst.2.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
      · exact h0
    obtain ⟨hlwf, hfield⟩ := hfields₀ grant hl0 hlc0 hΔC hi hwf hlen
    rw [hrank_old hlc0]
    exact ⟨hlwf, hfield.weakenTheory (hgrow_below (r₀ ctorNm))⟩

/-- Installing `.v438` quotients on top of any `LargeNatPropStructTheory t₀` that is `Ready .v438`
yields a `LargeNatQuotPropStructTheory (Revision.addQuotient t₀)`. -/
public theorem largeNatQuotPropStruct_of_addQuotient {t₀ : Theory}
    (ht₀ : LargeNatPropStructTheory t₀) (hready : Revision.Ready .v438 t₀.env)
    (heq_safe : ∀ ⦃nP nI nN all c isRec isRefl isUnsafe⦄,
      t₀.visible.lookup eqName =
        some (.inductInfo eqName 1 canonicalEqType nP nI nN all [c] isRec isRefl isUnsafe) →
      isUnsafe = false) :
    LargeNatQuotPropStructTheory (Revision.addQuotient t₀) := by
  let t := Revision.addQuotient t₀
  have hrev : t.revision = .v438 := ht₀.revision
  have hgrow : Grows t₀ t := {
    revision := rfl
    projection := rfl
    names := by
      change t₀.env.LE (t₀.revision.install t₀.env)
      rw [ht₀.revision]; exact hready.grows
    features _ _ h := h
    equations _ _ h := Or.inl h
  }
  have hinst : Revision.Installed .v438 t.env := by
    change Revision.Installed .v438 (t₀.revision.install t₀.env)
    rw [ht₀.revision]; exact hready.installed
  have hvis_eq : ∀ c, t.visible.lookup c =
      (Revision.install .v438 t₀.env).hideProofs.lookup c := by
    intro c
    rw [Theory.visible, hrev]
    change ((t₀.revision.install t₀.env).hideProofs).lookup c = _
    rw [ht₀.revision]
  have heqns_iff : ∀ df, t.equations df ↔
      df = quotEqn ∨ (true = true ∧ (df = natRecZeroEq ∨ df = natRecSuccEq)) := by
    intro df
    constructor
    · rintro ⟨o, hreg, hact⟩
      rcases hreg with h0 | ⟨rfl, hmem⟩
      · cases o with
        | legacy => exact Or.inr ⟨rfl, (ht₀.equations_iff df).1 ⟨.legacy, h0, hact⟩⟩
        | quotient => exact Or.inl hact.2.2
        | recursor rnm => exact Or.inr ⟨rfl, (ht₀.equations_iff df).1 ⟨.recursor rnm, h0, hact⟩⟩
      · exact Or.inl (List.mem_singleton.1 hmem)
    · rintro (rfl | ⟨_, hnat⟩)
      · refine ⟨.quotient, Or.inr ⟨rfl, List.mem_cons_self⟩, ?_⟩
        change t.revision = .v438 ∧ t.revision.Installed t.env ∧ quotEqn = quotEqn
        rw [hrev]; exact ⟨rfl, hinst, rfl⟩
      · exact hgrow.laws ((ht₀.equations_iff df).2 hnat)
  have hhide_inst : (Revision.install .v438 t₀.env).hideProofs = Revision.install .v438 t₀.visible := by
    rw [Theory.visible, ht₀.revision]; exact env_hideProofs_install_v438 t₀.env
  have hclosed : EnvClosed t.visible t.equations := by
    have h1 := Revision.installed_closed .v438 t₀.visible ht₀.closed
    refine ⟨fun hit => ?_, fun hit hval => ?_, fun law => ?_⟩
    · rw [hvis_eq, hhide_inst] at hit; exact h1.type_closed hit
    · rw [hvis_eq, hhide_inst] at hit; exact h1.value_closed hit hval
    · rcases (heqns_iff _).1 law with rfl | ⟨_, hnat⟩
      · exact quotEqn_closed
      · exact ht₀.closed.eqn_closed ((ht₀.equations_iff _).2 hnat)
  have hvis_cases : ∀ ⦃c ci⦄, t.visible.lookup c = some ci →
      (c = quotName ∨ c = quotMkName ∨ c = quotLiftName ∨ c = quotIndName) ∨
      t₀.visible.lookup c = some ci := by
    intro c ci hit
    by_cases hq : c = quotName ∨ c = quotMkName ∨ c = quotLiftName ∨ c = quotIndName
    · exact Or.inl hq
    · right
      have hne : ∀ ci' ∈ Revision.quotientConstants .v438, c ≠ ci'.name := by
        intro ci' hmem
        simp only [Revision.quotientConstants, quotInfos, List.tail_cons, List.mem_cons,
          List.mem_nil_iff, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl <;>
          simp only [ConstInfo.name] <;>
          intro heq <;> exact hq (by simp [heq])
      rw [hvis_eq] at hit
      have hl : (Revision.install .v438 t₀.env).lookup c = t₀.env.lookup c := by
        unfold Revision.install
        change ((Revision.quotientConstants .v438).foldl Env.extend t₀.env).lookup c = t₀.env.lookup c
        exact Env.lookup_foldl_extend_of_not_mem (fun hmem => by
          obtain ⟨ci', hci', hname⟩ := List.mem_map.1 hmem
          exact hne ci' hci' hname.symm)
      rw [Theory.visible, ht₀.revision]
      change (t₀.env.lookup c).map ConstInfo.hideProof = some ci
      rw [← hl]; exact hit
  have hno_delta : ∀ ⦃c ci⦄, t.visible.lookup c = some ci → ci.deltaValue? = none := by
    intro c ci hit
    rcases hvis_cases hit with (rfl | rfl | rfl | rfl) | h0
    · cases Option.some.inj (hit.symm.trans (by rw [Theory.visible, hrev]; exact Env.lookup_hideProofs (hinst.2.2 _ List.mem_cons_self))); rfl
    · cases Option.some.inj (hit.symm.trans (by rw [Theory.visible, hrev]; exact Env.lookup_hideProofs (hinst.2.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)))); rfl
    · cases Option.some.inj (hit.symm.trans (by rw [Theory.visible, hrev]; exact Env.lookup_hideProofs (hinst.2.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))); rfl
    · cases Option.some.inj (hit.symm.trans (by rw [Theory.visible, hrev]; exact Env.lookup_hideProofs (hinst.2.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))); rfl
    · exact ht₀.no_delta h0
  obtain ⟨r₀, bound₀, hb₀, htypes₀, hfields₀⟩ := ht₀.ranked
  let rank : Name → Nat := fun c => if isQuotFamily c then bound₀ else r₀ c
  have hrank_old : ∀ ⦃c ci⦄, t₀.visible.lookup c = some ci → rank c = r₀ c := by
    intro c ci hit
    have hnq : isQuotFamily c = false := by
      cases hq : isQuotFamily c
      · rfl
      · exfalso
        have hmem : ∃ ci' ∈ Revision.quotientConstants .v438, ci'.name = c := by
          simp only [isQuotFamily, Bool.or_eq_true, beq_iff_eq] at hq
          rcases hq with ((rfl | rfl) | rfl) | rfl
          · exact ⟨_, List.mem_cons_self, rfl⟩
          · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
          · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩
          · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩
        obtain ⟨ci', hci', rfl⟩ := hmem
        have hnone := hready.2.2 ci' hci'
        rw [Theory.visible, ht₀.revision] at hit
        change (t₀.env.lookup ci'.name).map ConstInfo.hideProof = some ci at hit
        rw [hnone] at hit; cases hit
    simp [rank, hnq]
  have hgrow_below : ∀ k, Grows (belowTheory t₀ r₀ k) (belowTheory t rank k) := fun k => {
    revision := hgrow.revision
    projection := hgrow.projection
    features := hgrow.features
    equations := hgrow.equations
    names := {
      lookup := by
        intro c info hit
        change (if decide (r₀ c < k) then t₀.env.lookup c else none) = some info at hit
        split at hit
        next hlt =>
          have hvis : t₀.visible.lookup c = some info.hideProof := by
            rw [Theory.visible, ht₀.revision]; exact Env.lookup_hideProofs hit
          change (if decide (rank c < k) then t.env.lookup c else none) = some info
          rw [hrank_old hvis]
          simpa only [hlt, ite_true] using hgrow.names.lookup hit
        next => cases hit
      quotInit := hgrow.names.quotInit
    }
  }
  refine ⟨hrev, hinst, ?_, fun _ => ht₀.grows_nat.trans hgrow, hclosed, hno_delta, heqns_iff, rank, bound₀ + 1, ?_, ?_, ?_⟩
  · intro nP nI nN all c isRec isRefl isUnsafe hit
    rcases hvis_cases hit with (h | h | h | h) | h0
    · cases Option.some.inj (hit.symm.trans (by rw [h, Theory.visible, hrev]; exact Env.lookup_hideProofs (hinst.2.2 _ List.mem_cons_self)))
    · cases Option.some.inj (hit.symm.trans (by rw [h, Theory.visible, hrev]; exact Env.lookup_hideProofs (hinst.2.2 _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    · cases Option.some.inj (hit.symm.trans (by rw [h, Theory.visible, hrev]; exact Env.lookup_hideProofs (hinst.2.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    · cases Option.some.inj (hit.symm.trans (by rw [h, Theory.visible, hrev]; exact Env.lookup_hideProofs (hinst.2.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
    · exact heq_safe h0
  · intro c ci hit
    rcases hvis_cases hit with (rfl | rfl | rfl | rfl) | h0
    · simp [rank, isQuotFamily]
    · simp [rank, isQuotFamily]
    · simp [rank, isQuotFamily]
    · simp [rank, isQuotFamily]
    · rw [hrank_old h0]; exact Nat.lt_succ_of_lt (hb₀ h0)
  · intro c ci U ls hit hsafe hwf hlen hq1 hq2 hq3 hq4 hnat
    rcases hvis_cases hit with (rfl | rfl | rfl | rfl) | h0
    · exact absurd rfl hq1
    · exact absurd rfl hq2
    · exact absurd rfl hq3
    · exact absurd rfl hq4
    · obtain ⟨hn1, hn2, hn3, hn4⟩ := hnat rfl
      obtain ⟨u, hu⟩ := htypes₀ h0 hsafe hwf hlen hn1 hn2 hn3 hn4
      rw [hrank_old h0]
      exact ⟨u, hu.weakenTheory (hgrow_below (r₀ c))⟩
  · intro tn indU T' nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor U ls i ΔC BC
      grant hl hlc hΔC hi hwf hlen
    have hl0 : t₀.visible.lookup tn =
        some (.inductInfo tn indU T' nP nI nN allNms [ctorNm] isRec isRefl uInd) := by
      rcases hvis_cases hl with (rfl | rfl | rfl | rfl) | h0
      · cases Option.some.inj (hl.symm.trans (by rw [Theory.visible, hrev]; exact Env.lookup_hideProofs (hinst.2.2 _ List.mem_cons_self)))
      · cases Option.some.inj (hl.symm.trans (by rw [Theory.visible, hrev]; exact Env.lookup_hideProofs (hinst.2.2 _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      · cases Option.some.inj (hl.symm.trans (by rw [Theory.visible, hrev]; exact Env.lookup_hideProofs (hinst.2.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
      · cases Option.some.inj (hl.symm.trans (by rw [Theory.visible, hrev]; exact Env.lookup_hideProofs (hinst.2.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
      · exact h0
    have hlc0 : t₀.visible.lookup ctorNm =
        some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor) := by
      rcases hvis_cases hlc with (rfl | rfl | rfl | rfl) | h0
      · cases Option.some.inj (hlc.symm.trans (by rw [Theory.visible, hrev]; exact Env.lookup_hideProofs (hinst.2.2 _ List.mem_cons_self)))
      · cases Option.some.inj (hlc.symm.trans (by rw [Theory.visible, hrev]; exact Env.lookup_hideProofs (hinst.2.2 _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      · cases Option.some.inj (hlc.symm.trans (by rw [Theory.visible, hrev]; exact Env.lookup_hideProofs (hinst.2.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
      · cases Option.some.inj (hlc.symm.trans (by rw [Theory.visible, hrev]; exact Env.lookup_hideProofs (hinst.2.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
      · exact h0
    obtain ⟨hlwf, hfield⟩ := hfields₀ grant hl0 hlc0 hΔC hi hwf hlen
    rw [hrank_old hlc0]
    exact ⟨hlwf, hfield.weakenTheory (hgrow_below (r₀ ctorNm))⟩

/-! ### Concrete positive controls (`smallEqQuotTheory` with inactive `Eq.iota`, distinct from `HistoryControls.quot`) -/

/-- Pure `Eq` signature without `Eq.iota`: `Revision.signature Theory.empty eqNew`.
Strictly distinct from `HistoryControls.admitted eqNew` (no equations). -/
public abbrev smallEqSignature : Theory :=
  Revision.signature Theory.empty Revision.Controls.eqNew

/-- Concrete small-`Eq` active `.v438` quotient theory (inactive `Eq.iota`, active `quotEqn`). -/
public abbrev smallEqQuotTheory : Theory :=
  Revision.addQuotient smallEqSignature

/-- Concrete `smallEqQuotTheory` extended with `Quot.sound` via `declare`. -/
public abbrev smallEqQuotSoundTheory : Theory :=
  smallEqQuotTheory.append [.axiomInfo quotSoundName 1 (Revision.soundType .v438) false]

private theorem inst_liftN1_local (e x : Expr) :
    ∀ k, (e.liftN 1 k).inst x k = e := by
  induction e with
  | bvar i =>
    intro k
    by_cases hik : i < k
    · simp [Expr.liftN, Expr.inst, Expr.instVar, Lean4Lean.liftVar, hik]
    · have h1 : ¬ (1 + i < k) := by omega
      have h2 : ¬ (1 + i = k) := by omega
      simp [Expr.liftN, Expr.inst, Expr.instVar, Lean4Lean.liftVar, hik, h1, h2]
  | sort _ | const _ _ | lit _ => intro _; rfl
  | app f a ihf iha => intro k; simp [Expr.liftN, Expr.inst, ihf k, iha k]
  | lam A b ihA ihb => intro k; simp [Expr.liftN, Expr.inst, ihA k, ihb (k + 1)]
  | forallE A B ihA ihB => intro k; simp [Expr.liftN, Expr.inst, ihA k, ihB (k + 1)]
  | letE A v b ihA ihv ihb => intro k; simp [Expr.liftN, Expr.inst, ihA k, ihv k, ihb (k + 1)]
  | proj _ _ e ihe => intro k; simp [Expr.liftN, Expr.inst, ihe k]

private theorem eqEnvI_lookup_cases {c : Name} {ci : ConstInfo} (h : eqEnvI.lookup c = some ci) :
    (c = eqName ∧ ci = .inductInfo eqName 1 canonicalEqType 2 1 0 [eqName] [eqReflName] false false false) ∨
    (c = eqReflName ∧ ci = .ctorInfo eqReflName 1 canonicalEqReflType eqName 0 2 0 false) ∨
    (c = Lean4Lean.recName eqName ∧ ci = Block.recInfo eqDecl false 0) := by
  by_cases h1 : c = eqName
  · subst h1; exact Or.inl ⟨rfl, Option.some.inj (h.symm.trans eqEnvI_lookup_eq)⟩
  · by_cases h2 : c = eqReflName
    · subst h2; exact Or.inr (Or.inl ⟨rfl, Option.some.inj (h.symm.trans eqEnvI_lookup_refl)⟩)
    · by_cases h3 : c = Lean4Lean.recName eqName
      · subst h3
        have hrec : eqEnvI.lookup (Lean4Lean.recName eqName) = some (Block.recInfo eqDecl false 0) := by
          rw [eqEnvI]
          have hmem : Block.recInfo eqDecl false 0 ∈ Block.blockInfos eqDecl false :=
            List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 (by decide : 0 < 1)))
          exact Env.lookup_foldl_extend_of_mem (E := Env.empty) eq_nodup hmem
        exact Or.inr (Or.inr ⟨rfl, Option.some.inj (h.symm.trans hrec)⟩)
      · exfalso
        have hnone : eqEnvI.lookup c = none := by
          rw [eqEnvI, Env.lookup_foldl_extend_of_not_mem]
          · rfl
          · rw [eq_names]
            simp only [List.mem_cons, List.mem_nil_iff, or_false]
            rintro (rfl | rfl | rfl)
            · exact h1 rfl
            · exact h2 rfl
            · exact h3 rfl
        rw [hnone] at h; cases h

/-- `smallEqSignature` (`Revision.signature .empty eqNew`) is a `PropStructTheory` (0 equations,
`Eq` has `nF = 0` constructor fields). -/
public theorem smallEqSignature_propStruct : PropStructTheory smallEqSignature := by
  have henv : smallEqSignature.env = eqEnvI := Revision.Controls.eq_unchanged
  have hrec_type : (Block.recInfo eqDecl false 0).type = eqRecType := rfl
  have hrec_uvars : (Block.recInfo eqDecl false 0).uvars = 2 := rfl
  have hrec_hide : (Block.recInfo eqDecl false 0).hideProof = Block.recInfo eqDecl false 0 := rfl
  have hrec_delta : (Block.recInfo eqDecl false 0).deltaValue? = none := rfl
  have hvis : ∀ {c ci}, smallEqSignature.visible.lookup c = some ci →
      (c = eqName ∧ ci = .inductInfo eqName 1 canonicalEqType 2 1 0 [eqName] [eqReflName] false false false) ∨
      (c = eqReflName ∧ ci = .ctorInfo eqReflName 1 canonicalEqReflType eqName 0 2 0 false) ∨
      (c = Lean4Lean.recName eqName ∧ ci = Block.recInfo eqDecl false 0) := by
    intro c ci hit
    rw [Theory.visible, show smallEqSignature.revision = .v438 from rfl] at hit
    change (smallEqSignature.env.lookup c).map ConstInfo.hideProof = some ci at hit
    rw [henv] at hit
    cases hl : eqEnvI.lookup c with
    | none => rw [hl] at hit; cases hit
    | some raw =>
      rw [hl] at hit
      have hci : ci = raw.hideProof := (Option.some.inj hit).symm
      subst hci
      rcases eqEnvI_lookup_cases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, hrec_hide⟩)
  have hclosed : EnvClosed smallEqSignature.visible smallEqSignature.equations := by
    refine ⟨fun hit => ?_, fun hit hval => ?_, fun law => ?_⟩
    · rcases hvis hit with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · simp [ConstInfo.type, canonicalEqType, Expr.ClosedN]
      · simp [ConstInfo.type, canonicalEqReflType, Expr.ClosedN]
      · rw [hrec_type]; simp [eqRecType, eqMotiveTy, eqMinorTy, Expr.ClosedN]
    · rcases hvis hit with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · cases hval
      · cases hval
      · rw [hrec_delta] at hval; cases hval
    · rcases law with ⟨_, hreg, _⟩; exact hreg.elim
  have hno_delta : ∀ ⦃c ci⦄, smallEqSignature.visible.lookup c = some ci → ci.deltaValue? = none := by
    intro c ci hit
    rcases hvis hit with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rfl
    · rfl
    · exact hrec_delta
  let rank : Name → Nat := fun c =>
    if c == eqName then 0 else if c == eqReflName then 1 else 2
  refine ⟨rfl, hclosed, hno_delta, fun _ ⟨_, hreg, _⟩ => hreg.elim, rank, 3, ?_, ?_, ?_⟩
  · intro c ci hit
    rcases hvis hit with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      simp [rank, eqName, eqReflName, Lean4Lean.recName]
  · intro c ci U ls hit _ hwf hlen
    rcases hvis hit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases ls with
      | nil => cases hlen
      | cons u rest =>
        cases rest with
        | cons _ _ => cases hlen
        | nil =>
          have hu : u.WF U := hwf u List.mem_cons_self
          have h1 : Derives (belowTheory smallEqSignature rank (rank eqName)) U .safe []
              (.sort u) (.sort u) (.sort (.succ u)) := Derives.sortDF hu hu rfl
          have h2 : Derives (belowTheory smallEqSignature rank (rank eqName)) U .safe
              [.cdecl (.sort u)] (.bvar 0) (.bvar 0) (.sort u) := by
            simpa [Expr.lift, Expr.liftN] using
              (Derives.bvar (t := belowTheory smallEqSignature rank (rank eqName))
                (U := U) (safety := .safe) (Γ := [.cdecl (.sort u)]) .zeroC)
          have h3 : Derives (belowTheory smallEqSignature rank (rank eqName)) U .safe
              [.cdecl (.bvar 0), .cdecl (.sort u)] (.bvar 1) (.bvar 1) (.sort u) := by
            simpa [Expr.lift, Expr.liftN] using
              (Derives.bvar (t := belowTheory smallEqSignature rank (rank eqName))
                (U := U) (safety := .safe) (Γ := [.cdecl (.bvar 0), .cdecl (.sort u)]) (.succ .zeroC))
          have h4 : Derives (belowTheory smallEqSignature rank (rank eqName)) U .safe
              [.cdecl (.bvar 1), .cdecl (.bvar 0), .cdecl (.sort u)] (.sort .zero) (.sort .zero) (.sort (.succ .zero)) :=
            Derives.sortDF trivial trivial rfl
          exact ⟨_, by
            simpa [ConstInfo.type, canonicalEqType, Expr.instL, VLevel.inst] using
              Derives.forallEDF h1 (Derives.forallEDF h2 (Derives.forallEDF h3 h4))⟩
    · cases ls with
      | nil => cases hlen
      | cons u rest =>
        cases rest with
        | cons _ _ => cases hlen
        | nil =>
          have hu : u.WF U := hwf u List.mem_cons_self
          let tb := belowTheory smallEqSignature rank (rank eqReflName)
          have hleq : tb.visible.lookup eqName =
              some (.inductInfo eqName 1 canonicalEqType 2 1 0 [eqName] [eqReflName] false false false) := by
            change (Option.map ConstInfo.hideProof (if decide (rank eqName < rank eqReflName) then smallEqSignature.env.lookup eqName else none)) = _
            have hlt : rank eqName < rank eqReflName := by simp [rank, eqName, eqReflName]
            simp only [hlt, decide_true, ↓reduceIte, henv, eqEnvI_lookup_eq]; rfl
          have h1 : Derives tb U .safe [] (.sort u) (.sort u) (.sort (.succ u)) := Derives.sortDF hu hu rfl
          have h2 : Derives tb U .safe [.cdecl (.sort u)] (.bvar 0) (.bvar 0) (.sort u) := by
            simpa [Expr.lift, Expr.liftN] using
              (Derives.bvar (t := tb) (U := U) (safety := .safe) (Γ := [.cdecl (.sort u)]) .zeroC)
          let Γ2 : List LocalDecl := [.cdecl (.bvar 0), .cdecl (.sort u)]
          have hα : Derives tb U .safe Γ2 (.bvar 1) (.bvar 1) (.sort u) := by
            simpa [Γ2, Expr.lift, Expr.liftN] using
              (Derives.bvar (t := tb) (U := U) (safety := .safe) (Γ := Γ2) (.succ .zeroC))
          have ha : Derives tb U .safe Γ2 (.bvar 0) (.bvar 0) (.bvar 1) := by
            simpa [Γ2, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
              (Derives.bvar (t := tb) (U := U) (safety := .safe) (Γ := Γ2) .zeroC)
          have heqC : Derives tb U .safe Γ2 (.const eqName [u]) (.const eqName [u]) (canonicalEqType.instL [u]) :=
            Derives.constDF hleq (by decide) (by simp [ConstInfo.type, ConstInfo.uvars, canonicalEqType, Expr.LevelWF, VLevel.WF])
              (by intro x hx; cases hx with | head => exact hu | tail _ h' => cases h')
              (by intro x hx; cases hx with | head => exact hu | tail _ h' => cases h')
              rfl (.cons rfl .nil)
          have heq1 := Derives.appDF heqC hα
          have heq2 := Derives.appDF (by simpa [canonicalEqType, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar, Expr.liftN_zero] using heq1) ha
          have heq3 := Derives.appDF (by simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN1_local] using heq2) ha
          exact ⟨_, by
            simpa [ConstInfo.type, canonicalEqReflType, Expr.instL, VLevel.inst, Expr.inst] using
              Derives.forallEDF h1 (Derives.forallEDF h2 heq3)⟩
    · cases ls with
      | nil => cases hlen
      | cons v rest =>
        cases rest with
        | nil => cases hlen
        | cons u rest2 =>
          cases rest2 with
          | cons _ _ => cases hlen
          | nil =>
            have hv : v.WF U := hwf v List.mem_cons_self
            have hu : u.WF U := hwf u (List.mem_cons_of_mem _ List.mem_cons_self)
            let tb := belowTheory smallEqSignature rank (rank (Lean4Lean.recName eqName))
            have hleq : tb.visible.lookup eqName =
                some (.inductInfo eqName 1 canonicalEqType 2 1 0 [eqName] [eqReflName] false false false) := by
              change (Option.map ConstInfo.hideProof (if decide (rank eqName < rank (Lean4Lean.recName eqName)) then smallEqSignature.env.lookup eqName else none)) = _
              have hlt : rank eqName < rank (Lean4Lean.recName eqName) := by
                simp [rank, eqName, eqReflName, Lean4Lean.recName]
              simp only [hlt, decide_true, ↓reduceIte, henv, eqEnvI_lookup_eq]; rfl
            have hlrf : tb.visible.lookup eqReflName =
                some (.ctorInfo eqReflName 1 canonicalEqReflType eqName 0 2 0 false) := by
              change (Option.map ConstInfo.hideProof (if decide (rank eqReflName < rank (Lean4Lean.recName eqName)) then smallEqSignature.env.lookup eqReflName else none)) = _
              have hlt : rank eqReflName < rank (Lean4Lean.recName eqName) := by
                simp [rank, eqName, eqReflName, Lean4Lean.recName]
              simp only [hlt, decide_true, ↓reduceIte, henv, eqEnvI_lookup_refl]; rfl
            have heqApp : ∀ {Γ : List LocalDecl} {α a b : Expr},
                Derives tb U .safe Γ α α (.sort u) →
                Derives tb U .safe Γ a a α → Derives tb U .safe Γ b b α →
                Derives tb U .safe Γ (.app (.app (.app (.const eqName [u]) α) a) b)
                  (.app (.app (.app (.const eqName [u]) α) a) b) (.sort .zero) := by
              intro Γ α a b hα ha hb
              have hc : Derives tb U .safe Γ (.const eqName [u]) (.const eqName [u]) (canonicalEqType.instL [u]) :=
                Derives.constDF hleq (by decide) (by simp [ConstInfo.type, ConstInfo.uvars, canonicalEqType, Expr.LevelWF, VLevel.WF])
                  (by intro x hx; cases hx with | head => exact hu | tail _ h' => cases h')
                  (by intro x hx; cases hx with | head => exact hu | tail _ h' => cases h')
                  rfl (.cons rfl .nil)
              have h1 := Derives.appDF hc hα
              have h2 := Derives.appDF (by simpa [canonicalEqType, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar, Expr.liftN_zero] using h1) ha
              have h3 := Derives.appDF (by simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN1_local] using h2) hb
              exact h3
            have hreflApp : ∀ {Γ : List LocalDecl} {α a : Expr},
                Derives tb U .safe Γ α α (.sort u) → Derives tb U .safe Γ a a α →
                Derives tb U .safe Γ (.app (.app (.const eqReflName [u]) α) a)
                  (.app (.app (.const eqReflName [u]) α) a)
                  (.app (.app (.app (.const eqName [u]) α) a) a) := by
              intro Γ α a hα ha
              have hc : Derives tb U .safe Γ (.const eqReflName [u]) (.const eqReflName [u]) (canonicalEqReflType.instL [u]) :=
                Derives.constDF hlrf (by decide) (by simp [ConstInfo.type, ConstInfo.uvars, canonicalEqReflType, Expr.LevelWF, VLevel.WF])
                  (by intro x hx; cases hx with | head => exact hu | tail _ h' => cases h')
                  (by intro x hx; cases hx with | head => exact hu | tail _ h' => cases h')
                  rfl (.cons rfl .nil)
              have h1 := Derives.appDF hc hα
              have h2 := Derives.appDF (by simpa [canonicalEqReflType, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar, Expr.liftN_zero] using h1) ha
              simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN1_local] using h2
            let d1 : Expr := .sort u
            let d2 : Expr := .bvar 0
            let d3 : Expr := eqMotiveTy.instL [v, u]
            let d4 : Expr := eqMinorTy.instL [v, u]
            let d5 : Expr := .bvar 3
            let d6 : Expr := .app (.app (.app (.const eqName [u]) (.bvar 4)) (.bvar 3)) (.bvar 0)
            have hD1 : Derives tb U .safe [] d1 d1 (.sort (.succ u)) := Derives.sortDF hu hu rfl
            have hD2 : Derives tb U .safe [.cdecl d1] d2 d2 (.sort u) := by
              simpa [d1, d2, Expr.lift, Expr.liftN] using
                (Derives.bvar (t := tb) (U := U) (safety := .safe) (Γ := [.cdecl d1]) .zeroC)
            let Γ2 : List LocalDecl := [.cdecl d2, .cdecl d1]
            have hD3 : Derives tb U .safe Γ2 d3 d3 (.sort (.imax u (.imax .zero (.succ v)))) := by
              have hα : Derives tb U .safe Γ2 (.bvar 1) (.bvar 1) (.sort u) := by
                simpa [Γ2, d1, Expr.lift, Expr.liftN] using (Derives.bvar (t := tb) (U := U) (safety := .safe) (Γ := Γ2) (.succ .zeroC))
              let Γ2b := .cdecl (.bvar 1) :: Γ2
              have hα2 : Derives tb U .safe Γ2b (.bvar 2) (.bvar 2) (.sort u) := by
                simpa [Γ2b, Γ2, d1, Expr.lift, Expr.liftN] using (Derives.bvar (t := tb) (U := U) (safety := .safe) (Γ := Γ2b) (.succ (.succ .zeroC)))
              have ha2 : Derives tb U .safe Γ2b (.bvar 1) (.bvar 1) (.bvar 2) := by
                simpa [Γ2b, Γ2, d2, Expr.lift, Expr.liftN, Expr.liftN_bvar] using (Derives.bvar (t := tb) (U := U) (safety := .safe) (Γ := Γ2b) (.succ .zeroC))
              have hb2 : Derives tb U .safe Γ2b (.bvar 0) (.bvar 0) (.bvar 2) := by
                simpa [Γ2b, Γ2, Expr.lift, Expr.liftN, Expr.liftN_bvar] using (Derives.bvar (t := tb) (U := U) (safety := .safe) (Γ := Γ2b) .zeroC)
              have heq_t := heqApp hα2 ha2 hb2
              have hv_s : Derives tb U .safe (.cdecl (.app (.app (.app (.const eqName [u]) (.bvar 2)) (.bvar 1)) (.bvar 0)) :: Γ2b)
                  (.sort v) (.sort v) (.sort (.succ v)) := Derives.sortDF hv hv rfl
              simpa [d3, eqMotiveTy, Expr.instL, VLevel.inst] using
                Derives.forallEDF hα (Derives.forallEDF heq_t hv_s)
            let Γ3 := .cdecl d3 :: Γ2
            have hD4 : Derives tb U .safe Γ3 d4 d4 (.sort v) := by
              have hα3 : Derives tb U .safe Γ3 (.bvar 2) (.bvar 2) (.sort u) := by
                simpa [Γ3, Γ2, d1, Expr.lift, Expr.liftN] using (Derives.bvar (t := tb) (U := U) (safety := .safe) (Γ := Γ3) (.succ (.succ .zeroC)))
              have ha3 : Derives tb U .safe Γ3 (.bvar 1) (.bvar 1) (.bvar 2) := by
                simpa [Γ3, Γ2, d2, Expr.lift, Expr.liftN, Expr.liftN_bvar] using (Derives.bvar (t := tb) (U := U) (safety := .safe) (Γ := Γ3) (.succ .zeroC))
              have hm3 : Derives tb U .safe Γ3 (.bvar 0) (.bvar 0) (d3.lift) := Derives.bvar .zeroC
              have hm_a := Derives.appDF (by simpa [d3, eqMotiveTy, Expr.instL, VLevel.inst, Expr.lift, Expr.liftN, Expr.liftN_bvar] using hm3) ha3
              have hm_r := Derives.appDF (by simpa [Expr.inst, Expr.instVar, Expr.liftN_zero] using hm_a) (hreflApp hα3 ha3)
              exact hm_r
            let Γ4 := .cdecl d4 :: Γ3
            have hD5 : Derives tb U .safe Γ4 d5 d5 (.sort u) := by
              simpa [Γ4, Γ3, Γ2, d1, d5, Expr.lift, Expr.liftN] using
                (Derives.bvar (t := tb) (U := U) (safety := .safe) (Γ := Γ4) (.succ (.succ (.succ .zeroC))))
            let Γ5 := .cdecl d5 :: Γ4
            have hD6 : Derives tb U .safe Γ5 d6 d6 (.sort .zero) := by
              have hα5 : Derives tb U .safe Γ5 (.bvar 4) (.bvar 4) (.sort u) := by
                simpa [Γ5, Γ4, Γ3, Γ2, d1, Expr.lift, Expr.liftN] using
                  (Derives.bvar (t := tb) (U := U) (safety := .safe) (Γ := Γ5) (.succ (.succ (.succ (.succ .zeroC)))))
              have ha5 : Derives tb U .safe Γ5 (.bvar 3) (.bvar 3) (.bvar 4) := by
                simpa [Γ5, Γ4, Γ3, Γ2, d2, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
                  (Derives.bvar (t := tb) (U := U) (safety := .safe) (Γ := Γ5) (.succ (.succ (.succ .zeroC))))
              have hb5 : Derives tb U .safe Γ5 (.bvar 0) (.bvar 0) (.bvar 4) := by
                simpa [Γ5, Γ4, d5, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
                  (Derives.bvar (t := tb) (U := U) (safety := .safe) (Γ := Γ5) .zeroC)
              exact heqApp hα5 ha5 hb5
            let Γ6 := .cdecl d6 :: Γ5
            have hBody : Derives tb U .safe Γ6 (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0))
                (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0)) (.sort v) := by
              have hm6 : Derives tb U .safe Γ6 (.bvar 3) (.bvar 3) (d3.liftN 4 0) := by
                simpa [Γ6, Γ5, Γ4, Γ3, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using
                  (Derives.bvar (t := tb) (U := U) (safety := .safe) (Γ := Γ6) (.succ (.succ (.succ .zeroC))))
              have hb6 : Derives tb U .safe Γ6 (.bvar 1) (.bvar 1) (.bvar 5) := by
                simpa [Γ6, Γ5, d5, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
                  (Derives.bvar (t := tb) (U := U) (safety := .safe) (Γ := Γ6) (.succ .zeroC))
              have he6 : Derives tb U .safe Γ6 (.bvar 0) (.bvar 0) d6.lift := Derives.bvar .zeroC
              have h1 := Derives.appDF (by simpa [d3, eqMotiveTy, Expr.instL, VLevel.inst, Expr.liftN, Expr.liftN_bvar] using hm6) hb6
              have h2 := Derives.appDF (by simpa [d6, Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.inst, Expr.instVar, Expr.liftN_zero] using h1) he6
              exact h2
            rw [hrec_type]
            exact ⟨_, by
              simpa [eqRecType, d1, d2, d3, d4, d5, d6, Expr.instL, VLevel.inst] using
                Derives.forallEDF hD1 (Derives.forallEDF hD2 (Derives.forallEDF hD3
                  (Derives.forallEDF hD4 (Derives.forallEDF hD5 (Derives.forallEDF hD6 hBody)))))⟩
  · intro tn _ _ _ _ _ _ _ _ _ _ _ nF _ _ _ i _ _ _ hl hlc _ hi _ _
    rcases hvis hl with ⟨rfl, hEq⟩ | ⟨_, hbad⟩ | ⟨_, hbad⟩
    · rcases hvis hlc with ⟨_, hbad⟩ | ⟨rfl, hRfl⟩ | ⟨_, hbad⟩
      · cases hbad
      · injection hRfl with _ _ _ _ _ _ hnF _
        subst hnF; cases hi
      · cases hbad
    · cases hbad
    · cases hbad

/-- Concrete positive control #1 (`natOn = false`): `smallEqQuotTheory` (`addQuotient (signature .empty eqNew)`)
has active `.v438` `quotEqn`, inactive `Eq.iota`, and satisfies `QuotPropStructTheory`. -/
public theorem smallEqQuotTheory_quotPropStruct : QuotPropStructTheory smallEqQuotTheory :=
  quotPropStruct_of_addQuotient smallEqSignature_propStruct (Revision.Controls.ready .v438)
    (fun _ _ _ _ _ _ _ _ hit => by
      change ((Revision.Controls.eqNew.after Env.empty).lookup eqName).map ConstInfo.hideProof = _ at hit
      rw [Revision.Controls.eq_unchanged, eqEnvI_lookup_eq] at hit
      cases (Option.some.inj hit); rfl)

/-- `smallEqQuotTheory.env` has no theorems, so `hideProofs` is the identity on it. -/
private theorem smallEqQuotTheory_visible_eq_env :
    smallEqQuotTheory.visible = smallEqQuotTheory.env := by
  have henv : smallEqQuotTheory.env = Revision.install .v438 eqEnvI := by
    change Revision.install .v438 (Revision.Controls.eqNew.after Env.empty) = _
    rw [Revision.Controls.eq_unchanged]
  rw [Theory.visible, show smallEqQuotTheory.revision = .v438 from rfl, henv]
  change (Revision.install .v438 eqEnvI).hideProofs = Revision.install .v438 eqEnvI
  rw [env_hideProofs_install_v438]
  congr 1
  cases heq : eqEnvI with
  | mk lk qi =>
    dsimp only [Env.hideProofs]
    congr 1
    funext c
    have hl := congrArg (fun E => E.lookup c) heq
    dsimp only at hl
    cases hlc : lk c with
    | none => rfl
    | some ci =>
      rw [← hl] at hlc
      rcases eqEnvI_lookup_cases hlc with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · rfl
      · rfl
      · rfl

/-- `smallEqQuotTheory` is a valid `.v438` theory. -/
public theorem smallEqQuotTheory_valid : smallEqQuotTheory.Valid where
  revision := rfl
  index := ((Revision.Layout.Supported.empty Env.empty).extend Revision.Controls.eqVerified).grow
    (Revision.Controls.ready .v438).grows
  closed := by
    rw [← smallEqQuotTheory_visible_eq_env]
    exact smallEqQuotTheory_quotPropStruct.closed
  bodies := by
    intro n ci v h hv
    have hvis : smallEqQuotTheory.visible.lookup n = some ci := by
      rw [smallEqQuotTheory_visible_eq_env]; exact h
    rw [smallEqQuotTheory_quotPropStruct.no_delta hvis] at hv
    cases hv
  laws := by
    intro df law
    rcases (smallEqQuotTheory_quotPropStruct.equations_iff df).1 law with rfl | ⟨h, _⟩
    · refine ⟨?_, ?_⟩ <;> simp [Theory.permitted, quotEqn, quotTel, quotLiftRedex, Expr.lamTel]
    · cases h
  active := by
    intro o df hreg
    rcases hreg with h0 | ⟨rfl, hmem⟩
    · exact h0.elim
    · obtain rfl := List.mem_singleton.1 hmem
      exact ⟨rfl, Revision.Controls.installed .v438, rfl⟩

set_option maxHeartbeats 1500000 in
/-- Concrete positive control #2 (`natOn = false` + `declare` / `InversionModel.extend`):
`smallEqQuotSoundTheory := smallEqQuotTheory.append [.axiomInfo quotSoundName 1 (soundType .v438) false]`
satisfies `QuotPropStructTheory`. -/
public theorem smallEqQuotSoundTheory_quotPropStruct :
    QuotPropStructTheory smallEqQuotSoundTheory := by
  refine smallEqQuotTheory_quotPropStruct.declare smallEqQuotTheory_valid ?_ (by decide +kernel) ?_
  · change (Revision.Controls.withQuot .v438).lookup quotSoundName = none
    rw [Revision.Controls.withQuot, Revision.install, Revision.Controls.eq_unchanged, eqEnvI,
      ← Check.extendN_eq]
    rfl
  · intro U ls hwf hlen
    have hbase : TypedDefEq false smallEqQuotTheory.guard smallEqQuotTheory.visible
        smallEqQuotTheory.equations 1 .safe []
        (Revision.soundType .v438) (Revision.soundType .v438) (.sort .zero) := by
      apply Check.check_sound (eqL := []) (arithL := []) (fuel := 48)
        (fun _ m => nomatch m) (fun _ m => nomatch m)
      change Check.check false .semEqZero (Revision.Controls.withQuot .v438).hideProofs
        [] [] 1 .safe 48 [] (Revision.soundType .v438) (Revision.soundType .v438) (.sort .zero) = true
      rw [Revision.Controls.withQuot, Revision.install, Revision.Controls.eq_unchanged, eqEnvI,
        ← Check.extendN_eq]
      decide +kernel
    exact ⟨.zero, Revision.Core.lift (TypedDefEq.instL_core hwf hbase)⟩

/-! ### Concrete positive control #3 (`natOn = true`: large `Nat` + small `Eq` + active `.v438` quotients) -/

/-- Large `Nat` + small `Eq` signature (inactive `Eq.iota`, active `Nat.rec` equations). -/
public abbrev largeNatSmallEqSignature : Theory :=
  Revision.signature natTheory Revision.Controls.eqNew

/-- Concrete large-`Nat` + small-`Eq` + active `.v438` quotient theory. -/
public abbrev largeNatSmallEqQuotTheory : Theory :=
  Revision.addQuotient largeNatSmallEqSignature

private theorem eqNew_after_lookup (E : Env) (c : Name) :
    (Revision.Controls.eqNew.after E).lookup c =
      if c = Lean4Lean.recName eqName then some (Block.recInfo eqDecl false 0)
      else if c = eqReflName then some (.ctorInfo eqReflName 1 canonicalEqReflType eqName 0 2 0 false)
      else if c = eqName then some (.inductInfo eqName 1 canonicalEqType 2 1 0 [eqName] [eqReflName] false false false)
      else E.lookup c := by
  have hrec : Revision.Controls.eqNew.records =
      [.inductInfo eqName 1 canonicalEqType 2 1 0 [eqName] [eqReflName] false false false,
       .ctorInfo eqReflName 1 canonicalEqReflType eqName 0 2 0 false,
       Block.recInfo eqDecl false 0] := by
    rfl
  change (Revision.Controls.eqNew.records.foldl Env.extend E).lookup c = _
  rw [hrec]
  simp only [List.foldl_cons, List.foldl_nil, Env.extend]
  rfl

private theorem eqNew_extend_index (idx : Name → Option Features) (n : Name) :
    Revision.Controls.eqNew.extend idx n =
      if nameEqB eqName n then some ⟨false, true, true, false, false⟩ else idx n := by
  change (Option.map Prod.snd
    (List.find? (fun p => nameEqB p.1.name n)
      [(eqDecl.types[0], ⟨false, true, true, false, false⟩)])).orElse (fun _ => idx n) = _
  simp only [List.find?]
  change (Option.map Prod.snd
    (match nameEqB eqName n with
     | true => some (eqDecl.types[0], ⟨false, true, true, false, false⟩)
     | false => none)).orElse (fun _ => idx n) = _
  cases nameEqB eqName n <;> rfl

private theorem name_ne_of_eqB_false {a b : Name} (h : nameEqB a b = false) : a ≠ b :=
  fun heq => by rw [nameEqB_iff.mpr heq] at h; cases h

public theorem largeNatSmallEqSignature_grows_smallEq :
    Grows smallEqSignature largeNatSmallEqSignature where
  revision := rfl
  projection := rfl
  names := {
    lookup := by
      intro c ci hit
      change (Revision.Controls.eqNew.after Env.empty).lookup c = some ci at hit
      change (Revision.Controls.eqNew.after natTheory.env).lookup c = some ci
      rw [eqNew_after_lookup] at hit ⊢
      by_cases h1 : c = Lean4Lean.recName eqName
      · simpa [h1] using hit
      · by_cases h2 : c = eqReflName
        · simpa [h1, h2] using hit
        · by_cases h3 : c = eqName
          · simpa [h1, h2, h3] using hit
          · simp [h1, h2, h3] at hit; cases hit
    quotInit := id
  }
  features := by
    intro n a h
    change Revision.Controls.eqNew.extend Theory.empty.index n = some a at h
    change Revision.Controls.eqNew.extend natTheory.index n = some a
    rw [eqNew_extend_index] at h ⊢
    cases hc : nameEqB eqName n with
    | true => simpa [hc] using h
    | false => simp [hc] at h; cases h
  equations := by intro _ _ h; cases h

public theorem largeNatSmallEqSignature_grows_natTheory :
    Grows natTheory largeNatSmallEqSignature where
  revision := rfl
  projection := rfl
  names := {
    lookup := by
      intro c ci hit
      have hvis : natTheory.visible.lookup c = some ci.hideProof := by
        rw [Theory.visible, natTheory_revision]
        exact Env.lookup_hideProofs hit
      have hne : c ≠ eqName ∧ c ≠ eqReflName ∧ c ≠ Lean4Lean.recName eqName := by
        rcases natTheory_visible_lookup hvis with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
          exact ⟨name_ne_of_eqB_false (by decide), name_ne_of_eqB_false (by decide),
            name_ne_of_eqB_false (by decide)⟩
      change (Revision.Controls.eqNew.after natTheory.env).lookup c = some ci
      rw [eqNew_after_lookup]
      simp [hne.1, hne.2.1, hne.2.2, hit]
    quotInit := id
  }
  features := by
    intro n a h
    change Revision.Controls.eqNew.extend natTheory.index n = some a
    rw [eqNew_extend_index]
    have hne : nameEqB eqName n = false := by
      rw [natTheory_index_eq] at h
      cases hc : nameEqB natName n with
      | false => simp [hc] at h
      | true =>
        have hEq : natName = n := nameEqB_iff.mp hc
        subst hEq; decide
    simpa [hne] using h
  equations _ _ h := h

public theorem largeNatSmallEqSignature_largeNatPropStruct :
    LargeNatPropStructTheory largeNatSmallEqSignature := by
  refine largeNatPropStruct_of_join smallEqSignature_propStruct
    largeNatSmallEqSignature_grows_smallEq largeNatSmallEqSignature_grows_natTheory ?_ ?_ ?_ ?_
  · intro n ci hit
    change ((Revision.Controls.eqNew.after natTheory.env).lookup n).map ConstInfo.hideProof = some ci at hit
    rw [eqNew_after_lookup] at hit
    by_cases h1 : n = Lean4Lean.recName eqName
    · left
      change ((Revision.Controls.eqNew.after Env.empty).lookup n).map ConstInfo.hideProof = some ci
      rw [eqNew_after_lookup]; simpa [h1] using hit
    · by_cases h2 : n = eqReflName
      · left
        change ((Revision.Controls.eqNew.after Env.empty).lookup n).map ConstInfo.hideProof = some ci
        rw [eqNew_after_lookup]; simpa [h1, h2] using hit
      · by_cases h3 : n = eqName
        · left
          change ((Revision.Controls.eqNew.after Env.empty).lookup n).map ConstInfo.hideProof = some ci
          rw [eqNew_after_lookup]; simpa [h1, h2, h3] using hit
        · right
          simp only [h1, h2, h3, ↓reduceIte] at hit
          exact hit
  · intro n ci hit
    have hne : n ≠ eqName ∧ n ≠ eqReflName ∧ n ≠ Lean4Lean.recName eqName := by
      rcases natTheory_visible_lookup hit with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        exact ⟨name_ne_of_eqB_false (by decide), name_ne_of_eqB_false (by decide),
          name_ne_of_eqB_false (by decide)⟩
    change ((Revision.Controls.eqNew.after Env.empty).lookup n).map ConstInfo.hideProof = none
    rw [eqNew_after_lookup]
    simp [hne.1, hne.2.1, hne.2.2]; rfl
  · intro n iu T np ni nn all ctor recFlag reflFlag risk hl hallow
    change ((Revision.Controls.eqNew.after Env.empty).lookup n).map ConstInfo.hideProof = _ at hl
    rw [eqNew_after_lookup] at hl
    by_cases h1 : n = Lean4Lean.recName eqName
    · simp only [h1, ↓reduceIte, Option.map_some] at hl
      cases (Option.some.inj hl)
    · by_cases h2 : n = eqReflName
      · subst h2
        have hne : eqReflName ≠ Lean4Lean.recName eqName := name_ne_of_eqB_false (by decide)
        simp only [hne, ↓reduceIte, Option.map_some] at hl
        cases (Option.some.inj hl)
      · by_cases h3 : n = eqName
        · subst h3
          exfalso
          change (false || (Revision.Controls.eqNew.extend natTheory.index eqName).any Features.projections) = true at hallow
          rw [eqNew_extend_index] at hallow
          have : nameEqB eqName eqName = true := nameEqB_iff.mpr rfl
          simp [this] at hallow
        · simp only [h1, h2, h3, ↓reduceIte] at hl; cases hl
  · intro df law
    obtain ⟨o, hreg, _⟩ := law
    exact Or.inr ⟨o, hreg, natTheory_valid.active hreg⟩

public theorem largeNatSmallEqSignature_ready :
    Revision.Ready .v438 largeNatSmallEqSignature.env := by
  refine ⟨?_, ?_, (Revision.fresh_iff .v438).2 ?_⟩
  · change (Revision.Controls.eqNew.records.foldl Env.extend natTheory.env).quotInit = false
    rw [Env.quotInit_foldl_extend]
    rfl
  · exact eqEnvI_installed.mono (by
      rw [← Revision.Controls.eq_unchanged]
      exact largeNatSmallEqSignature_grows_smallEq.names)
  · intro ci hmem
    have hname := List.mem_map_of_mem (f := ConstInfo.name) hmem
    rw [quotInfos_names] at hname
    change (Revision.Controls.eqNew.after natTheory.env).lookup ci.name = none
    rw [eqNew_after_lookup]
    have hq_not_eq : ci.name ≠ Lean4Lean.recName eqName ∧ ci.name ≠ eqReflName ∧ ci.name ≠ eqName := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hname
      rcases hname with h | h | h | h <;> rw [h] <;>
        exact ⟨name_ne_of_eqB_false (by decide), name_ne_of_eqB_false (by decide),
          name_ne_of_eqB_false (by decide)⟩
    simp only [hq_not_eq.1, hq_not_eq.2.1, hq_not_eq.2.2, ↓reduceIte]
    cases hnat : natTheory.env.lookup ci.name with
    | none => rfl
    | some raw =>
      exfalso
      have hvis : natTheory.visible.lookup ci.name = some raw.hideProof := by
        rw [Theory.visible, natTheory_revision]; exact Env.lookup_hideProofs hnat
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hname
      rcases hname with h | h | h | h <;> rw [h] at hvis <;>
        rcases natTheory_visible_lookup hvis with ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ <;>
        exact name_ne_of_eqB_false (by decide) heq

/-- Concrete positive control #3 (`natOn = true`): `largeNatSmallEqQuotTheory`
(`addQuotient (signature natTheory eqNew)`) has active `.v438` `quotEqn` + large `Nat.rec`
equations, inactive `Eq.iota`, and satisfies `LargeNatQuotPropStructTheory`. -/
public theorem largeNatSmallEqQuotTheory_largeNatQuotPropStruct :
    LargeNatQuotPropStructTheory largeNatSmallEqQuotTheory :=
  largeNatQuotPropStruct_of_addQuotient
    largeNatSmallEqSignature_largeNatPropStruct
    largeNatSmallEqSignature_ready
    (fun _ _ _ _ _ _ _ _ hit => by
      change ((Revision.Controls.eqNew.after natTheory.env).lookup eqName).map ConstInfo.hideProof = _ at hit
      rw [eqNew_after_lookup] at hit
      have h1 : eqName ≠ Lean4Lean.recName eqName := name_ne_of_eqB_false (by decide)
      have h2 : eqName ≠ eqReflName := name_ne_of_eqB_false (by decide)
      simp only [h1, h2, ↓reduceIte, Option.map_some] at hit
      cases (Option.some.inj hit); rfl)

end Mettapedia.Languages.Lean.Spec.QuotShapeAlgebra
