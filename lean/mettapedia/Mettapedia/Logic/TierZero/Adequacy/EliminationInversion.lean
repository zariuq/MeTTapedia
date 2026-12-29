module

public import Mettapedia.Logic.TierZero.Adequacy.NaturalInversion
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SpineDomains
public import Mettapedia.Languages.Lean.Spec.InversionTransfer
import all Lean.Level

/-!
# Conversion inversion across elimination policies and structural transfer

This module lifts the pure-`Spec` inversion theorems of `InertShapeInversion`,
`NatShapeLogRel`, and `InversionTransfer` to `TypeGeneration.Inversion`, product
domain inversion (`Path Γ (.forallE A B) (.forallE C D) → Path Γ A C`), and
`TypedSpine.Domains`:

1. **General `InertTheory` bridge**: every ranked inert `.v438` theory is
   `TypeGeneration.Regular`, satisfies `TypeGeneration.Inversion`, satisfies
   product domain inversion, keeps `Sort` disjoint from `forallE`, and
   satisfies `TypedSpine.Domains` for every head in every introduced context.
2. **Both natural-number elimination policies**: `admitted largeNat`
   (= `NaturalEquations.theory`) and `admitted natSmall` both satisfy full
   sort, domain, and codomain inversion and `TypedSpine.Domains` across every
   universe depth `U` and every active-name predicate `P`.
3. **Additional concrete `InertTheory` policies**: `Theory.empty`,
   `admitted (wrap plain)`, and `admitted accNew`.
4. **Non-inert conservative retraction and separating negative control**:
   `cdEqTheory` (with computation equations `piEq` and `cdEq`) satisfies
   `TypeGeneration.Regular`, `TypeGeneration.Inversion`, product domain
   inversion, and `TypedSpine.Domains` via `cdEq_retraction`; meanwhile
   `piEqTheory` satisfies `TypeGeneration.Regular`, `Grows piEqTheory cdEqTheory`,
   and sort inversion (by forward transfer), yet **fails** `TypeGeneration.Inversion`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.EliminationInversion

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.NatWeakHead
open Mettapedia.Languages.Lean.Spec.NatShapeLattice
open Mettapedia.Languages.Lean.Spec.NatShapeLogRel
open Mettapedia.Languages.Lean.Spec.InertShapeInversion
open Mettapedia.Languages.Lean.Spec.InversionTransfer
open Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
open Mettapedia.Logic.TierZero.Adequacy.NaturalInversion
open Revision (Theory Grows)
open Revision.HistoryControls (admitted largeNat wrap plain)
open Revision.Controls (natSmall accNew accessible accessibleRec propOnly)
open TypeGeneration (Path Shape Generated Exposed Regular Inversion)
open ReadbackTerms (Entered)
open Lean4Lean (VLevel)
open _root_.Lean (DefinitionSafety Name)

/-! ## 1. Path transport, `TypedSpine.Domains`, and the general `InertTheory` bridge -/

/-- Convert a `TypeGeneration.Path` into a `NatWeakHead.TypePath`. -/
theorem toSpecPath {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl} {A B : Expr}
    (p : Path t U s Γ A B) : TypePath t U s Γ A B := by
  induction p with
  | same => exact .same
  | next _ h ih => exact .next ih h

/-- Convert a `NatWeakHead.TypePath` into a `TypeGeneration.Path`. -/
theorem ofSpecPath {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl} {A B : Expr}
    (p : TypePath t U s Γ A B) : Path t U s Γ A B := by
  induction p with
  | same => exact .same
  | next _ h ih => exact .next ih h

/-- Any regular theory with both `TypeGeneration.Inversion` and product domain inversion
satisfies `TypedSpine.Domains` for every head `f` in every introduced context. -/
public theorem typedSpine_domains_of_inversion
    {t : Theory} {U : Nat} {P : Name → Prop} {Γ : List LocalDecl} {f : Expr}
    (ok : Regular t .safe)
    (inv : Inversion t U .safe P)
    (dom : ∀ ⦃Γ A B C D⦄, Entered .introduced U P t .safe Γ →
      Path t U .safe Γ (.forallE A B) (.forallE C D) → Path t U .safe Γ A C)
    (ctx : Entered .introduced U P t .safe Γ) :
    TypedSpine.Domains t U .safe Γ f :=
  fun _ _ _ _ _ h1 h2 => ok.collapse inv ctx (dom ctx (ok.path inv ctx h1 h2))

/-- Every `InertTheory` satisfies `TypeFormation.Signature t .safe`. -/
public theorem inertTheory_typeFormation {t : Theory} (ht : InertTheory t) :
    TypeFormation.Signature t .safe where
  products := ht.products
  constant _ _ hit safe _ _ wf len := ht.constant_formed hit safe wf len
  rule _ law := (ht.no_equations _ law).elim

/-- Every `InertTheory` satisfies `TypeGeneration.Exposed t .safe`. -/
public theorem inertTheory_exposed {t : Theory} (ht : InertTheory t) :
    Exposed t .safe where
  definition _ _ _ hit _ hval := by
    have hnone := ht.no_delta hit
    rw [hval] at hnone; cases hnone
  rule _ law := (ht.no_equations _ law).elim

/-- Every `InertTheory` satisfies `TypeGeneration.Regular t .safe`. -/
public theorem inertTheory_regular {t : Theory} (ht : InertTheory t) :
    Regular t .safe :=
  ⟨ht.closed, ht.quiet, inertTheory_typeFormation ht, inertTheory_exposed ht⟩

/-- Every context entered under `.introduced` in an `InertTheory` is a well-formed `InertCtx`. -/
public theorem inertTheory_entered_to_inertCtx {t : Theory} (ht : InertTheory t)
    {U : Nat} {P : Name → Prop} {Γ : List LocalDecl}
    (h : Entered .introduced U P t .safe Γ) : InertCtx t U Γ := by
  have hsig := inertTheory_typeFormation ht
  generalize eq : ReadbackTerms.LocalRule.introduced = rule at h
  induction h with
  | initial => exact .nil
  | external bad => cases eq.trans bad
  | formed _ ty ih => exact .cdecl ih ty
  | inhabited prev typed ih =>
    have hctx := TypeFormation.entered ht.closed hsig (eq ▸ prev)
    obtain ⟨_, hty⟩ := TypeFormation.validity ht.closed hsig typed hctx
    exact .cdecl ih hty
  | domain prev fn ih =>
    have hctx := TypeFormation.entered ht.closed hsig (eq ▸ prev)
    obtain ⟨_, hty⟩ := (TypeFormation.product ht.closed hsig hctx
      (TypeFormation.validity ht.closed hsig fn hctx)).1
    exact .cdecl ih hty
  | defined prev typed ih =>
    have hctx := TypeFormation.entered ht.closed hsig (eq ▸ prev)
    obtain ⟨_, hty⟩ := TypeFormation.validity ht.closed hsig typed hctx
    exact .ldecl ih hty typed

/-- Every `InertTheory` satisfies `TypeGeneration.Inversion` at every universe depth `U`
and for every active-name predicate `P`. -/
public theorem inertTheory_inversion {t : Theory} (ht : InertTheory t)
    (U : Nat) (P : Name → Prop) : Inversion t U .safe P where
  sorts _ _ _ hctx p :=
    inert_sort_inv ht (inertTheory_entered_to_inertCtx ht hctx) (toSpecPath p)
  products _ _ _ _ _ hctx p :=
    ofSpecPath (inert_forallE_inv ht (inertTheory_entered_to_inertCtx ht hctx) (toSpecPath p)).2

/-- Product domain inversion for every `InertTheory`: convertible dependent products have
convertible domains in the same introduced context. -/
public theorem inertTheory_product_domain {t : Theory} (ht : InertTheory t)
    {U : Nat} {P : Name → Prop} {Γ : List LocalDecl} {A B C D : Expr}
    (hctx : Entered .introduced U P t .safe Γ)
    (p : Path t U .safe Γ (.forallE A B) (.forallE C D)) :
    Path t U .safe Γ A C :=
  ofSpecPath (inert_forallE_inv ht (inertTheory_entered_to_inertCtx ht hctx) (toSpecPath p)).1

/-- Sorts and products remain disjoint in every introduced context of an `InertTheory`. -/
public theorem inertTheory_sort_forallE_false {t : Theory} (ht : InertTheory t)
    {U : Nat} {P : Name → Prop} {Γ : List LocalDecl} {l : VLevel} {A B : Expr}
    (hctx : Entered .introduced U P t .safe Γ) :
    ¬ Path t U .safe Γ (.sort l) (.forallE A B) := fun p =>
  inert_sort_forallE_false ht (inertTheory_entered_to_inertCtx ht hctx) (toSpecPath p)

/-- Every `InertTheory` satisfies `TypedSpine.Domains` for every head `f` in every
introduced context. -/
public theorem inertTheory_typedSpine_domains {t : Theory} (ht : InertTheory t)
    {U : Nat} {P : Name → Prop} {Γ : List LocalDecl} {f : Expr}
    (hctx : Entered .introduced U P t .safe Γ) :
    TypedSpine.Domains t U .safe Γ f :=
  typedSpine_domains_of_inversion (inertTheory_regular ht) (inertTheory_inversion ht U P)
    (fun _ _ _ _ _ c p => inertTheory_product_domain ht c p) hctx

/-! ## 2. Large-elimination natural family (`admitted largeNat` = `NaturalEquations.theory`) -/

/-- Every context entered under `.introduced` in `admitted largeNat` (for any active-name
predicate `P`) is a well-formed `NatCtx`. -/
public theorem largeNat_entered_to_natCtx {U : Nat} {P : Name → Prop} {Γ : List LocalDecl}
    (h : Entered .introduced U P (admitted largeNat) .safe Γ) : NatCtx U Γ := by
  generalize eq : ReadbackTerms.LocalRule.introduced = rule at h
  induction h with
  | initial => exact .nil
  | external bad => cases eq.trans bad
  | formed _ ty ih => exact .cdecl ih ty
  | inhabited prev typed ih =>
    have hctx := TypeFormation.entered NaturalNames.regular.closed NaturalNames.regular.types (eq ▸ prev)
    obtain ⟨_, hty⟩ := TypeFormation.validity NaturalNames.regular.closed NaturalNames.regular.types typed hctx
    exact .cdecl ih hty
  | domain prev fn ih =>
    have hctx := TypeFormation.entered NaturalNames.regular.closed NaturalNames.regular.types (eq ▸ prev)
    obtain ⟨_, hty⟩ := (TypeFormation.product NaturalNames.regular.closed NaturalNames.regular.types hctx
      (TypeFormation.validity NaturalNames.regular.closed NaturalNames.regular.types fn hctx)).1
    exact .cdecl ih hty
  | defined prev typed ih =>
    have hctx := TypeFormation.entered NaturalNames.regular.closed NaturalNames.regular.types (eq ▸ prev)
    obtain ⟨_, hty⟩ := TypeFormation.validity NaturalNames.regular.closed NaturalNames.regular.types typed hctx
    exact .ldecl ih hty typed

/-- `TypeGeneration.Inversion` for the large-elimination natural family at every universe depth `U`
and every active-name predicate `P`. -/
public theorem largeNatInversion (U : Nat) (P : Name → Prop) :
    Inversion (admitted largeNat) U .safe P where
  sorts _ _ _ hctx p :=
    nat_sort_inv (largeNat_entered_to_natCtx hctx) (toSpecPath p)
  products _ _ _ _ _ hctx p :=
    ofSpecPath (nat_forallE_inv (largeNat_entered_to_natCtx hctx) (toSpecPath p)).2

/-- Product domain inversion for the large-elimination natural family
(`admitted largeNat` = `NaturalEquations.theory`). -/
public theorem largeNat_product_domain {U : Nat} {P : Name → Prop} {Γ : List LocalDecl}
    {A B C D : Expr}
    (hctx : Entered .introduced U P (admitted largeNat) .safe Γ)
    (p : Path (admitted largeNat) U .safe Γ (.forallE A B) (.forallE C D)) :
    Path (admitted largeNat) U .safe Γ A C :=
  ofSpecPath (nat_forallE_inv (largeNat_entered_to_natCtx hctx) (toSpecPath p)).1

/-- Sorts and products remain disjoint in `admitted largeNat` for every `P`. -/
public theorem largeNat_sort_forallE_false {U : Nat} {P : Name → Prop} {Γ : List LocalDecl}
    {l : VLevel} {A B : Expr}
    (hctx : Entered .introduced U P (admitted largeNat) .safe Γ) :
    ¬ Path (admitted largeNat) U .safe Γ (.sort l) (.forallE A B) := fun p =>
  nat_sort_forallE_false (largeNat_entered_to_natCtx hctx) (toSpecPath p)

/-- `TypedSpine.Domains` for every head `f` in every introduced context of `admitted largeNat`. -/
public theorem largeNat_typedSpine_domains {U : Nat} {P : Name → Prop} {Γ : List LocalDecl}
    {f : Expr} (hctx : Entered .introduced U P (admitted largeNat) .safe Γ) :
    TypedSpine.Domains (admitted largeNat) U .safe Γ f :=
  typedSpine_domains_of_inversion NaturalNames.regular (largeNatInversion U P)
    (fun _ _ _ _ _ c p => largeNat_product_domain c p) hctx

/-! ## 3. Concrete `InertTheory` instances and policy corollaries -/

/-! ### 3a. Empty theory (`Theory.empty`) -/

/-- `Theory.empty` is an `InertTheory`. -/
public theorem empty_inert : InertTheory Theory.empty where
  revision := rfl
  closed := (Revision.History.empty (policy := .standard)).valid.hidden
  no_delta {_ _} hit := by
    simp [Theory.empty, Theory.visible, Revision.visible, Env.hideProofs, Env.empty] at hit
  no_proj _ h := by
    rw [Theory.revised_allow rfl] at h
    obtain ⟨_, ha, _⟩ := h; cases ha
  no_eta _ h := by
    rw [Theory.revised_allow rfl] at h
    obtain ⟨_, ha, _⟩ := h; cases ha
  no_equations _ h := by rcases h with ⟨_, hreg, _⟩; cases hreg
  ranked := ⟨fun _ => 0, 0,
    ⟨fun {_ _} hit => by
      simp [Theory.empty, Theory.visible, Revision.visible, Env.hideProofs, Env.empty] at hit,
     fun {_ _ _ _} hit => by
      simp [Theory.empty, Theory.visible, Revision.visible, Env.hideProofs, Env.empty] at hit⟩⟩

public theorem empty_regular : Regular Theory.empty .safe := inertTheory_regular empty_inert

public theorem emptyInversion (U : Nat) (P : Name → Prop) : Inversion Theory.empty U .safe P :=
  inertTheory_inversion empty_inert U P

public theorem empty_product_domain {U : Nat} {P : Name → Prop} {Γ : List LocalDecl}
    {A B C D : Expr}
    (hctx : Entered .introduced U P Theory.empty .safe Γ)
    (p : Path Theory.empty U .safe Γ (.forallE A B) (.forallE C D)) :
    Path Theory.empty U .safe Γ A C :=
  inertTheory_product_domain empty_inert hctx p

public theorem empty_sort_forallE_false {U : Nat} {P : Name → Prop} {Γ : List LocalDecl}
    {l : VLevel} {A B : Expr}
    (hctx : Entered .introduced U P Theory.empty .safe Γ) :
    ¬ Path Theory.empty U .safe Γ (.sort l) (.forallE A B) :=
  inertTheory_sort_forallE_false empty_inert hctx

public theorem empty_typedSpine_domains {U : Nat} {P : Name → Prop} {Γ : List LocalDecl}
    {f : Expr} (hctx : Entered .introduced U P Theory.empty .safe Γ) :
    TypedSpine.Domains Theory.empty U .safe Γ f :=
  inertTheory_typedSpine_domains empty_inert hctx

/-! ### 3b. Small-elimination natural family (`admitted natSmall`) and unified natural policy -/

private def natSmallRank (n : Name) : Nat :=
  if nameEqB n natName then 0
  else if nameEqB n natZeroName || nameEqB n natSuccName then 1
  else 2

private theorem natSmall_lookup_nat :
    natSmallTheory.visible.lookup natName = some natInductInfo := by
  change ((Revision.Controls.natSmall.records.foldl Env.extend Env.empty).lookup natName).map
    ConstInfo.hideProof = some natInductInfo
  rw [natSmallTheory_records_eq, ← Check.extendN_eq]
  rfl

private theorem natSmall_lookup_zero :
    natSmallTheory.visible.lookup natZeroName = some natZeroInfo := by
  change ((Revision.Controls.natSmall.records.foldl Env.extend Env.empty).lookup natZeroName).map
    ConstInfo.hideProof = some natZeroInfo
  rw [natSmallTheory_records_eq, ← Check.extendN_eq]
  rfl

private theorem natSmall_lookup_succ :
    natSmallTheory.visible.lookup natSuccName = some natSuccInfo := by
  change ((Revision.Controls.natSmall.records.foldl Env.extend Env.empty).lookup natSuccName).map
    ConstInfo.hideProof = some natSuccInfo
  rw [natSmallTheory_records_eq, ← Check.extendN_eq]
  rfl

private theorem natSmall_const_nat {r U : Nat} (hr : 0 < r) {Γ : List LocalDecl} :
    Revision.Derives (belowTheory natSmallTheory natSmallRank r) U .safe Γ
      (.const natName []) (.const natName []) (.sort (.succ .zero)) := by
  have hit : (belowTheory natSmallTheory natSmallRank r).visible.lookup natName = some natInductInfo :=
    (belowTheory_visible_lookup_iff rfl natSmallRank r).2 ⟨hr, natSmall_lookup_nat⟩
  have h := Revision.Derives.constDF (t := belowTheory natSmallTheory natSmallRank r) (U := U)
    (safety := .safe) (Γ := Γ) hit (by decide) trivial
    (by intro _ hm; cases hm) (by intro _ hm; cases hm) rfl .nil
  simpa [natInductInfo, ConstInfo.type, Expr.instL, VLevel.inst] using h

private theorem natSmall_const_zero {r U : Nat} (hr : 1 < r) {Γ : List LocalDecl} :
    Revision.Derives (belowTheory natSmallTheory natSmallRank r) U .safe Γ
      (.const natZeroName []) (.const natZeroName []) (.const natName []) := by
  have hit : (belowTheory natSmallTheory natSmallRank r).visible.lookup natZeroName = some natZeroInfo :=
    (belowTheory_visible_lookup_iff rfl natSmallRank r).2 ⟨hr, natSmall_lookup_zero⟩
  have h := Revision.Derives.constDF (t := belowTheory natSmallTheory natSmallRank r) (U := U)
    (safety := .safe) (Γ := Γ) hit (by decide) (by decide)
    (by intro _ hm; cases hm) (by intro _ hm; cases hm) rfl .nil
  simpa [natZeroInfo, ConstInfo.type, Expr.instL] using h

private theorem natSmall_const_succ {r U : Nat} (hr : 1 < r) {Γ : List LocalDecl} :
    Revision.Derives (belowTheory natSmallTheory natSmallRank r) U .safe Γ
      (.const natSuccName []) (.const natSuccName [])
      (.forallE (.const natName []) (.const natName [])) := by
  have hit : (belowTheory natSmallTheory natSmallRank r).visible.lookup natSuccName = some natSuccInfo :=
    (belowTheory_visible_lookup_iff rfl natSmallRank r).2 ⟨hr, natSmall_lookup_succ⟩
  have h := Revision.Derives.constDF (t := belowTheory natSmallTheory natSmallRank r) (U := U)
    (safety := .safe) (Γ := Γ) hit (by decide) (by decide)
    (by intro _ hm; cases hm) (by intro _ hm; cases hm) rfl .nil
  simpa [natSuccInfo, ConstInfo.type, Expr.instL] using h

/-- `admitted natSmall` is an `InertTheory` (with ranks `Nat ↦ 0`, `Nat.zero/Nat.succ ↦ 1`,
`Nat.rec ↦ 2`). -/
public theorem smallNat_inert : InertTheory (admitted natSmall) where
  revision := rfl
  closed := Revision.HistoryControls.small_stuck.1.valid.hidden
  no_delta {_ _} hit := natSmallTheory_no_delta hit
  no_proj _ := natSmallTheory_no_proj
  no_eta _ := natSmallTheory_no_eta
  no_equations := natSmallTheory_no_equations
  ranked := by
    refine ⟨natSmallRank, 3, ?_, ?_⟩
    · intro c ci hit
      rcases natSmallTheory_visible_lookup hit with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        exact Nat.lt_of_sub_eq_succ rfl
    · intro c ci U ls hit _ _ len
      rcases natSmallTheory_visible_lookup hit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases ls with
        | cons _ _ => cases len
        | nil =>
          exact ⟨_, by simpa [natInductInfo, ConstInfo.type, Expr.instL, VLevel.inst] using
            (Revision.Derives.sortDF (t := belowTheory natSmallTheory natSmallRank (natSmallRank natName))
              (U := U) (safety := .safe) (Γ := []) (l := .succ .zero) (l' := .succ .zero) trivial trivial rfl)⟩
      · cases ls with
        | cons _ _ => cases len
        | nil =>
          exact ⟨_, by simpa [natZeroInfo, ConstInfo.type, Expr.instL] using
            natSmall_const_nat (r := natSmallRank natZeroName) (U := U) (by decide) (Γ := [])⟩
      · cases ls with
        | cons _ _ => cases len
        | nil =>
          have hN := natSmall_const_nat (r := natSmallRank natSuccName) (U := U) (by decide) (Γ := [])
          have hN1 := natSmall_const_nat (r := natSmallRank natSuccName) (U := U) (by decide)
            (Γ := [.cdecl (.const natName [])])
          exact ⟨_, by simpa [natSuccInfo, ConstInfo.type, Expr.instL] using Revision.Derives.forallEDF hN hN1⟩
      · cases ls with
        | cons _ _ => cases len
        | nil =>
          rw [natSmallRecInfo_type_eq]
          let t2 := belowTheory natSmallTheory natSmallRank (natSmallRank natRecName)
          have hr0 : 0 < natSmallRank natRecName := by decide
          have hr1 : 1 < natSmallRank natRecName := by decide
          let natE : Expr := .const natName []
          let motTy : Expr := .forallE natE (.sort .zero)
          let hzTy : Expr := .app (.bvar 0) (.const natZeroName [])
          let hsTy : Expr := .forallE natE (.forallE (.app (.bvar 2) (.bvar 0))
            (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))
          have hMot : Revision.Derives t2 U .safe [] motTy motTy (.sort (.imax (.succ .zero) (.succ .zero))) :=
            Revision.Derives.forallEDF (natSmall_const_nat hr0) (Revision.Derives.sortDF trivial trivial rfl)
          have hHz : Revision.Derives t2 U .safe [.cdecl motTy] hzTy hzTy (.sort .zero) := by
            have hb : Revision.Derives t2 U .safe [.cdecl motTy] (.bvar 0) (.bvar 0) motTy := by
              simpa [motTy, natE, Expr.lift, Expr.liftN] using
                (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := [.cdecl motTy]) .zeroC)
            exact Revision.Derives.appDF hb (natSmall_const_zero hr1)
          have hHs : Revision.Derives t2 U .safe [.cdecl hzTy, .cdecl motTy] hsTy hsTy
              (.sort (.imax (.succ .zero) (.imax .zero .zero))) := by
            let Γ3 := LocalDecl.cdecl natE :: .cdecl hzTy :: .cdecl motTy :: []
            let Γ4 := LocalDecl.cdecl (.app (.bvar 2) (.bvar 0)) :: Γ3
            have hM3 : Revision.Derives t2 U .safe Γ3 (.bvar 2) (.bvar 2) motTy := by
              simpa [motTy, natE, Expr.lift, Expr.liftN] using
                (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ3) (.succ (.succ .zeroC)))
            have hN3 : Revision.Derives t2 U .safe Γ3 (.bvar 0) (.bvar 0) natE := by
              simpa [natE, Expr.lift, Expr.liftN] using
                (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ3) .zeroC)
            have hMn : Revision.Derives t2 U .safe Γ3 (.app (.bvar 2) (.bvar 0)) (.app (.bvar 2) (.bvar 0)) (.sort .zero) :=
              Revision.Derives.appDF hM3 hN3
            have hM4 : Revision.Derives t2 U .safe Γ4 (.bvar 3) (.bvar 3) motTy := by
              simpa [motTy, natE, Expr.lift, Expr.liftN] using
                (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ4) (.succ (.succ (.succ .zeroC))))
            have hN4 : Revision.Derives t2 U .safe Γ4 (.bvar 1) (.bvar 1) natE := by
              simpa [natE, Expr.lift, Expr.liftN] using
                (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ4) (.succ .zeroC))
            have hSn : Revision.Derives t2 U .safe Γ4 (.app (.const natSuccName []) (.bvar 1))
                (.app (.const natSuccName []) (.bvar 1)) natE :=
              Revision.Derives.appDF (natSmall_const_succ hr1) hN4
            have hMsn : Revision.Derives t2 U .safe Γ4 (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1)))
                (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))) (.sort .zero) :=
              Revision.Derives.appDF hM4 hSn
            exact Revision.Derives.forallEDF (natSmall_const_nat hr0) (Revision.Derives.forallEDF hMn hMsn)
          have hRes : Revision.Derives t2 U .safe [.cdecl hsTy, .cdecl hzTy, .cdecl motTy]
              (.forallE natE (.app (.bvar 3) (.bvar 0)))
              (.forallE natE (.app (.bvar 3) (.bvar 0)))
              (.sort (.imax (.succ .zero) .zero)) := by
            let Γ4' := LocalDecl.cdecl natE :: .cdecl hsTy :: .cdecl hzTy :: .cdecl motTy :: []
            have hM4' : Revision.Derives t2 U .safe Γ4' (.bvar 3) (.bvar 3) motTy := by
              simpa [motTy, natE, Expr.lift, Expr.liftN] using
                (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ4') (.succ (.succ (.succ .zeroC))))
            have hT4' : Revision.Derives t2 U .safe Γ4' (.bvar 0) (.bvar 0) natE := by
              simpa [natE, Expr.lift, Expr.liftN] using
                (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ4') .zeroC)
            exact Revision.Derives.forallEDF (natSmall_const_nat hr0) (Revision.Derives.appDF hM4' hT4')
          exact ⟨_, by
            simpa [natRecType, Expr.instL, VLevel.inst, motTy, hzTy, hsTy, natE] using
              Revision.Derives.forallEDF hMot (Revision.Derives.forallEDF hHz (Revision.Derives.forallEDF hHs hRes))⟩

public theorem smallNat_regular : Regular (admitted natSmall) .safe :=
  inertTheory_regular smallNat_inert

public theorem smallNatInversion (U : Nat) (P : Name → Prop) :
    Inversion (admitted natSmall) U .safe P :=
  inertTheory_inversion smallNat_inert U P

public theorem smallNat_product_domain {U : Nat} {P : Name → Prop} {Γ : List LocalDecl}
    {A B C D : Expr}
    (hctx : Entered .introduced U P (admitted natSmall) .safe Γ)
    (p : Path (admitted natSmall) U .safe Γ (.forallE A B) (.forallE C D)) :
    Path (admitted natSmall) U .safe Γ A C :=
  inertTheory_product_domain smallNat_inert hctx p

public theorem smallNat_sort_forallE_false {U : Nat} {P : Name → Prop} {Γ : List LocalDecl}
    {l : VLevel} {A B : Expr}
    (hctx : Entered .introduced U P (admitted natSmall) .safe Γ) :
    ¬ Path (admitted natSmall) U .safe Γ (.sort l) (.forallE A B) :=
  inertTheory_sort_forallE_false smallNat_inert hctx

public theorem smallNat_typedSpine_domains {U : Nat} {P : Name → Prop} {Γ : List LocalDecl}
    {f : Expr} (hctx : Entered .introduced U P (admitted natSmall) .safe Γ) :
    TypedSpine.Domains (admitted natSmall) U .safe Γ f :=
  inertTheory_typedSpine_domains smallNat_inert hctx

/-- Unified natural-number theory parameterized by whether large elimination is enabled. -/
public def naturalElimTheory (large : Bool) : Theory :=
  if large then admitted largeNat else admitted natSmall

/-- Both natural-number elimination policies satisfy `TypeGeneration.Regular`. -/
public theorem naturalElimination_regular (large : Bool) :
    Regular (naturalElimTheory large) .safe := by
  cases large
  · exact smallNat_regular
  · exact NaturalNames.regular

/-- Unified conversion inversion (`sorts` and `products`) across both natural-number
elimination policies (`admitted largeNat` and `admitted natSmall`). -/
public theorem naturalEliminationInversion (large : Bool) (U : Nat) (P : Name → Prop) :
    Inversion (naturalElimTheory large) U .safe P := by
  cases large
  · exact smallNatInversion U P
  · exact largeNatInversion U P

/-- Unified product domain inversion across both natural-number elimination policies. -/
public theorem naturalElimination_product_domain (large : Bool)
    {U : Nat} {P : Name → Prop} {Γ : List LocalDecl} {A B C D : Expr}
    (hctx : Entered .introduced U P (naturalElimTheory large) .safe Γ)
    (p : Path (naturalElimTheory large) U .safe Γ (.forallE A B) (.forallE C D)) :
    Path (naturalElimTheory large) U .safe Γ A C := by
  cases large
  · exact smallNat_product_domain hctx p
  · exact largeNat_product_domain hctx p

/-- Unified `TypedSpine.Domains` across both natural-number elimination policies. -/
public theorem naturalElimination_typedSpine_domains (large : Bool)
    {U : Nat} {P : Name → Prop} {Γ : List LocalDecl} {f : Expr}
    (hctx : Entered .introduced U P (naturalElimTheory large) .safe Γ) :
    TypedSpine.Domains (naturalElimTheory large) U .safe Γ f := by
  cases large
  · exact smallNat_typedSpine_domains hctx
  · exact largeNat_typedSpine_domains hctx

/-! ### 3c. Opted-out single-field record (`admitted (wrap plain)`) -/

private abbrev wrapPlainTheory : Theory := admitted (wrap plain)

private def wrapIndInfo : ConstInfo :=
  .inductInfo `Wrap 1 (.forallE (.sort (.param 0)) (.sort (.param 0))) 1 0 0 [`Wrap] [`Wrap.mk] false false false

private def wrapMkInfo : ConstInfo :=
  .ctorInfo `Wrap.mk 1
    (.forallE (.sort (.param 0)) (.forallE (.bvar 0) (.app (.const `Wrap [.param 0]) (.bvar 1))))
    `Wrap 0 1 1 false

private def wrapRecInfo : ConstInfo :=
  (Recursors.declared plain).record CheckControls.wrapDecl false 0

private theorem wrapPlain_records_eq :
    (wrap plain).records = [wrapIndInfo, wrapMkInfo, wrapRecInfo] := rfl

private theorem wrapPlain_visible_lookup {c : Name} {ci : ConstInfo}
    (h : wrapPlainTheory.visible.lookup c = some ci) :
    (c = `Wrap ∧ ci = wrapIndInfo) ∨
    (c = `Wrap.mk ∧ ci = wrapMkInfo) ∨
    (c = `Wrap.rec ∧ ci = wrapRecInfo) := by
  change ((wrap plain).records.foldl Env.extend Env.empty |>.lookup c).map ConstInfo.hideProof = some ci at h
  obtain ⟨raw, hit, rfl⟩ := Option.map_eq_some_iff.mp h
  rcases Env.lookup_foldl_extend hit with ⟨hmem, rfl⟩ | hempty
  · rw [wrapPlain_records_eq] at hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact Or.inl ⟨rfl, rfl⟩
    · rcases List.mem_cons.mp hmem with rfl | hmem
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · rcases List.mem_singleton.mp hmem with rfl
        exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · cases hempty

private theorem wrapPlain_index_eq (n : Name) :
    wrapPlainTheory.index n = if nameEqB `Wrap n then some plain else none := by
  change (Option.map Prod.snd
    (List.find? (fun p : InductiveType × Features => nameEqB p.1.name n)
      [(CheckControls.wrapDecl.types[0], plain)])).orElse (fun _ => none) = _
  simp only [List.find?]
  change (Option.map Prod.snd
    (match nameEqB `Wrap n with
     | true => some (CheckControls.wrapDecl.types[0], plain)
     | false => none)).orElse (fun _ => none) = _
  cases nameEqB `Wrap n <;> rfl

private def wrapRank (n : Name) : Nat :=
  if nameEqB n `Wrap then 0
  else if nameEqB n `Wrap.mk then 1
  else 2

private theorem wrapPlain_lookup_wrap :
    wrapPlainTheory.visible.lookup `Wrap = some wrapIndInfo := by
  change (((wrap plain).records.foldl Env.extend Env.empty).lookup `Wrap).map ConstInfo.hideProof =
    some wrapIndInfo
  rw [wrapPlain_records_eq, ← Check.extendN_eq]; rfl

private theorem wrapPlain_lookup_mk :
    wrapPlainTheory.visible.lookup `Wrap.mk = some wrapMkInfo := by
  change (((wrap plain).records.foldl Env.extend Env.empty).lookup `Wrap.mk).map ConstInfo.hideProof =
    some wrapMkInfo
  rw [wrapPlain_records_eq, ← Check.extendN_eq]; rfl

private theorem wrapRecInfo_type_eq :
    wrapRecInfo.type =
      .forallE (.sort (.param 0))
        (.forallE (.forallE (.app (.const `Wrap [.param 0]) (.bvar 0)) (.sort .zero))
          (.forallE (.forallE (.bvar 1)
              (.app (.bvar 1) (.app (.app (.const `Wrap.mk [.param 0]) (.bvar 2)) (.bvar 0))))
            (.forallE (.app (.const `Wrap [.param 0]) (.bvar 2))
              (.app (.bvar 2) (.bvar 0))))) := rfl

private theorem wrapPlain_const_wrap {r U : Nat} (hr : 0 < r) {Γ : List LocalDecl}
    {l : VLevel} (hl : l.WF U) :
    Revision.Derives (belowTheory wrapPlainTheory wrapRank r) U .safe Γ
      (.const `Wrap [l]) (.const `Wrap [l]) (.forallE (.sort l) (.sort l)) := by
  have hit : (belowTheory wrapPlainTheory wrapRank r).visible.lookup `Wrap = some wrapIndInfo :=
    (belowTheory_visible_lookup_iff rfl wrapRank r).2 ⟨hr, wrapPlain_lookup_wrap⟩
  have hwf : ∀ u ∈ [l], u.WF U := by
    intro u hu; cases hu with | head => exact hl | tail _ hm => cases hm
  have h := Revision.Derives.constDF (t := belowTheory wrapPlainTheory wrapRank r) (U := U)
    (safety := .safe) (Γ := Γ) hit (by decide) (by decide) hwf hwf rfl (.cons rfl .nil)
  simpa [wrapIndInfo, ConstInfo.type, Expr.instL, VLevel.inst] using h

private theorem wrapPlain_const_mk {r U : Nat} (hr : 1 < r) {Γ : List LocalDecl}
    {l : VLevel} (hl : l.WF U) :
    Revision.Derives (belowTheory wrapPlainTheory wrapRank r) U .safe Γ
      (.const `Wrap.mk [l]) (.const `Wrap.mk [l])
      (.forallE (.sort l) (.forallE (.bvar 0) (.app (.const `Wrap [l]) (.bvar 1)))) := by
  have hit : (belowTheory wrapPlainTheory wrapRank r).visible.lookup `Wrap.mk = some wrapMkInfo :=
    (belowTheory_visible_lookup_iff rfl wrapRank r).2 ⟨hr, wrapPlain_lookup_mk⟩
  have hwf : ∀ u ∈ [l], u.WF U := by
    intro u hu; cases hu with | head => exact hl | tail _ hm => cases hm
  have h := Revision.Derives.constDF (t := belowTheory wrapPlainTheory wrapRank r) (U := U)
    (safety := .safe) (Γ := Γ) hit (by decide) (by decide) hwf hwf rfl (.cons rfl .nil)
  simpa [wrapMkInfo, ConstInfo.type, Expr.instL, VLevel.inst] using h

/-- `admitted (wrap plain)` is an `InertTheory`. -/
public theorem wrapPlain_inert : InertTheory (admitted (wrap plain)) where
  revision := rfl
  closed := (Revision.HistoryControls.first Revision.HistoryControls.opt_out).valid.hidden
  no_delta {_ _} hit := by
    rcases wrapPlain_visible_lookup hit with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  no_proj n h := by
    rw [Theory.revised_allow rfl] at h
    obtain ⟨a, ha, hp⟩ := h; rw [wrapPlain_index_eq] at ha
    cases hcmp : nameEqB `Wrap n
    · simp [hcmp] at ha
    · simp [hcmp] at ha; subst ha; cases hp
  no_eta n h := by
    rw [Theory.revised_allow rfl] at h
    obtain ⟨a, ha, hp⟩ := h; rw [wrapPlain_index_eq] at ha
    cases hcmp : nameEqB `Wrap n
    · simp [hcmp] at ha
    · simp [hcmp] at ha; subst ha; cases hp
  no_equations df h :=
    Revision.HistoryControls.no_computation (r := wrap plain)
      (Revision.Layout.Request.no_small (by rfl) (by rfl)) ⟨df, h⟩
  ranked := by
    refine ⟨wrapRank, 3, ?_, ?_⟩
    · intro c ci hit
      rcases wrapPlain_visible_lookup hit with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        exact Nat.lt_of_sub_eq_succ rfl
    · intro c ci U ls hit _ hwf len
      rcases wrapPlain_visible_lookup hit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases ls with
        | nil => cases len
        | cons l rest =>
          cases rest with
          | cons _ _ => cases len
          | nil =>
            have hl : l.WF U := hwf l (List.Mem.head _)
            exact ⟨_, by simpa [wrapIndInfo, ConstInfo.type, Expr.instL, VLevel.inst] using
              (Revision.Derives.forallEDF
                (Revision.Derives.sortDF (t := belowTheory wrapPlainTheory wrapRank (wrapRank `Wrap))
                  (U := U) (safety := .safe) (Γ := []) hl hl rfl)
                (Revision.Derives.sortDF hl hl rfl))⟩
      · cases ls with
        | nil => cases len
        | cons l rest =>
          cases rest with
          | cons _ _ => cases len
          | nil =>
            have hl : l.WF U := hwf l (List.Mem.head _)
            let t1 := belowTheory wrapPlainTheory wrapRank (wrapRank `Wrap.mk)
            have hr0 : 0 < wrapRank `Wrap.mk := by decide
            let Γ1 := [LocalDecl.cdecl (.sort l)]
            let Γ2 := LocalDecl.cdecl (.bvar 0) :: Γ1
            have hα1 : Revision.Derives t1 U .safe Γ1 (.bvar 0) (.bvar 0) (.sort l) := by
              simpa [Expr.lift, Expr.liftN] using
                (Revision.Derives.bvar (t := t1) (U := U) (safety := .safe) (Γ := Γ1) .zeroC)
            have hα2 : Revision.Derives t1 U .safe Γ2 (.bvar 1) (.bvar 1) (.sort l) := by
              simpa [Expr.lift, Expr.liftN] using
                (Revision.Derives.bvar (t := t1) (U := U) (safety := .safe) (Γ := Γ2) (.succ .zeroC))
            have hW2 : Revision.Derives t1 U .safe Γ2 (.app (.const `Wrap [l]) (.bvar 1))
                (.app (.const `Wrap [l]) (.bvar 1)) (.sort l) :=
              Revision.Derives.appDF (wrapPlain_const_wrap hr0 hl) hα2
            exact ⟨_, by simpa [wrapMkInfo, ConstInfo.type, Expr.instL, VLevel.inst] using
              Revision.Derives.forallEDF (Revision.Derives.sortDF hl hl rfl) (Revision.Derives.forallEDF hα1 hW2)⟩
      · cases ls with
        | nil => cases len
        | cons l rest =>
          cases rest with
          | cons _ _ => cases len
          | nil =>
            have hl : l.WF U := hwf l (List.Mem.head _)
            let t2 := belowTheory wrapPlainTheory wrapRank (wrapRank `Wrap.rec)
            have hr0 : 0 < wrapRank `Wrap.rec := by decide
            have hr1 : 1 < wrapRank `Wrap.rec := by decide
            let wApp (k : Nat) : Expr := .app (.const `Wrap [l]) (.bvar k)
            let motTy : Expr := .forallE (wApp 0) (.sort .zero)
            let mkTy : Expr := .forallE (.bvar 1)
              (.app (.bvar 1) (.app (.app (.const `Wrap.mk [l]) (.bvar 2)) (.bvar 0)))
            let Γ1 := [LocalDecl.cdecl (.sort l)]
            let Γ2 := LocalDecl.cdecl motTy :: Γ1
            let Γ3 := LocalDecl.cdecl mkTy :: Γ2
            have hα1 : Revision.Derives t2 U .safe Γ1 (.bvar 0) (.bvar 0) (.sort l) := by
              simpa [Expr.lift, Expr.liftN] using
                (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ1) .zeroC)
            have hMot : Revision.Derives t2 U .safe Γ1 motTy motTy (.sort (.imax l (.succ .zero))) :=
              Revision.Derives.forallEDF (Revision.Derives.appDF (wrapPlain_const_wrap hr0 hl) hα1)
                (Revision.Derives.sortDF trivial trivial rfl)
            have hα2 : Revision.Derives t2 U .safe Γ2 (.bvar 1) (.bvar 1) (.sort l) := by
              simpa [Expr.lift, Expr.liftN] using
                (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ2) (.succ .zeroC))
            let Γ2v := LocalDecl.cdecl (.bvar 1) :: Γ2
            have hα2v : Revision.Derives t2 U .safe Γ2v (.bvar 2) (.bvar 2) (.sort l) := by
              simpa [Expr.lift, Expr.liftN] using
                (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ2v) (.succ (.succ .zeroC)))
            have hv2v : Revision.Derives t2 U .safe Γ2v (.bvar 0) (.bvar 0) (.bvar 2) := by
              simpa [Expr.lift, Expr.liftN] using
                (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ2v) .zeroC)
            have hM2v : Revision.Derives t2 U .safe Γ2v (.bvar 1) (.bvar 1) (.forallE (wApp 2) (.sort .zero)) := by
              simpa [motTy, wApp, Expr.lift, Expr.liftN, Lean4Lean.liftVar] using
                (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ2v) (.succ .zeroC))
            have hMkApp : Revision.Derives t2 U .safe Γ2v
                (.app (.app (.const `Wrap.mk [l]) (.bvar 2)) (.bvar 0))
                (.app (.app (.const `Wrap.mk [l]) (.bvar 2)) (.bvar 0)) (wApp 2) := by
              have h1 := Revision.Derives.appDF (wrapPlain_const_mk hr1 hl) hα2v
              simpa [Expr.inst, Expr.instVar, Expr.liftN, Lean4Lean.liftVar, wApp] using
                Revision.Derives.appDF h1 hv2v
            have hMk : Revision.Derives t2 U .safe Γ2 mkTy mkTy (.sort (.imax l .zero)) :=
              Revision.Derives.forallEDF hα2 (Revision.Derives.appDF hM2v hMkApp)
            have hα3 : Revision.Derives t2 U .safe Γ3 (.bvar 2) (.bvar 2) (.sort l) := by
              simpa [Expr.lift, Expr.liftN] using
                (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ3) (.succ (.succ .zeroC)))
            have hW3 : Revision.Derives t2 U .safe Γ3 (wApp 2) (wApp 2) (.sort l) :=
              Revision.Derives.appDF (wrapPlain_const_wrap hr0 hl) hα3
            let Γ4 := LocalDecl.cdecl (wApp 2) :: Γ3
            have hM4 : Revision.Derives t2 U .safe Γ4 (.bvar 2) (.bvar 2) (.forallE (wApp 3) (.sort .zero)) := by
              simpa [motTy, wApp, Expr.lift, Expr.liftN, Lean4Lean.liftVar] using
                (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ4) (.succ (.succ .zeroC)))
            have ht4 : Revision.Derives t2 U .safe Γ4 (.bvar 0) (.bvar 0) (wApp 3) := by
              simpa [wApp, Expr.lift, Expr.liftN, Lean4Lean.liftVar] using
                (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ4) .zeroC)
            have hRes : Revision.Derives t2 U .safe Γ3 (.forallE (wApp 2) (.app (.bvar 2) (.bvar 0)))
                (.forallE (wApp 2) (.app (.bvar 2) (.bvar 0))) (.sort (.imax l .zero)) :=
              Revision.Derives.forallEDF hW3 (Revision.Derives.appDF hM4 ht4)
            have hty_eq : wrapRecInfo.type.instL [l] =
                .forallE (.sort l) (.forallE motTy (.forallE mkTy (.forallE (wApp 2) (.app (.bvar 2) (.bvar 0))))) := by
              rw [wrapRecInfo_type_eq]
              simp [Expr.instL, VLevel.inst, motTy, mkTy, wApp]
            rw [hty_eq]
            exact ⟨_, Revision.Derives.forallEDF (Revision.Derives.sortDF hl hl rfl)
              (Revision.Derives.forallEDF hMot (Revision.Derives.forallEDF hMk hRes))⟩

public theorem wrapPlain_regular : Regular (admitted (wrap plain)) .safe :=
  inertTheory_regular wrapPlain_inert

public theorem wrapPlainInversion (U : Nat) (P : Name → Prop) :
    Inversion (admitted (wrap plain)) U .safe P :=
  inertTheory_inversion wrapPlain_inert U P

public theorem wrapPlain_product_domain {U : Nat} {P : Name → Prop} {Γ : List LocalDecl}
    {A B C D : Expr}
    (hctx : Entered .introduced U P (admitted (wrap plain)) .safe Γ)
    (p : Path (admitted (wrap plain)) U .safe Γ (.forallE A B) (.forallE C D)) :
    Path (admitted (wrap plain)) U .safe Γ A C :=
  inertTheory_product_domain wrapPlain_inert hctx p

public theorem wrapPlain_sort_forallE_false {U : Nat} {P : Name → Prop} {Γ : List LocalDecl}
    {l : VLevel} {A B : Expr}
    (hctx : Entered .introduced U P (admitted (wrap plain)) .safe Γ) :
    ¬ Path (admitted (wrap plain)) U .safe Γ (.sort l) (.forallE A B) :=
  inertTheory_sort_forallE_false wrapPlain_inert hctx

public theorem wrapPlain_typedSpine_domains {U : Nat} {P : Name → Prop} {Γ : List LocalDecl}
    {f : Expr} (hctx : Entered .introduced U P (admitted (wrap plain)) .safe Γ) :
    TypedSpine.Domains (admitted (wrap plain)) U .safe Γ f :=
  inertTheory_typedSpine_domains wrapPlain_inert hctx

/-! ### 3d. Propositional accessibility recursor (`admitted accNew`) -/

private abbrev accNewTheory : Theory := admitted accNew

private def accIndInfo : ConstInfo := (Revision.Layout.data accessible false)[0]'(by decide)
private def accIntroInfo : ConstInfo := (Revision.Layout.data accessible false)[1]'(by decide)
private def accRecInfo : ConstInfo :=
  .recInfo `Acc.rec 1 accessibleRec [`Acc] 2 1 1 1 [] false false

private theorem accNew_records_eq :
    accNew.records = [accIndInfo, accIntroInfo, accRecInfo] := rfl

private theorem accNew_visible_lookup {c : Name} {ci : ConstInfo}
    (h : accNewTheory.visible.lookup c = some ci) :
    (c = `Acc ∧ ci = accIndInfo) ∨
    (c = `Acc.intro ∧ ci = accIntroInfo) ∨
    (c = `Acc.rec ∧ ci = accRecInfo) := by
  change ((accNew.records.foldl Env.extend Env.empty).lookup c).map ConstInfo.hideProof = some ci at h
  obtain ⟨raw, hit, rfl⟩ := Option.map_eq_some_iff.mp h
  rcases Env.lookup_foldl_extend hit with ⟨hmem, rfl⟩ | hempty
  · rw [accNew_records_eq] at hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact Or.inl ⟨rfl, rfl⟩
    · rcases List.mem_cons.mp hmem with rfl | hmem
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · rcases List.mem_singleton.mp hmem with rfl
        exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · cases hempty

private theorem accNew_index_eq (n : Name) :
    accNewTheory.index n = if nameEqB `Acc n then some propOnly else none := by
  change (Option.map Prod.snd
    (List.find? (fun p : InductiveType × Features => nameEqB p.1.name n)
      [(accessible.types[0], propOnly)])).orElse (fun _ => none) = _
  simp only [List.find?]
  change (Option.map Prod.snd
    (match nameEqB `Acc n with
     | true => some (accessible.types[0], propOnly)
     | false => none)).orElse (fun _ => none) = _
  cases nameEqB `Acc n <;> rfl

private def accRank (n : Name) : Nat :=
  if nameEqB n `Acc then 0
  else if nameEqB n `Acc.intro then 1
  else 2

private theorem accNew_lookup_acc :
    accNewTheory.visible.lookup `Acc = some accIndInfo := by
  change ((accNew.records.foldl Env.extend Env.empty).lookup `Acc).map ConstInfo.hideProof =
    some accIndInfo
  rw [accNew_records_eq, ← Check.extendN_eq]; rfl

private theorem accNew_lookup_intro :
    accNewTheory.visible.lookup `Acc.intro = some accIntroInfo := by
  change ((accNew.records.foldl Env.extend Env.empty).lookup `Acc.intro).map ConstInfo.hideProof =
    some accIntroInfo
  rw [accNew_records_eq, ← Check.extendN_eq]; rfl

private theorem accIndInfo_type_eq :
    accIndInfo.type =
      .forallE (.sort (.param 0))
        (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
          (.forallE (.bvar 1) (.sort .zero))) := rfl

private theorem accIntroInfo_type_eq :
    accIntroInfo.type =
      .forallE (.sort (.param 0))
        (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
          (.forallE (.bvar 1)
            (.forallE (.forallE (.bvar 2)
                (.forallE (.app (.app (.bvar 2) (.bvar 0)) (.bvar 1))
                  (.app (.app (.app (.const `Acc [.param 0]) (.bvar 4)) (.bvar 3)) (.bvar 1))))
              (.app (.app (.app (.const `Acc [.param 0]) (.bvar 3)) (.bvar 2)) (.bvar 1))))) := rfl

private theorem accNew_const_acc {r U : Nat} (hr : 0 < r) {Γ : List LocalDecl}
    {l : VLevel} (hl : l.WF U) :
    Revision.Derives (belowTheory accNewTheory accRank r) U .safe Γ
      (.const `Acc [l]) (.const `Acc [l]) (accIndInfo.type.instL [l]) := by
  have hit : (belowTheory accNewTheory accRank r).visible.lookup `Acc = some accIndInfo :=
    (belowTheory_visible_lookup_iff rfl accRank r).2 ⟨hr, accNew_lookup_acc⟩
  have hwf : ∀ u ∈ [l], u.WF U := by
    intro u hu; cases hu with | head => exact hl | tail _ hm => cases hm
  exact Revision.Derives.constDF hit (by decide) (by decide) hwf hwf rfl (.cons rfl .nil)

private theorem accNew_const_intro {r U : Nat} (hr : 1 < r) {Γ : List LocalDecl}
    {l : VLevel} (hl : l.WF U) :
    Revision.Derives (belowTheory accNewTheory accRank r) U .safe Γ
      (.const `Acc.intro [l]) (.const `Acc.intro [l]) (accIntroInfo.type.instL [l]) := by
  have hit : (belowTheory accNewTheory accRank r).visible.lookup `Acc.intro = some accIntroInfo :=
    (belowTheory_visible_lookup_iff rfl accRank r).2 ⟨hr, accNew_lookup_intro⟩
  have hwf : ∀ u ∈ [l], u.WF U := by
    intro u hu; cases hu with | head => exact hl | tail _ hm => cases hm
  exact Revision.Derives.constDF hit (by decide) (by decide) hwf hwf rfl (.cons rfl .nil)

private theorem accNew_app_acc {r U : Nat} (hr : 0 < r) {Γ : List LocalDecl} {l : VLevel} (hl : l.WF U)
    {a b x : Nat}
    (hA : Revision.Derives (belowTheory accNewTheory accRank r) U .safe Γ (.bvar a) (.bvar a) (.sort l))
    (hR : Revision.Derives (belowTheory accNewTheory accRank r) U .safe Γ (.bvar b) (.bvar b)
      (.forallE (.bvar a) (.forallE (.bvar (a + 1)) (.sort .zero))))
    (hX : Revision.Derives (belowTheory accNewTheory accRank r) U .safe Γ (.bvar x) (.bvar x) (.bvar a)) :
    Revision.Derives (belowTheory accNewTheory accRank r) U .safe Γ
      (.app (.app (.app (.const `Acc [l]) (.bvar a)) (.bvar b)) (.bvar x))
      (.app (.app (.app (.const `Acc [l]) (.bvar a)) (.bvar b)) (.bvar x)) (.sort .zero) := by
  have hc : Revision.Derives (belowTheory accNewTheory accRank r) U .safe Γ
      (.const `Acc [l]) (.const `Acc [l])
      (.forallE (.sort l) (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
        (.forallE (.bvar 1) (.sort .zero)))) := by
    have h0 := accNew_const_acc (Γ := Γ) hr hl
    rw [accIndInfo_type_eq] at h0
    simpa [Expr.instL, VLevel.inst] using h0
  have h1 := Revision.Derives.appDF hc hA
  have h1' : Revision.Derives (belowTheory accNewTheory accRank r) U .safe Γ
      (.app (.const `Acc [l]) (.bvar a)) (.app (.const `Acc [l]) (.bvar a))
      (.forallE (.forallE (.bvar a) (.forallE (.bvar (a + 1)) (.sort .zero)))
        (.forallE (.bvar (a + 1)) (.sort .zero))) := by
    simpa [Expr.inst, Expr.instVar, Expr.liftN, Lean4Lean.liftVar, Nat.add_comm] using h1
  have h2 := Revision.Derives.appDF h1' hR
  have h2' : Revision.Derives (belowTheory accNewTheory accRank r) U .safe Γ
      (.app (.app (.const `Acc [l]) (.bvar a)) (.bvar b))
      (.app (.app (.const `Acc [l]) (.bvar a)) (.bvar b))
      (.forallE (.bvar a) (.sort .zero)) := by
    simpa [Expr.inst, Expr.instVar, Nat.add_sub_cancel] using h2
  exact Revision.Derives.appDF h2' hX

private theorem accNew_app_intro {r U : Nat} (hr : 1 < r) {Γ : List LocalDecl} {l : VLevel} (hl : l.WF U)
    {a b x h : Nat}
    (hA : Revision.Derives (belowTheory accNewTheory accRank r) U .safe Γ (.bvar a) (.bvar a) (.sort l))
    (hR : Revision.Derives (belowTheory accNewTheory accRank r) U .safe Γ (.bvar b) (.bvar b)
      (.forallE (.bvar a) (.forallE (.bvar (a + 1)) (.sort .zero))))
    (hX : Revision.Derives (belowTheory accNewTheory accRank r) U .safe Γ (.bvar x) (.bvar x) (.bvar a))
    (hH : Revision.Derives (belowTheory accNewTheory accRank r) U .safe Γ (.bvar h) (.bvar h)
      (.forallE (.bvar a) (.forallE (.app (.app (.bvar (b + 1)) (.bvar 0)) (.bvar (x + 1)))
        (.app (.app (.app (.const `Acc [l]) (.bvar (a + 2))) (.bvar (b + 2))) (.bvar 1))))) :
    Revision.Derives (belowTheory accNewTheory accRank r) U .safe Γ
      (.app (.app (.app (.app (.const `Acc.intro [l]) (.bvar a)) (.bvar b)) (.bvar x)) (.bvar h))
      (.app (.app (.app (.app (.const `Acc.intro [l]) (.bvar a)) (.bvar b)) (.bvar x)) (.bvar h))
      (.app (.app (.app (.const `Acc [l]) (.bvar a)) (.bvar b)) (.bvar x)) := by
  have hc' : Revision.Derives (belowTheory accNewTheory accRank r) U .safe Γ
      (.const `Acc.intro [l]) (.const `Acc.intro [l])
      (.forallE (.sort l)
        (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
          (.forallE (.bvar 1)
            (.forallE (.forallE (.bvar 2)
                (.forallE (.app (.app (.bvar 2) (.bvar 0)) (.bvar 1))
                  (.app (.app (.app (.const `Acc [l]) (.bvar 4)) (.bvar 3)) (.bvar 1))))
              (.app (.app (.app (.const `Acc [l]) (.bvar 3)) (.bvar 2)) (.bvar 1)))))) := by
    have h0 := accNew_const_intro (Γ := Γ) hr hl
    rw [accIntroInfo_type_eq] at h0
    simpa [Expr.instL, VLevel.inst] using h0
  have h1 := Revision.Derives.appDF hc' hA
  have h1' : Revision.Derives (belowTheory accNewTheory accRank r) U .safe Γ
      (.app (.const `Acc.intro [l]) (.bvar a)) (.app (.const `Acc.intro [l]) (.bvar a))
      (.forallE (.forallE (.bvar a) (.forallE (.bvar (a + 1)) (.sort .zero)))
        (.forallE (.bvar (a + 1))
          (.forallE (.forallE (.bvar (a + 2))
              (.forallE (.app (.app (.bvar 2) (.bvar 0)) (.bvar 1))
                (.app (.app (.app (.const `Acc [l]) (.bvar (a + 4))) (.bvar 3)) (.bvar 1))))
            (.app (.app (.app (.const `Acc [l]) (.bvar (a + 3))) (.bvar 2)) (.bvar 1))))) := by
    simpa [Expr.inst, Expr.instVar, Expr.liftN, Lean4Lean.liftVar, Nat.add_comm] using h1
  have h2 := Revision.Derives.appDF h1' hR
  have h2' : Revision.Derives (belowTheory accNewTheory accRank r) U .safe Γ
      (.app (.app (.const `Acc.intro [l]) (.bvar a)) (.bvar b))
      (.app (.app (.const `Acc.intro [l]) (.bvar a)) (.bvar b))
      (.forallE (.bvar a)
        (.forallE (.forallE (.bvar (a + 1))
            (.forallE (.app (.app (.bvar (b + 2)) (.bvar 0)) (.bvar 1))
              (.app (.app (.app (.const `Acc [l]) (.bvar (a + 3))) (.bvar (b + 3))) (.bvar 1))))
          (.app (.app (.app (.const `Acc [l]) (.bvar (a + 2))) (.bvar (b + 2))) (.bvar 1)))) := by
    have hlt : ¬ a + 4 < 3 := by omega
    simpa [Expr.inst, Expr.instVar, Expr.liftN, Lean4Lean.liftVar, Nat.add_comm, hlt] using h2
  have h3 := Revision.Derives.appDF h2' hX
  have h3' : Revision.Derives (belowTheory accNewTheory accRank r) U .safe Γ
      (.app (.app (.app (.const `Acc.intro [l]) (.bvar a)) (.bvar b)) (.bvar x))
      (.app (.app (.app (.const `Acc.intro [l]) (.bvar a)) (.bvar b)) (.bvar x))
      (.forallE (.forallE (.bvar a)
          (.forallE (.app (.app (.bvar (b + 1)) (.bvar 0)) (.bvar (x + 1)))
            (.app (.app (.app (.const `Acc [l]) (.bvar (a + 2))) (.bvar (b + 2))) (.bvar 1))))
        (.app (.app (.app (.const `Acc [l]) (.bvar (a + 1))) (.bvar (b + 1))) (.bvar (x + 1)))) := by
    simpa [Expr.inst, Expr.instVar, Expr.liftN, Lean4Lean.liftVar, Nat.add_comm] using h3
  have h4 := Revision.Derives.appDF h3' hH
  simpa [Expr.inst, Expr.instVar, Nat.add_sub_cancel] using h4

/-- `admitted accNew` is an `InertTheory`. -/
public theorem accNew_inert : InertTheory (admitted accNew) where
  revision := rfl
  closed := Revision.HistoryControls.acc_stuck.1.valid.hidden
  no_delta {_ _} hit := by
    rcases accNew_visible_lookup hit with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  no_proj n h := by
    rw [Theory.revised_allow rfl] at h
    obtain ⟨a, ha, hp⟩ := h; rw [accNew_index_eq] at ha
    cases hcmp : nameEqB `Acc n
    · simp [hcmp] at ha
    · simp [hcmp] at ha; subst ha; cases hp
  no_eta n h := by
    rw [Theory.revised_allow rfl] at h
    obtain ⟨a, ha, hp⟩ := h; rw [accNew_index_eq] at ha
    cases hcmp : nameEqB `Acc n
    · simp [hcmp] at ha
    · simp [hcmp] at ha; subst ha; cases hp
  no_equations df h := Revision.HistoryControls.acc_stuck.2 ⟨df, h⟩
  ranked := by
    refine ⟨accRank, 3, ?_, ?_⟩
    · intro c ci hit
      rcases accNew_visible_lookup hit with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        exact Nat.lt_of_sub_eq_succ rfl
    · intro c ci U ls hit _ hwf len
      rcases accNew_visible_lookup hit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases ls with
        | nil => cases len
        | cons l rest =>
          cases rest with
          | cons _ _ => cases len
          | nil =>
            have hl : l.WF U := hwf l (List.Mem.head _)
            let t0 := belowTheory accNewTheory accRank (accRank `Acc)
            let relTy : Expr := .forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))
            let Γ1 := [LocalDecl.cdecl (.sort l)]
            let Γ2 := LocalDecl.cdecl relTy :: Γ1
            have hα1 : Revision.Derives t0 U .safe Γ1 (.bvar 0) (.bvar 0) (.sort l) := by
              simpa [Expr.lift, Expr.liftN] using
                (Revision.Derives.bvar (t := t0) (U := U) (safety := .safe) (Γ := Γ1) .zeroC)
            have hα1' : Revision.Derives t0 U .safe (.cdecl (.bvar 0) :: Γ1) (.bvar 1) (.bvar 1) (.sort l) := by
              simpa [Expr.lift, Expr.liftN] using
                (Revision.Derives.bvar (t := t0) (U := U) (safety := .safe) (Γ := .cdecl (.bvar 0) :: Γ1) (.succ .zeroC))
            have hRel : Revision.Derives t0 U .safe Γ1 relTy relTy (.sort (.imax l (.imax l (.succ .zero)))) :=
              Revision.Derives.forallEDF hα1 (Revision.Derives.forallEDF hα1' (Revision.Derives.sortDF trivial trivial rfl))
            have hα2 : Revision.Derives t0 U .safe Γ2 (.bvar 1) (.bvar 1) (.sort l) := by
              simpa [Expr.lift, Expr.liftN] using
                (Revision.Derives.bvar (t := t0) (U := U) (safety := .safe) (Γ := Γ2) (.succ .zeroC))
            have hX : Revision.Derives t0 U .safe Γ2 (.forallE (.bvar 1) (.sort .zero))
                (.forallE (.bvar 1) (.sort .zero)) (.sort (.imax l (.succ .zero))) :=
              Revision.Derives.forallEDF hα2 (Revision.Derives.sortDF trivial trivial rfl)
            rw [accIndInfo_type_eq]
            exact ⟨_, by
              simpa [Expr.instL, VLevel.inst, relTy] using
                (Revision.Derives.forallEDF (Revision.Derives.sortDF hl hl rfl) (Revision.Derives.forallEDF hRel hX))⟩
      · cases ls with
        | nil => cases len
        | cons l rest =>
          cases rest with
          | cons _ _ => cases len
          | nil =>
            have hl : l.WF U := hwf l (List.Mem.head _)
            let t1 := belowTheory accNewTheory accRank (accRank `Acc.intro)
            have hr0 : 0 < accRank `Acc.intro := by decide
            let relTy : Expr := .forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))
            let ihTy : Expr := .forallE (.bvar 2)
              (.forallE (.app (.app (.bvar 2) (.bvar 0)) (.bvar 1))
                (.app (.app (.app (.const `Acc [l]) (.bvar 4)) (.bvar 3)) (.bvar 1)))
            let Γ1 := [LocalDecl.cdecl (.sort l)]
            let Γ2 := LocalDecl.cdecl relTy :: Γ1
            let Γ3 := LocalDecl.cdecl (.bvar 1) :: Γ2
            let Γ4 := LocalDecl.cdecl ihTy :: Γ3
            have hα1 : Revision.Derives t1 U .safe Γ1 (.bvar 0) (.bvar 0) (.sort l) := by
              simpa [Expr.lift, Expr.liftN] using
                (Revision.Derives.bvar (t := t1) (U := U) (safety := .safe) (Γ := Γ1) .zeroC)
            have hα1' : Revision.Derives t1 U .safe (.cdecl (.bvar 0) :: Γ1) (.bvar 1) (.bvar 1) (.sort l) := by
              simpa [Expr.lift, Expr.liftN] using
                (Revision.Derives.bvar (t := t1) (U := U) (safety := .safe) (Γ := .cdecl (.bvar 0) :: Γ1) (.succ .zeroC))
            have hRel : Revision.Derives t1 U .safe Γ1 relTy relTy (.sort (.imax l (.imax l (.succ .zero)))) :=
              Revision.Derives.forallEDF hα1 (Revision.Derives.forallEDF hα1' (Revision.Derives.sortDF trivial trivial rfl))
            have hα2 : Revision.Derives t1 U .safe Γ2 (.bvar 1) (.bvar 1) (.sort l) := by
              simpa [Expr.lift, Expr.liftN] using
                (Revision.Derives.bvar (t := t1) (U := U) (safety := .safe) (Γ := Γ2) (.succ .zeroC))
            have hα3 : Revision.Derives t1 U .safe Γ3 (.bvar 2) (.bvar 2) (.sort l) := by
              simpa [Expr.lift, Expr.liftN] using
                (Revision.Derives.bvar (t := t1) (U := U) (safety := .safe) (Γ := Γ3) (.succ (.succ .zeroC)))
            let Γ3y := LocalDecl.cdecl (.bvar 2) :: Γ3
            have hR3y : Revision.Derives t1 U .safe Γ3y (.bvar 2) (.bvar 2)
                (.forallE (.bvar 3) (.forallE (.bvar 4) (.sort .zero))) := by
              simpa [relTy, Expr.lift, Expr.liftN, Lean4Lean.liftVar] using
                (Revision.Derives.bvar (t := t1) (U := U) (safety := .safe) (Γ := Γ3y) (.succ (.succ .zeroC)))
            have hy3y : Revision.Derives t1 U .safe Γ3y (.bvar 0) (.bvar 0) (.bvar 3) := by
              simpa [Expr.lift, Expr.liftN, Lean4Lean.liftVar] using
                (Revision.Derives.bvar (t := t1) (U := U) (safety := .safe) (Γ := Γ3y) .zeroC)
            have hx3y : Revision.Derives t1 U .safe Γ3y (.bvar 1) (.bvar 1) (.bvar 3) := by
              simpa [Expr.lift, Expr.liftN, Lean4Lean.liftVar] using
                (Revision.Derives.bvar (t := t1) (U := U) (safety := .safe) (Γ := Γ3y) (.succ .zeroC))
            have hRyx : Revision.Derives t1 U .safe Γ3y (.app (.app (.bvar 2) (.bvar 0)) (.bvar 1))
                (.app (.app (.bvar 2) (.bvar 0)) (.bvar 1)) (.sort .zero) := by
              have h1 := Revision.Derives.appDF hR3y hy3y
              simpa [Expr.inst, Expr.instVar] using Revision.Derives.appDF h1 hx3y
            let Γ3yh := LocalDecl.cdecl (.app (.app (.bvar 2) (.bvar 0)) (.bvar 1)) :: Γ3y
            have hAccY : Revision.Derives t1 U .safe Γ3yh
                (.app (.app (.app (.const `Acc [l]) (.bvar 4)) (.bvar 3)) (.bvar 1))
                (.app (.app (.app (.const `Acc [l]) (.bvar 4)) (.bvar 3)) (.bvar 1)) (.sort .zero) := by
              refine accNew_app_acc hr0 hl
                (by simpa [Expr.lift, Expr.liftN] using
                  (Revision.Derives.bvar (t := t1) (U := U) (safety := .safe) (Γ := Γ3yh) (.succ (.succ (.succ (.succ .zeroC))))))
                (by simpa [relTy, Expr.lift, Expr.liftN, Lean4Lean.liftVar] using
                  (Revision.Derives.bvar (t := t1) (U := U) (safety := .safe) (Γ := Γ3yh) (.succ (.succ (.succ .zeroC)))))
                (by simpa [Expr.lift, Expr.liftN, Lean4Lean.liftVar] using
                  (Revision.Derives.bvar (t := t1) (U := U) (safety := .safe) (Γ := Γ3yh) (.succ .zeroC)))
            have hIH : Revision.Derives t1 U .safe Γ3 ihTy ihTy (.sort (.imax l (.imax .zero .zero))) :=
              Revision.Derives.forallEDF hα3 (Revision.Derives.forallEDF hRyx hAccY)
            have hAccX : Revision.Derives t1 U .safe Γ4
                (.app (.app (.app (.const `Acc [l]) (.bvar 3)) (.bvar 2)) (.bvar 1))
                (.app (.app (.app (.const `Acc [l]) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.sort .zero) := by
              refine accNew_app_acc hr0 hl
                (by simpa [Expr.lift, Expr.liftN] using
                  (Revision.Derives.bvar (t := t1) (U := U) (safety := .safe) (Γ := Γ4) (.succ (.succ (.succ .zeroC)))))
                (by simpa [relTy, Expr.lift, Expr.liftN, Lean4Lean.liftVar] using
                  (Revision.Derives.bvar (t := t1) (U := U) (safety := .safe) (Γ := Γ4) (.succ (.succ .zeroC))))
                (by simpa [Expr.lift, Expr.liftN, Lean4Lean.liftVar] using
                  (Revision.Derives.bvar (t := t1) (U := U) (safety := .safe) (Γ := Γ4) (.succ .zeroC)))
            rw [accIntroInfo_type_eq]
            exact ⟨_, by
              simpa [Expr.instL, VLevel.inst, relTy, ihTy] using
                (Revision.Derives.forallEDF (Revision.Derives.sortDF hl hl rfl)
                  (Revision.Derives.forallEDF hRel (Revision.Derives.forallEDF hα2 (Revision.Derives.forallEDF hIH hAccX))))⟩
      · cases ls with
        | nil => cases len
        | cons l rest =>
          cases rest with
          | cons _ _ => cases len
          | nil =>
            have hl : l.WF U := hwf l (List.Mem.head _)
            let t2 := belowTheory accNewTheory accRank (accRank `Acc.rec)
            have hr0 : 0 < accRank `Acc.rec := by decide
            have hr1 : 1 < accRank `Acc.rec := by decide
            let relTy : Expr := .forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))
            let accApp (a r x : Nat) : Expr := .app (.app (.app (.const `Acc [l]) (.bvar a)) (.bvar r)) (.bvar x)
            let motTy : Expr := .forallE (.bvar 1) (.forallE (accApp 2 1 0) (.sort .zero))
            let childrenTy : Expr := .forallE (.bvar 3)
              (.forallE (.app (.app (.bvar 3) (.bvar 0)) (.bvar 1)) (accApp 5 4 1))
            let hypsTy : Expr := .forallE (.bvar 4)
              (.forallE (.app (.app (.bvar 4) (.bvar 0)) (.bvar 2))
                (.app (.app (.bvar 4) (.bvar 1)) (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))))
            let minorTy : Expr := .forallE (.bvar 2) (.forallE childrenTy (.forallE hypsTy
              (.app (.app (.bvar 3) (.bvar 2))
                (.app (.app (.app (.app (.const `Acc.intro [l]) (.bvar 5)) (.bvar 4)) (.bvar 2)) (.bvar 1)))))
            let Γ1 := [LocalDecl.cdecl (.sort l)]
            let Γ2 := LocalDecl.cdecl relTy :: Γ1
            let Γ3 := LocalDecl.cdecl motTy :: Γ2
            let Γ4 := LocalDecl.cdecl minorTy :: Γ3
            have hα1 : Revision.Derives t2 U .safe Γ1 (.bvar 0) (.bvar 0) (.sort l) := by
              simpa [Expr.lift, Expr.liftN] using
                (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ1) .zeroC)
            have hα1' : Revision.Derives t2 U .safe (.cdecl (.bvar 0) :: Γ1) (.bvar 1) (.bvar 1) (.sort l) := by
              simpa [Expr.lift, Expr.liftN] using
                (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := .cdecl (.bvar 0) :: Γ1) (.succ .zeroC))
            have hRel : Revision.Derives t2 U .safe Γ1 relTy relTy (.sort (.imax l (.imax l (.succ .zero)))) :=
              Revision.Derives.forallEDF hα1 (Revision.Derives.forallEDF hα1' (Revision.Derives.sortDF trivial trivial rfl))
            have hα2 : Revision.Derives t2 U .safe Γ2 (.bvar 1) (.bvar 1) (.sort l) := by
              simpa [Expr.lift, Expr.liftN] using
                (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ2) (.succ .zeroC))
            let Γ2x := LocalDecl.cdecl (.bvar 1) :: Γ2
            have hAcc2x : Revision.Derives t2 U .safe Γ2x (accApp 2 1 0) (accApp 2 1 0) (.sort .zero) :=
              accNew_app_acc hr0 hl
                (by simpa [Expr.lift, Expr.liftN] using
                  (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ2x) (.succ (.succ .zeroC))))
                (by simpa [relTy, Expr.lift, Expr.liftN, Lean4Lean.liftVar] using
                  (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ2x) (.succ .zeroC)))
                (by simpa [Expr.lift, Expr.liftN, Lean4Lean.liftVar] using
                  (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ2x) .zeroC))
            have hMot : Revision.Derives t2 U .safe Γ2 motTy motTy (.sort (.imax l (.imax .zero (.succ .zero)))) :=
              Revision.Derives.forallEDF hα2 (Revision.Derives.forallEDF hAcc2x (Revision.Derives.sortDF trivial trivial rfl))
            have hα3 : Revision.Derives t2 U .safe Γ3 (.bvar 2) (.bvar 2) (.sort l) := by
              simpa [Expr.lift, Expr.liftN] using
                (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ3) (.succ (.succ .zeroC)))
            let Γ3x := LocalDecl.cdecl (.bvar 2) :: Γ3
            let Γ3xy := LocalDecl.cdecl (.bvar 3) :: Γ3x
            have hα3x : Revision.Derives t2 U .safe Γ3x (.bvar 3) (.bvar 3) (.sort l) := by
              simpa [Expr.lift, Expr.liftN] using
                (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ3x) (.succ (.succ (.succ .zeroC))))
            have hRyx3 : Revision.Derives t2 U .safe Γ3xy (.app (.app (.bvar 3) (.bvar 0)) (.bvar 1))
                (.app (.app (.bvar 3) (.bvar 0)) (.bvar 1)) (.sort .zero) := by
              have hR : Revision.Derives t2 U .safe Γ3xy (.bvar 3) (.bvar 3)
                  (.forallE (.bvar 4) (.forallE (.bvar 5) (.sort .zero))) := by
                simpa [relTy, Expr.lift, Expr.liftN, Lean4Lean.liftVar] using
                  (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ3xy) (.succ (.succ (.succ .zeroC))))
              have hy : Revision.Derives t2 U .safe Γ3xy (.bvar 0) (.bvar 0) (.bvar 4) := by
                simpa [Expr.lift, Expr.liftN, Lean4Lean.liftVar] using
                  (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ3xy) .zeroC)
              have hx : Revision.Derives t2 U .safe Γ3xy (.bvar 1) (.bvar 1) (.bvar 4) := by
                simpa [Expr.lift, Expr.liftN, Lean4Lean.liftVar] using
                  (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ3xy) (.succ .zeroC))
              have h1 := Revision.Derives.appDF hR hy
              simpa [Expr.inst, Expr.instVar] using Revision.Derives.appDF h1 hx
            let Γ3xyh := LocalDecl.cdecl (.app (.app (.bvar 3) (.bvar 0)) (.bvar 1)) :: Γ3xy
            have hAcc3y : Revision.Derives t2 U .safe Γ3xyh (accApp 5 4 1) (accApp 5 4 1) (.sort .zero) :=
              accNew_app_acc hr0 hl
                (by simpa [Expr.lift, Expr.liftN] using
                  (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ3xyh) (.succ (.succ (.succ (.succ (.succ .zeroC)))))))
                (by simpa [relTy, Expr.lift, Expr.liftN, Lean4Lean.liftVar] using
                  (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ3xyh) (.succ (.succ (.succ (.succ .zeroC))))))
                (by simpa [Expr.lift, Expr.liftN, Lean4Lean.liftVar] using
                  (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ3xyh) (.succ .zeroC)))
            have hChildren : Revision.Derives t2 U .safe Γ3x childrenTy childrenTy (.sort (.imax l (.imax .zero .zero))) :=
              Revision.Derives.forallEDF hα3x (Revision.Derives.forallEDF hRyx3 hAcc3y)
            let Γ3xc := LocalDecl.cdecl childrenTy :: Γ3x
            have hα3xc : Revision.Derives t2 U .safe Γ3xc (.bvar 4) (.bvar 4) (.sort l) := by
              simpa [Expr.lift, Expr.liftN] using
                (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ3xc) (.succ (.succ (.succ (.succ .zeroC)))))
            let Γ3xcy := LocalDecl.cdecl (.bvar 4) :: Γ3xc
            have hRyx4 : Revision.Derives t2 U .safe Γ3xcy (.app (.app (.bvar 4) (.bvar 0)) (.bvar 2))
                (.app (.app (.bvar 4) (.bvar 0)) (.bvar 2)) (.sort .zero) := by
              have hR : Revision.Derives t2 U .safe Γ3xcy (.bvar 4) (.bvar 4)
                  (.forallE (.bvar 5) (.forallE (.bvar 6) (.sort .zero))) := by
                simpa [relTy, Expr.lift, Expr.liftN, Lean4Lean.liftVar] using
                  (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ3xcy) (.succ (.succ (.succ (.succ .zeroC)))))
              have hy : Revision.Derives t2 U .safe Γ3xcy (.bvar 0) (.bvar 0) (.bvar 5) := by
                simpa [Expr.lift, Expr.liftN, Lean4Lean.liftVar] using
                  (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ3xcy) .zeroC)
              have hx : Revision.Derives t2 U .safe Γ3xcy (.bvar 2) (.bvar 2) (.bvar 5) := by
                simpa [Expr.lift, Expr.liftN, Lean4Lean.liftVar] using
                  (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ3xcy) (.succ (.succ .zeroC)))
              have h1 := Revision.Derives.appDF hR hy
              simpa [Expr.inst, Expr.instVar] using Revision.Derives.appDF h1 hx
            let Γ3xcyh := LocalDecl.cdecl (.app (.app (.bvar 4) (.bvar 0)) (.bvar 2)) :: Γ3xcy
            have hHypBody : Revision.Derives t2 U .safe Γ3xcyh
                (.app (.app (.bvar 4) (.bvar 1)) (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)))
                (.app (.app (.bvar 4) (.bvar 1)) (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)))
                (.sort .zero) := by
              have hM : Revision.Derives t2 U .safe Γ3xcyh (.bvar 4) (.bvar 4)
                  (.forallE (.bvar 6) (.forallE (accApp 7 6 0) (.sort .zero))) := by
                simpa [motTy, accApp, Expr.lift, Expr.liftN, Lean4Lean.liftVar] using
                  (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ3xcyh) (.succ (.succ (.succ (.succ .zeroC)))))
              have hy : Revision.Derives t2 U .safe Γ3xcyh (.bvar 1) (.bvar 1) (.bvar 6) := by
                simpa [Expr.lift, Expr.liftN, Lean4Lean.liftVar] using
                  (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ3xcyh) (.succ .zeroC))
              have hC : Revision.Derives t2 U .safe Γ3xcyh (.bvar 2) (.bvar 2)
                  (.forallE (.bvar 6) (.forallE (.app (.app (.bvar 6) (.bvar 0)) (.bvar 4)) (accApp 8 7 1))) := by
                simpa [childrenTy, accApp, Expr.lift, Expr.liftN, Lean4Lean.liftVar] using
                  (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ3xcyh) (.succ (.succ .zeroC)))
              have hCy := Revision.Derives.appDF hC hy
              have hCy' : Revision.Derives t2 U .safe Γ3xcyh (.app (.bvar 2) (.bvar 1)) (.app (.bvar 2) (.bvar 1))
                  (.forallE (.app (.app (.bvar 5) (.bvar 1)) (.bvar 3)) (accApp 7 6 2)) := by
                simpa [accApp, Expr.inst, Expr.instVar, Expr.liftN, Lean4Lean.liftVar] using hCy
              have hRelProof : Revision.Derives t2 U .safe Γ3xcyh (.bvar 0) (.bvar 0)
                  (.app (.app (.bvar 5) (.bvar 1)) (.bvar 3)) := by
                simpa [Expr.lift, Expr.liftN, Lean4Lean.liftVar] using
                  (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ3xcyh) .zeroC)
              have hCyh : Revision.Derives t2 U .safe Γ3xcyh
                  (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))
                  (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)) (accApp 6 5 1) := by
                simpa [accApp, Expr.inst, Expr.instVar, Expr.liftN, Lean4Lean.liftVar] using
                  Revision.Derives.appDF hCy' hRelProof
              have hMy : Revision.Derives t2 U .safe Γ3xcyh (.app (.bvar 4) (.bvar 1)) (.app (.bvar 4) (.bvar 1))
                  (.forallE (accApp 6 5 1) (.sort .zero)) := by
                simpa [accApp, Expr.inst, Expr.instVar, Expr.liftN, Lean4Lean.liftVar] using
                  Revision.Derives.appDF hM hy
              exact Revision.Derives.appDF hMy hCyh
            have hHyps : Revision.Derives t2 U .safe Γ3xc hypsTy hypsTy (.sort (.imax l (.imax .zero .zero))) :=
              Revision.Derives.forallEDF hα3xc (Revision.Derives.forallEDF hRyx4 hHypBody)
            let Γ3xch := LocalDecl.cdecl hypsTy :: Γ3xc
            have hMinorBody : Revision.Derives t2 U .safe Γ3xch
                (.app (.app (.bvar 3) (.bvar 2))
                  (.app (.app (.app (.app (.const `Acc.intro [l]) (.bvar 5)) (.bvar 4)) (.bvar 2)) (.bvar 1)))
                (.app (.app (.bvar 3) (.bvar 2))
                  (.app (.app (.app (.app (.const `Acc.intro [l]) (.bvar 5)) (.bvar 4)) (.bvar 2)) (.bvar 1)))
                (.sort .zero) := by
              have hM : Revision.Derives t2 U .safe Γ3xch (.bvar 3) (.bvar 3)
                  (.forallE (.bvar 5) (.forallE (accApp 6 5 0) (.sort .zero))) := by
                simpa [motTy, accApp, Expr.lift, Expr.liftN, Lean4Lean.liftVar] using
                  (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ3xch) (.succ (.succ (.succ .zeroC))))
              have hx : Revision.Derives t2 U .safe Γ3xch (.bvar 2) (.bvar 2) (.bvar 5) := by
                simpa [Expr.lift, Expr.liftN, Lean4Lean.liftVar] using
                  (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ3xch) (.succ (.succ .zeroC)))
              have hMx : Revision.Derives t2 U .safe Γ3xch (.app (.bvar 3) (.bvar 2)) (.app (.bvar 3) (.bvar 2))
                  (.forallE (accApp 5 4 2) (.sort .zero)) := by
                simpa [accApp, Expr.inst, Expr.instVar, Expr.liftN, Lean4Lean.liftVar] using
                  Revision.Derives.appDF hM hx
              have hIntro : Revision.Derives t2 U .safe Γ3xch
                  (.app (.app (.app (.app (.const `Acc.intro [l]) (.bvar 5)) (.bvar 4)) (.bvar 2)) (.bvar 1))
                  (.app (.app (.app (.app (.const `Acc.intro [l]) (.bvar 5)) (.bvar 4)) (.bvar 2)) (.bvar 1))
                  (accApp 5 4 2) := by
                refine accNew_app_intro hr1 hl
                  (by simpa [Expr.lift, Expr.liftN] using
                    (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ3xch) (.succ (.succ (.succ (.succ (.succ .zeroC)))))))
                  (by simpa [relTy, Expr.lift, Expr.liftN, Lean4Lean.liftVar] using
                    (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ3xch) (.succ (.succ (.succ (.succ .zeroC))))))
                  hx
                  (by simpa [childrenTy, accApp, Expr.lift, Expr.liftN, Lean4Lean.liftVar] using
                    (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ3xch) (.succ .zeroC)))
              exact Revision.Derives.appDF hMx hIntro
            have hMinor : Revision.Derives t2 U .safe Γ3 minorTy minorTy
                (.sort (.imax l (.imax (.imax l (.imax .zero .zero)) (.imax (.imax l (.imax .zero .zero)) .zero)))) :=
              Revision.Derives.forallEDF hα3 (Revision.Derives.forallEDF hChildren (Revision.Derives.forallEDF hHyps hMinorBody))
            have hα4 : Revision.Derives t2 U .safe Γ4 (.bvar 3) (.bvar 3) (.sort l) := by
              simpa [Expr.lift, Expr.liftN] using
                (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ4) (.succ (.succ (.succ .zeroC))))
            let Γ4x := LocalDecl.cdecl (.bvar 3) :: Γ4
            have hAcc4x : Revision.Derives t2 U .safe Γ4x (accApp 4 3 0) (accApp 4 3 0) (.sort .zero) :=
              accNew_app_acc hr0 hl
                (by simpa [Expr.lift, Expr.liftN] using
                  (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ4x) (.succ (.succ (.succ (.succ .zeroC))))))
                (by simpa [relTy, Expr.lift, Expr.liftN, Lean4Lean.liftVar] using
                  (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ4x) (.succ (.succ (.succ .zeroC)))))
                (by simpa [Expr.lift, Expr.liftN, Lean4Lean.liftVar] using
                  (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ4x) .zeroC))
            let Γ4xa := LocalDecl.cdecl (accApp 4 3 0) :: Γ4x
            have hFinalBody : Revision.Derives t2 U .safe Γ4xa
                (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0))
                (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0)) (.sort .zero) := by
              have hM : Revision.Derives t2 U .safe Γ4xa (.bvar 3) (.bvar 3)
                  (.forallE (.bvar 5) (.forallE (accApp 6 5 0) (.sort .zero))) := by
                simpa [motTy, accApp, Expr.lift, Expr.liftN, Lean4Lean.liftVar] using
                  (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ4xa) (.succ (.succ (.succ .zeroC))))
              have hx : Revision.Derives t2 U .safe Γ4xa (.bvar 1) (.bvar 1) (.bvar 5) := by
                simpa [Expr.lift, Expr.liftN, Lean4Lean.liftVar] using
                  (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ4xa) (.succ .zeroC))
              have ha : Revision.Derives t2 U .safe Γ4xa (.bvar 0) (.bvar 0) (accApp 5 4 1) := by
                simpa [accApp, Expr.lift, Expr.liftN, Lean4Lean.liftVar] using
                  (Revision.Derives.bvar (t := t2) (U := U) (safety := .safe) (Γ := Γ4xa) .zeroC)
              have hMx : Revision.Derives t2 U .safe Γ4xa (.app (.bvar 3) (.bvar 1)) (.app (.bvar 3) (.bvar 1))
                  (.forallE (accApp 5 4 1) (.sort .zero)) := by
                simpa [accApp, Expr.inst, Expr.instVar, Expr.liftN, Lean4Lean.liftVar] using
                  Revision.Derives.appDF hM hx
              exact Revision.Derives.appDF hMx ha
            have hFinal : Revision.Derives t2 U .safe Γ4
                (.forallE (.bvar 3) (.forallE (accApp 4 3 0) (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0))))
                (.forallE (.bvar 3) (.forallE (accApp 4 3 0) (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0))))
                (.sort (.imax l (.imax .zero .zero))) :=
              Revision.Derives.forallEDF hα4 (Revision.Derives.forallEDF hAcc4x hFinalBody)
            exact ⟨_, by
              simpa [accRecInfo, ConstInfo.type, accessibleRec, Expr.forallTel, Expr.appN,
                Expr.instL, VLevel.inst, relTy, motTy, childrenTy, hypsTy, minorTy, accApp] using
                Revision.Derives.forallEDF (Revision.Derives.sortDF hl hl rfl)
                  (Revision.Derives.forallEDF hRel (Revision.Derives.forallEDF hMot (Revision.Derives.forallEDF hMinor hFinal)))⟩

public theorem accNew_regular : Regular (admitted accNew) .safe :=
  inertTheory_regular accNew_inert

public theorem accNewInversion (U : Nat) (P : Name → Prop) :
    Inversion (admitted accNew) U .safe P :=
  inertTheory_inversion accNew_inert U P

public theorem accNew_product_domain {U : Nat} {P : Name → Prop} {Γ : List LocalDecl}
    {A B C D : Expr}
    (hctx : Entered .introduced U P (admitted accNew) .safe Γ)
    (p : Path (admitted accNew) U .safe Γ (.forallE A B) (.forallE C D)) :
    Path (admitted accNew) U .safe Γ A C :=
  inertTheory_product_domain accNew_inert hctx p

public theorem accNew_sort_forallE_false {U : Nat} {P : Name → Prop} {Γ : List LocalDecl}
    {l : VLevel} {A B : Expr}
    (hctx : Entered .introduced U P (admitted accNew) .safe Γ) :
    ¬ Path (admitted accNew) U .safe Γ (.sort l) (.forallE A B) :=
  inertTheory_sort_forallE_false accNew_inert hctx

public theorem accNew_typedSpine_domains {U : Nat} {P : Name → Prop} {Γ : List LocalDecl}
    {f : Expr} (hctx : Entered .introduced U P (admitted accNew) .safe Γ) :
    TypedSpine.Domains (admitted accNew) U .safe Γ f :=
  inertTheory_typedSpine_domains accNew_inert hctx

/-! ## 4. Non-inert conservative retraction (`cdEqTheory`) and negative control (`piEqTheory`) -/

private theorem cdEqTheory_typeFormation : TypeFormation.Signature cdEqTheory .safe where
  products := cdEqTheory_products
  constant _ _ hit _ _ ls _ len := by
    rcases cdEnv_visible_lookup hit with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · cases ls with | cons _ _ => cases len | nil => exact ⟨_, Revision.Derives.sortDF trivial trivial rfl⟩
    · cases ls with | cons _ _ => cases len | nil => exact ⟨_, Revision.Derives.sortDF trivial trivial rfl⟩
  rule _ law _ _ ls _ len := by
    rcases cdEqTheory_equations_iff.1 law with rfl | rfl
    · cases ls with | cons _ _ => cases len | nil => exact ⟨_, Revision.Derives.sortDF trivial trivial rfl⟩
    · cases ls with | cons _ _ => cases len | nil => exact ⟨_, Revision.Derives.sortDF trivial trivial rfl⟩

private theorem piEqTheory_typeFormation : TypeFormation.Signature piEqTheory .safe where
  products := {
    definition := fun _ _ _ hit _ hval => by
      rcases piEqTheory_visible_lookup hit with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hval
    equation := fun _ law _ U ls _ len => by
      obtain rfl := piEqTheory_equations_iff.1 law
      cases ls with
      | cons _ _ => cases len
      | nil =>
        have hC : Revision.Derives piEqTheory U .safe [.cdecl (.sort .zero)] (.const constC [])
            (.const constC []) (.sort (.succ .zero)) := by
          have h := Revision.Derives.constDF (t := piEqTheory) (U := U) (safety := .safe) (Γ := [.cdecl (.sort .zero)])
            cdEnv_lookup_c (by decide) trivial (by intro _ hm; cases hm) (by intro _ hm; cases hm) rfl .nil
          simpa [cInfo, ConstInfo.type, Expr.instL, VLevel.inst] using h
        have hD : Revision.Derives piEqTheory U .safe [.cdecl (.sort .zero)] (.const constD [])
            (.const constD []) (.sort (.succ .zero)) := by
          have h := Revision.Derives.constDF (t := piEqTheory) (U := U) (safety := .safe) (Γ := [.cdecl (.sort .zero)])
            cdEnv_lookup_d (by decide) trivial (by intro _ hm; cases hm) (by intro _ hm; cases hm) rfl .nil
          simpa [dInfo, ConstInfo.type, Expr.instL, VLevel.inst] using h
        constructor
        · intro _ _ eq; cases eq; exact ⟨⟨_, Revision.Derives.sortDF trivial trivial rfl⟩, ⟨_, hC⟩⟩
        · intro _ _ eq; cases eq; exact ⟨⟨_, Revision.Derives.sortDF trivial trivial rfl⟩, ⟨_, hD⟩⟩
  }
  constant _ _ hit _ _ ls _ len := by
    rcases piEqTheory_visible_lookup hit with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · cases ls with | cons _ _ => cases len | nil => exact ⟨_, Revision.Derives.sortDF trivial trivial rfl⟩
    · cases ls with | cons _ _ => cases len | nil => exact ⟨_, Revision.Derives.sortDF trivial trivial rfl⟩
  rule _ law _ _ ls _ len := by
    obtain rfl := piEqTheory_equations_iff.1 law
    cases ls with | cons _ _ => cases len | nil => exact ⟨_, Revision.Derives.sortDF trivial trivial rfl⟩

private theorem piEqTheory_exposed : Exposed piEqTheory .safe where
  definition _ _ _ hit _ hval := by
    rcases piEqTheory_visible_lookup hit with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hval
  rule _ law _ U ls _ len := by
    obtain rfl := piEqTheory_equations_iff.1 law
    cases ls with
    | cons _ _ => cases len
    | nil =>
      have hC : Revision.Derives piEqTheory U .safe [.cdecl (.sort .zero)] (.const constC [])
          (.const constC []) (.sort (.succ .zero)) := by
        have h := Revision.Derives.constDF (t := piEqTheory) (U := U) (safety := .safe) (Γ := [.cdecl (.sort .zero)])
          cdEnv_lookup_c (by decide) trivial (by intro _ hm; cases hm) (by intro _ hm; cases hm) rfl .nil
        simpa [cInfo, ConstInfo.type, Expr.instL, VLevel.inst] using h
      have hD : Revision.Derives piEqTheory U .safe [.cdecl (.sort .zero)] (.const constD [])
          (.const constD []) (.sort (.succ .zero)) := by
        have h := Revision.Derives.constDF (t := piEqTheory) (U := U) (safety := .safe) (Γ := [.cdecl (.sort .zero)])
          cdEnv_lookup_d (by decide) trivial (by intro _ hm; cases hm) (by intro _ hm; cases hm) rfl .nil
        simpa [dInfo, ConstInfo.type, Expr.instL, VLevel.inst] using h
      have hcast : Revision.Derives piEqTheory U .safe [] (.sort (.imax (.succ .zero) (.succ .zero)))
          (.sort (.succ .zero)) (.sort (.succ (.imax (.succ .zero) (.succ .zero)))) :=
        Revision.Derives.sortDF ⟨trivial, trivial⟩ trivial (by funext _; simp [VLevel.eval, Lean.Nat.imax])
      refine ⟨?_, ?_⟩
      · simpa [piEq, Expr.instL, VLevel.inst] using
          (Shape.product (Revision.Derives.sortDF (l := .zero) (l' := .zero) trivial trivial rfl) hC).generated.cast hcast
      · simpa [piEq, Expr.instL, VLevel.inst] using
          (Shape.product (Revision.Derives.sortDF (l := .zero) (l' := .zero) trivial trivial rfl) hD).generated.cast hcast

private theorem cdEqTheory_exposed : Exposed cdEqTheory .safe where
  definition _ _ _ hit _ hval := by
    rcases cdEnv_visible_lookup hit with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hval
  rule _ law _ U ls hwf len := by
    rcases cdEqTheory_equations_iff.1 law with rfl | rfl
    · have ⟨hL, hR⟩ := piEqTheory_exposed.rule (piEqTheory_equations_iff.2 rfl) (by decide)
        (U := U) (ls := ls) hwf len
      exact ⟨hL.grow piEqTheory_grows_cdEqTheory, hR.grow piEqTheory_grows_cdEqTheory⟩
    · cases ls with
      | cons _ _ => cases len
      | nil =>
        refine ⟨?_, ?_⟩
        · simpa [cdEq, cInfo, ConstInfo.type, Expr.instL, VLevel.inst] using
            (Shape.constant (t := cdEqTheory) (U := U) (s := .safe) (Γ := [])
              cdEnv_lookup_c (by decide) trivial (by intro _ hm; cases hm) (by intro _ hm; cases hm) rfl .nil).generated
        · simpa [cdEq, dInfo, ConstInfo.type, Expr.instL, VLevel.inst] using
            (Shape.constant (t := cdEqTheory) (U := U) (s := .safe) (Γ := [])
              cdEnv_lookup_d (by decide) trivial (by intro _ hm; cases hm) (by intro _ hm; cases hm) rfl .nil).generated

/-- `cdEqTheory` satisfies `TypeGeneration.Regular cdEqTheory .safe`. -/
public theorem cdEqTheory_regular : Regular cdEqTheory .safe :=
  ⟨cdEqTheory_closed, fun _ _ _ _ _ _ _ _ _ _ _ _ h => cdEqTheory_no_proj h,
   cdEqTheory_typeFormation, cdEqTheory_exposed⟩

/-- `piEqTheory` satisfies `TypeGeneration.Regular piEqTheory .safe`. -/
public theorem piEqTheory_regular : Regular piEqTheory .safe :=
  ⟨piEqTheory_closed, fun _ _ _ _ _ _ _ _ _ _ _ _ h => piEqTheory_no_proj h,
   piEqTheory_typeFormation, piEqTheory_exposed⟩

private theorem cdEqTheory_entered_to_inertCtx {U : Nat} {P : Name → Prop} {Γ : List LocalDecl}
    (h : Entered .introduced U P cdEqTheory .safe Γ) : InertCtx cdEqTheory U Γ := by
  generalize eq : ReadbackTerms.LocalRule.introduced = rule at h
  induction h with
  | initial => exact .nil
  | external bad => cases eq.trans bad
  | formed _ ty ih => exact .cdecl ih ty
  | inhabited prev typed ih =>
    have hctx := TypeFormation.entered cdEqTheory_closed cdEqTheory_typeFormation (eq ▸ prev)
    obtain ⟨_, hty⟩ := TypeFormation.validity cdEqTheory_closed cdEqTheory_typeFormation typed hctx
    exact .cdecl ih hty
  | domain prev fn ih =>
    have hctx := TypeFormation.entered cdEqTheory_closed cdEqTheory_typeFormation (eq ▸ prev)
    obtain ⟨_, hty⟩ := (TypeFormation.product cdEqTheory_closed cdEqTheory_typeFormation hctx
      (TypeFormation.validity cdEqTheory_closed cdEqTheory_typeFormation fn hctx)).1
    exact .cdecl ih hty
  | defined prev typed ih =>
    have hctx := TypeFormation.entered cdEqTheory_closed cdEqTheory_typeFormation (eq ▸ prev)
    obtain ⟨_, hty⟩ := TypeFormation.validity cdEqTheory_closed cdEqTheory_typeFormation typed hctx
    exact .ldecl ih hty typed

private theorem piEqTheory_entered_to_inertCtx {U : Nat} {P : Name → Prop} {Γ : List LocalDecl}
    (h : Entered .introduced U P piEqTheory .safe Γ) : InertCtx piEqTheory U Γ := by
  generalize eq : ReadbackTerms.LocalRule.introduced = rule at h
  induction h with
  | initial => exact .nil
  | external bad => cases eq.trans bad
  | formed _ ty ih => exact .cdecl ih ty
  | inhabited prev typed ih =>
    have hctx := TypeFormation.entered piEqTheory_closed piEqTheory_typeFormation (eq ▸ prev)
    obtain ⟨_, hty⟩ := TypeFormation.validity piEqTheory_closed piEqTheory_typeFormation typed hctx
    exact .cdecl ih hty
  | domain prev fn ih =>
    have hctx := TypeFormation.entered piEqTheory_closed piEqTheory_typeFormation (eq ▸ prev)
    obtain ⟨_, hty⟩ := (TypeFormation.product piEqTheory_closed piEqTheory_typeFormation hctx
      (TypeFormation.validity piEqTheory_closed piEqTheory_typeFormation fn hctx)).1
    exact .cdecl ih hty
  | defined prev typed ih =>
    have hctx := TypeFormation.entered piEqTheory_closed piEqTheory_typeFormation (eq ▸ prev)
    obtain ⟨_, hty⟩ := TypeFormation.validity piEqTheory_closed piEqTheory_typeFormation typed hctx
    exact .ldecl ih hty typed

/-- `cdEqTheory` satisfies full `TypeGeneration.Inversion` via the conservative retraction
`cdEq_retraction : cdEqTheory ⇄ oneConstTheory`. -/
public theorem cdEqTheory_inversion (U : Nat) (P : Name → Prop) :
    Inversion cdEqTheory U .safe P where
  sorts _ _ _ hctx p :=
    cdEqTheory_sort_inv (cdEqTheory_entered_to_inertCtx hctx) (toSpecPath p)
  products _ _ _ _ _ hctx p :=
    ofSpecPath (cdEqTheory_forallE_inv (cdEqTheory_entered_to_inertCtx hctx) (toSpecPath p)).2

/-- Product domain inversion for `cdEqTheory`. -/
public theorem cdEqTheory_product_domain {U : Nat} {P : Name → Prop} {Γ : List LocalDecl}
    {A B C D : Expr}
    (hctx : Entered .introduced U P cdEqTheory .safe Γ)
    (p : Path cdEqTheory U .safe Γ (.forallE A B) (.forallE C D)) :
    Path cdEqTheory U .safe Γ A C :=
  ofSpecPath (cdEqTheory_forallE_inv (cdEqTheory_entered_to_inertCtx hctx) (toSpecPath p)).1

/-- Sorts and products remain disjoint in `cdEqTheory`. -/
public theorem cdEqTheory_sort_forallE_false {U : Nat} {P : Name → Prop} {Γ : List LocalDecl}
    {l : VLevel} {A B : Expr}
    (hctx : Entered .introduced U P cdEqTheory .safe Γ) :
    ¬ Path cdEqTheory U .safe Γ (.sort l) (.forallE A B) := fun p =>
  cdEqTheory_sort_forallE_false_spec (cdEqTheory_entered_to_inertCtx hctx) (toSpecPath p)
  where
    cdEqTheory_sort_forallE_false_spec := @InversionTransfer.cdEqTheory_sort_forallE_false

/-- `TypedSpine.Domains` holds in every introduced context of `cdEqTheory`. -/
public theorem cdEqTheory_typedSpine_domains {U : Nat} {P : Name → Prop} {Γ : List LocalDecl}
    {f : Expr} (hctx : Entered .introduced U P cdEqTheory .safe Γ) :
    TypedSpine.Domains cdEqTheory U .safe Γ f :=
  typedSpine_domains_of_inversion cdEqTheory_regular (cdEqTheory_inversion U P)
    (fun _ _ _ _ _ c p => cdEqTheory_product_domain c p) hctx

/-- Sort inversion holds for `piEqTheory` by forward transfer along
`piEqTheory_grows_cdEqTheory : Grows piEqTheory cdEqTheory`. -/
public theorem piEqTheory_sorts_inversion {U : Nat} {P : Name → Prop} {Γ : List LocalDecl}
    {l m : VLevel}
    (hctx : Entered .introduced U P piEqTheory .safe Γ)
    (p : Path piEqTheory U .safe Γ (.sort l) (.sort m)) : l ≈ m :=
  piEqTheory_sort_inv (piEqTheory_entered_to_inertCtx hctx) (toSpecPath p)

/-- Sorts and products remain disjoint in `piEqTheory` by forward transfer along
`piEqTheory_grows_cdEqTheory`. -/
public theorem piEqTheory_sort_forallE_false_ctx {U : Nat} {P : Name → Prop} {Γ : List LocalDecl}
    {l : VLevel} {A B : Expr}
    (hctx : Entered .introduced U P piEqTheory .safe Γ) :
    ¬ Path piEqTheory U .safe Γ (.sort l) (.forallE A B) := fun p =>
  InversionTransfer.piEqTheory_sort_forallE_false (piEqTheory_entered_to_inertCtx hctx) (toSpecPath p)

/-- Machine-checked negative control: even though `piEqTheory` is `TypeGeneration.Regular`,
embeds into `cdEqTheory` via `Grows piEqTheory cdEqTheory`, and satisfies sort inversion
(`piEqTheory_sorts_inversion`), `piEqTheory` **fails** `TypeGeneration.Inversion` because
non-conservative forward translation cannot transfer product inversion. -/
public theorem piEqTheory_not_inversion (P : Name → Prop) :
    ¬ Inversion piEqTheory 0 .safe P := fun inv =>
  piEqTheory_not_forallE_inv (toSpecPath (inv.products Entered.initial (ofSpecPath piEqTheory_pi_path)))

end Mettapedia.Logic.TierZero.Adequacy.EliminationInversion
