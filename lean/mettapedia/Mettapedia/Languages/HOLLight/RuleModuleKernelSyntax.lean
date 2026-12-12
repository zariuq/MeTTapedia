module

public import Mettapedia.Languages.HOLLight.RuleModuleAlphaOrder
public import Mettapedia.Languages.HOLLight.RuleModuleSymMap
public import Mettapedia.Languages.HOLLight.Rules

/-!
# Syntax, Order, Substitution, and OpenTheory Bridge for `HOLLightKernel.module`

This module transcribes the syntax, comparison, typing, free-variable, hypothesis-set,
term-substitution (`vsubst`), and type-instantiation (`inst`) rules of
`Mettapedia/metta/gslt/module/HOLLightKernel.module` (lines 648–1110) and proves their
exact correspondence with `Mettapedia.Languages.OpenTheory` and
`Mettapedia.Languages.HOLLight.SourceSubstitution`:

1. **Strict total orders (`StrictOrd`)**: lifts `RuleModuleSymMap.strictOrd_cmpStr` to
   `cmpType`, `cmpTypes`, `cmpLeaf`, `cmpTerm`, and `RuleModuleAlphaOrder.order`.
2. **Injective symbol environments (`SymEnv`)**: maps `HOLLightKernel.module`'s byte-string
   names to `OpenTheory.TypeOp` and `OpenTheory.Const` injectively (`"bool" ↦ TypeOp.bool`,
   `"fun" ↦ TypeOp.function`, `"=" ↦ Const.equality`, and all user-declared names into the
   disjoint `["HOL"]` namespace so user names like `"->"` cannot collide with `"fun"`).
3. **Typing and canonicalization (`ValidBinders`, `WTerm`, `canonTerm`)**: connects
   `type-of`, `mk-comb`, `mk-abs`, `safe-mk-eq`, and `split-eq` to `SourceTerm.check`,
   `CanonicalTerm.ApplicationSemantics`, `AbstractionSemantics`, `EqualityViewSemantics`,
   and `EqualityConstructionSemantics`.
4. **Alpha-order & hypothesis sets (`SortedAlpha`, `TermUnion`, `TermRemove`, `vfreeIn`)**:
   proves `alphaorder` equality coincides with de Bruijn `DBTerm` equality, `vfreeIn`
   coincides with `DBTerm.FreeOccurrence`, `term_union` computes canonical `Finset` union,
   and `term_remove` on `SortedAlpha` lists computes canonical `Finset.erase`.
5. **Substitutions (`VsubstRec`, `InstRec`, `TermImageVsubst`, `TermImageInst`)**: proves
   `vsubst` commutes with `SourceSubstitution.termSubstitution` (including capture-avoiding
   binder renaming via `variant`) and `inst` commutes with
   `SourceSubstitution.typeOnlySubstitution` (including clash-renaming via `variant` + `vsubst`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.HOLLight.RuleModuleKernelSyntax

open Mettapedia.Languages.HOLLight.RuleModulePrimitives
open Mettapedia.Languages.HOLLight.RuleModuleComparisonLaws
open Mettapedia.Languages.HOLLight.RuleModuleInterning
open Mettapedia.Languages.HOLLight.RuleModuleAlphaOrder
open Mettapedia.Languages.HOLLight.RuleModuleSymMap
open Mettapedia.Languages.HOLLight.SourceSubstitution
open Mettapedia.Languages.OpenTheory

/-! ## Section 1: Strict Total Orders on `Ty`, `Tys`, `Term`, and `Scoped` -/

private theorem lex_lt_trans {α β : Type} {c1 : α → α → Ord} {c2 : β → β → Ord}
    (h1 : StrictOrd α c1) (h2 : StrictOrd β c2)
    {a1 b1 c1' : α} {a2 b2 c2' : β}
    (hab : (match c1 a1 b1 with | .lt => Ord.lt | .gt => Ord.gt | .eq => c2 a2 b2) = .lt)
    (hbc : (match c1 b1 c1' with | .lt => Ord.lt | .gt => Ord.gt | .eq => c2 b2 c2') = .lt) :
    (match c1 a1 c1' with | .lt => Ord.lt | .gt => Ord.gt | .eq => c2 a2 c2') = .lt := by
  cases h1ab : c1 a1 b1 <;> rw [h1ab] at hab
  · cases h1bc : c1 b1 c1' <;> rw [h1bc] at hbc
    · rw [h1.lt_trans _ _ _ h1ab h1bc]
    · have := (h1.eq_iff _ _).mp h1bc; subst this; rw [h1ab]
    · cases hbc
  · have := (h1.eq_iff _ _).mp h1ab; subst this
    cases h1bc : c1 a1 c1' <;> simp_all
    exact h2.lt_trans _ _ _ hab hbc
  · cases hab

private theorem lex_gt_iff {α β : Type} {c1 : α → α → Ord} {c2 : β → β → Ord}
    (h1 : StrictOrd α c1) (h2 : StrictOrd β c2)
    (a1 b1 : α) (a2 b2 : β) :
    (match c1 a1 b1 with | .lt => Ord.lt | .gt => Ord.gt | .eq => c2 a2 b2) = .gt ↔
    (match c1 b1 a1 with | .lt => Ord.lt | .gt => Ord.gt | .eq => c2 b2 a2) = .lt := by
  cases h1ab : c1 a1 b1
  · have hba : c1 b1 a1 = .gt := (h1.gt_iff b1 a1).mpr h1ab
    simp [hba]
  · have heq := (h1.eq_iff _ _).mp h1ab; subst heq
    simp [h1.refl, h2.gt_iff]
  · have hba : c1 b1 a1 = .lt := (h1.gt_iff a1 b1).mp h1ab
    simp [hba]

mutual

private theorem cmpType_lt_trans : ∀ a b c : RuleModuleComparisonLaws.Ty,
    cmpType a b = .lt → cmpType b c = .lt → cmpType a c = .lt
  | .Tyvar x, .Tyvar y, .Tyvar z, h1, h2 => strictOrd_cmpStr.lt_trans x y z h1 h2
  | .Tyvar _, .Tyvar _, .Tyapp _ _, _, _ => rfl
  | .Tyvar _, .Tyapp _ _, .Tyvar _, _, h2 => by cases h2
  | .Tyvar _, .Tyapp _ _, .Tyapp _ _, _, _ => rfl
  | .Tyapp _ _, .Tyvar _, _, h1, _ => by cases h1
  | .Tyapp _ _, .Tyapp _ _, .Tyvar _, _, h2 => by cases h2
  | .Tyapp n1 a1, .Tyapp n2 a2, .Tyapp n3 a3, h1, h2 => by
    simp only [cmpType] at h1 h2 ⊢
    cases hs1 : cmpStr n1 n2 <;> rw [hs1] at h1
    · cases hs2 : cmpStr n2 n3 <;> rw [hs2] at h2
      · rw [strictOrd_cmpStr.lt_trans _ _ _ hs1 hs2]
      · have := (strictOrd_cmpStr.eq_iff _ _).mp hs2; subst this; rw [hs1]
      · cases h2
    · have := (strictOrd_cmpStr.eq_iff _ _).mp hs1; subst this
      cases hs2 : cmpStr n1 n3 <;> simp_all
      exact cmpTypes_lt_trans a1 a2 a3 h1 h2
    · cases h1

private theorem cmpTypes_lt_trans : ∀ a b c : Tys,
    cmpTypes a b = .lt → cmpTypes b c = .lt → cmpTypes a c = .lt
  | .tynil, .tynil, _, h1, _ => by cases h1
  | .tynil, .tycons _ _, .tynil, _, h2 => by cases h2
  | .tynil, .tycons _ _, .tycons _ _, _, _ => rfl
  | .tycons _ _, .tynil, _, h1, _ => by cases h1
  | .tycons _ _, .tycons _ _, .tynil, _, h2 => by cases h2
  | .tycons x xs, .tycons y ys, .tycons z zs, h1, h2 => by
    simp only [cmpTypes] at h1 h2 ⊢
    cases ht1 : cmpType x y <;> rw [ht1] at h1
    · cases ht2 : cmpType y z <;> rw [ht2] at h2
      · rw [cmpType_lt_trans x y z ht1 ht2]
      · have := (cmpType_eq_iff y z).mp ht2; subst this; rw [ht1]
      · cases h2
    · have := (cmpType_eq_iff x y).mp ht1; subst this
      cases ht2 : cmpType x z <;> simp_all
      exact cmpTypes_lt_trans xs ys zs h1 h2
    · cases h1

end

mutual

private theorem cmpType_symm : ∀ a b : RuleModuleComparisonLaws.Ty,
    (cmpType a b = .gt ↔ cmpType b a = .lt) ∧ (cmpType a b = .lt ↔ cmpType b a = .gt)
  | .Tyvar x, .Tyvar y =>
    ⟨strictOrd_cmpStr.gt_iff x y, (strictOrd_cmpStr.gt_iff y x).symm⟩
  | .Tyvar _, .Tyapp _ _ => by simp [cmpType]
  | .Tyapp _ _, .Tyvar _ => by simp [cmpType]
  | .Tyapp n1 a1, .Tyapp n2 a2 => by
    simp only [cmpType]
    cases hs : cmpStr n1 n2
    · have hba := (strictOrd_cmpStr.gt_iff n2 n1).mpr hs; simp [hba]
    · have heq := (strictOrd_cmpStr.eq_iff n1 n2).mp hs; subst heq
      simp [strictOrd_cmpStr.refl, cmpTypes_symm a1 a2]
    · have hba := (strictOrd_cmpStr.gt_iff n1 n2).mp hs; simp [hba]

private theorem cmpTypes_symm : ∀ a b : Tys,
    (cmpTypes a b = .gt ↔ cmpTypes b a = .lt) ∧ (cmpTypes a b = .lt ↔ cmpTypes b a = .gt)
  | .tynil, .tynil => by simp [cmpTypes]
  | .tynil, .tycons _ _ => by simp [cmpTypes]
  | .tycons _ _, .tynil => by simp [cmpTypes]
  | .tycons x xs, .tycons y ys => by
    simp only [cmpTypes]
    cases ht : cmpType x y
    · have hba := (cmpType_symm x y).2.mp ht; simp [hba]
    · have heq := (cmpType_eq_iff x y).mp ht; subst heq
      simp [cmpType_refl, cmpTypes_symm xs ys]
    · have hba := (cmpType_symm x y).1.mp ht; simp [hba]

end

private theorem cmpType_gt_iff (a b : RuleModuleComparisonLaws.Ty) :
    cmpType a b = .gt ↔ cmpType b a = .lt := (cmpType_symm a b).1

private theorem cmpTypes_gt_iff (a b : Tys) :
    cmpTypes a b = .gt ↔ cmpTypes b a = .lt := (cmpTypes_symm a b).1

theorem strictOrd_cmpType : StrictOrd RuleModuleComparisonLaws.Ty cmpType :=
  ⟨cmpType_eq_iff, cmpType_lt_trans, cmpType_gt_iff⟩

theorem strictOrd_cmpTypes : StrictOrd Tys cmpTypes :=
  ⟨cmpTypes_eq_iff, cmpTypes_lt_trans, cmpTypes_gt_iff⟩

theorem strictOrd_cmpLeafPair : StrictOrd Key (fun a b => cmpLeaf a.1 a.2 b.1 b.2) where
  eq_iff a b := by
    rcases a with ⟨n1, t1⟩; rcases b with ⟨n2, t2⟩
    simpa [Prod.mk.injEq] using cmpLeaf_eq_iff n1 t1 n2 t2
  lt_trans a b c h1 h2 := by
    rcases a with ⟨n1, t1⟩; rcases b with ⟨n2, t2⟩; rcases c with ⟨n3, t3⟩
    have hEq : ∀ x y s t, cmpLeaf x s y t =
        match cmpStr x y with | .lt => Ord.lt | .gt => Ord.gt | .eq => cmpType s t := by
      intro x y s t; unfold cmpLeaf; cases cmpStr x y <;> rfl
    rw [hEq] at h1 h2 ⊢
    exact lex_lt_trans strictOrd_cmpStr strictOrd_cmpType h1 h2
  gt_iff a b := by
    rcases a with ⟨n1, t1⟩; rcases b with ⟨n2, t2⟩
    have hEq : ∀ x y s t, cmpLeaf x s y t =
        match cmpStr x y with | .lt => Ord.lt | .gt => Ord.gt | .eq => cmpType s t := by
      intro x y s t; unfold cmpLeaf; cases cmpStr x y <;> rfl
    rw [hEq, hEq]
    exact lex_gt_iff strictOrd_cmpStr strictOrd_cmpType n1 n2 t1 t2

private theorem strictOrd_natCmp : StrictOrd Nat RuleModuleComponents.natCmp where
  eq_iff a b := by
    unfold RuleModuleComponents.natCmp
    by_cases h1 : a < b <;> by_cases h2 : b < a <;> simp [h1, h2] <;> omega
  lt_trans a b c h1 h2 := by
    unfold RuleModuleComponents.natCmp at h1 h2 ⊢
    by_cases hab : a < b
    · by_cases hbc : b < c
      · have hac : a < c := Nat.lt_trans hab hbc; simp [hac]
      · by_cases hcb : c < b <;> simp [hbc, hcb] at h2
    · by_cases hba : b < a <;> simp [hab, hba] at h1
  gt_iff a b := by
    unfold RuleModuleComponents.natCmp
    by_cases hab : a < b <;> by_cases hba : b < a <;> simp [hab, hba]
    omega

private theorem strictOrd_positionKey :
    StrictOrd (Position Key) (comparePosition (fun a b => cmpLeaf a.1 a.2 b.1 b.2)) where
  eq_iff a b := by
    cases a <;> cases b <;>
      simp [comparePosition, strictOrd_natCmp.eq_iff, strictOrd_cmpLeafPair.eq_iff]
  lt_trans a b c h1 h2 := by
    cases a <;> cases b <;> cases c <;>
      simp only [comparePosition] at h1 h2 ⊢
    all_goals first
      | contradiction
      | exact strictOrd_natCmp.lt_trans _ _ _ h1 h2
      | exact strictOrd_cmpLeafPair.lt_trans _ _ _ h1 h2
  gt_iff a b := by
    cases a <;> cases b <;>
      simp [comparePosition, strictOrd_natCmp.gt_iff, strictOrd_cmpLeafPair.gt_iff]

private theorem scopedOrder_lt_trans : ∀ a b c : Scoped,
    order a b = .lt → order b c = .lt → order a c = .lt
  | .const n1 t1, .const n2 t2, .const n3 t3, h1, h2 =>
    strictOrd_cmpLeafPair.lt_trans (n1, t1) (n2, t2) (n3, t3) h1 h2
  | .const _ _, .const _ _, .var _, _, _ => rfl
  | .const _ _, .const _ _, .app _ _, _, _ => rfl
  | .const _ _, .const _ _, .abs _ _, _, _ => rfl
  | .const _ _, .var _, .const _ _, _, h2 => by cases h2
  | .const _ _, .var _, .var _, _, _ => rfl
  | .const _ _, .var _, .app _ _, _, _ => rfl
  | .const _ _, .var _, .abs _ _, _, _ => rfl
  | .const _ _, .app _ _, .const _ _, _, h2 => by cases h2
  | .const _ _, .app _ _, .var _, _, h2 => by cases h2
  | .const _ _, .app _ _, .app _ _, _, _ => rfl
  | .const _ _, .app _ _, .abs _ _, _, _ => rfl
  | .const _ _, .abs _ _, .const _ _, _, h2 => by cases h2
  | .const _ _, .abs _ _, .var _, _, h2 => by cases h2
  | .const _ _, .abs _ _, .app _ _, _, h2 => by cases h2
  | .const _ _, .abs _ _, .abs _ _, _, _ => rfl
  | .var _, .const _ _, _, h1, _ => by cases h1
  | .var x, .var y, .var z, h1, h2 => strictOrd_positionKey.lt_trans x y z h1 h2
  | .var _, .var _, .const _ _, _, h2 => by cases h2
  | .var _, .var _, .app _ _, _, _ => rfl
  | .var _, .var _, .abs _ _, _, _ => rfl
  | .var _, .app _ _, .const _ _, _, h2 => by cases h2
  | .var _, .app _ _, .var _, _, h2 => by cases h2
  | .var _, .app _ _, .app _ _, _, _ => rfl
  | .var _, .app _ _, .abs _ _, _, _ => rfl
  | .var _, .abs _ _, .const _ _, _, h2 => by cases h2
  | .var _, .abs _ _, .var _, _, h2 => by cases h2
  | .var _, .abs _ _, .app _ _, _, h2 => by cases h2
  | .var _, .abs _ _, .abs _ _, _, _ => rfl
  | .app _ _, .const _ _, _, h1, _ => by cases h1
  | .app _ _, .var _, _, h1, _ => by cases h1
  | .app _ _, .app _ _, .const _ _, _, h2 => by cases h2
  | .app _ _, .app _ _, .var _, _, h2 => by cases h2
  | .app _ _, .app _ _, .abs _ _, _, _ => rfl
  | .app f1 x1, .app f2 x2, .app f3 x3, h1, h2 => by
    simp only [order] at h1 h2 ⊢
    cases hf1 : order f1 f2 <;> rw [hf1] at h1
    · cases hf2 : order f2 f3 <;> rw [hf2] at h2
      · rw [scopedOrder_lt_trans f1 f2 f3 hf1 hf2]
      · have := (order_eq_iff f2 f3).mp hf2; subst this; rw [hf1]
      · cases h2
    · have := (order_eq_iff f1 f2).mp hf1; subst this
      cases hf2 : order f1 f3 <;> simp_all
      exact scopedOrder_lt_trans x1 x2 x3 h1 h2
    · cases h1
  | .app _ _, .abs _ _, .const _ _, _, h2 => by cases h2
  | .app _ _, .abs _ _, .var _, _, h2 => by cases h2
  | .app _ _, .abs _ _, .app _ _, _, h2 => by cases h2
  | .app _ _, .abs _ _, .abs _ _, _, _ => rfl
  | .abs _ _, .const _ _, _, h1, _ => by cases h1
  | .abs _ _, .var _, _, h1, _ => by cases h1
  | .abs _ _, .app _ _, _, h1, _ => by cases h1
  | .abs _ _, .abs _ _, .const _ _, _, h2 => by cases h2
  | .abs _ _, .abs _ _, .var _, _, h2 => by cases h2
  | .abs _ _, .abs _ _, .app _ _, _, h2 => by cases h2
  | .abs a1 s1, .abs a2 s2, .abs a3 s3, h1, h2 => by
    simp only [order] at h1 h2 ⊢
    cases ha1 : cmpType a1 a2 <;> rw [ha1] at h1
    · cases ha2 : cmpType a2 a3 <;> rw [ha2] at h2
      · rw [cmpType_lt_trans a1 a2 a3 ha1 ha2]
      · have := (cmpType_eq_iff a2 a3).mp ha2; subst this; rw [ha1]
      · cases h2
    · have := (cmpType_eq_iff a1 a2).mp ha1; subst this
      cases ha2 : cmpType a1 a3 <;> simp_all
      exact scopedOrder_lt_trans s1 s2 s3 h1 h2
    · cases h1

private theorem scopedOrder_symm : ∀ a b : Scoped,
    (order a b = .gt ↔ order b a = .lt) ∧ (order a b = .lt ↔ order b a = .gt)
  | .const n1 t1, .const n2 t2 =>
    ⟨strictOrd_cmpLeafPair.gt_iff (n1, t1) (n2, t2),
     (strictOrd_cmpLeafPair.gt_iff (n2, t2) (n1, t1)).symm⟩
  | .const _ _, .var _ => by simp [order]
  | .const _ _, .app _ _ => by simp [order]
  | .const _ _, .abs _ _ => by simp [order]
  | .var _, .const _ _ => by simp [order]
  | .var x, .var y =>
    ⟨strictOrd_positionKey.gt_iff x y, (strictOrd_positionKey.gt_iff y x).symm⟩
  | .var _, .app _ _ => by simp [order]
  | .var _, .abs _ _ => by simp [order]
  | .app _ _, .const _ _ => by simp [order]
  | .app _ _, .var _ => by simp [order]
  | .app f1 x1, .app f2 x2 => by
    simp only [order]
    cases hf : order f1 f2
    · have hba := (scopedOrder_symm f1 f2).2.mp hf; simp [hba]
    · have heq := (order_eq_iff f1 f2).mp hf; subst heq
      have hrefl : order f1 f1 = .eq := (order_eq_iff f1 f1).mpr rfl
      simp [hrefl, scopedOrder_symm x1 x2]
    · have hba := (scopedOrder_symm f1 f2).1.mp hf; simp [hba]
  | .app _ _, .abs _ _ => by simp [order]
  | .abs _ _, .const _ _ => by simp [order]
  | .abs _ _, .var _ => by simp [order]
  | .abs _ _, .app _ _ => by simp [order]
  | .abs a1 s1, .abs a2 s2 => by
    simp only [order]
    cases ha : cmpType a1 a2
    · have hba := (cmpType_symm a1 a2).2.mp ha; simp [hba]
    · have heq := (cmpType_eq_iff a1 a2).mp ha; subst heq
      simp [cmpType_refl, scopedOrder_symm s1 s2]
    · have hba := (cmpType_symm a1 a2).1.mp ha; simp [hba]

private theorem scopedOrder_gt_iff (a b : Scoped) :
    order a b = .gt ↔ order b a = .lt := (scopedOrder_symm a b).1

theorem strictOrd_scopedOrder : StrictOrd Scoped order :=
  ⟨order_eq_iff, scopedOrder_lt_trans, scopedOrder_gt_iff⟩

/-! ## Section 2: Builtin Names, Types, Terms, Lists, and Kernel Helpers -/

abbrev HTy := RuleModuleComparisonLaws.Ty
abbrev HTerm := RuleModuleComparisonLaws.Term

/-- Builtin names matching `HOLLightKernel.module` lines 649–657. -/
def nmBool : Str :=
  .ncons (.byte .x6 .x2) (.ncons (.byte .x6 .xf) (.ncons (.byte .x6 .xf) (.ncons (.byte .x6 .xc) .nnil)))
def nmFun : Str :=
  .ncons (.byte .x6 .x6) (.ncons (.byte .x7 .x5) (.ncons (.byte .x6 .xe) .nnil))
def nmEq : Str := .ncons (.byte .x3 .xd) .nnil
def nmA : Str := .ncons (.byte .x4 .x1) .nnil
def nmB : Str := .ncons (.byte .x4 .x2) .nnil
def nmSmallA : Str := .ncons (.byte .x6 .x1) .nnil
def nmSmallR : Str := .ncons (.byte .x7 .x2) .nnil
def nmInd : Str := .ncons (.byte .x6 .x9) (.ncons (.byte .x6 .xe) (.ncons (.byte .x6 .x4) .nnil))
def nmAt : Str := .ncons (.byte .x4 .x0) .nnil

def boolTy : HTy := .Tyapp nmBool .tynil
def aty : HTy := .Tyvar nmA
def mkFunTy (d r : HTy) : HTy := .Tyapp nmFun (.tycons d (.tycons r .tynil))

inductive FunTy
  | funParts (d r : HTy)
  | notFun
  deriving DecidableEq, Repr

def destFunTy : HTy → FunTy
  | .Tyapp n (.tycons d (.tycons r .tynil)) =>
    match strEq n nmFun with
    | .yes => .funParts d r
    | .no => .notFun
  | _ => .notFun

theorem destFunTy_eq_funParts_iff {ty d r : HTy} :
    destFunTy ty = .funParts d r ↔ ty = mkFunTy d r := by
  cases ty with
  | Tyvar _ => simp [destFunTy, mkFunTy]
  | Tyapp n args =>
    cases args with
    | tynil => simp [destFunTy, mkFunTy]
    | tycons d0 rest =>
      cases rest with
      | tynil => simp [destFunTy, mkFunTy]
      | tycons r0 rest2 =>
        cases rest2 with
        | tynil =>
          simp only [destFunTy, mkFunTy]
          cases h : strEq n nmFun with
          | yes =>
            have heq := (strEq_eq_yes_iff n nmFun).mp h
            subst heq
            simp
          | no =>
            have hne : n ≠ nmFun := fun heq => by
              have := (strEq_eq_yes_iff n nmFun).mpr heq; rw [h] at this; cases this
            simp [hne]
        | tycons _ _ => simp [destFunTy, mkFunTy]

inductive SplitEq
  | eqn (op l r : HTerm)
  | noEqn
  deriving DecidableEq, Repr

def splitEq : HTerm → SplitEq
  | .Comb (.Comb (.Const n ty) l) r =>
    match strEq n nmEq with
    | .yes => .eqn (.Const n ty) l r
    | .no => .noEqn
  | _ => .noEqn

theorem splitEq_eq_eqn_iff {tm op l r : HTerm} :
    splitEq tm = .eqn op l r ↔
      ∃ ty, op = .Const nmEq ty ∧ tm = .Comb (.Comb (.Const nmEq ty) l) r := by
  cases tm with
  | Var _ _ | Const _ _ | Abs _ _ => simp [splitEq]
  | Comb f r0 =>
    cases f with
    | Var _ _ | Const _ _ | Abs _ _ => simp [splitEq]
    | Comb op0 l0 =>
      cases op0 with
      | Var _ _ | Comb _ _ | Abs _ _ => simp [splitEq]
      | Const n ty =>
        simp only [splitEq]
        cases h : strEq n nmEq with
        | yes =>
          have heq := (strEq_eq_yes_iff n nmEq).mp h
          subst heq
          constructor
          · intro he; cases he; exact ⟨ty, rfl, rfl⟩
          · rintro ⟨ty', h1, h2⟩; cases h1; cases h2; rfl
        | no =>
          have hne : n ≠ nmEq := fun heq => by
            have := (strEq_eq_yes_iff n nmEq).mpr heq; rw [h] at this; cases this
          simp [hne]

/-- `hl:type-of` (`HOLLightKernel.module` lines 816–821). -/
def typeOf? : HTerm → Option HTy
  | .Var _ ty => some ty
  | .Const _ ty => some ty
  | .Comb s _ =>
    match typeOf? s with
    | some sty =>
      match destFunTy sty with
      | .funParts _ r => some r
      | .notFun => none
    | none => none
  | .Abs (.Var _ ty) t =>
    match typeOf? t with
    | some tt => some (mkFunTy ty tt)
    | none => none
  | .Abs _ _ => none

/-- `hl:safe-mk-eq` (`HOLLightKernel.module` lines 963–965). -/
def safeMkEq? (l r : HTerm) : Option HTerm :=
  match typeOf? l with
  | some ty =>
    let eqTy := mkFunTy ty (mkFunTy ty boolTy)
    some (.Comb (.Comb (.Const nmEq eqTy) l) r)
  | none => none

/-- Pair lists matching `TyPairs` and `TmPairs` (`(val, key)` order). -/
inductive TyPairs
  | nil
  | cons (val key : HTy) (rest : TyPairs)
  deriving DecidableEq, Repr

inductive TmPairs
  | nil
  | cons (val key : HTerm) (rest : TmPairs)
  deriving DecidableEq, Repr

/-- `hl:typ-rev-assocd` (`HOLLightKernel.module` lines 782–786). -/
def typRevAssocD (key : HTy) : TyPairs → HTy → HTy
  | .nil, d => d
  | .cons val k2 xs, d =>
    match tyEq k2 key with
    | .yes => val
    | .no => typRevAssocD key xs d

/-- `hl:typ-lookup` (`HOLLightKernel.module` lines 1096–1100). -/
def typLookup (key : HTy) : TyPairs → Option HTy
  | .nil => none
  | .cons val k2 xs =>
    match tyEq k2 key with
    | .yes => some val
    | .no => typLookup key xs

/-- `hl:ty-mem` .. `hl:ty-length` (`HOLLightKernel.module` lines 749–772). -/
def tyMem (x : HTy) : Tys → Flag
  | .tynil => .no
  | .tycons y ys =>
    match tyEq x y with
    | .yes => .yes
    | .no => tyMem x ys

def tyInsert (x : HTy) (l : Tys) : Tys :=
  match tyMem x l with
  | .yes => l
  | .no => .tycons x l

def tyUnion : Tys → Tys → Tys
  | .tynil, l2 => l2
  | .tycons h t, l2 => tyInsert h (tyUnion t l2)

def tySubset : Tys → Tys → Flag
  | .tynil, _ => .yes
  | .tycons h t, l2 =>
    match tyMem h l2 with
    | .no => .no
    | .yes => tySubset t l2

def tySortInsert (x : HTy) : Tys → Tys
  | .tynil => .tycons x .tynil
  | .tycons y ys =>
    match cmpType x y with
    | .lt => .tycons x (.tycons y ys)
    | .eq => .tycons x (.tycons y ys)
    | .gt => .tycons y (tySortInsert x ys)

def tySort : Tys → Tys
  | .tynil => .tynil
  | .tycons x xs => tySortInsert x (tySort xs)

def tyLength : Tys → BNat
  | .tynil => .nz
  | .tycons _ xs => natInc (tyLength xs)

/- `hl:tyvars` and `hl:tyvars-list` (`HOLLightKernel.module` lines 775–779). -/
mutual
def tyvars : HTy → Tys
  | .Tyvar n => .tycons (.Tyvar n) .tynil
  | .Tyapp _ args => tyvarsList args

def tyvarsList : Tys → Tys
  | .tynil => .tynil
  | .tycons a rest => tyUnion (tyvars a) (tyvarsList rest)
end

/-- `hl:type-vars-in-term` (`HOLLightKernel.module` lines 854–859). -/
def typeVarsInTerm : HTerm → Tys
  | .Var _ ty => tyvars ty
  | .Const _ ty => tyvars ty
  | .Comb s t => tyUnion (typeVarsInTerm s) (typeVarsInTerm t)
  | .Abs (.Var _ ty) t => tyUnion (tyvars ty) (typeVarsInTerm t)
  | .Abs _ _ => .tynil

/-- One-way type matching (`HOLLightKernel.module` lines 1077–1095). -/
inductive MatchR
  | ok (b : TyPairs)
  | fail
  deriving DecidableEq, Repr

mutual
def tyMatch : HTy → HTy → TyPairs → MatchR
  | .Tyvar v, ty, b =>
    match typLookup (.Tyvar v) b with
    | none => .ok (.cons ty (.Tyvar v) b)
    | some x =>
      match tyEq x ty with
      | .yes => .ok b
      | .no => .fail
  | .Tyapp _ _, .Tyvar _, _ => .fail
  | .Tyapp n pa, .Tyapp m ta, b =>
    match strEq n m with
    | .no => .fail
    | .yes => tyMatchList pa ta b

def tyMatchList : Tys → Tys → TyPairs → MatchR
  | .tynil, .tynil, b => .ok b
  | .tynil, .tycons _ _, _ => .fail
  | .tycons _ _, .tynil, _ => .fail
  | .tycons p ps, .tycons t ts, b =>
    match tyMatch p t b with
    | .fail => .fail
    | .ok b' => tyMatchList ps ts b'
end

/- `hl:type-subst` (`HOLLightKernel.module` lines 787–791). -/
mutual
def typeSubst (i : TyPairs) : HTy → HTy
  | .Tyvar n => typRevAssocD (.Tyvar n) i (.Tyvar n)
  | .Tyapp n args => .Tyapp n (typeSubstList i args)

def typeSubstList (i : TyPairs) : Tys → Tys
  | .tynil => .tynil
  | .tycons a rest => .tycons (typeSubst i a) (typeSubstList i rest)
end

/-- `hl:tmp-rev-assocd` (`HOLLightKernel.module` lines 808–812). -/
def tmpRevAssocD (key : HTerm) : TmPairs → HTerm → HTerm
  | .nil, d => d
  | .cons val k2 xs, d =>
    match tmEq k2 key with
    | .yes => val
    | .no => tmpRevAssocD key xs d

/-- `hl:tm-mem` (`HOLLightKernel.module` lines 794–797). -/
def tmMem (x : HTerm) : Tms → Flag
  | .tmnil => .no
  | .tmcons y ys =>
    match tmEq x y with
    | .yes => .yes
    | .no => tmMem x ys

/-- `hl:tm-insert` (`HOLLightKernel.module` lines 798–800). -/
def tmInsert (x : HTerm) (l : Tms) : Tms :=
  match tmMem x l with
  | .yes => l
  | .no => .tmcons x l

/-- `hl:tm-union` (`HOLLightKernel.module` lines 801–802). -/
def tmUnion : Tms → Tms → Tms
  | .tmnil, l2 => l2
  | .tmcons h t, l2 => tmInsert h (tmUnion t l2)

/-- `hl:tm-subtract` (`HOLLightKernel.module` lines 803–807). -/
def tmSubtract : Tms → Tms → Tms
  | .tmnil, _ => .tmnil
  | .tmcons h t, l2 =>
    let rest := tmSubtract t l2
    match tmMem h l2 with
    | .yes => rest
    | .no => .tmcons h rest

/-- `hl:frees` (`HOLLightKernel.module` lines 824–829). -/
def frees : HTerm → Tms
  | .Var n ty => .tmcons (.Var n ty) .tmnil
  | .Const _ _ => .tmnil
  | .Abs bv bod => tmSubtract (frees bod) (.tmcons bv .tmnil)
  | .Comb s t => tmUnion (frees s) (frees t)

/-- `hl:freesin` (`HOLLightKernel.module` lines 833–838). -/
def freesin (acc : Tms) : HTerm → Flag
  | .Var n ty => tmMem (.Var n ty) acc
  | .Const _ _ => .yes
  | .Abs bv bod => freesin (.tmcons bv acc) bod
  | .Comb s t =>
    match freesin acc s with
    | .no => .no
    | .yes => freesin acc t

/-- `hl:vfree-in` (`HOLLightKernel.module` lines 839–848). -/
def vfreeIn (v : HTerm) : HTerm → Flag
  | .Var n ty => tmEq (.Var n ty) v
  | .Const n ty => tmEq (.Const n ty) v
  | .Abs bv bod =>
    match tmEq v bv with
    | .yes => .no
    | .no => vfreeIn v bod
  | .Comb s t =>
    match vfreeIn v s with
    | .yes => .yes
    | .no => vfreeIn v t

/-- `hl:exists-vfree-in` (`HOLLightKernel.module` lines 849–853). -/
def existsVfreeIn (v : HTerm) : Tms → Flag
  | .tmnil => .no
  | .tmcons h t =>
    match vfreeIn v h with
    | .yes => .yes
    | .no => existsVfreeIn v t

/-- `hl:vsubst-pair-good` and `hl:vsubst-good` (`HOLLightKernel.module` lines 874–882). -/
def vsubstPairGood (t : HTerm) : HTerm → Flag
  | .Var _ y =>
    match typeOf? t with
    | some tt => tyEq tt y
    | none => .no
  | _ => .no

def vsubstGood : TmPairs → Flag
  | .nil => .yes
  | .cons t x rest =>
    match vsubstPairGood t x with
    | .no => .no
    | .yes => vsubstGood rest

/-- `hl:vs-filter` (`HOLLightKernel.module` lines 904–908). -/
def vsFilter : TmPairs → HTerm → TmPairs
  | .nil, _ => .nil
  | .cons t x rest, v =>
    match tmEq x v with
    | .yes => vsFilter rest v
    | .no => .cons t x (vsFilter rest v)

/-- `hl:vs-capture` (`HOLLightKernel.module` lines 910–917). -/
def vsCapture : TmPairs → HTerm → HTerm → Flag
  | .nil, _, _ => .no
  | .cons t x rest, v, s =>
    match vfreeIn v t with
    | .no => vsCapture rest v s
    | .yes =>
      match vfreeIn x s with
      | .yes => .yes
      | .no => vsCapture rest v s

/-- `hl:inst-frees` (`HOLLightKernel.module` lines 958–960). -/
def instFrees (tyin : TyPairs) : Tms → Option Tms
  | .tmnil => some .tmnil
  | .tmcons (.Var n ty) rest =>
    (instFrees tyin rest).map fun r => .tmcons (.Var n (typeSubst tyin ty)) r
  | .tmcons _ _ => none

/-- `hl:variant` (`HOLLightKernel.module` lines 862–866). -/
inductive Variant (avoid : Tms) : HTerm → HTerm → Prop
  | fresh {n : Str} {ty : HTy} :
      existsVfreeIn (.Var n ty) avoid = .no →
      Variant avoid (.Var n ty) (.Var n ty)
  | prime {n : Str} {ty : HTy} {r : HTerm} :
      existsVfreeIn (.Var n ty) avoid = .yes →
      Variant avoid (.Var (strPrime n) ty) r →
      Variant avoid (.Var n ty) r

theorem variant_spec {avoid : Tms} {v r : HTerm} (h : Variant avoid v r) :
    ∃ n n' ty, v = .Var n ty ∧ r = .Var n' ty ∧ existsVfreeIn (.Var n' ty) avoid = .no := by
  induction h with
  | @fresh n ty hno => exact ⟨n, n, ty, rfl, rfl, hno⟩
  | @prime n ty r _ _ ih =>
    obtain ⟨_, n', ty', heq, hr, hno⟩ := ih
    cases heq
    exact ⟨n, n', ty, rfl, hr, hno⟩

/-- `hl:vsubst-rec` (`HOLLightKernel.module` lines 884–902). -/
inductive VsubstRec : TmPairs → HTerm → HTerm → Prop
  | var {il : TmPairs} {n : Str} {ty : HTy} :
      VsubstRec il (.Var n ty) (tmpRevAssocD (.Var n ty) il (.Var n ty))
  | const {il : TmPairs} {n : Str} {ty : HTy} :
      VsubstRec il (.Const n ty) (.Const n ty)
  | comb {il : TmPairs} {s t s1 t1 : HTerm} :
      VsubstRec il s s1 → VsubstRec il t t1 →
      VsubstRec il (.Comb s t) (.Comb s1 t1)
  | absNil {il : TmPairs} {v s : HTerm} :
      vsFilter il v = .nil →
      VsubstRec il (.Abs v s) (.Abs v s)
  | absSame {il : TmPairs} {v s s1 : HTerm} {t0 x0 : HTerm} {rest0 : TmPairs} :
      vsFilter il v = .cons t0 x0 rest0 →
      VsubstRec (.cons t0 x0 rest0) s s1 →
      tmEq s1 s = .yes →
      VsubstRec il (.Abs v s) (.Abs v s)
  | absNoCap {il : TmPairs} {v s s1 : HTerm} {t0 x0 : HTerm} {rest0 : TmPairs} :
      vsFilter il v = .cons t0 x0 rest0 →
      VsubstRec (.cons t0 x0 rest0) s s1 →
      tmEq s1 s = .no →
      vsCapture (.cons t0 x0 rest0) v s = .no →
      VsubstRec il (.Abs v s) (.Abs v s1)
  | absCap {il : TmPairs} {v s s1 v1 s2 : HTerm} {t0 x0 : HTerm} {rest0 : TmPairs} :
      vsFilter il v = .cons t0 x0 rest0 →
      VsubstRec (.cons t0 x0 rest0) s s1 →
      tmEq s1 s = .no →
      vsCapture (.cons t0 x0 rest0) v s = .yes →
      Variant (.tmcons s1 .tmnil) v v1 →
      VsubstRec (.cons v1 v (.cons t0 x0 rest0)) s s2 →
      VsubstRec il (.Abs v s) (.Abs v1 s2)

/-- Result of `hl:inst-rec` (`InstR`). -/
inductive InstR
  | ok (tm : HTerm)
  | clash (tm : HTerm)
  deriving DecidableEq, Repr

/-- `hl:inst-rec` (`HOLLightKernel.module` lines 924–956). -/
inductive InstRec : TmPairs → TyPairs → HTerm → InstR → Prop
  | varOk {env : TmPairs} {tyin : TyPairs} {n : Str} {ty : HTy} :
      tmEq (tmpRevAssocD (.Var n (typeSubst tyin ty)) env (.Var n ty)) (.Var n ty) = .yes →
      InstRec env tyin (.Var n ty) (.ok (.Var n (typeSubst tyin ty)))
  | varClash {env : TmPairs} {tyin : TyPairs} {n : Str} {ty : HTy} :
      tmEq (tmpRevAssocD (.Var n (typeSubst tyin ty)) env (.Var n ty)) (.Var n ty) = .no →
      InstRec env tyin (.Var n ty) (.clash (.Var n (typeSubst tyin ty)))
  | const {env : TmPairs} {tyin : TyPairs} {n : Str} {ty : HTy} :
      InstRec env tyin (.Const n ty) (.ok (.Const n (typeSubst tyin ty)))
  | combClashL {env : TmPairs} {tyin : TyPairs} {f x w : HTerm} :
      InstRec env tyin f (.clash w) →
      InstRec env tyin (.Comb f x) (.clash w)
  | combClashR {env : TmPairs} {tyin : TyPairs} {f x f1 w : HTerm} :
      InstRec env tyin f (.ok f1) →
      InstRec env tyin x (.clash w) →
      InstRec env tyin (.Comb f x) (.clash w)
  | combOk {env : TmPairs} {tyin : TyPairs} {f x f1 x1 : HTerm} :
      InstRec env tyin f (.ok f1) →
      InstRec env tyin x (.ok x1) →
      InstRec env tyin (.Comb f x) (.ok (.Comb f1 x1))
  | absOk {env : TmPairs} {tyin : TyPairs} {n : Str} {ty : HTy} {t t1 : HTerm} :
      InstRec (.cons (.Var n ty) (.Var n (typeSubst tyin ty)) env) tyin t (.ok t1) →
      InstRec env tyin (.Abs (.Var n ty) t) (.ok (.Abs (.Var n (typeSubst tyin ty)) t1))
  | absClashOther {env : TmPairs} {tyin : TyPairs} {n : Str} {ty : HTy} {t w : HTerm} :
      InstRec (.cons (.Var n ty) (.Var n (typeSubst tyin ty)) env) tyin t (.clash w) →
      tmEq w (.Var n (typeSubst tyin ty)) = .no →
      InstRec env tyin (.Abs (.Var n ty) t) (.clash w)
  | absClashRename {env : TmPairs} {tyin : TyPairs} {n n2 : Str} {ty ty2 : HTy}
      {t w t2 : HTerm} {ifr : Tms} {r : InstR} :
      InstRec (.cons (.Var n ty) (.Var n (typeSubst tyin ty)) env) tyin t (.clash w) →
      tmEq w (.Var n (typeSubst tyin ty)) = .yes →
      instFrees tyin (frees t) = some ifr →
      Variant ifr (.Var n (typeSubst tyin ty)) (.Var n2 ty2) →
      VsubstRec (.cons (.Var n2 ty) (.Var n ty) .nil) t t2 →
      InstRec env tyin (.Abs (.Var n2 ty) t2) r →
      InstRec env tyin (.Abs (.Var n ty) t) r

/-- `hl:inst` (`HOLLightKernel.module` lines 920–922). -/
inductive Inst : TyPairs → HTerm → HTerm → Prop
  | nil {tm : HTerm} : Inst .nil tm tm
  | cons {a b : HTy} {rest : TyPairs} {tm r : HTerm} :
      InstRec .nil (.cons a b rest) tm (.ok r) →
      Inst (.cons a b rest) tm r

/-- `hl:term-union` (`HOLLightKernel.module` lines 1020–1026), using `namedOrder []` (`alphaorder`). -/
inductive TermUnion : Tms → Tms → Tms → Prop
  | nilL {l2 : Tms} : TermUnion .tmnil l2 l2
  | nilR {h : HTerm} {t : Tms} : TermUnion (.tmcons h t) .tmnil (.tmcons h t)
  | consEq {h1 h2 : HTerm} {t1 t2 r : Tms} :
      namedOrder [] h1 h2 = some .eq →
      TermUnion t1 t2 r →
      TermUnion (.tmcons h1 t1) (.tmcons h2 t2) (.tmcons h1 r)
  | consLt {h1 h2 : HTerm} {t1 t2 r : Tms} :
      namedOrder [] h1 h2 = some .lt →
      TermUnion t1 (.tmcons h2 t2) r →
      TermUnion (.tmcons h1 t1) (.tmcons h2 t2) (.tmcons h1 r)
  | consGt {h1 h2 : HTerm} {t1 t2 r : Tms} :
      namedOrder [] h1 h2 = some .gt →
      TermUnion (.tmcons h1 t1) t2 r →
      TermUnion (.tmcons h1 t1) (.tmcons h2 t2) (.tmcons h2 r)

/-- `hl:term-remove` (`HOLLightKernel.module` lines 1027–1032). -/
inductive TermRemove : HTerm → Tms → Tms → Prop
  | nil {t : HTerm} : TermRemove t .tmnil .tmnil
  | consGt {t s : HTerm} {ss r : Tms} :
      namedOrder [] t s = some .gt →
      TermRemove t ss r →
      TermRemove t (.tmcons s ss) (.tmcons s r)
  | consEq {t s : HTerm} {ss : Tms} :
      namedOrder [] t s = some .eq →
      TermRemove t (.tmcons s ss) ss
  | consLt {t s : HTerm} {ss : Tms} :
      namedOrder [] t s = some .lt →
      TermRemove t (.tmcons s ss) (.tmcons s ss)

/-- `hl:term-image-inst` (`HOLLightKernel.module` lines 1034–1038, 1044–1045). -/
inductive TermImageInst (tyin : TyPairs) : Tms → Tms → Prop
  | nil : TermImageInst tyin .tmnil .tmnil
  | consSame {h h1 : HTerm} {t t1 : Tms} :
      Inst tyin h h1 →
      TermImageInst tyin t t1 →
      tmsEq (.tmcons h1 t1) (.tmcons h t) = .yes →
      TermImageInst tyin (.tmcons h t) (.tmcons h t)
  | consDiff {h h1 : HTerm} {t t1 r : Tms} :
      Inst tyin h h1 →
      TermImageInst tyin t t1 →
      tmsEq (.tmcons h1 t1) (.tmcons h t) = .no →
      TermUnion (.tmcons h1 .tmnil) t1 r →
      TermImageInst tyin (.tmcons h t) r

/-- `hl:term-image-vsubst` (`HOLLightKernel.module` lines 1039–1045). -/
inductive TermImageVsubst (theta : TmPairs) : Tms → Tms → Prop
  | nil : TermImageVsubst theta .tmnil .tmnil
  | consSame {h h1 : HTerm} {t t1 : Tms} :
      VsubstRec theta h h1 →
      TermImageVsubst theta t t1 →
      tmsEq (.tmcons h1 t1) (.tmcons h t) = .yes →
      TermImageVsubst theta (.tmcons h t) (.tmcons h t)
  | consDiff {h h1 : HTerm} {t t1 r : Tms} :
      VsubstRec theta h h1 →
      TermImageVsubst theta t t1 →
      tmsEq (.tmcons h1 t1) (.tmcons h t) = .no →
      TermUnion (.tmcons h1 .tmnil) t1 r →
      TermImageVsubst theta (.tmcons h t) r

/-! ## Section 3: Injective Symbol Environments and Translation to OpenTheory -/

/-- An injective mapping from `HOLLightKernel.module`'s byte-string names to
`OpenTheory.TypeOp` and `OpenTheory.Const`, sending `"bool"`, `"fun"`, and `"="` to the
primitive OpenTheory symbols. -/
structure SymEnv where
  typeOp : Str → OpenTheory.TypeOp
  constSym : Str → OpenTheory.Const
  bool_eq : typeOp nmBool = .bool
  fun_eq : typeOp nmFun = .function
  eq_eq : constSym nmEq = .equality
  typeOp_inj : Function.Injective typeOp
  constSym_inj : Function.Injective constSym

/-- User-declared names live in the disjoint `["HOL"]` namespace, so no user-declared name
(even `"->"`) can ever collide with `TypeOp.bool`, `TypeOp.function`, or `Const.equality`. -/
def holUserName (s : Str) : OpenTheory.Name :=
  ⟨["HOL"], SourceOctets.encode (decodeStr s)⟩

theorem holUserName_injective : Function.Injective holUserName := by
  intro a b h
  have hcomp : SourceOctets.encode (decodeStr a) = SourceOctets.encode (decodeStr b) :=
    congrArg OpenTheory.Name.component h
  exact decodeStr_injective (SourceOctets.encode_injective hcomp)

theorem holUserName_ne_global (s : Str) (g : String) :
    holUserName s ≠ OpenTheory.Name.global g := by
  intro h
  have hns := congrArg OpenTheory.Name.namespaceComponents h
  simp [holUserName, OpenTheory.Name.global] at hns

/-- Concrete default `SymEnv` sending every non-builtin name to `holUserName s` with
`.undefined` provenance. -/
def SymEnv.base : SymEnv where
  typeOp s :=
    if s = nmBool then .bool
    else if s = nmFun then .function
    else .mk (holUserName s) .undefined
  constSym s :=
    if s = nmEq then .equality
    else .mk (holUserName s) .undefined
  bool_eq := by simp
  fun_eq := by
    have hne : nmFun ≠ nmBool := by decide
    simp [hne]
  eq_eq := by simp
  typeOp_inj a b h := by
    dsimp only at h
    by_cases ha1 : a = nmBool
    · subst ha1; simp only [↓reduceIte] at h
      by_cases hb1 : b = nmBool
      · exact hb1.symm
      · simp only [hb1, ↓reduceIte] at h
        by_cases hb2 : b = nmFun
        · simp [hb2, TypeOp.bool, TypeOp.function, OpenTheory.Name.global] at h
        · simp only [hb2, ↓reduceIte, TypeOp.bool] at h
          have hn : OpenTheory.Name.global "bool" = holUserName b := by injection h
          exact False.elim (holUserName_ne_global b "bool" hn.symm)
    · simp only [ha1, ↓reduceIte] at h
      by_cases ha2 : a = nmFun
      · subst ha2; simp only [↓reduceIte] at h
        by_cases hb1 : b = nmBool
        · simp [hb1, TypeOp.bool, TypeOp.function, OpenTheory.Name.global] at h
        · simp only [hb1, ↓reduceIte] at h
          by_cases hb2 : b = nmFun
          · exact hb2.symm
          · simp only [hb2, ↓reduceIte, TypeOp.function] at h
            have hn : OpenTheory.Name.global "->" = holUserName b := by injection h
            exact False.elim (holUserName_ne_global b "->" hn.symm)
      · simp only [ha2, ↓reduceIte] at h
        by_cases hb1 : b = nmBool
        · simp only [hb1, ↓reduceIte, TypeOp.bool] at h
          have hn : holUserName a = OpenTheory.Name.global "bool" := by injection h
          exact False.elim (holUserName_ne_global a "bool" hn)
        · simp only [hb1, ↓reduceIte] at h
          by_cases hb2 : b = nmFun
          · simp only [hb2, ↓reduceIte, TypeOp.function] at h
            have hn : holUserName a = OpenTheory.Name.global "->" := by injection h
            exact False.elim (holUserName_ne_global a "->" hn)
          · simp only [hb2, ↓reduceIte] at h
            have hn : holUserName a = holUserName b := by injection h
            exact holUserName_injective hn
  constSym_inj a b h := by
    dsimp only at h
    by_cases ha1 : a = nmEq
    · subst ha1; simp only [↓reduceIte] at h
      by_cases hb1 : b = nmEq
      · exact hb1.symm
      · simp only [hb1, ↓reduceIte, Const.equality] at h
        have hn : OpenTheory.Name.global "=" = holUserName b := by injection h
        exact False.elim (holUserName_ne_global b "=" hn.symm)
    · simp only [ha1, ↓reduceIte] at h
      by_cases hb1 : b = nmEq
      · simp only [hb1, ↓reduceIte, Const.equality] at h
        have hn : holUserName a = OpenTheory.Name.global "=" := by injection h
        exact False.elim (holUserName_ne_global a "=" hn)
      · simp only [hb1, ↓reduceIte] at h
        have hn : holUserName a = holUserName b := by injection h
        exact holUserName_injective hn

/-- Term and type variable names map injectively via `SourceOctets.globalName`. -/
def toOTVarName (s : Str) : OpenTheory.Name :=
  SourceOctets.globalName (decodeStr s)

theorem toOTVarName_injective : Function.Injective toOTVarName :=
  fun _ _ h => decodeStr_injective (SourceOctets.globalName_injective h)

/-- Convert `Tys` to `List HTy`. -/
def tysToList : Tys → List HTy
  | .tynil => []
  | .tycons x xs => x :: tysToList xs

/-- Convert `Tms` to `List HTerm`. -/
def tmsToList : Tms → List HTerm
  | .tmnil => []
  | .tmcons x xs => x :: tmsToList xs

/- Translate module types to `OpenTheory.Ty`. -/
mutual
def toOTTy (ρ : SymEnv) : HTy → OpenTheory.Ty
  | .Tyvar n => .var (toOTVarName n)
  | .Tyapp n args => .op (ρ.typeOp n) (toOTTyList ρ args)

def toOTTyList (ρ : SymEnv) : Tys → List OpenTheory.Ty
  | .tynil => []
  | .tycons a rest => toOTTy ρ a :: toOTTyList ρ rest
end

theorem toOTTy_boolTy (ρ : SymEnv) : toOTTy ρ boolTy = OpenTheory.Ty.bool := by
  simp [toOTTy, toOTTyList, boolTy, ρ.bool_eq, OpenTheory.Ty.bool]

theorem toOTTy_mkFunTy (ρ : SymEnv) (d r : HTy) :
    toOTTy ρ (mkFunTy d r) = OpenTheory.Ty.function (toOTTy ρ d) (toOTTy ρ r) := by
  simp [toOTTy, toOTTyList, mkFunTy, ρ.fun_eq, OpenTheory.Ty.function]

mutual
theorem toOTTy_injective (ρ : SymEnv) : ∀ a b : HTy, toOTTy ρ a = toOTTy ρ b → a = b
  | .Tyvar n1, .Tyvar n2, h => by
    simp only [toOTTy, OpenTheory.Ty.var.injEq] at h
    exact congrArg RuleModuleComparisonLaws.Ty.Tyvar (toOTVarName_injective h)
  | .Tyvar _, .Tyapp _ _, h => by simp [toOTTy] at h
  | .Tyapp _ _, .Tyvar _, h => by simp [toOTTy] at h
  | .Tyapp n1 a1, .Tyapp n2 a2, h => by
    simp only [toOTTy, OpenTheory.Ty.op.injEq] at h
    exact congrArg₂ RuleModuleComparisonLaws.Ty.Tyapp (ρ.typeOp_inj h.1) (toOTTyList_injective ρ a1 a2 h.2)

theorem toOTTyList_injective (ρ : SymEnv) : ∀ a b : Tys, toOTTyList ρ a = toOTTyList ρ b → a = b
  | .tynil, .tynil, _ => rfl
  | .tynil, .tycons _ _, h => by simp [toOTTyList] at h
  | .tycons _ _, .tynil, h => by simp [toOTTyList] at h
  | .tycons x xs, .tycons y ys, h => by
    simp only [toOTTyList, List.cons.injEq] at h
    exact congrArg₂ Tys.tycons (toOTTy_injective ρ x y h.1) (toOTTyList_injective ρ xs ys h.2)
end

/-- Every abstraction binder in `t` is a `Var`. -/
def ValidBinders : HTerm → Prop
  | .Var _ _ => True
  | .Const _ _ => True
  | .Comb f x => ValidBinders f ∧ ValidBinders x
  | .Abs (.Var _ _) b => ValidBinders b
  | .Abs _ _ => False

theorem prepare_isSome_of_validBinders (env : List Key) {t : HTerm} (hv : ValidBinders t) :
    ∃ sc, prepare env t = some sc := by
  induction t generalizing env with
  | Var n a => exact ⟨_, rfl⟩
  | Const n a => exact ⟨_, rfl⟩
  | Comb f x ihf ihx =>
    obtain ⟨sf, hf⟩ := ihf env hv.1
    obtain ⟨sx, hx⟩ := ihx env hv.2
    exact ⟨.app sf sx, by simp [prepare, hf, hx]⟩
  | Abs v b _ ihb =>
    cases v with
    | Var n a =>
      obtain ⟨sb, hb⟩ := ihb ((n, a) :: env) hv
      exact ⟨.abs a sb, by simp [prepare, hb]⟩
    | Const _ _ | Comb _ _ | Abs _ _ => exact False.elim hv

theorem validBinders_of_prepare_some {env : List Key} {t : HTerm} {sc : Scoped}
    (hp : prepare env t = some sc) : ValidBinders t := by
  induction t generalizing env sc with
  | Var _ _ | Const _ _ => trivial
  | Comb f x ihf ihx =>
    simp only [prepare, bind, Option.bind, pure] at hp
    cases hpf : prepare env f with
    | none => simp [hpf] at hp
    | some sf =>
      rw [hpf] at hp
      cases hpx : prepare env x with
      | none => simp [hpx] at hp
      | some sx => exact ⟨ihf hpf, ihx hpx⟩
  | Abs v b _ ihb =>
    cases v with
    | Var n a =>
      simp only [prepare, bind, Option.bind, pure] at hp
      cases hpb : prepare ((n, a) :: env) b with
      | none => simp [hpb] at hp
      | some sb => exact ihb hpb
    | Const _ _ | Comb _ _ | Abs _ _ => simp [prepare] at hp

/-- Translate a module `Term` to `OpenTheory.SourceTerm` (succeeds iff `ValidBinders`). -/
def toOTSource? (ρ : SymEnv) : HTerm → Option OpenTheory.SourceTerm
  | .Var n ty => some (.var (toOTVarName n) (toOTTy ρ ty))
  | .Const n ty => some (.const (ρ.constSym n) (toOTTy ρ ty))
  | .Comb f x => do
    let sf ← toOTSource? ρ f
    let sx ← toOTSource? ρ x
    pure (.app sf sx)
  | .Abs (.Var n ty) b => do
    let sb ← toOTSource? ρ b
    pure (.abs (toOTVarName n) (toOTTy ρ ty) sb)
  | .Abs _ _ => none

theorem toOTSource?_isSome_iff (ρ : SymEnv) (t : HTerm) :
    (∃ s, toOTSource? ρ t = some s) ↔ ValidBinders t := by
  induction t with
  | Var _ _ | Const _ _ => simp [toOTSource?, ValidBinders]
  | Comb f x ihf ihx =>
    constructor
    · rintro ⟨s, hs⟩
      simp only [toOTSource?, bind, Option.bind] at hs
      cases hf : toOTSource? ρ f with
      | none => simp [hf] at hs
      | some sf =>
        rw [hf] at hs
        cases hx : toOTSource? ρ x with
        | none => simp [hx] at hs
        | some sx => exact ⟨ihf.mp ⟨sf, hf⟩, ihx.mp ⟨sx, hx⟩⟩
    · rintro ⟨hvf, hvx⟩
      obtain ⟨sf, hf⟩ := ihf.mpr hvf
      obtain ⟨sx, hx⟩ := ihx.mpr hvx
      exact ⟨.app sf sx, by simp [toOTSource?, hf, hx]⟩
  | Abs v b _ ihb =>
    cases v with
    | Var n ty =>
      constructor
      · rintro ⟨s, hs⟩
        simp only [toOTSource?, bind, Option.bind] at hs
        cases hb : toOTSource? ρ b with
        | none => simp [hb] at hs
        | some sb => exact ihb.mp ⟨sb, hb⟩
      · intro hvb
        obtain ⟨sb, hb⟩ := ihb.mpr hvb
        exact ⟨.abs (toOTVarName n) (toOTTy ρ ty) sb, by simp [toOTSource?, hb]⟩
    | Const _ _ | Comb _ _ | Abs _ _ =>
      simp [toOTSource?, ValidBinders]

/-- Translate a binder key `(n, ty)` to `OpenTheory.SourceVar`. -/
def toOTKey (ρ : SymEnv) (k : Key) : SourceVar :=
  ⟨toOTVarName k.1, toOTTy ρ k.2⟩

theorem toOTKey_injective (ρ : SymEnv) : Function.Injective (toOTKey ρ) := by
  intro ⟨n1, t1⟩ ⟨n2, t2⟩ h
  simp only [toOTKey, OpenTheory.Var.mk.injEq] at h
  exact Prod.ext (toOTVarName_injective h.1) (toOTTy_injective ρ t1 t2 h.2)

/-- Translate a `Scoped` key directly into `DBTerm`. -/
def scopedToDB (ρ : SymEnv) : Scoped → DBTerm
  | .const n ty => .const (ρ.constSym n) (toOTTy ρ ty)
  | .var (.bound i) => .bound i
  | .var (.free k) => .free (toOTKey ρ k)
  | .app f x => .app (scopedToDB ρ f) (scopedToDB ρ x)
  | .abs d b => .abs (toOTTy ρ d) (scopedToDB ρ b)

theorem scopedToDB_injective (ρ : SymEnv) : Function.Injective (scopedToDB ρ) := by
  intro a b h
  induction a generalizing b with
  | const n1 t1 =>
    cases b with
    | const n2 t2 =>
      simp only [scopedToDB, DBTerm.const.injEq] at h
      exact congrArg₂ Scoped.const (ρ.constSym_inj h.1) (toOTTy_injective ρ t1 t2 h.2)
    | var pos => cases pos <;> simp [scopedToDB] at h
    | app _ _ | abs _ _ => simp [scopedToDB] at h
  | var p1 =>
    cases p1 with
    | bound i =>
      cases b with
      | var p2 =>
        cases p2 with
        | bound j => simp only [scopedToDB, DBTerm.bound.injEq] at h; rw [h]
        | free _ => simp [scopedToDB] at h
      | const _ _ | app _ _ | abs _ _ => simp [scopedToDB] at h
    | free k1 =>
      cases b with
      | var p2 =>
        cases p2 with
        | bound _ => simp [scopedToDB] at h
        | free k2 =>
          simp only [scopedToDB, DBTerm.free.injEq] at h
          rw [toOTKey_injective ρ h]
      | const _ _ | app _ _ | abs _ _ => simp [scopedToDB] at h
  | app f1 x1 ihf ihx =>
    cases b with
    | app f2 x2 =>
      simp only [scopedToDB, DBTerm.app.injEq] at h
      exact congrArg₂ Scoped.app (ihf h.1) (ihx h.2)
    | var pos => cases pos <;> simp [scopedToDB] at h
    | const _ _ | abs _ _ => simp [scopedToDB] at h
  | abs d1 s1 ihs =>
    cases b with
    | abs d2 s2 =>
      simp only [scopedToDB, DBTerm.abs.injEq] at h
      exact congrArg₂ Scoped.abs (toOTTy_injective ρ d1 d2 h.1) (ihs h.2)
    | var pos => cases pos <;> simp [scopedToDB] at h
    | const _ _ | app _ _ => simp [scopedToDB] at h

private theorem locate_eq_boundIndex (ρ : SymEnv) (k : Key) (env : List Key) :
    match locate k env with
    | .bound i => boundIndex (toOTKey ρ k) (env.map (toOTKey ρ)) = some i
    | .free k' => k' = k ∧ boundIndex (toOTKey ρ k) (env.map (toOTKey ρ)) = none := by
  induction env with
  | nil => simp [locate, boundIndex]
  | cons hd tl ih =>
    simp only [locate, List.map_cons, boundIndex]
    by_cases h : k = hd
    · subst h
      simp [sourceVarSame_eq_true_iff]
    · have hne : toOTKey ρ k ≠ toOTKey ρ hd := fun heq => h (toOTKey_injective ρ heq)
      have hsame : sourceVarSame (toOTKey ρ k) (toOTKey ρ hd) = false := by
        cases hs : sourceVarSame (toOTKey ρ k) (toOTKey ρ hd)
        · rfl
        · exact absurd ((sourceVarSame_eq_true_iff _ _).mp hs) hne
      simp only [h, ↓reduceIte, hsame]
      cases hloc : locate k tl with
      | bound i =>
        rw [hloc] at ih
        have hstep : locate k (hd :: tl) = .bound (i + 1) := by
          simp only [locate, h, ↓reduceIte, hloc]; rfl
        show (match Position.bound (i + 1) with
          | .bound j => (boundIndex (toOTKey ρ k) (List.map (toOTKey ρ) tl)).map (· + 1) = some j
          | .free k' => k' = k ∧ (boundIndex (toOTKey ρ k) (List.map (toOTKey ρ) tl)).map (· + 1) = none)
        simp [ih]
      | free k' =>
        rw [hloc] at ih
        show (match Position.free k' with
          | .bound j => (boundIndex (toOTKey ρ k) (List.map (toOTKey ρ) tl)).map (· + 1) = some j
          | .free k'' => k'' = k ∧ (boundIndex (toOTKey ρ k) (List.map (toOTKey ρ) tl)).map (· + 1) = none)
        simp [ih.1, ih.2]

/-- Core correspondence between `RuleModuleAlphaOrder.prepare` and `SourceTerm.toDB`! -/
theorem prepare_scopedToDB (ρ : SymEnv) (env : List Key) {t : HTerm} {sc : Scoped} {src : SourceTerm}
    (hp : prepare env t = some sc) (hs : toOTSource? ρ t = some src) :
    scopedToDB ρ sc = src.toDB (env.map (toOTKey ρ)) := by
  induction t generalizing env sc src with
  | Const n ty =>
    simp only [prepare, Option.some.injEq] at hp; subst hp
    simp only [toOTSource?, Option.some.injEq] at hs; subst hs
    simp [scopedToDB, SourceTerm.toDB]
  | Var n ty =>
    simp only [prepare, Option.some.injEq] at hp; subst hp
    simp only [toOTSource?, Option.some.injEq] at hs; subst hs
    have hloc := locate_eq_boundIndex ρ (n, ty) env
    cases h : locate (n, ty) env with
    | bound i =>
      rw [h] at hloc
      simp only [scopedToDB, SourceTerm.toDB]
      rw [show (⟨toOTVarName n, toOTTy ρ ty⟩ : SourceVar) = toOTKey ρ (n, ty) from rfl, hloc]
    | free k' =>
      rw [h] at hloc
      obtain ⟨rfl, hnone⟩ := hloc
      simp only [scopedToDB, SourceTerm.toDB]
      rw [show (⟨toOTVarName n, toOTTy ρ ty⟩ : SourceVar) = toOTKey ρ (n, ty) from rfl, hnone]
  | Comb f x ihf ihx =>
    simp only [prepare, bind, Option.bind, pure] at hp
    cases hpf : prepare env f with
    | none => simp [hpf] at hp
    | some sf =>
      rw [hpf] at hp
      cases hpx : prepare env x with
      | none => simp [hpx] at hp
      | some sx =>
        simp only [hpx, Option.some.injEq] at hp; subst hp
        simp only [toOTSource?, bind, Option.bind] at hs
        cases hsf : toOTSource? ρ f with
        | none => simp [hsf] at hs
        | some srcf =>
          rw [hsf] at hs
          cases hsx : toOTSource? ρ x with
          | none => simp [hsx] at hs
          | some srcx =>
            simp only [hsx, pure, Option.some.injEq] at hs; subst hs
            simp [scopedToDB, SourceTerm.toDB, ihf env hpf hsf, ihx env hpx hsx]
  | Abs v b _ ihb =>
    cases v with
    | Var n ty =>
      simp only [prepare, bind, Option.bind, pure] at hp
      cases hpb : prepare ((n, ty) :: env) b with
      | none => simp [hpb] at hp
      | some sb =>
        simp only [hpb, Option.some.injEq] at hp; subst hp
        simp only [toOTSource?, bind, Option.bind] at hs
        cases hsb : toOTSource? ρ b with
        | none => simp [hsb] at hs
        | some srcb =>
          simp only [hsb, pure, Option.some.injEq] at hs; subst hs
          simp [scopedToDB, SourceTerm.toDB, toOTKey, ihb ((n, ty) :: env) hpb hsb]
    | Const _ _ | Comb _ _ | Abs _ _ => simp [prepare] at hp

/-- **Alpha-order equality coincides with OpenTheory de Bruijn equality (`SourceTerm.toDB []`).** -/
theorem alphaorder_eq_iff_toDB (ρ : SymEnv) {a b : HTerm} {sa sb : SourceTerm}
    (ha : toOTSource? ρ a = some sa) (hb : toOTSource? ρ b = some sb) :
    namedOrder [] a b = some .eq ↔ sa.toDB [] = sb.toDB [] := by
  have hva := (toOTSource?_isSome_iff ρ a).mp ⟨sa, ha⟩
  have hvb := (toOTSource?_isSome_iff ρ b).mp ⟨sb, hb⟩
  obtain ⟨sca, hpa⟩ := prepare_isSome_of_validBinders [] hva
  obtain ⟨scb, hpb⟩ := prepare_isSome_of_validBinders [] hvb
  have hord := prepared_order [] a b hpa hpb
  have hda := prepare_scopedToDB ρ [] hpa ha
  have hdb := prepare_scopedToDB ρ [] hpb hb
  rw [hord, Option.some.injEq, order_eq_iff]
  constructor
  · intro heq; subst heq; exact hda.symm.trans hdb
  · intro hdb_eq
    exact scopedToDB_injective ρ (hda.trans (hdb_eq.trans hdb.symm))

/-! ## Section 4: Well-Typed Module Terms (`WTerm`) and Canonicalization -/

/-- Well-typed module term with respect to `SymEnv` `ρ`: its translated `SourceTerm` passes
`OpenTheory.SourceTerm.check` and matches `typeOf?`. -/
structure WTerm (ρ : SymEnv) (t : HTerm) where
  src : SourceTerm
  canon : CanonicalTerm
  htype : HTy
  toSrc : toOTSource? ρ t = some src
  checked : src.check = some canon
  typeOf_eq : typeOf? t = some htype
  ty_eq : canon.ty = toOTTy ρ htype

theorem WTerm.validBinders {ρ : SymEnv} {t : HTerm} (w : WTerm ρ t) : ValidBinders t :=
  (toOTSource?_isSome_iff ρ t).mp ⟨w.src, w.toSrc⟩

theorem WTerm.src_unique {ρ : SymEnv} {t : HTerm} (w1 w2 : WTerm ρ t) : w1.src = w2.src :=
  Option.some.inj (w1.toSrc.symm.trans w2.toSrc)

theorem WTerm.canon_unique {ρ : SymEnv} {t : HTerm} (w1 w2 : WTerm ρ t) : w1.canon = w2.canon := by
  have h1 := w1.checked
  rw [w1.src_unique w2] at h1
  exact Option.some.inj (h1.symm.trans w2.checked)

theorem WTerm.htype_unique {ρ : SymEnv} {t : HTerm} (w1 w2 : WTerm ρ t) : w1.htype = w2.htype :=
  Option.some.inj (w1.typeOf_eq.symm.trans w2.typeOf_eq)

theorem WTerm.toDB_eq {ρ : SymEnv} {t : HTerm} (w : WTerm ρ t) : w.src.toDB [] = w.canon.term :=
  (SourceTerm.check_eq_some_iff w.src w.canon).mp w.checked

/-- `SourceTerm.toDB (binders ++ [v]) t = DBTerm.closeFreeAt v binders.length (t.toDB binders)`. -/
theorem sourceTerm_toDB_append_singleton (t : SourceTerm) (binders : List SourceVar) (v : SourceVar) :
    t.toDB (binders ++ [v]) = DBTerm.closeFreeAt v binders.length (t.toDB binders) := by
  cases t with
  | const c ty => simp [SourceTerm.toDB, DBTerm.closeFreeAt]
  | var n ty =>
    simp only [SourceTerm.toDB]
    have hbi : ∀ (bs : List SourceVar) (w : SourceVar),
        boundIndex w (bs ++ [v]) =
          match boundIndex w bs with
          | some i => some i
          | none => if sourceVarSame w v then some bs.length else none := by
      intro bs w
      induction bs with
      | nil => simp [boundIndex]
      | cons b rest ih =>
        simp only [List.cons_append, boundIndex, List.length_cons]
        by_cases hs : sourceVarSame w b = true
        · simp [hs]
        · simp only [hs, Bool.false_eq_true, ↓reduceIte, ih]
          cases boundIndex w rest with
          | some i => simp
          | none =>
            by_cases hv : sourceVarSame w v = true <;> simp [hv]
    rw [hbi]
    cases hb : boundIndex ⟨n, ty⟩ binders with
    | some i =>
      simp [DBTerm.closeFreeAt]
    | none =>
      by_cases hv : sourceVarSame ⟨n, ty⟩ v = true
      · have heq := (sourceVarSame_eq_true_iff _ _).mp hv
        subst heq
        simp [hv, DBTerm.closeFreeAt_exact]
      · have hne : (⟨n, ty⟩ : SourceVar) ≠ v := fun heq =>
          hv ((sourceVarSame_eq_true_iff _ _).mpr heq)
        simp [hv, DBTerm.closeFreeAt_other v ⟨n, ty⟩ binders.length hne.symm]
  | app f x =>
    simp only [SourceTerm.toDB, DBTerm.closeFreeAt,
      sourceTerm_toDB_append_singleton f binders v,
      sourceTerm_toDB_append_singleton x binders v]
  | abs n ty b =>
    simp only [SourceTerm.toDB, DBTerm.closeFreeAt]
    have hcons : (⟨n, ty⟩ :: binders) ++ [v] = ⟨n, ty⟩ :: (binders ++ [v]) := rfl
    rw [← hcons, sourceTerm_toDB_append_singleton b (⟨n, ty⟩ :: binders) v]
    rfl
termination_by sizeOf t

theorem sourceTerm_toDB_singleton (t : SourceTerm) (v : SourceVar) :
    t.toDB [v] = DBTerm.closeFreeAt v 0 (t.toDB []) :=
  sourceTerm_toDB_append_singleton t [] v

/-- Every well-typed `Var`, `Const`, `Comb`, `Abs`, and `safeMkEq` builds a `WTerm`. -/
def WTerm.mkVar (ρ : SymEnv) (n : Str) (ty : HTy) : WTerm ρ (.Var n ty) where
  src := .var (toOTVarName n) (toOTTy ρ ty)
  canon := ⟨.free ⟨toOTVarName n, toOTTy ρ ty⟩, toOTTy ρ ty, by simp [DBTerm.inferType]⟩
  htype := ty
  toSrc := rfl
  checked := by
    rw [SourceTerm.check_eq_some_iff]
    simp [SourceTerm.toDB, boundIndex]
  typeOf_eq := rfl
  ty_eq := rfl

def WTerm.mkConst (ρ : SymEnv) (n : Str) (ty : HTy) : WTerm ρ (.Const n ty) where
  src := .const (ρ.constSym n) (toOTTy ρ ty)
  canon := ⟨.const (ρ.constSym n) (toOTTy ρ ty), toOTTy ρ ty, by simp [DBTerm.inferType]⟩
  htype := ty
  toSrc := rfl
  checked := by
    rw [SourceTerm.check_eq_some_iff]
    simp [SourceTerm.toDB]
  typeOf_eq := rfl
  ty_eq := rfl

def WTerm.mkComb {ρ : SymEnv} {f x : HTerm} (wf : WTerm ρ f) (wx : WTerm ρ x)
    {d r : HTy} (hfun : destFunTy wf.htype = .funParts d r) (hdom : tyEq d wx.htype = .yes) :
    WTerm ρ (.Comb f x) :=
  let hd : d = wx.htype := (tyEq_eq_yes_iff d wx.htype).mp hdom
  let hfty : wf.htype = mkFunTy d r := destFunTy_eq_funParts_iff.mp hfun
  let hcanon_fun : wf.canon.ty = .function wx.canon.ty (toOTTy ρ r) := by
    rw [wf.ty_eq, hfty, toOTTy_mkFunTy, hd, wx.ty_eq]
  let c : CanonicalTerm :=
    ⟨.app wf.canon.term wx.canon.term, toOTTy ρ r, by
      simp [DBTerm.inferType, wf.canon.checked, wx.canon.checked, hcanon_fun,
        OpenTheory.Ty.destFunction?_function, OpenTheory.Ty.same_eq_true_iff]⟩
  { src := .app wf.src wx.src
    canon := c
    htype := r
    toSrc := by simp [toOTSource?, wf.toSrc, wx.toSrc]
    checked := by
      rw [SourceTerm.check_eq_some_iff]
      simp [c, SourceTerm.toDB, wf.toDB_eq, wx.toDB_eq]
    typeOf_eq := by simp [typeOf?, wf.typeOf_eq, hfun]
    ty_eq := rfl }

def WTerm.mkAbs {ρ : SymEnv} (n : Str) (ty : HTy) {b : HTerm} (wb : WTerm ρ b) :
    WTerm ρ (.Abs (.Var n ty) b) :=
  let v : SourceVar := ⟨toOTVarName n, toOTTy ρ ty⟩
  let c : CanonicalTerm := wb.canon.abstractFree v
  { src := .abs (toOTVarName n) (toOTTy ρ ty) wb.src
    canon := c
    htype := mkFunTy ty wb.htype
    toSrc := by simp [toOTSource?, wb.toSrc]
    checked := by
      rw [SourceTerm.check_eq_some_iff]
      simp only [c, CanonicalTerm.abstractFree, SourceTerm.toDB, sourceTerm_toDB_singleton,
        wb.toDB_eq, v]
    typeOf_eq := by simp [typeOf?, wb.typeOf_eq]
    ty_eq := by simp [c, CanonicalTerm.abstractFree, v, wb.ty_eq, toOTTy_mkFunTy] }

def WTerm.mkSafeEq {ρ : SymEnv} {l r : HTerm} (wl : WTerm ρ l) (wr : WTerm ρ r)
    (hty : wl.htype = wr.htype) :
    WTerm ρ (.Comb (.Comb (.Const nmEq (mkFunTy wl.htype (mkFunTy wl.htype boolTy))) l) r) :=
  let eqTy := mkFunTy wl.htype (mkFunTy wl.htype boolTy)
  let weq : WTerm ρ (.Const nmEq eqTy) := WTerm.mkConst ρ nmEq eqTy
  let w1 : WTerm ρ (.Comb (.Const nmEq eqTy) l) :=
    WTerm.mkComb weq wl
      (destFunTy_eq_funParts_iff.mpr (show weq.htype = mkFunTy wl.htype (mkFunTy wl.htype boolTy) from rfl))
      (tyEq_refl _)
  WTerm.mkComb w1 wr
    (destFunTy_eq_funParts_iff.mpr (show w1.htype = mkFunTy wl.htype boolTy from rfl))
    ((tyEq_eq_yes_iff _ _).mpr hty)

theorem destFunction?_toOTTy {ρ : SymEnv} {hty : HTy} {dom cod : OpenTheory.Ty}
    (h : (toOTTy ρ hty).destFunction? = some (dom, cod)) :
    ∃ d r : HTy, hty = mkFunTy d r ∧ toOTTy ρ d = dom ∧ toOTTy ρ r = cod := by
  cases hty with
  | Tyvar _ => simp [toOTTy, OpenTheory.Ty.destFunction?] at h
  | Tyapp n args =>
    cases args with
    | tynil => simp [toOTTy, toOTTyList, OpenTheory.Ty.destFunction?] at h
    | tycons d rest =>
      cases rest with
      | tynil => simp [toOTTy, toOTTyList, OpenTheory.Ty.destFunction?] at h
      | tycons r rest2 =>
        cases rest2 with
        | tynil =>
          simp only [toOTTy, toOTTyList, OpenTheory.Ty.destFunction?] at h
          split at h
          · rename_i hsame
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            have hop : ρ.typeOp n = TypeOp.function := (TypeOp.same_eq_true_iff _ _).mp hsame
            have hn : n = nmFun := ρ.typeOp_inj (hop.trans ρ.fun_eq.symm)
            subst hn
            exact ⟨d, r, rfl, h.1, h.2⟩
          · cases h
        | tycons _ _ => simp [toOTTy, toOTTyList, OpenTheory.Ty.destFunction?] at h

/-- Core typing agreement: if a translated `SourceTerm` passes `DBTerm.inferType` under a
binder context coming from `bs : List Key`, then `typeOf? t` succeeds and translates to the
exact same `OpenTheory.Ty`. -/
theorem inferType_eq_toOTTy_typeOf (ρ : SymEnv) :
    ∀ (t : HTerm) (bs : List Key) (src : SourceTerm) (τ : OpenTheory.Ty),
      toOTSource? ρ t = some src →
      (src.toDB (bs.map (toOTKey ρ))).inferType (bs.map fun k => toOTTy ρ k.2) = some τ →
      ∃ hty, typeOf? t = some hty ∧ toOTTy ρ hty = τ
  | .Var n ty, bs, src, τ, hsrc, hinf => by
    simp only [toOTSource?, Option.some.injEq] at hsrc; subst hsrc
    simp only [SourceTerm.toDB] at hinf
    have hloc := locate_eq_boundIndex ρ (n, ty) bs
    cases hl : locate (n, ty) bs with
    | bound i =>
      rw [hl] at hloc
      rw [show (⟨toOTVarName n, toOTTy ρ ty⟩ : SourceVar) = toOTKey ρ (n, ty) from rfl, hloc] at hinf
      simp only [DBTerm.inferType] at hinf
      -- Find bs[i]? = some (n, ty) via locate
      have hget : ∀ (env : List Key) (k : Key) (j : Nat),
          locate k env = .bound j → env[j]? = some k := by
        intro env k
        induction env with
        | nil => intro j hj; cases hj
        | cons hd tl ih =>
          intro j hj
          simp only [locate] at hj
          by_cases heq : k = hd
          · subst heq; simp only [↓reduceIte, Position.bound.injEq] at hj; subst hj; rfl
          · simp only [heq, ↓reduceIte] at hj
            cases hsub : locate k tl with
            | free _ => rw [hsub] at hj; cases hj
            | bound j' =>
              rw [hsub] at hj
              have hjj : j' + 1 = j := by cases hj; rfl
              subst hjj
              simpa using ih j' hsub
      have hbsi := hget bs (n, ty) i hl
      rw [List.getElem?_map, hbsi] at hinf
      simp only [Option.map_some, Option.some.injEq] at hinf
      exact ⟨ty, rfl, hinf⟩
    | free k' =>
      rw [hl] at hloc
      obtain ⟨rfl, hnone⟩ := hloc
      rw [show (⟨toOTVarName n, toOTTy ρ ty⟩ : SourceVar) = toOTKey ρ (n, ty) from rfl, hnone] at hinf
      simp only [DBTerm.inferType, Option.some.injEq] at hinf
      exact ⟨ty, rfl, hinf⟩
  | .Const n ty, _, src, τ, hsrc, hinf => by
    simp only [toOTSource?, Option.some.injEq] at hsrc; subst hsrc
    simp only [SourceTerm.toDB, DBTerm.inferType, Option.some.injEq] at hinf
    exact ⟨ty, rfl, hinf⟩
  | .Comb f x, bs, src, τ, hsrc, hinf => by
    simp only [toOTSource?, bind, Option.bind] at hsrc
    cases hsf : toOTSource? ρ f with
    | none => simp [hsf] at hsrc
    | some sf =>
      rw [hsf] at hsrc
      cases hsx : toOTSource? ρ x with
      | none => simp [hsx] at hsrc
      | some sx =>
        simp only [hsx, pure, Option.some.injEq] at hsrc; subst hsrc
        simp only [SourceTerm.toDB, DBTerm.inferType, bind, Option.bind] at hinf
        cases hif : (sf.toDB (bs.map (toOTKey ρ))).inferType (bs.map fun k => toOTTy ρ k.2) with
        | none => simp [hif] at hinf
        | some fty =>
          rw [hif] at hinf
          cases hix : (sx.toDB (bs.map (toOTKey ρ))).inferType (bs.map fun k => toOTTy ρ k.2) with
          | none => simp [hix] at hinf
          | some xty =>
            rw [hix] at hinf
            simp only [] at hinf
            cases hdf : fty.destFunction? with
            | none => simp [hdf] at hinf
            | some dr =>
              rcases dr with ⟨dom, cod⟩
              rw [hdf] at hinf
              by_cases hsame : OpenTheory.Ty.same dom xty = true
              · simp only [hsame, ↓reduceIte, Option.some.injEq] at hinf; subst hinf
                obtain ⟨hfty, htf, hfty_eq⟩ := inferType_eq_toOTTy_typeOf ρ f bs sf fty hsf hif
                rw [← hfty_eq] at hdf
                obtain ⟨d, r, rfl, _, hr_eq⟩ := destFunction?_toOTTy hdf
                have hfd : destFunTy (mkFunTy d r) = .funParts d r := destFunTy_eq_funParts_iff.mpr rfl
                exact ⟨r, by simp [typeOf?, htf, hfd], hr_eq⟩
              · simp [hsame] at hinf
  | .Abs v b, bs, src, τ, hsrc, hinf => by
    cases v with
    | Const _ _ | Comb _ _ | Abs _ _ => simp [toOTSource?] at hsrc
    | Var n ty =>
      simp only [toOTSource?, bind, Option.bind] at hsrc
      cases hsb : toOTSource? ρ b with
      | none => simp [hsb] at hsrc
      | some sb =>
        simp only [hsb, pure, Option.some.injEq] at hsrc; subst hsrc
        simp only [SourceTerm.toDB, DBTerm.inferType, bind, Option.bind] at hinf
        have hmap_k : (⟨toOTVarName n, toOTTy ρ ty⟩ :: bs.map (toOTKey ρ)) =
            ((n, ty) :: bs).map (toOTKey ρ) := rfl
        have hmap_t : (toOTTy ρ ty :: bs.map (fun k => toOTTy ρ k.2)) =
            ((n, ty) :: bs).map (fun k => toOTTy ρ k.2) := rfl
        rw [hmap_k, hmap_t] at hinf
        cases hib : (sb.toDB (((n, ty) :: bs).map (toOTKey ρ))).inferType
            (((n, ty) :: bs).map fun k => toOTTy ρ k.2) with
        | none => rw [hib] at hinf; cases hinf
        | some cod =>
          rw [hib] at hinf
          simp only [pure, Option.some.injEq] at hinf; subst hinf
          obtain ⟨hbty, htb, hb_eq⟩ :=
            inferType_eq_toOTTy_typeOf ρ b ((n, ty) :: bs) sb cod hsb hib
          exact ⟨mkFunTy ty hbty, by simp [typeOf?, htb], by simp [toOTTy_mkFunTy, hb_eq]⟩

/-- Construct `WTerm` directly from `toOTSource?` and `SourceTerm.check`. -/
def WTerm.of_check {ρ : SymEnv} {t : HTerm} {src : SourceTerm} {c : CanonicalTerm}
    (hto : toOTSource? ρ t = some src) (hchk : src.check = some c) : WTerm ρ t :=
  have hdb : src.toDB [] = c.term := (SourceTerm.check_eq_some_iff src c).mp hchk
  have hinf : (src.toDB ([].map (toOTKey ρ))).inferType ([].map fun k : Key => toOTTy ρ k.2) = some c.ty := by
    simpa [hdb] using c.checked
  have hex : ∃ hty, typeOf? t = some hty ∧ toOTTy ρ hty = c.ty :=
    inferType_eq_toOTTy_typeOf ρ t [] src c.ty hto hinf
  { src := src
    canon := c
    htype := (typeOf? t).get (by rcases hex with ⟨hty, h, _⟩; simp [h])
    toSrc := hto
    checked := hchk
    typeOf_eq := by rcases hex with ⟨hty, h, _⟩; simp [h]
    ty_eq := by rcases hex with ⟨hty, h, heq⟩; simp [h, heq] }

/-- Construct `CheckedSourceTerm` from `WTerm`. -/
def WTerm.checkedSource {ρ : SymEnv} {t : HTerm} (w : WTerm ρ t) : CheckedSourceTerm :=
  ⟨w.src, w.canon.ty, (DBTerm.inferType_toDB [] w.src).symm.trans (by rw [w.toDB_eq]; exact w.canon.checked)⟩

theorem WTerm.checkedSource_canonical {ρ : SymEnv} {t : HTerm} (w : WTerm ρ t) :
    w.checkedSource.canonical = w.canon := by
  apply CanonicalTerm.ext_term
  exact w.toDB_eq

/-- Deconstruct a well-typed application `Comb f x`. -/
theorem WTerm.destComb {ρ : SymEnv} {f x : HTerm} (w : WTerm ρ (.Comb f x)) :
    ∃ (wf : WTerm ρ f) (wx : WTerm ρ x) (d r : HTy),
      destFunTy wf.htype = .funParts d r ∧
      d = wx.htype ∧ r = w.htype ∧
      CanonicalTerm.ApplicationSemantics wf.canon wx.canon w.canon := by
  have hto := w.toSrc
  simp only [toOTSource?, bind, Option.bind] at hto
  cases hsf : toOTSource? ρ f with
  | none => simp [hsf] at hto
  | some sf =>
    rw [hsf] at hto
    cases hsx : toOTSource? ρ x with
    | none => simp [hsx] at hto
    | some sx =>
      simp only [hsx, pure, Option.some.injEq] at hto
      have hdb := w.toDB_eq
      rw [← hto] at hdb
      have hinf := w.canon.checked
      rw [← hdb] at hinf
      simp only [SourceTerm.toDB, DBTerm.inferType, bind, Option.bind] at hinf
      cases hif : (sf.toDB []).inferType [] with
      | none => simp [hif] at hinf
      | some fty =>
        rw [hif] at hinf
        cases hix : (sx.toDB []).inferType [] with
        | none => simp [hix] at hinf
        | some xty =>
          rw [hix] at hinf
          simp only [] at hinf
          cases hdf : fty.destFunction? with
          | none => simp [hdf] at hinf
          | some dr =>
            rcases dr with ⟨dom, cod⟩
            rw [hdf] at hinf
            by_cases hsame : OpenTheory.Ty.same dom xty = true
            · simp only [hsame, ↓reduceIte, Option.some.injEq] at hinf
              have hdom_eq : dom = xty := (OpenTheory.Ty.same_eq_true_iff _ _).mp hsame
              let cf : CanonicalTerm := ⟨sf.toDB [], fty, hif⟩
              let cx : CanonicalTerm := ⟨sx.toDB [], xty, hix⟩
              have hcf : sf.check = some cf := (SourceTerm.check_eq_some_iff sf cf).mpr rfl
              have hcx : sx.check = some cx := (SourceTerm.check_eq_some_iff sx cx).mpr rfl
              let wf : WTerm ρ f := WTerm.of_check hsf hcf
              let wx : WTerm ρ x := WTerm.of_check hsx hcx
              have hwf_ty : toOTTy ρ wf.htype = fty := wf.ty_eq.symm
              rw [← hwf_ty] at hdf
              obtain ⟨d, r, hfty_eq, hd_eq, hr_eq⟩ := destFunction?_toOTTy hdf
              have hwx_d : d = wx.htype :=
                toOTTy_injective ρ d wx.htype (hd_eq.trans (hdom_eq.trans wx.ty_eq))
              have hr_w : r = w.htype :=
                toOTTy_injective ρ r w.htype (hr_eq.trans (hinf.trans w.ty_eq))
              refine ⟨wf, wx, d, r, destFunTy_eq_funParts_iff.mpr hfty_eq, hwx_d, hr_w, ?_⟩
              refine ⟨dom, cod, ?_, hdom_eq, ?_⟩
              · show wf.canon.ty.destFunction? = some (dom, cod)
                rw [wf.ty_eq]
                exact hdf
              · show w.canon.term = .app wf.canon.term wx.canon.term
                rw [← hdb]
                simp [SourceTerm.toDB, wf, wx, WTerm.of_check, cf, cx]
            · simp [hsame] at hinf

private theorem instantiateAt_toDB_append_singleton (s : SourceTerm) (bs : List SourceVar) (v0 : SourceVar) :
    DBTerm.instantiateAt (.free v0) bs.length (s.toDB (bs ++ [v0])) = s.toDB bs := by
  cases s with
  | const _ _ => simp [SourceTerm.toDB, DBTerm.instantiateAt]
  | var m t =>
    rw [sourceTerm_toDB_append_singleton]
    simp only [SourceTerm.toDB]
    cases hb : boundIndex ⟨m, t⟩ bs with
    | some i =>
      have hlt_aux : ∀ (l : List SourceVar) (k : Nat), boundIndex ⟨m, t⟩ l = some k → k < l.length := by
        intro l
        induction l with
        | nil => intro _ h; simp [boundIndex] at h
        | cons b rest ih =>
          intro k hk
          simp only [boundIndex] at hk
          split at hk
          · cases hk; simp
          · cases hsub : boundIndex ⟨m, t⟩ rest with
            | none => rw [hsub] at hk; cases hk
            | some j =>
              rw [hsub] at hk
              simp only [Option.map_some, Option.some.injEq] at hk
              subst hk
              exact Nat.succ_lt_succ (ih j hsub)
      have hlt : i < bs.length := hlt_aux bs i hb
      simp [DBTerm.closeFreeAt, DBTerm.instantiateAt, Nat.ne_of_lt hlt]
    | none =>
      by_cases hs : (⟨m, t⟩ : SourceVar) = v0
      · subst hs; simp
      · simp [DBTerm.closeFreeAt, DBTerm.instantiateAt, Ne.symm hs]
  | app f x =>
    simp only [SourceTerm.toDB, DBTerm.instantiateAt,
      instantiateAt_toDB_append_singleton f bs v0,
      instantiateAt_toDB_append_singleton x bs v0]
  | abs m t bod =>
    simp only [SourceTerm.toDB, DBTerm.instantiateAt]
    exact congrArg (DBTerm.abs t) (instantiateAt_toDB_append_singleton bod (⟨m, t⟩ :: bs) v0)
termination_by sizeOf s

/-- Deconstruct a well-typed abstraction `Abs v b`. -/
theorem WTerm.destAbs {ρ : SymEnv} {v b : HTerm} (w : WTerm ρ (.Abs v b)) :
    ∃ (n : Str) (ty : HTy) (wb : WTerm ρ b),
      v = .Var n ty ∧ w.htype = mkFunTy ty wb.htype ∧
      CanonicalTerm.AbstractionSemantics (toOTKey ρ (n, ty)) wb.canon w.canon := by
  have hto := w.toSrc
  cases v with
  | Const _ _ | Comb _ _ | Abs _ _ => simp [toOTSource?] at hto
  | Var n ty =>
    simp only [toOTSource?, bind, Option.bind] at hto
    cases hsb : toOTSource? ρ b with
    | none => simp [hsb] at hto
    | some sb =>
      simp only [hsb, pure, Option.some.injEq] at hto
      have hdb := w.toDB_eq
      rw [← hto] at hdb
      have hinf := w.canon.checked
      rw [← hdb] at hinf
      simp only [SourceTerm.toDB, DBTerm.inferType, bind, Option.bind] at hinf
      have hk_eq : (⟨toOTVarName n, toOTTy ρ ty⟩ : SourceVar) = toOTKey ρ (n, ty) := rfl
      rw [hk_eq] at hinf
      cases hib : (sb.toDB [toOTKey ρ (n, ty)]).inferType [toOTTy ρ ty] with
      | none => rw [hib] at hinf; cases hinf
      | some cod =>
        rw [hib] at hinf
        have hclose : sb.toDB [toOTKey ρ (n, ty)] =
            DBTerm.closeFreeAt (toOTKey ρ (n, ty)) 0 (sb.toDB []) :=
          sourceTerm_toDB_singleton sb (toOTKey ρ (n, ty))
        have hfree_chk : (DBTerm.free (toOTKey ρ (n, ty))).inferType [] = some (toOTTy ρ ty) := by
          simp [DBTerm.inferType, toOTKey]
        have hb_inf : (sb.toDB []).inferType [] = some cod := by
          have h1 := DBTerm.inferType_instantiateAt (.free (toOTKey ρ (n, ty)))
            (sb.toDB [toOTKey ρ (n, ty)]) (toOTTy ρ ty) hfree_chk [] (by simpa using hib)
          have h2 := instantiateAt_toDB_append_singleton sb [] (toOTKey ρ (n, ty))
          simp only [List.nil_append, List.length_nil] at h2
          simpa [h2] using h1
        let cb : CanonicalTerm := ⟨sb.toDB [], cod, hb_inf⟩
        have hcb : sb.check = some cb := (SourceTerm.check_eq_some_iff sb cb).mpr rfl
        let wb : WTerm ρ b := WTerm.of_check hsb hcb
        have hcod_eq : (toOTTy ρ ty).function cod = w.canon.ty := by
          simpa [pure] using hinf
        refine ⟨n, ty, wb, rfl, ?_, ?_⟩
        · apply toOTTy_injective ρ
          rw [← w.ty_eq, ← hcod_eq, toOTTy_mkFunTy, ← wb.ty_eq]
          rfl
        · show w.canon.term = .abs (toOTKey ρ (n, ty)).ty (DBTerm.closeFreeAt (toOTKey ρ (n, ty)) 0 wb.canon.term)
          rw [← hdb]
          simp only [SourceTerm.toDB, wb, WTerm.of_check, cb]
          rw [show (⟨toOTVarName n, toOTTy ρ ty⟩ : SourceVar) = toOTKey ρ (n, ty) from rfl, hclose]
          rfl

/-- `WTerm.mkSafeEq` realizes `CanonicalTerm.EqualityConstructionSemantics`. -/
theorem WTerm.mkSafeEq_semantics {ρ : SymEnv} {l r : HTerm} (wl : WTerm ρ l) (wr : WTerm ρ r)
    (hty : wl.htype = wr.htype) :
    CanonicalTerm.EqualityConstructionSemantics wl.canon wr.canon (WTerm.mkSafeEq wl wr hty).canon := by
  refine ⟨?_, ?_⟩
  · rw [wl.ty_eq, wr.ty_eq, hty]
  · simp [WTerm.mkSafeEq, WTerm.mkComb, WTerm.mkConst, CanonicalTerm.equalityDB,
      ρ.eq_eq, toOTTy_mkFunTy, toOTTy_boolTy, OpenTheory.Ty.equality, wl.ty_eq]

/-- Deconstruct an equality `Comb (Comb (Const "=" eqTy) l) r` given that `eqTy` is an instance
of `A -> A -> bool` (guaranteed by `FormedInThy` for all terms in a replay). -/
theorem WTerm.destEq {ρ : SymEnv} {eqTy : HTy} {l r : HTerm}
    (w : WTerm ρ (.Comb (.Comb (.Const nmEq eqTy) l) r))
    (hinst : ∃ α, eqTy = mkFunTy α (mkFunTy α boolTy)) :
    ∃ (wl : WTerm ρ l) (wr : WTerm ρ r),
      wl.htype = wr.htype ∧ w.htype = boolTy ∧
      CanonicalTerm.EqualityViewSemantics w.canon wl.canon wr.canon := by
  obtain ⟨w1, wr, d2, r2, hfun2, hd2, hr2, happ2⟩ := w.destComb
  obtain ⟨wop, wl, d1, r1, hfun1, hd1, hr1, happ1⟩ := w1.destComb
  obtain ⟨α, rfl⟩ := hinst
  have hop_ty : wop.htype = mkFunTy α (mkFunTy α boolTy) := Option.some.inj wop.typeOf_eq.symm
  rw [hop_ty, destFunTy_eq_funParts_iff] at hfun1
  have hαd1 : α = d1 ∧ mkFunTy α boolTy = r1 := by
    simp only [mkFunTy, RuleModuleComparisonLaws.Ty.Tyapp.injEq, Tys.tycons.injEq] at hfun1
    exact ⟨hfun1.2.1, hfun1.2.2.1⟩
  obtain ⟨rfl, rfl⟩ := hαd1
  rw [← hr1, destFunTy_eq_funParts_iff] at hfun2
  have hd2_r2 : α = d2 ∧ boolTy = r2 := by
    simp only [mkFunTy, RuleModuleComparisonLaws.Ty.Tyapp.injEq, Tys.tycons.injEq] at hfun2
    exact ⟨hfun2.2.1, hfun2.2.2.1⟩
  obtain ⟨rfl, rfl⟩ := hd2_r2
  have hlr : wl.htype = wr.htype := hd1.symm.trans hd2
  have hwbool : w.htype = boolTy := hr2.symm
  have wop_term : wop.canon.term = .const Const.equality (OpenTheory.Ty.equality wl.canon.ty) := by
    have h1 := wop.toDB_eq
    have h2 : wop.src = .const (ρ.constSym nmEq) (toOTTy ρ (mkFunTy α (mkFunTy α boolTy))) :=
      Option.some.inj wop.toSrc.symm
    rw [h2] at h1
    rw [← h1]
    simp [SourceTerm.toDB, ρ.eq_eq, toOTTy_mkFunTy, toOTTy_boolTy, OpenTheory.Ty.equality,
      wl.ty_eq, hd1]
  refine ⟨wl, wr, hlr, hwbool, ?_, ?_⟩
  · rw [wl.ty_eq, wr.ty_eq, hlr]
  · obtain ⟨_, _, _, _, hterm2⟩ := happ2
    obtain ⟨_, _, _, _, hterm1⟩ := happ1
    rw [hterm2, hterm1, wop_term]
    rfl

/-- `instantiateAt (.free v)` is a left inverse to `closeFreeAt v` on terms with no dangling
bound indices at `ctx.length`. -/
theorem instantiateAt_closeFreeAt_self (v : SourceVar) (d : DBTerm) (ctx : List OpenTheory.Ty)
    {τ : OpenTheory.Ty} (hchk : d.inferType ctx = some τ) :
    DBTerm.instantiateAt (.free v) ctx.length (DBTerm.closeFreeAt v ctx.length d) = d := by
  induction d generalizing ctx τ with
  | const _ _ => simp [DBTerm.closeFreeAt, DBTerm.instantiateAt]
  | free w =>
    by_cases h : v = w
    · subst h; simp
    · simp [DBTerm.closeFreeAt, DBTerm.instantiateAt, h]
  | bound i =>
    simp only [DBTerm.inferType] at hchk
    have hlt : i < ctx.length := (List.getElem?_eq_some_iff.mp hchk).1
    simp [DBTerm.closeFreeAt, DBTerm.instantiateAt, Nat.ne_of_lt hlt]
  | app f x ihf ihx =>
    simp only [DBTerm.inferType, bind, Option.bind] at hchk
    cases hif : f.inferType ctx with
    | none => simp [hif] at hchk
    | some fty =>
      rw [hif] at hchk
      cases hix : x.inferType ctx with
      | none => simp [hix] at hchk
      | some xty =>
        simp only [DBTerm.closeFreeAt, DBTerm.instantiateAt, ihf ctx hif, ihx ctx hix]
  | abs dom b ihb =>
    simp only [DBTerm.inferType, bind, Option.bind] at hchk
    cases hib : b.inferType (dom :: ctx) with
    | none => simp [hib] at hchk
    | some cod =>
      simp only [DBTerm.closeFreeAt, DBTerm.instantiateAt]
      exact congrArg (DBTerm.abs dom) (ihb (dom :: ctx) hib)

/-- Trivial beta redex `Comb (Abs (Var n ty) bod) (Var n ty)` satisfies both `TrivialBetaRedex`
and `CanonicalTerm.BetaReductionSemantics` with contractum `bod`. -/
theorem WTerm.beta_semantics {ρ : SymEnv} {n : Str} {ty : HTy} {bod : HTerm}
    (w : WTerm ρ (.Comb (.Abs (.Var n ty) bod) (.Var n ty))) :
    ∃ (wbod : WTerm ρ bod),
      w.htype = wbod.htype ∧
      TrivialBetaRedex w.src ∧
      CanonicalTerm.BetaReductionSemantics w.canon wbod.canon := by
  obtain ⟨wabs, warg, d, r, hfun, hd, hr, happ⟩ := w.destComb
  obtain ⟨n', ty', wbod, hv, habsty, habs_sem⟩ := wabs.destAbs
  cases hv
  have htriv : TrivialBetaRedex w.src := by
    have hs := w.toSrc
    simp only [toOTSource?, wbod.toSrc, bind, Option.bind, pure, Option.some.injEq] at hs
    rw [← hs]
    exact ⟨rfl, rfl⟩
  have hhr : w.htype = wbod.htype := by
    rw [habsty, destFunTy_eq_funParts_iff] at hfun
    simp only [mkFunTy, RuleModuleComparisonLaws.Ty.Tyapp.injEq, Tys.tycons.injEq] at hfun
    exact hr.symm.trans hfun.2.2.1.symm
  obtain ⟨_, _, _, _, hterm⟩ := happ
  have harg_term : warg.canon.term = .free (toOTKey ρ (n, ty)) := by
    have h1 := warg.toDB_eq
    have h2 : warg.src = .var (toOTVarName n) (toOTTy ρ ty) := Option.some.inj warg.toSrc.symm
    rw [h2] at h1
    simpa [SourceTerm.toDB, boundIndex, toOTKey] using h1.symm
  refine ⟨wbod, hhr, htriv, toOTTy ρ ty, DBTerm.closeFreeAt (toOTKey ρ (n, ty)) 0 wbod.canon.term,
    warg.canon, ?_, ?_⟩
  · rw [hterm, habs_sem]
    rfl
  · rw [harg_term]
    exact (instantiateAt_closeFreeAt_self (toOTKey ρ (n, ty)) wbod.canon.term [] wbod.canon.checked).symm

/-- `toDB` under any binder context depends only on `toDB []`. -/
theorem toDB_eq_of_toDB_nil_eq {s1 s2 : SourceTerm} (h : s1.toDB [] = s2.toDB [])
    (binders : List SourceVar) : s1.toDB binders = s2.toDB binders := by
  induction binders using List.reverseRecOn with
  | nil => exact h
  | append_singleton bs v ih =>
    rw [sourceTerm_toDB_append_singleton, sourceTerm_toDB_append_singleton, ih]

/-! ## Section 5: Free Variables, Type Variables, and One-Way Type Matching -/

theorem tmMem_eq_yes_iff (x : HTerm) (l : Tms) :
    tmMem x l = .yes ↔ x ∈ tmsToList l := by
  induction l with
  | tmnil => simp [tmMem, tmsToList]
  | tmcons y ys ih =>
    simp only [tmMem, tmsToList, List.mem_cons]
    cases heq : tmEq x y with
    | yes =>
      have hxy := (tmEq_eq_yes_iff x y).mp heq
      simp [hxy]
    | no =>
      have hne : x ≠ y := fun h => by
        have := (tmEq_eq_yes_iff x y).mpr h; rw [heq] at this; cases this
      simp [hne, ih]

theorem tmMem_eq_no_iff (x : HTerm) (l : Tms) :
    tmMem x l = .no ↔ x ∉ tmsToList l := by
  cases h : tmMem x l with
  | yes =>
    have hm := (tmMem_eq_yes_iff x l).mp h
    simp [hm]
  | no =>
    have hnm : x ∉ tmsToList l := fun hm => by
      have := (tmMem_eq_yes_iff x l).mpr hm; rw [h] at this; cases this
    simp [hnm]

theorem mem_tmsToList_tmInsert (x y : HTerm) (l : Tms) :
    x ∈ tmsToList (tmInsert y l) ↔ x = y ∨ x ∈ tmsToList l := by
  unfold tmInsert
  cases h : tmMem y l with
  | yes =>
    have hy := (tmMem_eq_yes_iff y l).mp h
    exact ⟨Or.inr, fun h1 => h1.elim (fun heq => heq ▸ hy) id⟩
  | no => simp [tmsToList]

theorem mem_tmsToList_tmUnion (x : HTerm) (l1 l2 : Tms) :
    x ∈ tmsToList (tmUnion l1 l2) ↔ x ∈ tmsToList l1 ∨ x ∈ tmsToList l2 := by
  induction l1 with
  | tmnil => simp [tmUnion, tmsToList]
  | tmcons h t ih =>
    simp only [tmUnion, tmsToList, List.mem_cons, mem_tmsToList_tmInsert, ih]
    tauto

theorem mem_tmsToList_tmSubtract (x : HTerm) (l1 l2 : Tms) :
    x ∈ tmsToList (tmSubtract l1 l2) ↔ x ∈ tmsToList l1 ∧ x ∉ tmsToList l2 := by
  induction l1 with
  | tmnil => simp [tmSubtract, tmsToList]
  | tmcons h t ih =>
    simp only [tmSubtract, tmsToList, List.mem_cons]
    cases hm : tmMem h l2 with
    | yes =>
      have hhl2 := (tmMem_eq_yes_iff h l2).mp hm
      simp only [ih]
      constructor
      · rintro ⟨hx, hnot⟩; exact ⟨Or.inr hx, hnot⟩
      · rintro ⟨rfl | hx, hnot⟩
        · exact absurd hhl2 hnot
        · exact ⟨hx, hnot⟩
    | no =>
      have hnh := (tmMem_eq_no_iff h l2).mp hm
      simp only [tmsToList, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨hx, hnot⟩)
        · exact ⟨Or.inl rfl, hnh⟩
        · exact ⟨Or.inr hx, hnot⟩
      · rintro ⟨rfl | hx, hnot⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hnot⟩

/-- `vfreeIn (.Var nv tyv) t = .yes` iff `Var nv tyv` is in `frees t`. -/
theorem vfreeIn_var_iff_mem_frees (nv : Str) (tyv : HTy) (t : HTerm) :
    vfreeIn (.Var nv tyv) t = .yes ↔ (.Var nv tyv) ∈ tmsToList (frees t) := by
  induction t with
  | Var n ty =>
    simp only [vfreeIn, frees, tmsToList, List.mem_singleton, tmEq_eq_yes_iff]
    exact eq_comm
  | Const n ty =>
    simp only [vfreeIn, frees, tmsToList, List.not_mem_nil, iff_false]
    intro h
    have := (tmEq_eq_yes_iff _ _).mp h
    cases this
  | Comb s u ihs ihu =>
    simp only [vfreeIn, frees, mem_tmsToList_tmUnion]
    cases hs : vfreeIn (.Var nv tyv) s with
    | yes => simp [ihs.mp hs]
    | no =>
      have hns : (.Var nv tyv) ∉ tmsToList (frees s) := fun hm => by
        have := ihs.mpr hm; rw [hs] at this; cases this
      simp [hns, ihu]
  | Abs bv bod _ ihb =>
    simp only [vfreeIn, frees, mem_tmsToList_tmSubtract, tmsToList, List.mem_singleton]
    cases heq : tmEq (.Var nv tyv) bv with
    | yes =>
      have hveq := (tmEq_eq_yes_iff _ _).mp heq
      simp [hveq]
    | no =>
      have hne : (.Var nv tyv) ≠ bv := fun h => by
        have := (tmEq_eq_yes_iff _ _).mpr h; rw [heq] at this; cases this
      simp [hne, ihb]

/-- Generalized correspondence between `vfreeIn (.Var nv tyv) t` and `DBTerm.FreeOccurrence`. -/
theorem vfreeIn_eq_yes_iff_freeOccurrence_aux (ρ : SymEnv) (nv : Str) (tyv : HTy) :
    ∀ (t : HTerm) (bs : List Key) (src : SourceTerm),
      toOTSource? ρ t = some src →
      ((vfreeIn (.Var nv tyv) t = .yes ∧ (nv, tyv) ∉ bs) ↔
        DBTerm.FreeOccurrence (toOTKey ρ (nv, tyv)) (src.toDB (bs.map (toOTKey ρ))))
  | .Var n ty, bs, src, hsrc => by
    simp only [toOTSource?, Option.some.injEq] at hsrc; subst hsrc
    simp only [vfreeIn, tmEq_eq_yes_iff, RuleModuleComparisonLaws.Term.Var.injEq, SourceTerm.toDB]
    have hloc := locate_eq_boundIndex ρ (n, ty) bs
    have hnotmem_iff : ∀ (l : List Key) (k : Key), k ∉ l ↔ ∃ k', locate k l = .free k' := by
      intro l
      induction l with
      | nil => intro k; simp [locate]
      | cons hd tl ih =>
        intro k
        simp only [List.mem_cons, not_or, locate]
        by_cases h : k = hd
        · simp [h]
        · simp only [h, not_false_eq_true, true_and, ↓reduceIte]
          cases hsub : locate k tl with
          | bound i =>
            have hstep : locate k (hd :: tl) = .bound (i + 1) := by
              simp only [locate, h, ↓reduceIte, hsub]; rfl
            have : ¬ (∃ k', locate k tl = .free k') := by rw [hsub]; rintro ⟨_, h'⟩; cases h'
            have hmem : k ∈ tl := Classical.byContradiction fun hnm => this ((ih k).mp hnm)
            constructor
            · intro hnm; exact absurd hmem hnm
            · rintro ⟨k', hk'⟩
              have : Position.bound (i + 1) = Position.free k' := by exact hk'
              cases this
          | free k' =>
            have hnm : k ∉ tl := (ih k).mpr ⟨k', hsub⟩
            constructor
            · intro _; exact ⟨k', rfl⟩
            · intro _; exact hnm
    constructor
    · rintro ⟨⟨rfl, rfl⟩, hnm⟩
      obtain ⟨k', hfree⟩ := (hnotmem_iff bs (n, ty)).mp hnm
      rw [hfree] at hloc
      rw [show (⟨toOTVarName n, toOTTy ρ ty⟩ : SourceVar) = toOTKey ρ (n, ty) from rfl, hloc.2]
      exact .here
    · intro hocc
      cases hl : locate (n, ty) bs with
      | bound i =>
        rw [hl] at hloc
        rw [show (⟨toOTVarName n, toOTTy ρ ty⟩ : SourceVar) = toOTKey ρ (n, ty) from rfl, hloc] at hocc
        cases hocc
      | free k' =>
        rw [hl] at hloc
        obtain ⟨rfl, hnone⟩ := hloc
        rw [show (⟨toOTVarName n, toOTTy ρ ty⟩ : SourceVar) = toOTKey ρ (n, ty) from rfl, hnone] at hocc
        have hkeq : toOTKey ρ (nv, tyv) = toOTKey ρ (n, ty) := by
          have hf := (DBTerm.hasFree_eq_true_iff _ _).mpr hocc
          exact (sourceVarSame_eq_true_iff _ _).mp (by simpa [DBTerm.hasFree] using hf)
        have hkey := toOTKey_injective ρ hkeq
        have hnm := (hnotmem_iff bs (n, ty)).mpr ⟨(n, ty), hl⟩
        have hpair : (nv, tyv) = (n, ty) := hkey
        exact ⟨⟨(congrArg Prod.fst hkey).symm, (congrArg Prod.snd hkey).symm⟩, by rwa [hpair]⟩
  | .Const n ty, bs, src, hsrc => by
    simp only [toOTSource?, Option.some.injEq] at hsrc; subst hsrc
    simp only [vfreeIn, SourceTerm.toDB]
    constructor
    · rintro ⟨h, _⟩; have := (tmEq_eq_yes_iff _ _).mp h; cases this
    · intro h; cases h
  | .Comb f x, bs, src, hsrc => by
    simp only [toOTSource?, bind, Option.bind] at hsrc
    cases hsf : toOTSource? ρ f with
    | none => simp [hsf] at hsrc
    | some sf =>
      rw [hsf] at hsrc
      cases hsx : toOTSource? ρ x with
      | none => simp [hsx] at hsrc
      | some sx =>
        simp only [hsx, pure, Option.some.injEq] at hsrc; subst hsrc
        have ihf := vfreeIn_eq_yes_iff_freeOccurrence_aux ρ nv tyv f bs sf hsf
        have ihx := vfreeIn_eq_yes_iff_freeOccurrence_aux ρ nv tyv x bs sx hsx
        simp only [vfreeIn, SourceTerm.toDB]
        constructor
        · rintro ⟨hv, hnm⟩
          cases hvf : vfreeIn (.Var nv tyv) f with
          | yes => exact .appFunction (ihf.mp ⟨hvf, hnm⟩)
          | no =>
            rw [hvf] at hv
            exact .appArgument (ihx.mp ⟨hv, hnm⟩)
        · intro hocc
          cases hocc with
          | appFunction hf =>
            obtain ⟨hvf, hnm⟩ := ihf.mpr hf
            exact ⟨by simp [hvf], hnm⟩
          | appArgument hx =>
            obtain ⟨hvx, hnm⟩ := ihx.mpr hx
            cases hvf : vfreeIn (.Var nv tyv) f <;> exact ⟨by simp [hvx], hnm⟩
  | .Abs bv b, bs, src, hsrc => by
    cases bv with
    | Const _ _ | Comb _ _ | Abs _ _ => simp [toOTSource?] at hsrc
    | Var n ty =>
      simp only [toOTSource?, bind, Option.bind] at hsrc
      cases hsb : toOTSource? ρ b with
      | none => simp [hsb] at hsrc
      | some sb =>
        simp only [hsb, pure, Option.some.injEq] at hsrc; subst hsrc
        have ihb := vfreeIn_eq_yes_iff_freeOccurrence_aux ρ nv tyv b ((n, ty) :: bs) sb hsb
        simp only [vfreeIn, SourceTerm.toDB]
        have hmap_k : (⟨toOTVarName n, toOTTy ρ ty⟩ :: bs.map (toOTKey ρ)) =
            ((n, ty) :: bs).map (toOTKey ρ) := rfl
        rw [hmap_k]
        cases heq : tmEq (.Var nv tyv) (.Var n ty) with
        | yes =>
          have hveq := (tmEq_eq_yes_iff _ _).mp heq
          cases hveq
          constructor
          · rintro ⟨h, _⟩; cases h
          · intro hocc
            cases hocc with
            | absBody hb =>
              have ⟨_, hnm⟩ := ihb.mpr hb
              exact False.elim (hnm (List.mem_cons_self))
        | no =>
          have hne : (nv, tyv) ≠ (n, ty) := fun h => by
            cases h
            have := (tmEq_eq_yes_iff (.Var nv tyv) (.Var nv tyv)).mpr rfl
            rw [heq] at this; cases this
          constructor
          · rintro ⟨hvb, hnm⟩
            have hnm' : (nv, tyv) ∉ (n, ty) :: bs := by simp [hne, hnm]
            exact .absBody (ihb.mp ⟨hvb, hnm'⟩)
          · intro hocc
            cases hocc with
            | absBody hb =>
              obtain ⟨hvb, hnm'⟩ := ihb.mpr hb
              exact ⟨hvb, fun hm => hnm' (List.mem_cons_of_mem _ hm)⟩

/-- At the empty context, `vfreeIn (.Var nv tyv) t = .yes` coincides with `DBTerm.FreeOccurrence`. -/
theorem vfreeIn_eq_yes_iff_freeOccurrence (ρ : SymEnv) (nv : Str) (tyv : HTy)
    {t : HTerm} {src : SourceTerm} (hsrc : toOTSource? ρ t = some src) :
    vfreeIn (.Var nv tyv) t = .yes ↔
      DBTerm.FreeOccurrence (toOTKey ρ (nv, tyv)) (src.toDB []) := by
  simpa using vfreeIn_eq_yes_iff_freeOccurrence_aux ρ nv tyv t [] src hsrc

theorem vfreeIn_eq_no_iff_not_freeOccurrence (ρ : SymEnv) (nv : Str) (tyv : HTy)
    {t : HTerm} {src : SourceTerm} (hsrc : toOTSource? ρ t = some src) :
    vfreeIn (.Var nv tyv) t = .no ↔
      ¬ DBTerm.FreeOccurrence (toOTKey ρ (nv, tyv)) (src.toDB []) := by
  cases h : vfreeIn (.Var nv tyv) t with
  | yes =>
    have hf := (vfreeIn_eq_yes_iff_freeOccurrence ρ nv tyv hsrc).mp h
    simp [hf]
  | no =>
    have hnf : ¬ DBTerm.FreeOccurrence (toOTKey ρ (nv, tyv)) (src.toDB []) := fun hf => by
      have := (vfreeIn_eq_yes_iff_freeOccurrence ρ nv tyv hsrc).mpr hf
      rw [h] at this; cases this
    simp [hnf]

theorem existsVfreeIn_eq_no_iff (v : HTerm) (l : Tms) :
    existsVfreeIn v l = .no ↔ ∀ t ∈ tmsToList l, vfreeIn v t = .no := by
  induction l with
  | tmnil => simp [existsVfreeIn, tmsToList]
  | tmcons h t ih =>
    simp only [existsVfreeIn, tmsToList, List.mem_cons]
    cases hv : vfreeIn v h with
    | yes =>
      simp only [reduceCtorEq, false_iff, not_forall]
      exact ⟨h, Or.inl rfl, by simp [hv]⟩
    | no =>
      rw [ih]
      constructor
      · intro hall x hx
        rcases hx with rfl | hx
        · exact hv
        · exact hall x hx
      · intro hall x hx
        exact hall x (Or.inr hx)

/-- `freesin acc t = .yes` iff every free variable of `t` is in `acc`. -/
theorem freesin_eq_yes_iff (acc : Tms) (t : HTerm) :
    freesin acc t = .yes ↔ ∀ nv tyv, vfreeIn (.Var nv tyv) t = .yes → (.Var nv tyv) ∈ tmsToList acc := by
  induction t generalizing acc with
  | Var n ty =>
    simp only [freesin, tmMem_eq_yes_iff, vfreeIn, tmEq_eq_yes_iff, RuleModuleComparisonLaws.Term.Var.injEq]
    constructor
    · intro hm nv tyv ⟨rfl, rfl⟩; exact hm
    · intro h; exact h n ty ⟨rfl, rfl⟩
  | Const n ty =>
    simp only [freesin, true_iff]
    intro nv tyv h
    have := (tmEq_eq_yes_iff _ _).mp h; cases this
  | Comb s u ihs ihu =>
    simp only [freesin, vfreeIn]
    cases hs : freesin acc s with
    | no =>
      simp only [reduceCtorEq, false_iff, not_forall]
      have hns : ¬ (∀ nv tyv, vfreeIn (.Var nv tyv) s = .yes → (.Var nv tyv) ∈ tmsToList acc) :=
        fun hall => by have := (ihs acc).mpr hall; rw [hs] at this; cases this
      push Not at hns
      obtain ⟨nv, tyv, hvs, hnm⟩ := hns
      exact ⟨nv, tyv, by simp [hvs], hnm⟩
    | yes =>
      have halls := (ihs acc).mp hs
      rw [ihu acc]
      constructor
      · intro hallu nv tyv hv
        cases hvs : vfreeIn (.Var nv tyv) s with
        | yes => exact halls nv tyv hvs
        | no => rw [hvs] at hv; exact hallu nv tyv hv
      · intro hall nv tyv hvu
        cases hvs : vfreeIn (.Var nv tyv) s with
        | yes => exact halls nv tyv hvs
        | no => exact hall nv tyv (by simp [hvs, hvu])
  | Abs bv bod _ ihb =>
    simp only [freesin, ihb (.tmcons bv acc), tmsToList, List.mem_cons, vfreeIn]
    constructor
    · intro hall nv tyv hv
      cases heq : tmEq (.Var nv tyv) bv with
      | yes => rw [heq] at hv; cases hv
      | no =>
        rw [heq] at hv
        have hne : (.Var nv tyv) ≠ bv := fun h => by
          have := (tmEq_eq_yes_iff _ _).mpr h; rw [heq] at this; cases this
        rcases hall nv tyv hv with h1 | h2
        · exact absurd h1 hne
        · exact h2
    · intro hall nv tyv hv
      by_cases h : (.Var nv tyv) = bv
      · exact Or.inl h
      · have hno : tmEq (.Var nv tyv) bv = .no := by
          cases hc : tmEq (.Var nv tyv) bv with
          | yes => exact absurd ((tmEq_eq_yes_iff _ _).mp hc) h
          | no => rfl
        exact Or.inr (hall nv tyv (by simp [hno, hv]))

/-- `freesin .tmnil t = .yes` implies `OpenTheory.DBTerm.HasNoFreeVariables (src.toDB [])`. -/
theorem hasNoFreeVariables_of_freesin_nil (ρ : SymEnv) {t : HTerm} {src : SourceTerm}
    (hsrc : toOTSource? ρ t = some src) (hfr : freesin .tmnil t = .yes) :
    OpenTheory.DBTerm.HasNoFreeVariables (src.toDB []) := by
  have hall := (freesin_eq_yes_iff .tmnil t).mp hfr
  have aux : ∀ (u : HTerm) (bs : List Key) (su : SourceTerm),
      toOTSource? ρ u = some su →
      (∀ nv tyv, vfreeIn (.Var nv tyv) u = .yes → (nv, tyv) ∈ bs) →
      OpenTheory.DBTerm.HasNoFreeVariables (su.toDB (bs.map (toOTKey ρ))) := by
    intro u
    induction u with
    | Const _ _ =>
      intro bs su hsu _
      simp only [toOTSource?, Option.some.injEq] at hsu; subst hsu
      simp only [SourceTerm.toDB]
      exact .const
    | Var n ty =>
      intro bs su hsu hcov
      simp only [toOTSource?, Option.some.injEq] at hsu; subst hsu
      have hmem : (n, ty) ∈ bs := hcov n ty ((tmEq_eq_yes_iff _ _).mpr rfl)
      have hloc := locate_eq_boundIndex ρ (n, ty) bs
      cases hl : locate (n, ty) bs with
      | bound i =>
        rw [hl] at hloc
        simp only [SourceTerm.toDB]
        rw [show (⟨toOTVarName n, toOTTy ρ ty⟩ : SourceVar) = toOTKey ρ (n, ty) from rfl, hloc]
        exact .bound
      | free k' =>
        exfalso
        have aux_not_free : ∀ (l : List Key) (k0 : Key), (n, ty) ∈ l → locate (n, ty) l = .free k0 → False := by
          intro l
          induction l with
          | nil => intro _ hm _; cases hm
          | cons hd tl ih =>
            intro k0 hm hloc'
            simp only [locate] at hloc'
            by_cases h : (n, ty) = hd
            · simp [h] at hloc'
            · simp only [h, ↓reduceIte] at hloc'
              cases hsub : locate (n, ty) tl with
              | bound i => rw [hsub] at hloc'; cases hloc'
              | free k'' =>
                rcases List.mem_cons.mp hm with rfl | htl
                · exact h rfl
                · exact ih k'' htl hsub
        exact aux_not_free bs k' hmem hl
    | Comb f x ihf ihx =>
      intro bs su hsu hcov
      simp only [toOTSource?, bind, Option.bind] at hsu
      cases hsf : toOTSource? ρ f with
      | none => simp [hsf] at hsu
      | some sf =>
        rw [hsf] at hsu
        cases hsx : toOTSource? ρ x with
        | none => simp [hsx] at hsu
        | some sx =>
          simp only [hsx, pure, Option.some.injEq] at hsu; subst hsu
          simp only [SourceTerm.toDB]
          refine .app (ihf bs sf hsf fun nv tyv hvf => hcov nv tyv (by simp [vfreeIn, hvf]))
            (ihx bs sx hsx fun nv tyv hvx => hcov nv tyv ?_)
          cases hvf : vfreeIn (.Var nv tyv) f <;> simp [vfreeIn, hvf, hvx]
    | Abs bv bod _ ihb =>
      intro bs su hsu hcov
      cases bv with
      | Const _ _ | Comb _ _ | Abs _ _ => simp [toOTSource?] at hsu
      | Var n ty =>
        simp only [toOTSource?, bind, Option.bind] at hsu
        cases hsb : toOTSource? ρ bod with
        | none => simp [hsb] at hsu
        | some sb =>
          simp only [hsb, pure, Option.some.injEq] at hsu; subst hsu
          simp only [SourceTerm.toDB]
          apply OpenTheory.DBTerm.HasNoFreeVariables.abs
          have hmap_k : (⟨toOTVarName n, toOTTy ρ ty⟩ :: bs.map (toOTKey ρ)) =
              ((n, ty) :: bs).map (toOTKey ρ) := rfl
          rw [hmap_k]
          apply ihb ((n, ty) :: bs) sb hsb
          intro nv tyv hvb
          by_cases h : (nv, tyv) = (n, ty)
          · rw [h]; exact List.mem_cons_self
          · apply List.mem_cons_of_mem
            apply hcov nv tyv
            have hno : tmEq (.Var nv tyv) (.Var n ty) = .no := by
              cases hc : tmEq (.Var nv tyv) (.Var n ty) with
              | yes =>
                have := (tmEq_eq_yes_iff _ _).mp hc
                cases this; exact absurd rfl h
              | no => rfl
            simp [vfreeIn, hno, hvb]
  exact aux t [] src hsrc fun nv tyv hv => absurd (hall nv tyv hv) (by simp [tmsToList])

/-- Properties of `tyMem`, `tyInsert`, `tyUnion`, `tySubset`, `tyLength`, `tySort`. -/
theorem tyMem_eq_yes_iff (x : HTy) : ∀ l : Tys, tyMem x l = .yes ↔ x ∈ tysToList l
  | .tynil => by simp [tyMem, tysToList]
  | .tycons y ys => by
    simp only [tyMem, tysToList, List.mem_cons]
    cases heq : tyEq x y with
    | yes => simp [(tyEq_eq_yes_iff x y).mp heq]
    | no =>
      have hne : x ≠ y := fun h => by
        have := (tyEq_eq_yes_iff x y).mpr h; rw [heq] at this; cases this
      simp [hne, tyMem_eq_yes_iff x ys]

theorem mem_tysToList_tyInsert (x y : HTy) (l : Tys) :
    x ∈ tysToList (tyInsert y l) ↔ x = y ∨ x ∈ tysToList l := by
  unfold tyInsert
  cases h : tyMem y l with
  | yes =>
    have hy := (tyMem_eq_yes_iff y l).mp h
    exact ⟨Or.inr, fun h1 => h1.elim (fun heq => heq ▸ hy) id⟩
  | no => simp [tysToList]

theorem nodup_tyInsert (y : HTy) {l : Tys} (hnd : (tysToList l).Nodup) :
    (tysToList (tyInsert y l)).Nodup := by
  unfold tyInsert
  cases h : tyMem y l with
  | yes => exact hnd
  | no =>
    have hnm : y ∉ tysToList l := fun hm => by
      have := (tyMem_eq_yes_iff y l).mpr hm; rw [h] at this; cases this
    exact List.nodup_cons.mpr ⟨hnm, hnd⟩

theorem mem_tysToList_tyUnion (x : HTy) : ∀ (l1 l2 : Tys),
    x ∈ tysToList (tyUnion l1 l2) ↔ x ∈ tysToList l1 ∨ x ∈ tysToList l2
  | .tynil, l2 => by simp [tyUnion, tysToList]
  | .tycons h t, l2 => by
    simp only [tyUnion, tysToList, List.mem_cons, mem_tysToList_tyInsert, mem_tysToList_tyUnion x t l2]
    tauto

theorem nodup_tyUnion : ∀ (l1 : Tys) {l2 : Tys}, (tysToList l2).Nodup →
    (tysToList (tyUnion l1 l2)).Nodup
  | .tynil, _, hnd2 => hnd2
  | .tycons h t, _, hnd2 => nodup_tyInsert h (nodup_tyUnion t hnd2)

theorem tySubset_eq_yes_iff : ∀ (l1 l2 : Tys),
    tySubset l1 l2 = .yes ↔ ∀ x ∈ tysToList l1, x ∈ tysToList l2
  | .tynil, _ => by simp [tySubset, tysToList]
  | .tycons h t, l2 => by
    simp only [tySubset, tysToList, List.mem_cons]
    cases hm : tyMem h l2 with
    | no =>
      have hnm : h ∉ tysToList l2 := fun h1 => by
        have := (tyMem_eq_yes_iff h l2).mpr h1; rw [hm] at this; cases this
      simp only [reduceCtorEq, false_iff, not_forall]
      exact ⟨h, Or.inl rfl, hnm⟩
    | yes =>
      have hhl2 := (tyMem_eq_yes_iff h l2).mp hm
      rw [tySubset_eq_yes_iff t l2]
      constructor
      · intro hall x hx; rcases hx with rfl | hx; exact hhl2; exact hall x hx
      · intro hall x hx; exact hall x (Or.inr hx)

theorem tyLength_val : ∀ ts : Tys, val (tyLength ts) = (tysToList ts).length
  | .tynil => rfl
  | .tycons _ xs => by simp [tyLength, tysToList, val_natInc, tyLength_val xs]

theorem tyLength_canon : ∀ ts : Tys, Canon (tyLength ts)
  | .tynil => .nz
  | .tycons _ xs => canon_natInc (tyLength_canon xs)

/- `tyvars` and `typeVarsInTerm` produce nodup lists of `.Tyvar`s matching OpenTheory `typeVariables`. -/
mutual
theorem tyvars_nodup : ∀ ty : HTy, (tysToList (tyvars ty)).Nodup
  | .Tyvar _ => by simp [tyvars, tysToList]
  | .Tyapp _ args => tyvarsList_nodup args

theorem tyvarsList_nodup : ∀ ts : Tys, (tysToList (tyvarsList ts)).Nodup
  | .tynil => by simp [tyvarsList, tysToList]
  | .tycons a rest => nodup_tyUnion (tyvars a) (tyvarsList_nodup rest)
end

mutual
theorem tyvars_only_var : ∀ (ty : HTy) (x : HTy), x ∈ tysToList (tyvars ty) → ∃ n, x = .Tyvar n
  | .Tyvar n, x, hx => by simp [tyvars, tysToList] at hx; exact ⟨n, hx⟩
  | .Tyapp _ args, x, hx => tyvarsList_only_var args x hx

theorem tyvarsList_only_var : ∀ (ts : Tys) (x : HTy), x ∈ tysToList (tyvarsList ts) → ∃ n, x = .Tyvar n
  | .tynil, _, hx => by simp [tyvarsList, tysToList] at hx
  | .tycons a rest, x, hx => by
    simp only [tyvarsList, mem_tysToList_tyUnion] at hx
    exact hx.elim (tyvars_only_var a x) (tyvarsList_only_var rest x)
end

mutual
theorem mem_tyvars_iff_typeVariables (ρ : SymEnv) :
    ∀ (ty : HTy) (n : Str),
      (.Tyvar n) ∈ tysToList (tyvars ty) ↔ toOTVarName n ∈ (toOTTy ρ ty).typeVariables
  | .Tyvar m, n => by
    simp only [tyvars, tysToList, List.mem_singleton, RuleModuleComparisonLaws.Ty.Tyvar.injEq,
      toOTTy, OpenTheory.Ty.typeVariables, Finset.mem_singleton]
    exact ⟨congrArg toOTVarName, fun h => toOTVarName_injective h⟩
  | .Tyapp op args, n => by
    simp only [tyvars, toOTTy, OpenTheory.Ty.typeVariables]
    exact mem_tyvarsList_iff_typeVariables ρ args n

theorem mem_tyvarsList_iff_typeVariables (ρ : SymEnv) :
    ∀ (ts : Tys) (n : Str),
      (.Tyvar n) ∈ tysToList (tyvarsList ts) ↔
        toOTVarName n ∈ OpenTheory.Ty.typeVariablesList (toOTTyList ρ ts)
  | .tynil, n => by simp [tyvarsList, tysToList, toOTTyList, OpenTheory.Ty.typeVariablesList]
  | .tycons a rest, n => by
    simp only [tyvarsList, mem_tysToList_tyUnion, toOTTyList, OpenTheory.Ty.typeVariablesList,
      Finset.mem_union, mem_tyvars_iff_typeVariables ρ a n, mem_tyvarsList_iff_typeVariables ρ rest n]
end

theorem typeVarsInTerm_nodup (t : HTerm) : (tysToList (typeVarsInTerm t)).Nodup := by
  induction t with
  | Var _ ty | Const _ ty => exact tyvars_nodup ty
  | Comb s u _ ihu => exact nodup_tyUnion _ ihu
  | Abs v bod _ ihb =>
    cases v with
    | Var _ ty => exact nodup_tyUnion _ ihb
    | Const _ _ | Comb _ _ | Abs _ _ => simp [typeVarsInTerm, tysToList]

theorem typeVarsInTerm_only_var (t : HTerm) :
    ∀ x ∈ tysToList (typeVarsInTerm t), ∃ n, x = .Tyvar n := by
  induction t with
  | Var _ ty | Const _ ty => exact tyvars_only_var ty
  | Comb s u ihs ihu =>
    intro x hx
    simp only [typeVarsInTerm, mem_tysToList_tyUnion] at hx
    exact hx.elim (ihs x) (ihu x)
  | Abs v bod _ ihb =>
    cases v with
    | Var _ ty =>
      intro x hx
      simp only [typeVarsInTerm, mem_tysToList_tyUnion] at hx
      exact hx.elim (tyvars_only_var ty x) (ihb x)
    | Const _ _ | Comb _ _ | Abs _ _ => simp [typeVarsInTerm, tysToList]

theorem mem_typeVarsInTerm_iff_aux (ρ : SymEnv) :
    ∀ (t : HTerm) (bs : List Key) (src : SourceTerm) (n : Str),
      toOTSource? ρ t = some src →
      (∀ k ∈ bs, ∀ m, (.Tyvar m) ∈ tysToList (tyvars k.2) → toOTVarName m ∈ (toOTTy ρ k.2).typeVariables) →
      ((.Tyvar n) ∈ tysToList (typeVarsInTerm t) ↔
        (toOTVarName n ∈ (src.toDB (bs.map (toOTKey ρ))).typeVariables ∨
         ∃ k ∈ bs, vfreeIn (.Var k.1 k.2) t = .yes ∧ (.Tyvar n) ∈ tysToList (tyvars k.2))) := by
  intro t
  induction t with
  | Const c ty =>
    intro bs src n hsrc _
    simp only [toOTSource?, Option.some.injEq] at hsrc; subst hsrc
    simp only [typeVarsInTerm, mem_tyvars_iff_typeVariables ρ ty n, SourceTerm.toDB,
      DBTerm.typeVariables, vfreeIn]
    constructor
    · exact Or.inl
    · rintro (h | ⟨k, _, hv, _⟩)
      · exact h
      · have := (tmEq_eq_yes_iff _ _).mp hv; cases this
  | Var m ty =>
    intro bs src n hsrc _
    simp only [toOTSource?, Option.some.injEq] at hsrc; subst hsrc
    simp only [typeVarsInTerm, SourceTerm.toDB]
    have hloc := locate_eq_boundIndex ρ (m, ty) bs
    cases hl : locate (m, ty) bs with
    | bound i =>
      rw [hl] at hloc
      rw [show (⟨toOTVarName m, toOTTy ρ ty⟩ : SourceVar) = toOTKey ρ (m, ty) from rfl, hloc]
      simp only [DBTerm.typeVariables, Finset.notMem_empty, false_or]
      have hmem : (m, ty) ∈ bs := by
        have aux_mem : ∀ (l : List Key) (j : Nat), locate (m, ty) l = .bound j → (m, ty) ∈ l := by
          intro l
          induction l with
          | nil => intro _ h; cases h
          | cons hd tl ih =>
            intro j hj
            simp only [locate] at hj
            by_cases h : (m, ty) = hd
            · rw [h]; exact List.mem_cons_self
            · simp only [h, ↓reduceIte] at hj
              cases hsub : locate (m, ty) tl with
              | free _ => rw [hsub] at hj; cases hj
              | bound j' => exact List.mem_cons_of_mem _ (ih j' hsub)
        exact aux_mem bs i hl
      constructor
      · intro htv
        exact ⟨(m, ty), hmem, (tmEq_eq_yes_iff _ _).mpr rfl, htv⟩
      · rintro ⟨k, _, hv, htv⟩
        have heq := (tmEq_eq_yes_iff _ _).mp hv
        have hk2 : k.2 = ty := by cases heq; rfl
        rwa [hk2] at htv
    | free k' =>
      rw [hl] at hloc
      obtain ⟨rfl, hnone⟩ := hloc
      rw [show (⟨toOTVarName m, toOTTy ρ ty⟩ : SourceVar) = toOTKey ρ (m, ty) from rfl, hnone]
      simp only [DBTerm.typeVariables, toOTKey, mem_tyvars_iff_typeVariables ρ ty n]
      constructor
      · exact Or.inl
      · rintro (h | ⟨k, _, hv, htv⟩)
        · exact h
        · have heq := (tmEq_eq_yes_iff _ _).mp hv
          have hk2 : k.2 = ty := by cases heq; rfl
          rw [hk2] at htv
          exact (mem_tyvars_iff_typeVariables ρ ty n).mp htv
  | Comb f x ihf ihx =>
    intro bs src n hsrc htriv
    simp only [toOTSource?, bind, Option.bind] at hsrc
    cases hsf : toOTSource? ρ f with
    | none => simp [hsf] at hsrc
    | some sf =>
      rw [hsf] at hsrc
      cases hsx : toOTSource? ρ x with
      | none => simp [hsx] at hsrc
      | some sx =>
        simp only [hsx, pure, Option.some.injEq] at hsrc; subst hsrc
        have hf := ihf bs sf n hsf htriv
        have hx := ihx bs sx n hsx htriv
        simp only [typeVarsInTerm, mem_tysToList_tyUnion, SourceTerm.toDB, DBTerm.typeVariables,
          Finset.mem_union, hf, hx, vfreeIn]
        constructor
        · rintro ((h | ⟨k, hkm, hvf, htv⟩) | (h | ⟨k, hkm, hvx, htv⟩))
          · exact Or.inl (Or.inl h)
          · exact Or.inr ⟨k, hkm, by simp [hvf], htv⟩
          · exact Or.inl (Or.inr h)
          · refine Or.inr ⟨k, hkm, ?_, htv⟩
            cases hvf : vfreeIn (.Var k.1 k.2) f <;> simp [hvx]
        · rintro ((h | h) | ⟨k, hkm, hv, htv⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl h)
          · cases hvf : vfreeIn (.Var k.1 k.2) f with
            | yes => exact Or.inl (Or.inr ⟨k, hkm, hvf, htv⟩)
            | no => rw [hvf] at hv; exact Or.inr (Or.inr ⟨k, hkm, hv, htv⟩)
  | Abs bv bod _ ihb =>
    intro bs src n hsrc htriv
    cases bv with
    | Const _ _ | Comb _ _ | Abs _ _ => simp [toOTSource?] at hsrc
    | Var m ty =>
      simp only [toOTSource?, bind, Option.bind] at hsrc
      cases hsb : toOTSource? ρ bod with
      | none => simp [hsb] at hsrc
      | some sb =>
        simp only [hsb, pure, Option.some.injEq] at hsrc; subst hsrc
        have hmap_k : (⟨toOTVarName m, toOTTy ρ ty⟩ :: bs.map (toOTKey ρ)) =
            ((m, ty) :: bs).map (toOTKey ρ) := rfl
        have hb := ihb ((m, ty) :: bs) sb n hsb (fun k _ m' hm' => (mem_tyvars_iff_typeVariables ρ k.2 m').mp hm')
        simp only [typeVarsInTerm, mem_tysToList_tyUnion, SourceTerm.toDB, hmap_k,
          DBTerm.typeVariables, Finset.mem_union, mem_tyvars_iff_typeVariables ρ ty n, hb, vfreeIn]
        constructor
        · rintro (ht | (h | ⟨k, hkm, hvb, htv⟩))
          · exact Or.inl (Or.inl ht)
          · exact Or.inl (Or.inr h)
          · rcases List.mem_cons.mp hkm with rfl | htl
            · exact Or.inl (Or.inl ((mem_tyvars_iff_typeVariables ρ ty n).mp htv))
            · by_cases heq : k = (m, ty)
              · subst heq; exact Or.inl (Or.inl ((mem_tyvars_iff_typeVariables ρ ty n).mp htv))
              · have hno : tmEq (.Var k.1 k.2) (.Var m ty) = .no := by
                  cases hc : tmEq (.Var k.1 k.2) (.Var m ty) with
                  | yes =>
                    have := (tmEq_eq_yes_iff _ _).mp hc
                    cases this; exact absurd rfl heq
                  | no => rfl
                exact Or.inr ⟨k, htl, by simp [hno, hvb], htv⟩
        · rintro ((ht | h) | ⟨k, hkm, hv, htv⟩)
          · exact Or.inl ht
          · exact Or.inr (Or.inl h)
          · cases hc : tmEq (.Var k.1 k.2) (.Var m ty) with
            | yes => rw [hc] at hv; cases hv
            | no =>
              rw [hc] at hv
              exact Or.inr (Or.inr ⟨k, List.mem_cons_of_mem _ hkm, hv, htv⟩)

/-- At `bs = []`, `typeVarsInTerm t` computes the exact OpenTheory `DBTerm.typeVariables`! -/
theorem mem_typeVarsInTerm_iff (ρ : SymEnv) {t : HTerm} {src : SourceTerm}
    (hsrc : toOTSource? ρ t = some src) (n : Str) :
    (.Tyvar n) ∈ tysToList (typeVarsInTerm t) ↔ toOTVarName n ∈ (src.toDB []).typeVariables := by
  simpa using mem_typeVarsInTerm_iff_aux ρ t [] src n hsrc (fun _ h => by cases h)

/-- One-way type matching `tyMatch` soundness: if `tyMatch g ty b = .ok b'`, then `b'` extends
`b` on `b`'s keys and `typeSubst b' g = ty`. -/
def TyPairsExtends (b b' : TyPairs) : Prop :=
  ∀ k v, typLookup k b = some v → typLookup k b' = some v

theorem tyPairsExtends_refl (b : TyPairs) : TyPairsExtends b b := fun _ _ h => h

theorem tyPairsExtends_trans {a b c : TyPairs} (h1 : TyPairsExtends a b) (h2 : TyPairsExtends b c) :
    TyPairsExtends a c := fun k v hk => h2 k v (h1 k v hk)

theorem typRevAssocD_eq_of_typLookup {k val d : HTy} {b : TyPairs}
    (h : typLookup k b = some val) : typRevAssocD k b d = val := by
  induction b with
  | nil => cases h
  | cons v k2 xs ih =>
    simp only [typLookup, typRevAssocD] at h ⊢
    cases heq : tyEq k2 k with
    | yes => rw [heq] at h; exact Option.some.inj h
    | no => rw [heq] at h; exact ih h

mutual
theorem tyMatch_sound : ∀ (g ty : HTy) (b b' : TyPairs),
    tyMatch g ty b = .ok b' → TyPairsExtends b b' ∧ ∀ b2, TyPairsExtends b' b2 → typeSubst b2 g = ty
  | .Tyvar v, ty, b, b', h => by
    simp only [tyMatch] at h
    cases hl : typLookup (.Tyvar v) b with
    | none =>
      rw [hl] at h
      simp only [MatchR.ok.injEq] at h; subst h
      refine ⟨?_, ?_⟩
      · intro k val hk
        simp only [typLookup]
        cases heq : tyEq (.Tyvar v) k with
        | yes =>
          have hkv := (tyEq_eq_yes_iff _ _).mp heq
          subst hkv; rw [hl] at hk; cases hk
        | no => exact hk
      · intro b2 hext
        have hlook : typLookup (.Tyvar v) b2 = some ty :=
          hext (.Tyvar v) ty (by simp [typLookup, tyEq_refl])
        exact typRevAssocD_eq_of_typLookup hlook
    | some x =>
      rw [hl] at h
      cases heq : tyEq x ty with
      | no => simp [heq] at h
      | yes =>
        simp only [heq, MatchR.ok.injEq] at h; subst h
        have hxt := (tyEq_eq_yes_iff x ty).mp heq
        subst hxt
        exact ⟨tyPairsExtends_refl b, fun b2 hext => typRevAssocD_eq_of_typLookup (hext (.Tyvar v) x hl)⟩
  | .Tyapp _ _, .Tyvar _, _, _, h => by simp [tyMatch] at h
  | .Tyapp n pa, .Tyapp m ta, b, b', h => by
    simp only [tyMatch] at h
    cases hs : strEq n m with
    | no => rw [hs] at h; cases h
    | yes =>
      rw [hs] at h
      have hnm := (strEq_eq_yes_iff n m).mp hs
      subst hnm
      obtain ⟨hext, hsub⟩ := tyMatchList_sound pa ta b b' h
      exact ⟨hext, fun b2 hext2 => congrArg (RuleModuleComparisonLaws.Ty.Tyapp n) (hsub b2 hext2)⟩

theorem tyMatchList_sound : ∀ (ps ts : Tys) (b b' : TyPairs),
    tyMatchList ps ts b = .ok b' →
      TyPairsExtends b b' ∧ ∀ b2, TyPairsExtends b' b2 → typeSubstList b2 ps = ts
  | .tynil, .tynil, b, b', h => by
    simp only [tyMatchList, MatchR.ok.injEq] at h; subst h
    exact ⟨tyPairsExtends_refl b, fun _ _ => rfl⟩
  | .tynil, .tycons _ _, _, _, h => by simp [tyMatchList] at h
  | .tycons _ _, .tynil, _, _, h => by simp [tyMatchList] at h
  | .tycons p ps, .tycons t ts, b, b', h => by
    simp only [tyMatchList] at h
    cases hm : tyMatch p t b with
    | fail => rw [hm] at h; cases h
    | ok bm =>
      rw [hm] at h
      obtain ⟨hext1, hsub1⟩ := tyMatch_sound p t b bm hm
      obtain ⟨hext2, hsub2⟩ := tyMatchList_sound ps ts bm b' h
      refine ⟨tyPairsExtends_trans hext1 hext2, fun b2 hext3 => ?_⟩
      exact congrArg₂ Tys.tycons (hsub1 b2 (tyPairsExtends_trans hext2 hext3)) (hsub2 b2 hext3)
end

theorem tyMatch_nil_sound {g ty : HTy} {b : TyPairs} (h : tyMatch g ty .nil = .ok b) :
    typeSubst b g = ty :=
  (tyMatch_sound g ty .nil b h).2 b (tyPairsExtends_refl b)

/-- `tySort` preserves membership, `Nodup`, and sorts in ascending `cmpType` order. -/
theorem mem_tysToList_tySortInsert (x y : HTy) : ∀ l : Tys,
    x ∈ tysToList (tySortInsert y l) ↔ x = y ∨ x ∈ tysToList l
  | .tynil => by simp [tySortInsert, tysToList]
  | .tycons z zs => by
    simp only [tySortInsert, tysToList, List.mem_cons]
    cases cmpType y z <;> simp [tysToList, mem_tysToList_tySortInsert x y zs]
    tauto

theorem mem_tysToList_tySort (x : HTy) : ∀ l : Tys,
    x ∈ tysToList (tySort l) ↔ x ∈ tysToList l
  | .tynil => by simp [tySort, tysToList]
  | .tycons h t => by simp [tySort, tysToList, mem_tysToList_tySortInsert, mem_tysToList_tySort x t]

theorem nodup_tySortInsert (y : HTy) : ∀ {l : Tys}, y ∉ tysToList l → (tysToList l).Nodup →
    (tysToList (tySortInsert y l)).Nodup
  | .tynil, _, _ => by simp [tySortInsert, tysToList]
  | .tycons z zs, hnm, hnd => by
    simp only [tysToList, List.mem_cons, not_or] at hnm
    simp only [tysToList, List.nodup_cons] at hnd
    unfold tySortInsert
    cases cmpType y z
    · exact List.nodup_cons.mpr ⟨by simp [tysToList, hnm.1, hnm.2], List.nodup_cons.mpr hnd⟩
    · exact List.nodup_cons.mpr ⟨by simp [tysToList, hnm.1, hnm.2], List.nodup_cons.mpr hnd⟩
    · refine List.nodup_cons.mpr ⟨?_, nodup_tySortInsert y hnm.2 hnd.2⟩
      rw [mem_tysToList_tySortInsert]
      rintro (rfl | hz)
      · exact hnm.1 rfl
      · exact hnd.1 hz

theorem nodup_tySort : ∀ {l : Tys}, (tysToList l).Nodup → (tysToList (tySort l)).Nodup
  | .tynil, _ => by simp [tySort, tysToList]
  | .tycons h t, hnd => by
    simp only [tysToList, List.nodup_cons] at hnd
    exact nodup_tySortInsert h (by rw [mem_tysToList_tySort]; exact hnd.1) (nodup_tySort hnd.2)

theorem pairwise_tySortInsert (y : HTy) : ∀ {l : Tys},
    (tysToList l).Pairwise (fun a b => cmpType a b ≠ .gt) →
    (tysToList (tySortInsert y l)).Pairwise (fun a b => cmpType a b ≠ .gt)
  | .tynil, _ => by simp [tySortInsert, tysToList]
  | .tycons z zs, hp => by
    simp only [tysToList, List.pairwise_cons] at hp
    unfold tySortInsert
    cases hc : cmpType y z with
    | lt =>
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr hp⟩
      intro w hw
      simp only [tysToList, List.mem_cons] at hw
      rcases hw with rfl | hw
      · simp [hc]
      · have hzw := hp.1 w hw
        cases hzwc : cmpType z w with
        | lt => rw [strictOrd_cmpType.lt_trans y z w hc hzwc]; decide
        | eq =>
          have := (strictOrd_cmpType.eq_iff z w).mp hzwc; subst this; simp [hc]
        | gt => exact absurd hzwc hzw
    | eq =>
      have hyz := (strictOrd_cmpType.eq_iff y z).mp hc; subst hyz
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr hp⟩
      intro w hw
      simp only [tysToList, List.mem_cons] at hw
      rcases hw with rfl | hw
      · simp [strictOrd_cmpType.refl]
      · exact hp.1 w hw
    | gt =>
      refine List.pairwise_cons.mpr ⟨?_, pairwise_tySortInsert y hp.2⟩
      intro w hw
      rw [mem_tysToList_tySortInsert] at hw
      rcases hw with rfl | hw
      · have hzy := (strictOrd_cmpType.gt_iff w z).mp hc
        simp [hzy]
      · exact hp.1 w hw

theorem pairwise_tySort : ∀ l : Tys,
    (tysToList (tySort l)).Pairwise (fun a b => cmpType a b ≠ .gt)
  | .tynil => by simp [tySort, tysToList]
  | .tycons h t => pairwise_tySortInsert h (pairwise_tySort t)

/-- `cmpStr` agrees with `SourceOctets.encode` order on `decodeStr`. -/
theorem cmpStr_ne_gt_iff_encode_le (a b : Str) :
    cmpStr a b ≠ .gt ↔ SourceOctets.encode (decodeStr a) ≤ SourceOctets.encode (decodeStr b) := by
  rw [SourceOctets.encode_le_iff, cmpStr_refines]
  suffices ∀ u v : List UInt8, nativeCmp u v ≠ .gt ↔ ¬ (v < u) from this (decodeStr a) (decodeStr b)
  intro u
  induction u with
  | nil =>
    intro v
    cases v <;> simp [nativeCmp]
  | cons x xs ih =>
    intro v
    cases v with
    | nil =>
      have hlt : ([] : List UInt8) < x :: xs := List.nil_lt_cons x xs
      simp [nativeCmp, hlt]
    | cons y ys =>
      simp only [nativeCmp]
      rcases Nat.lt_trichotomy x.toNat y.toNat with hlt | heq | hgt
      · rw [Nat.compare_eq_lt.mpr hlt]
        have hxlt : x < y := hlt
        have hnot : ¬ (y :: ys < x :: xs) := by
          rw [List.cons_lt_cons_iff]
          rintro (hyx | ⟨rfl, _⟩)
          · exact Nat.lt_asymm hlt hyx
          · exact Nat.lt_irrefl _ hlt
        simp [hnot]
      · rw [Nat.compare_eq_eq.mpr heq]
        have hxy : x = y := UInt8.toNat_inj.mp heq
        subst hxy
        rw [ih ys]
        simp
      · rw [Nat.compare_eq_gt.mpr hgt]
        have hylt : y < x := hgt
        have hlt2 : y :: ys < x :: xs := List.cons_lt_cons_iff.mpr (Or.inl hylt)
        simp [hlt2]

/-! ## Section 6: Hypothesis Lists (`WTms`, `SortedAlpha`, `TermUnion`, `TermRemove`) -/

/-- Pure canonicalization helper for hypothesis sets. -/
def canonOf? (ρ : SymEnv) (t : HTerm) : Option CanonicalTerm :=
  (toOTSource? ρ t).bind SourceTerm.check

theorem WTerm.canonOf?_eq {ρ : SymEnv} {t : HTerm} (w : WTerm ρ t) :
    canonOf? ρ t = some w.canon := by
  simp [canonOf?, w.toSrc, w.checked]

/-- A hypothesis list is well-typed when every entry is a well-typed boolean term. -/
def WTms (ρ : SymEnv) (l : Tms) : Prop :=
  ∀ t ∈ tmsToList l, ∃ w : WTerm ρ t, w.htype = boolTy

/-- A hypothesis list is strictly ascending under `alphaorder` (`namedOrder []`). -/
def SortedAlpha (l : Tms) : Prop :=
  (tmsToList l).Pairwise (fun a b => namedOrder [] a b = some .lt)

/-- Extensional `Finset CanonicalTerm` represented by a hypothesis list. -/
def toHypFinset (ρ : SymEnv) : Tms → Finset CanonicalTerm
  | .tmnil => ∅
  | .tmcons h t =>
    match canonOf? ρ h with
    | some c => insert c (toHypFinset ρ t)
    | none => toHypFinset ρ t

theorem mem_toHypFinset_iff {ρ : SymEnv} {l : Tms} (hl : WTms ρ l) (c : CanonicalTerm) :
    c ∈ toHypFinset ρ l ↔ ∃ t ∈ tmsToList l, canonOf? ρ t = some c := by
  induction l with
  | tmnil => simp [toHypFinset, tmsToList]
  | tmcons h t ih =>
    obtain ⟨wh, _⟩ := hl h (by simp [tmsToList])
    have ht : WTms ρ t := fun x hx => hl x (by simp [tmsToList, hx])
    simp only [toHypFinset, wh.canonOf?_eq, Finset.mem_insert, ih ht, tmsToList, List.mem_cons]
    constructor
    · rintro (rfl | ⟨x, hxm, hxc⟩)
      · exact ⟨h, Or.inl rfl, wh.canonOf?_eq⟩
      · exact ⟨x, Or.inr hxm, hxc⟩
    · rintro ⟨x, rfl | hxm, hxc⟩
      · exact Or.inl (Option.some.inj (hxc.symm.trans wh.canonOf?_eq))
      · exact Or.inr ⟨x, hxm, hxc⟩

theorem namedOrder_total_of_validBinders {a b : HTerm} (ha : ValidBinders a) (hb : ValidBinders b) :
    ∃ o, namedOrder [] a b = some o := by
  obtain ⟨sca, hpa⟩ := prepare_isSome_of_validBinders [] ha
  obtain ⟨scb, hpb⟩ := prepare_isSome_of_validBinders [] hb
  exact ⟨order sca scb, prepared_order [] a b hpa hpb⟩

/-! Note: `namedOrder` short-circuits on mismatched head constructors (`Const < Var < Comb < Abs`),
so we state `namedOrder` order laws explicitly for `ValidBinders` terms (which `WTms` always gives). -/
theorem namedOrder_lt_trans_vb {a b c : HTerm}
    (ha : ValidBinders a) (hb : ValidBinders b) (hc : ValidBinders c)
    (hab : namedOrder [] a b = some .lt) (hbc : namedOrder [] b c = some .lt) :
    namedOrder [] a c = some .lt := by
  obtain ⟨sca, hpa⟩ := prepare_isSome_of_validBinders [] ha
  obtain ⟨scb, hpb⟩ := prepare_isSome_of_validBinders [] hb
  obtain ⟨scc, hpc⟩ := prepare_isSome_of_validBinders [] hc
  rw [prepared_order [] a b hpa hpb, Option.some.injEq] at hab
  rw [prepared_order [] b c hpb hpc, Option.some.injEq] at hbc
  rw [prepared_order [] a c hpa hpc, Option.some.injEq]
  exact strictOrd_scopedOrder.lt_trans sca scb scc hab hbc

theorem namedOrder_eq_lt_vb {a b c : HTerm}
    (ha : ValidBinders a) (hb : ValidBinders b) (hc : ValidBinders c)
    (hab : namedOrder [] a b = some .eq) (hbc : namedOrder [] b c = some .lt) :
    namedOrder [] a c = some .lt := by
  obtain ⟨sca, hpa⟩ := prepare_isSome_of_validBinders [] ha
  obtain ⟨scb, hpb⟩ := prepare_isSome_of_validBinders [] hb
  obtain ⟨scc, hpc⟩ := prepare_isSome_of_validBinders [] hc
  rw [prepared_order [] a b hpa hpb, Option.some.injEq, order_eq_iff] at hab
  rw [prepared_order [] b c hpb hpc, Option.some.injEq] at hbc
  rw [prepared_order [] a c hpa hpc, Option.some.injEq, hab]
  exact hbc

theorem namedOrder_gt_iff_vb {a b : HTerm} (ha : ValidBinders a) (hb : ValidBinders b) :
    namedOrder [] a b = some .gt ↔ namedOrder [] b a = some .lt := by
  obtain ⟨sca, hpa⟩ := prepare_isSome_of_validBinders [] ha
  obtain ⟨scb, hpb⟩ := prepare_isSome_of_validBinders [] hb
  rw [prepared_order [] a b hpa hpb, prepared_order [] b a hpb hpa,
    Option.some.injEq, Option.some.injEq]
  exact strictOrd_scopedOrder.gt_iff sca scb

theorem namedOrder_eq_iff_canon_eq {ρ : SymEnv} {a b : HTerm} (wa : WTerm ρ a) (wb : WTerm ρ b) :
    namedOrder [] a b = some .eq ↔ wa.canon = wb.canon := by
  rw [alphaorder_eq_iff_toDB ρ wa.toSrc wb.toSrc, wa.toDB_eq, wb.toDB_eq]
  exact ⟨CanonicalTerm.ext_term, congrArg CanonicalTerm.term⟩

theorem WTms.validBinders {ρ : SymEnv} {l : Tms} (hl : WTms ρ l) {t : HTerm} (hm : t ∈ tmsToList l) :
    ValidBinders t := by
  obtain ⟨w, _⟩ := hl t hm
  exact w.validBinders

/-- `TermUnion` preserves `WTms`, `SortedAlpha`, and computes the exact canonical `Finset` union! -/
theorem termUnion_sound {ρ : SymEnv} {a b r : Tms} (hu : TermUnion a b r)
    (ha : WTms ρ a) (hb : WTms ρ b) (hsa : SortedAlpha a) (hsb : SortedAlpha b) :
    WTms ρ r ∧ SortedAlpha r ∧ toHypFinset ρ r = toHypFinset ρ a ∪ toHypFinset ρ b ∧
    (∀ x ∈ tmsToList r, x ∈ tmsToList a ∨ x ∈ tmsToList b) := by
  induction hu with
  | @nilL l2 =>
    exact ⟨hb, hsb, by simp [toHypFinset], fun x hx => Or.inr hx⟩
  | @nilR h t =>
    exact ⟨ha, hsa, by simp [toHypFinset], fun x hx => Or.inl hx⟩
  | @consEq h1 h2 t1 t2 r' heq hu' ih =>
    have ha' : WTms ρ t1 := fun x hx => ha x (by simp [tmsToList, hx])
    have hb' : WTms ρ t2 := fun x hx => hb x (by simp [tmsToList, hx])
    obtain ⟨wh1, hb1⟩ := ha h1 (by simp [tmsToList])
    obtain ⟨wh2, hb2⟩ := hb h2 (by simp [tmsToList])
    simp only [SortedAlpha, tmsToList, List.pairwise_cons] at hsa hsb
    obtain ⟨hwr, hsr, hfin, hmem⟩ := ih ha' hb' hsa.2 hsb.2
    have hcanon : wh1.canon = wh2.canon := (namedOrder_eq_iff_canon_eq wh1 wh2).mp heq
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [tmsToList, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨wh1, hb1⟩
      · exact hwr x hx
    · refine List.pairwise_cons.mpr ⟨?_, hsr⟩
      intro y hy
      rcases hmem y hy with hya | hyb
      · exact hsa.1 y hya
      · exact namedOrder_eq_lt_vb wh1.validBinders wh2.validBinders (hb'.validBinders hyb) heq (hsb.1 y hyb)
    · simp only [toHypFinset, wh1.canonOf?_eq, wh2.canonOf?_eq, hfin, hcanon]
      ext c; simp
    · intro x hx
      simp only [tmsToList, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Or.inl (by simp [tmsToList])
      · rcases hmem x hx with h1' | h2'
        · exact Or.inl (by simp [tmsToList, h1'])
        · exact Or.inr (by simp [tmsToList, h2'])
  | @consLt h1 h2 t1 t2 r' hlt hu' ih =>
    have ha' : WTms ρ t1 := fun x hx => ha x (by simp [tmsToList, hx])
    obtain ⟨wh1, hb1⟩ := ha h1 (by simp [tmsToList])
    obtain ⟨wh2, hb2⟩ := hb h2 (by simp [tmsToList])
    simp only [SortedAlpha, tmsToList, List.pairwise_cons] at hsa hsb
    obtain ⟨hwr, hsr, hfin, hmem⟩ := ih ha' hb hsa.2 (List.pairwise_cons.mpr hsb)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [tmsToList, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨wh1, hb1⟩
      · exact hwr x hx
    · refine List.pairwise_cons.mpr ⟨?_, hsr⟩
      intro y hy
      rcases hmem y hy with hya | hyb
      · exact hsa.1 y hya
      · simp only [tmsToList, List.mem_cons] at hyb
        rcases hyb with rfl | hyb
        · exact hlt
        · exact namedOrder_lt_trans_vb wh1.validBinders wh2.validBinders (hb.validBinders (by simp [tmsToList, hyb])) hlt (hsb.1 y hyb)
    · simp only [toHypFinset, wh1.canonOf?_eq, hfin]
      ext c; simp
    · intro x hx
      simp only [tmsToList, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Or.inl (by simp [tmsToList])
      · rcases hmem x hx with h1' | h2'
        · exact Or.inl (by simp [tmsToList, h1'])
        · exact Or.inr h2'
  | @consGt h1 h2 t1 t2 r' hgt hu' ih =>
    have hb' : WTms ρ t2 := fun x hx => hb x (by simp [tmsToList, hx])
    obtain ⟨wh1, hb1⟩ := ha h1 (by simp [tmsToList])
    obtain ⟨wh2, hb2⟩ := hb h2 (by simp [tmsToList])
    have hlt21 : namedOrder [] h2 h1 = some .lt :=
      (namedOrder_gt_iff_vb wh1.validBinders wh2.validBinders).mp hgt
    simp only [SortedAlpha, tmsToList, List.pairwise_cons] at hsa hsb
    obtain ⟨hwr, hsr, hfin, hmem⟩ := ih ha hb' (List.pairwise_cons.mpr hsa) hsb.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [tmsToList, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨wh2, hb2⟩
      · exact hwr x hx
    · refine List.pairwise_cons.mpr ⟨?_, hsr⟩
      intro y hy
      rcases hmem y hy with hya | hyb
      · simp only [tmsToList, List.mem_cons] at hya
        rcases hya with rfl | hya
        · exact hlt21
        · exact namedOrder_lt_trans_vb wh2.validBinders wh1.validBinders (ha.validBinders (by simp [tmsToList, hya])) hlt21 (hsa.1 y hya)
      · exact hsb.1 y hyb
    · simp only [toHypFinset, wh2.canonOf?_eq, hfin]
      ext c; simp
    · intro x hx
      simp only [tmsToList, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Or.inr (by simp [tmsToList])
      · rcases hmem x hx with h1' | h2'
        · exact Or.inl h1'
        · exact Or.inr (by simp [tmsToList, h2'])

/-- `TermRemove` preserves `WTms`, `SortedAlpha`, and computes exact `Finset.erase` on `SortedAlpha` lists! -/
theorem termRemove_sound {ρ : SymEnv} {t : HTerm} {l r : Tms} (hr : TermRemove t l r)
    (wt : WTerm ρ t) (hl : WTms ρ l) (hsl : SortedAlpha l) :
    WTms ρ r ∧ SortedAlpha r ∧ toHypFinset ρ r = (toHypFinset ρ l).erase wt.canon ∧
    (∀ x ∈ tmsToList r, x ∈ tmsToList l) := by
  induction hr with
  | nil => exact ⟨hl, hsl, by simp [toHypFinset], fun _ h => h⟩
  | @consGt s ss r' hgt hr' ih =>
    obtain ⟨ws, hbs⟩ := hl s (by simp [tmsToList])
    have hl' : WTms ρ ss := fun x hx => hl x (by simp [tmsToList, hx])
    simp only [SortedAlpha, tmsToList, List.pairwise_cons] at hsl
    obtain ⟨hwr, hsr, hfin, hsub⟩ := ih hl' hsl.2
    have hne : ws.canon ≠ wt.canon := by
      intro heq
      have hord := (namedOrder_eq_iff_canon_eq wt ws).mpr heq.symm
      rw [hgt] at hord; cases hord
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [tmsToList, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨ws, hbs⟩
      · exact hwr x hx
    · exact List.pairwise_cons.mpr ⟨fun y hy => hsl.1 y (hsub y hy), hsr⟩
    · simp only [toHypFinset, ws.canonOf?_eq, hfin]
      exact (Finset.erase_insert_of_ne hne).symm
    · intro x hx
      simp only [tmsToList, List.mem_cons] at hx ⊢
      exact hx.imp id (hsub x)
  | @consEq s ss heq =>
    obtain ⟨ws, _⟩ := hl s (by simp [tmsToList])
    have hl' : WTms ρ ss := fun x hx => hl x (by simp [tmsToList, hx])
    simp only [SortedAlpha, tmsToList, List.pairwise_cons] at hsl
    have hceq : wt.canon = ws.canon := (namedOrder_eq_iff_canon_eq wt ws).mp heq
    have hnotmem : wt.canon ∉ toHypFinset ρ ss := by
      rw [mem_toHypFinset_iff hl']
      rintro ⟨y, hym, hyc⟩
      obtain ⟨wy, _⟩ := hl' y hym
      have hwy : wy.canon = wt.canon := Option.some.inj (wy.canonOf?_eq.symm.trans hyc)
      have hlt := hsl.1 y hym
      have hord := (namedOrder_eq_iff_canon_eq ws wy).mpr (hceq.symm.trans hwy.symm)
      rw [hlt] at hord; cases hord
    refine ⟨hl', hsl.2, ?_, fun x hx => List.mem_cons_of_mem _ hx⟩
    simp only [toHypFinset, ws.canonOf?_eq, ← hceq]
    exact (Finset.erase_insert hnotmem).symm
  | @consLt s ss hlt =>
    obtain ⟨ws, _⟩ := hl s (by simp [tmsToList])
    simp only [SortedAlpha, tmsToList, List.pairwise_cons] at hsl
    have hnotmem : wt.canon ∉ toHypFinset ρ (.tmcons s ss) := by
      rw [mem_toHypFinset_iff hl]
      rintro ⟨y, hym, hyc⟩
      obtain ⟨wy, _⟩ := hl y hym
      have hwy : wy.canon = wt.canon := Option.some.inj (wy.canonOf?_eq.symm.trans hyc)
      have hord_lt : namedOrder [] t y = some .lt := by
        simp only [tmsToList, List.mem_cons] at hym
        rcases hym with rfl | hym
        · exact hlt
        · exact namedOrder_lt_trans_vb wt.validBinders ws.validBinders wy.validBinders hlt (hsl.1 y hym)
      have hord_eq := (namedOrder_eq_iff_canon_eq wt wy).mpr hwy.symm
      rw [hord_lt] at hord_eq; cases hord_eq
    exact ⟨hl, List.pairwise_cons.mpr hsl, (Finset.erase_eq_of_notMem hnotmem).symm, fun _ h => h⟩

/-! ## Section 7: Substitutions (`typeSubst`, `VsubstRec`, `InstRec`, `TermImage*`) -/

/-- Translate `TyPairs` to OpenTheory `(replacement, key)` pairs. -/
def toOTTyPairs (ρ : SymEnv) : TyPairs → List (OpenTheory.Ty × OpenTheory.Ty)
  | .nil => []
  | .cons val key rest => (toOTTy ρ val, toOTTy ρ key) :: toOTTyPairs ρ rest

theorem toOTTy_typRevAssocD_var (ρ : SymEnv) (n : Str) (i : TyPairs) :
    toOTTy ρ (typRevAssocD (.Tyvar n) i (.Tyvar n)) =
      variableType (toOTTyPairs ρ i) (toOTVarName n) := by
  induction i with
  | nil => rfl
  | cons val key rest ih =>
    simp only [typRevAssocD, toOTTyPairs]
    cases key with
    | Tyvar m =>
      simp only [toOTTy, variableType]
      cases heq : tyEq (.Tyvar m) (.Tyvar n) with
      | yes =>
        have hmn := (tyEq_eq_yes_iff (.Tyvar m) (.Tyvar n)).mp heq
        cases hmn; simp
      | no =>
        have hne : toOTVarName n ≠ toOTVarName m := fun h => by
          have hm : n = m := toOTVarName_injective h
          subst hm
          have := (tyEq_eq_yes_iff (.Tyvar n) (.Tyvar n)).mpr rfl
          rw [heq] at this; cases this
        simp [hne, ih]
    | Tyapp op args =>
      have hno : tyEq (.Tyapp op args) (.Tyvar n) = .no := by
        cases hc : tyEq (.Tyapp op args) (.Tyvar n) with
        | yes => have := (tyEq_eq_yes_iff _ _).mp hc; cases this
        | no => rfl
      simp [hno, toOTTy, variableType, ih]

mutual
theorem toOTTy_typeSubst (ρ : SymEnv) (i : TyPairs) :
    ∀ ty : HTy, toOTTy ρ (typeSubst i ty) = (typeSubstitution (toOTTyPairs ρ i)).apply (toOTTy ρ ty)
  | .Tyvar n => by
    rw [SourceSubstitution.apply_type]
    simpa [typeSubst, toOTTy, typeAction] using toOTTy_typRevAssocD_var ρ n i
  | .Tyapp op args => by
    simp only [typeSubst, toOTTy, TypeSubst.apply_op]
    exact congrArg (OpenTheory.Ty.op (ρ.typeOp op)) (toOTTyList_typeSubstList ρ i args)

theorem toOTTyList_typeSubstList (ρ : SymEnv) (i : TyPairs) :
    ∀ ts : Tys, toOTTyList ρ (typeSubstList i ts) =
      (toOTTyList ρ ts).map (typeSubstitution (toOTTyPairs ρ i)).apply
  | .tynil => rfl
  | .tycons a rest => by
    simp only [typeSubstList, toOTTyList, List.map_cons, toOTTy_typeSubst ρ i a,
      toOTTyList_typeSubstList ρ i rest]
end

/-- Pure translation of `TmPairs` into OpenTheory `TermMaplet`s. -/
def checkSourceTerm? (ρ : SymEnv) (t : HTerm) : Option CheckedSourceTerm :=
  match toOTSource? ρ t with
  | none => none
  | some s =>
    match h : s.inferType with
    | some ty => some ⟨s, ty, h⟩
    | none => none

private theorem toOTSource?_eq_var_iff {ρ : SymEnv} {t : HTerm} {nm : OpenTheory.Name} {ty : OpenTheory.Ty}
    (h : toOTSource? ρ t = some (.var nm ty)) : ∃ n hty, t = .Var n hty := by
  cases t with
  | Var n hty => exact ⟨n, hty, rfl⟩
  | Const _ _ => simp [toOTSource?] at h
  | Comb f x =>
    simp only [toOTSource?, bind, Option.bind] at h
    cases hf : toOTSource? ρ f with
    | none => simp [hf] at h
    | some sf =>
      rw [hf] at h
      cases hx : toOTSource? ρ x <;> simp [hx] at h
  | Abs v b =>
    cases v with
    | Const _ _ | Comb _ _ | Abs _ _ => simp [toOTSource?] at h
    | Var _ _ =>
      simp only [toOTSource?, bind, Option.bind] at h
      cases hb : toOTSource? ρ b <;> simp [hb] at h

theorem checkSourceTerm?_eq_some_iff (ρ : SymEnv) (t : HTerm) (c : CheckedSourceTerm) :
    checkSourceTerm? ρ t = some c ↔ toOTSource? ρ t = some c.source := by
  unfold checkSourceTerm?
  cases hto : toOTSource? ρ t with
  | none => simp
  | some s =>
    simp only [Option.some.injEq]
    constructor
    · intro h
      split at h
      · rename_i ty hty
        have heq := Option.some.inj h
        rw [← heq]
      · cases h
    · intro hs; subst hs
      split
      · rename_i ty hty
        rcases c with ⟨cs, cty, hcty⟩
        have htyeq : ty = cty := Option.some.inj (hty.symm.trans hcty)
        subst htyeq
        rfl
      · rename_i hnone
        rw [c.checked] at hnone; cases hnone

theorem WTerm.checkSourceTerm?_eq {ρ : SymEnv} {t : HTerm} (w : WTerm ρ t) :
    checkSourceTerm? ρ t = some w.checkedSource :=
  (checkSourceTerm?_eq_some_iff ρ t w.checkedSource).mpr w.toSrc

theorem checkSourceTerm?_var (ρ : SymEnv) (n : Str) (ty : HTy) :
    checkSourceTerm? ρ (.Var n ty) = some (CheckedSourceTerm.ofVariable (toOTKey ρ (n, ty))) :=
  (checkSourceTerm?_eq_some_iff ρ (.Var n ty) _).mpr rfl

theorem applyDB_empty (d : DBTerm) : TermSubst.empty.applyDB d = d := by
  induction d with
  | const _ _ => simp [TermSubst.empty]
  | bound _ => simp [TermSubst.empty]
  | free w =>
    rw [TermSubst.applyDB_free_of_lookup_none TermSubst.empty w rfl]
    simp [TermSubst.empty, TypeSubst.applyVar]
  | app _ _ ihf ihx => rw [TermSubst.applyDB_app, ihf, ihx]
  | abs _ _ ihb =>
    rw [TermSubst.applyDB_abs, ihb]
    change DBTerm.abs (TypeSubst.empty.apply _) _ = _
    rw [TypeSubst.apply_empty]

def toOTMaplets? (ρ : SymEnv) : TmPairs → Option (List TermMaplet)
  | .nil => some []
  | .cons val key rest => do
    let cval ← checkSourceTerm? ρ val
    let skey ← toOTSource? ρ key
    let mrest ← toOTMaplets? ρ rest
    pure ((cval, skey) :: mrest)

/-- Every `TmPairs` whose entries are well-typed terms translates via `toOTMaplets?`. -/
def WTmPairs (ρ : SymEnv) : TmPairs → Prop
  | .nil => True
  | .cons val key rest => Nonempty (WTerm ρ val) ∧ Nonempty (WTerm ρ key) ∧ WTmPairs ρ rest

theorem toOTMaplets?_isSome_of_WTmPairs {ρ : SymEnv} {il : TmPairs} (hw : WTmPairs ρ il) :
    ∃ ms, toOTMaplets? ρ il = some ms := by
  induction il with
  | nil => exact ⟨[], rfl⟩
  | cons val key rest ih =>
    obtain ⟨⟨wval⟩, ⟨wkey⟩, hrest⟩ := hw
    obtain ⟨ms, hms⟩ := ih hrest
    exact ⟨(wval.checkedSource, wkey.src) :: ms, by
      simp [toOTMaplets?, wval.checkSourceTerm?_eq, wkey.toSrc, hms]⟩

theorem vsubstGood_admissible {ρ : SymEnv} {il : TmPairs} {ms : List TermMaplet}
    (hm : toOTMaplets? ρ il = some ms) (hg : vsubstGood il = .yes) :
    TermMapletsAdmissible ms := by
  induction il generalizing ms with
  | nil =>
    simp only [toOTMaplets?, Option.some.injEq] at hm; subst hm
    intro _ h; cases h
  | cons val key rest ih =>
    simp only [toOTMaplets?, bind, Option.bind] at hm
    cases hcv : checkSourceTerm? ρ val with
    | none => simp [hcv] at hm
    | some cval =>
      rw [hcv] at hm
      cases hsk : toOTSource? ρ key with
      | none => simp [hsk] at hm
      | some skey =>
        rw [hsk] at hm
        cases hmr : toOTMaplets? ρ rest with
        | none => simp [hmr] at hm
        | some mrest =>
          simp only [hmr, pure, Option.some.injEq] at hm; subst hm
          simp only [vsubstGood] at hg
          cases hpg : vsubstPairGood val key with
          | no => rw [hpg] at hg; cases hg
          | yes =>
            rw [hpg] at hg
            intro entry hmem
            rcases List.mem_cons.mp hmem with rfl | hmem
            · cases key with
              | Const _ _ | Comb _ _ | Abs _ _ => simp [vsubstPairGood] at hpg
              | Var n y =>
                simp only [vsubstPairGood] at hpg
                cases htv : typeOf? val with
                | none => simp [htv] at hpg
                | some tt =>
                  rw [htv] at hpg
                  have htt : tt = y := (tyEq_eq_yes_iff tt y).mp hpg
                  subst htt
                  simp only [toOTSource?, Option.some.injEq] at hsk; subst hsk
                  -- Connect `cval.ty` to `toOTTy ρ tt` via `inferType_eq_toOTTy_typeOf`!
                  have hsv : toOTSource? ρ val = some cval.source :=
                    (checkSourceTerm?_eq_some_iff ρ val cval).mp hcv
                  have hdbinf : (cval.source.toDB ([].map (toOTKey ρ))).inferType ([].map fun k : Key => toOTTy ρ k.2) = some cval.ty := by
                    simpa using (DBTerm.inferType_toDB [] cval.source).trans cval.checked
                  obtain ⟨hty, htv2, htyeq⟩ := inferType_eq_toOTTy_typeOf ρ val [] cval.source cval.ty hsv hdbinf
                  have heq_t : hty = tt := Option.some.inj (htv2.symm.trans htv)
                  subst heq_t
                  exact htyeq.symm
            · exact ih hmr hg entry hmem

theorem toOTMaplets?_vsFilter {ρ : SymEnv} {il : TmPairs} {ms : List TermMaplet}
    (hm : toOTMaplets? ρ il = some ms) (nv : Str) (tyv : HTy) :
    ∃ ms', toOTMaplets? ρ (vsFilter il (.Var nv tyv)) = some ms' ∧
      (termSubstitution ms').lookup (toOTKey ρ (nv, tyv)) = none ∧
      (∀ w, w ≠ toOTKey ρ (nv, tyv) → (termSubstitution ms').lookup w = (termSubstitution ms).lookup w) ∧
      (vsubstGood il = .yes → vsubstGood (vsFilter il (.Var nv tyv)) = .yes) := by
  induction il generalizing ms with
  | nil =>
    simp only [toOTMaplets?, Option.some.injEq] at hm; subst hm
    exact ⟨[], rfl, rfl, fun _ _ => rfl, fun _ => rfl⟩
  | cons val key rest ih =>
    simp only [toOTMaplets?, bind, Option.bind] at hm
    cases hcv : checkSourceTerm? ρ val with
    | none => simp [hcv] at hm
    | some cval =>
      rw [hcv] at hm
      cases hsk : toOTSource? ρ key with
      | none => simp [hsk] at hm
      | some skey =>
        rw [hsk] at hm
        cases hmr : toOTMaplets? ρ rest with
        | none => simp [hmr] at hm
        | some mrest =>
          simp only [hmr, pure, Option.some.injEq] at hm; subst hm
          obtain ⟨ms', hms', hlook_eq, hlook_ne, hgood'⟩ := ih hmr
          simp only [vsFilter]
          cases heq : tmEq key (.Var nv tyv) with
          | yes =>
            have hkv := (tmEq_eq_yes_iff _ _).mp heq; subst hkv
            simp only [toOTSource?, Option.some.injEq] at hsk; subst hsk
            refine ⟨ms', hms', hlook_eq, fun w hw => ?_, fun hg => ?_⟩
            · have hs : sourceVarSame (toOTKey ρ (nv, tyv)) w = false := by
                cases hc : sourceVarSame (toOTKey ρ (nv, tyv)) w with
                | false => rfl
                | true => exact absurd ((sourceVarSame_eq_true_iff _ _).mp hc).symm hw
              rw [hlook_ne w hw, lookup_termSubstitution, lookup_termSubstitution]
              simp only [termReplacement]
              rw [show (⟨toOTVarName nv, toOTTy ρ tyv⟩ : SourceVar) = toOTKey ρ (nv, tyv) from rfl, hs]
              rfl
            · simp only [vsubstGood] at hg
              cases hpg : vsubstPairGood val (.Var nv tyv) with
              | no => rw [hpg] at hg; cases hg
              | yes => rw [hpg] at hg; exact hgood' hg
          | no =>
            have hne_key : key ≠ .Var nv tyv := fun h => by
              have := (tmEq_eq_yes_iff _ _).mpr h; rw [heq] at this; cases this
            refine ⟨(cval, skey) :: ms', by simp [toOTMaplets?, hcv, hsk, hms'], ?_, fun w hw => ?_, fun hg => ?_⟩
            · cases hk : key with
              | Var m tym =>
                subst hk
                simp only [toOTSource?, Option.some.injEq] at hsk; subst hsk
                have hne_k : toOTKey ρ (m, tym) ≠ toOTKey ρ (nv, tyv) := fun h =>
                  hne_key (by have := toOTKey_injective ρ h; cases this; rfl)
                have hs : sourceVarSame (toOTKey ρ (m, tym)) (toOTKey ρ (nv, tyv)) = false := by
                  cases hc : sourceVarSame (toOTKey ρ (m, tym)) (toOTKey ρ (nv, tyv)) with
                  | false => rfl
                  | true => exact absurd ((sourceVarSame_eq_true_iff _ _).mp hc) hne_k
                rw [lookup_termSubstitution]
                simp only [termReplacement]
                rw [show (⟨toOTVarName m, toOTTy ρ tym⟩ : SourceVar) = toOTKey ρ (m, tym) from rfl, hs]
                simpa [lookup_termSubstitution] using hlook_eq
              | Const _ _ | Comb _ _ | Abs _ _ =>
                rw [lookup_termSubstitution]
                cases skey with
                | var _ _ =>
                  exfalso
                  obtain ⟨_, _, h0⟩ := toOTSource?_eq_var_iff hsk
                  rw [hk] at h0; cases h0
                | const _ _ | app _ _ | abs _ _ =>
                  simpa [termReplacement, lookup_termSubstitution] using hlook_eq
            · cases hk : key with
              | Var m tym =>
                subst hk
                simp only [toOTSource?, Option.some.injEq] at hsk; subst hsk
                rw [lookup_termSubstitution, lookup_termSubstitution]
                simp only [termReplacement]
                cases sourceVarSame ⟨toOTVarName m, toOTTy ρ tym⟩ w with
                | true => rfl
                | false => simpa [lookup_termSubstitution] using hlook_ne w hw
              | Const _ _ | Comb _ _ | Abs _ _ =>
                rw [lookup_termSubstitution, lookup_termSubstitution]
                cases skey with
                | var _ _ =>
                  exfalso
                  obtain ⟨_, _, h0⟩ := toOTSource?_eq_var_iff hsk
                  rw [hk] at h0; cases h0
                | const _ _ | app _ _ | abs _ _ =>
                  simpa [termReplacement, lookup_termSubstitution] using hlook_ne w hw
            · simp only [vsubstGood] at hg ⊢
              cases hpg : vsubstPairGood val key with
              | no => rw [hpg] at hg; cases hg
              | yes => rw [hpg] at hg; exact hgood' hg

theorem closeFreeAt_of_not_freeOccurrence {v : SourceVar} {d : DBTerm} (depth : Nat)
    (h : ¬ DBTerm.FreeOccurrence v d) : DBTerm.closeFreeAt v depth d = d := by
  induction d generalizing depth with
  | const _ _ | bound _ => simp [DBTerm.closeFreeAt]
  | free w =>
    have hne : v ≠ w := fun heq => h (heq ▸ .here)
    exact DBTerm.closeFreeAt_other v w depth hne
  | app f x ihf ihx =>
    simp only [DBTerm.closeFreeAt,
      ihf depth (fun hf => h (.appFunction hf)),
      ihx depth (fun hx => h (.appArgument hx))]
  | abs dom b ihb =>
    simp only [DBTerm.closeFreeAt, ihb (depth + 1) (fun hb => h (.absBody hb))]

theorem applyDB_eq_self_free {σ : TermSubst} (_ : σ.types = TypeSubst.empty) {d : DBTerm}
    (h : σ.applyDB d = d) {w : SourceVar} (hf : DBTerm.FreeOccurrence w d) :
    σ.applyDB (.free w) = .free w := by
  induction hf with
  | here => exact h
  | appFunction _ ih =>
    simp only [TermSubst.applyDB_app, DBTerm.app.injEq] at h
    exact ih h.1
  | appArgument _ ih =>
    simp only [TermSubst.applyDB_app, DBTerm.app.injEq] at h
    exact ih h.2
  | absBody _ ih =>
    simp only [TermSubst.applyDB_abs, DBTerm.abs.injEq] at h
    exact ih h.2

theorem freeOccurrence_applyDB_of_free {σ : TermSubst} {d : DBTerm} {w u : SourceVar}
    (hw : DBTerm.FreeOccurrence w d) (hu : DBTerm.FreeOccurrence u (σ.applyDB (.free w))) :
    DBTerm.FreeOccurrence u (σ.applyDB d) := by
  induction hw with
  | here => exact hu
  | appFunction _ ih => rw [TermSubst.applyDB_app]; exact .appFunction ih
  | appArgument _ ih => rw [TermSubst.applyDB_app]; exact .appArgument ih
  | absBody _ ih => rw [TermSubst.applyDB_abs]; exact .absBody ih

/-- Master commutation lemma unifying all four `VsubstRec` abstraction cases! -/
theorem closeFreeAt_applyDB_comm {σ τ : TermSubst}
    (hσt : σ.types = TypeSubst.empty) (hτt : τ.types = TypeSubst.empty)
    {v v1 : SourceVar} {d : DBTerm}
    (hagree : ∀ w, DBTerm.FreeOccurrence w d → w ≠ v → τ.lookup w = σ.lookup w)
    (hnocap : ∀ w r, DBTerm.FreeOccurrence w d → w ≠ v → σ.lookup w = some r →
      ¬ DBTerm.FreeOccurrence v1 r.canonical.term)
    (hfresh : ∀ w, DBTerm.FreeOccurrence w d → w ≠ v → σ.lookup w = none → w ≠ v1)
    (hbinder : DBTerm.FreeOccurrence v d →
      (v1 = v ∧ τ.lookup v = none) ∨ (∃ r, τ.lookup v = some r ∧ r.canonical.term = .free v1)) :
    ∀ depth : Nat,
      DBTerm.closeFreeAt v1 depth (τ.applyDB d) = σ.applyDB (DBTerm.closeFreeAt v depth d) := by
  induction d with
  | const c ty => intro _; simp [DBTerm.closeFreeAt, hσt, hτt]
  | bound i => intro _; simp [DBTerm.closeFreeAt]
  | app f x ihf ihx =>
    intro depth
    simp only [TermSubst.applyDB_app, DBTerm.closeFreeAt]
    exact congrArg₂ DBTerm.app
      (ihf (fun w hw => hagree w (.appFunction hw))
           (fun w r hw => hnocap w r (.appFunction hw))
           (fun w hw => hfresh w (.appFunction hw))
           (fun hv => hbinder (.appFunction hv)) depth)
      (ihx (fun w hw => hagree w (.appArgument hw))
           (fun w r hw => hnocap w r (.appArgument hw))
           (fun w hw => hfresh w (.appArgument hw))
           (fun hv => hbinder (.appArgument hv)) depth)
  | abs dom b ihb =>
    intro depth
    simp only [TermSubst.applyDB_abs, DBTerm.closeFreeAt, hσt, hτt, TypeSubst.apply_empty]
    exact congrArg (DBTerm.abs dom)
      (ihb (fun w hw => hagree w (.absBody hw))
           (fun w r hw => hnocap w r (.absBody hw))
           (fun w hw => hfresh w (.absBody hw))
           (fun hv => hbinder (.absBody hv)) (depth + 1))
  | free w =>
    intro depth
    by_cases hwv : w = v
    · rw [hwv, DBTerm.closeFreeAt_exact, TermSubst.applyDB_bound]
      rcases hbinder (hwv ▸ .here) with ⟨hv1eq, hnone⟩ | ⟨r, hsome, hterm⟩
      · have hτ : τ.applyDB (.free v) = .free v := by
          rw [TermSubst.applyDB_free_of_lookup_none τ v (by simp [hτt, TypeSubst.applyVar, hnone])]
          simp [hτt, TypeSubst.applyVar]
        rw [hτ, hv1eq, DBTerm.closeFreeAt_exact]
      · have hτ : τ.applyDB (.free v) = .free v1 := by
          rw [TermSubst.applyDB_free_of_lookup_some τ v r (by simp [hτt, TypeSubst.applyVar, hsome]), hterm]
        rw [hτ, DBTerm.closeFreeAt_exact]
    · rw [DBTerm.closeFreeAt_other v w depth (Ne.symm hwv)]
      have hl := hagree w .here hwv
      cases hσl : σ.lookup w with
      | none =>
        have hτl : τ.lookup w = none := hl.trans hσl
        have hσa : σ.applyDB (.free w) = .free w := by
          rw [TermSubst.applyDB_free_of_lookup_none σ w (by simp [hσt, TypeSubst.applyVar, hσl])]
          simp [hσt, TypeSubst.applyVar]
        have hτa : τ.applyDB (.free w) = .free w := by
          rw [TermSubst.applyDB_free_of_lookup_none τ w (by simp [hτt, TypeSubst.applyVar, hτl])]
          simp [hτt, TypeSubst.applyVar]
        rw [hσa, hτa, DBTerm.closeFreeAt_other v1 w depth (Ne.symm (hfresh w .here hwv hσl))]
      | some r =>
        have hτl : τ.lookup w = some r := hl.trans hσl
        have hσa : σ.applyDB (.free w) = r.canonical.term :=
          TermSubst.applyDB_free_of_lookup_some σ w r (by simp [hσt, TypeSubst.applyVar, hσl])
        have hτa : τ.applyDB (.free w) = r.canonical.term :=
          TermSubst.applyDB_free_of_lookup_some τ w r (by simp [hτt, TypeSubst.applyVar, hτl])
        rw [hσa, hτa, closeFreeAt_of_not_freeOccurrence depth (hnocap w r .here hwv hσl)]

theorem vsCapture_no_spec (ρ : SymEnv) {il : TmPairs} {ms : List TermMaplet}
    (hm : toOTMaplets? ρ il = some ms) {nv : Str} {tyv : HTy} {s : HTerm} {ssrc : SourceTerm}
    (hs : toOTSource? ρ s = some ssrc) (hnc : vsCapture il (.Var nv tyv) s = .no)
    {w : SourceVar} {r : CheckedSourceTerm}
    (hocc : DBTerm.FreeOccurrence w (ssrc.toDB []))
    (hlook : (termSubstitution ms).lookup w = some r) :
    ¬ DBTerm.FreeOccurrence (toOTKey ρ (nv, tyv)) r.canonical.term := by
  induction il generalizing ms with
  | nil =>
    simp only [toOTMaplets?, Option.some.injEq] at hm; subst hm
    simp [termSubstitution, termEntries, TermSubst.lookup] at hlook
  | cons val key rest ih =>
    simp only [toOTMaplets?, bind, Option.bind] at hm
    cases hcv : checkSourceTerm? ρ val with
    | none => simp [hcv] at hm
    | some cval =>
      rw [hcv] at hm
      cases hsk : toOTSource? ρ key with
      | none => simp [hsk] at hm
      | some skey =>
        rw [hsk] at hm
        cases hmr : toOTMaplets? ρ rest with
        | none => simp [hmr] at hm
        | some mrest =>
          simp only [hmr, pure, Option.some.injEq] at hm; subst hm
          simp only [vsCapture] at hnc
          cases key with
          | Var m tym =>
            simp only [toOTSource?, Option.some.injEq] at hsk; subst hsk
            rw [lookup_termSubstitution] at hlook
            simp only [termReplacement] at hlook
            by_cases hsame : sourceVarSame (toOTKey ρ (m, tym)) w = true
            · have hw : w = toOTKey ρ (m, tym) := ((sourceVarSame_eq_true_iff _ _).mp hsame).symm
              subst hw
              rw [show (⟨toOTVarName m, toOTTy ρ tym⟩ : SourceVar) = toOTKey ρ (m, tym) from rfl,
                hsame] at hlook
              simp only [↓reduceIte, Option.some.injEq] at hlook; subst hlook
              have hvs : vfreeIn (.Var m tym) s = .yes :=
                (vfreeIn_eq_yes_iff_freeOccurrence ρ m tym hs).mpr hocc
              cases hvv : vfreeIn (.Var nv tyv) val with
              | yes => rw [hvv, hvs] at hnc; cases hnc
              | no =>
                have hsv : toOTSource? ρ val = some cval.source :=
                  (checkSourceTerm?_eq_some_iff ρ val cval).mp hcv
                exact (vfreeIn_eq_no_iff_not_freeOccurrence ρ nv tyv hsv).mp hvv
            · have hsf : sourceVarSame (toOTKey ρ (m, tym)) w = false := by
                cases hc : sourceVarSame (toOTKey ρ (m, tym)) w <;> simp_all
              rw [show (⟨toOTVarName m, toOTTy ρ tym⟩ : SourceVar) = toOTKey ρ (m, tym) from rfl,
                hsf] at hlook
              simp only [Bool.false_eq_true, ↓reduceIte] at hlook
              rw [← lookup_termSubstitution] at hlook
              have hnc' : vsCapture rest (.Var nv tyv) s = .no := by
                cases hvv : vfreeIn (.Var nv tyv) val with
                | no => rw [hvv] at hnc; exact hnc
                | yes =>
                  rw [hvv] at hnc
                  cases hvs : vfreeIn (.Var m tym) s with
                  | yes => rw [hvs] at hnc; cases hnc
                  | no => rw [hvs] at hnc; exact hnc
              exact ih hmr hnc' hlook
          | Const _ _ | Comb _ _ | Abs _ _ =>
            have hnc' : vsCapture rest (.Var nv tyv) s = .no := by
              cases hvv : vfreeIn (.Var nv tyv) val with
              | no => rw [hvv] at hnc; exact hnc
              | yes =>
                rw [hvv] at hnc
                cases hvs : vfreeIn _ s with
                | yes => rw [hvs] at hnc; cases hnc
                | no => rw [hvs] at hnc; exact hnc
            have hlook' : (termSubstitution mrest).lookup w = some r := by
              rw [lookup_termSubstitution] at hlook ⊢
              cases skey with
              | var _ _ =>
                exfalso
                obtain ⟨_, _, h0⟩ := toOTSource?_eq_var_iff hsk
                cases h0
              | const _ _ | app _ _ | abs _ _ => exact hlook
            exact ih hmr hnc' hlook'

theorem tmpRevAssocD_lookup (ρ : SymEnv) {il : TmPairs} {ms : List TermMaplet}
    (hm : toOTMaplets? ρ il = some ms) (n : Str) (ty : HTy) :
    ∃ rsrc, toOTSource? ρ (tmpRevAssocD (.Var n ty) il (.Var n ty)) = some rsrc ∧
      rsrc.toDB [] = (termSubstitution ms).applyDB (.free (toOTKey ρ (n, ty))) := by
  induction il generalizing ms with
  | nil =>
    simp only [toOTMaplets?, Option.some.injEq] at hm; subst hm
    refine ⟨.var (toOTVarName n) (toOTTy ρ ty), rfl, ?_⟩
    simp [SourceTerm.toDB, boundIndex, termSubstitution, termEntries, TermSubst.applyDB,
      TermSubst.lookup, TypeSubst.applyVar, toOTKey]
  | cons val key rest ih =>
    simp only [toOTMaplets?, bind, Option.bind] at hm
    cases hcv : checkSourceTerm? ρ val with
    | none => simp [hcv] at hm
    | some cval =>
      rw [hcv] at hm
      cases hsk : toOTSource? ρ key with
      | none => simp [hsk] at hm
      | some skey =>
        rw [hsk] at hm
        cases hmr : toOTMaplets? ρ rest with
        | none => simp [hmr] at hm
        | some mrest =>
          simp only [hmr, pure, Option.some.injEq] at hm; subst hm
          simp only [tmpRevAssocD]
          cases heq : tmEq key (.Var n ty) with
          | yes =>
            have hkeq := (tmEq_eq_yes_iff _ _).mp heq; subst hkeq
            simp only [toOTSource?, Option.some.injEq] at hsk; subst hsk
            have hsv : toOTSource? ρ val = some cval.source :=
              (checkSourceTerm?_eq_some_iff ρ val cval).mp hcv
            refine ⟨cval.source, hsv, ?_⟩
            have hfound : (termSubstitution ((cval, .var (toOTVarName n) (toOTTy ρ ty)) :: mrest)).lookup
                (toOTKey ρ (n, ty)) = some cval := by
              rw [lookup_termSubstitution]
              simp [termReplacement, toOTKey]
            rw [TermSubst.applyDB_free_of_lookup_some _ _ _
              (by simpa [termSubstitution, TypeSubst.applyVar] using hfound)]
            rfl
          | no =>
            have hne : key ≠ .Var n ty := fun h => by
              have := (tmEq_eq_yes_iff _ _).mpr h; rw [heq] at this; cases this
            obtain ⟨rsrc, hrsrc, hdb⟩ := ih hmr
            refine ⟨rsrc, hrsrc, ?_⟩
            have hlook_eq : (termSubstitution ((cval, skey) :: mrest)).lookup (toOTKey ρ (n, ty)) =
                (termSubstitution mrest).lookup (toOTKey ρ (n, ty)) := by
              rw [lookup_termSubstitution, lookup_termSubstitution]
              cases key with
              | Var m tym =>
                simp only [toOTSource?, Option.some.injEq] at hsk; subst hsk
                have hnek : toOTKey ρ (m, tym) ≠ toOTKey ρ (n, ty) := fun h =>
                  hne (by have := toOTKey_injective ρ h; cases this; rfl)
                have hsf : sourceVarSame (toOTKey ρ (m, tym)) (toOTKey ρ (n, ty)) = false := by
                  cases hc : sourceVarSame (toOTKey ρ (m, tym)) (toOTKey ρ (n, ty)) with
                  | false => rfl
                  | true => exact absurd ((sourceVarSame_eq_true_iff _ _).mp hc) hnek
                simp only [termReplacement]
                rw [show (⟨toOTVarName m, toOTTy ρ tym⟩ : SourceVar) = toOTKey ρ (m, tym) from rfl, hsf]
                rfl
              | Const _ _ | Comb _ _ | Abs _ _ =>
                cases skey with
                | var _ _ =>
                  exfalso
                  obtain ⟨_, _, h0⟩ := toOTSource?_eq_var_iff hsk
                  cases h0
                | const _ _ | app _ _ | abs _ _ => rfl
            rw [hdb]
            simp only [TermSubst.applyDB, termSubstitution, TypeSubst.applyVar, TypeSubst.apply_empty]
            change _ = match (termSubstitution ((cval, skey) :: mrest)).lookup (toOTKey ρ (n, ty)) with
              | some replacement => replacement.canonical.term
              | none => .free (toOTKey ρ (n, ty))
            rw [hlook_eq]
            rfl

/-- **Main `VsubstRec` theorem:** `VsubstRec il t r` computes exact OpenTheory `termSubstitution`! -/
theorem vsubstRec_toDB (ρ : SymEnv) {il : TmPairs} {t r : HTerm} (hv : VsubstRec il t r)
    {ms : List TermMaplet} (hm : toOTMaplets? ρ il = some ms)
    {tsrc : SourceTerm} (ht : toOTSource? ρ t = some tsrc) :
    ∃ rsrc, toOTSource? ρ r = some rsrc ∧
      rsrc.toDB [] = (termSubstitution ms).applyDB (tsrc.toDB []) := by
  induction hv generalizing ms tsrc with
  | @var il' n ty =>
    simp only [toOTSource?, Option.some.injEq] at ht; subst ht
    simpa [SourceTerm.toDB, boundIndex, toOTKey] using tmpRevAssocD_lookup ρ hm n ty
  | @const il' n ty =>
    simp only [toOTSource?, Option.some.injEq] at ht; subst ht
    exact ⟨.const (ρ.constSym n) (toOTTy ρ ty), rfl, by simp [SourceTerm.toDB, termSubstitution]⟩
  | @comb il' s u s1 u1 hvs hvu ihs ihu =>
    simp only [toOTSource?, bind, Option.bind] at ht
    cases hss : toOTSource? ρ s with
    | none => simp [hss] at ht
    | some ss =>
      rw [hss] at ht
      cases hsu : toOTSource? ρ u with
      | none => simp [hsu] at ht
      | some su =>
        simp only [hsu, pure, Option.some.injEq] at ht; subst ht
        obtain ⟨ss1, hss1, hdbs⟩ := ihs hm hss
        obtain ⟨su1, hsu1, hdbu⟩ := ihu hm hsu
        exact ⟨.app ss1 su1, by simp [toOTSource?, hss1, hsu1], by simp [SourceTerm.toDB, hdbs, hdbu]⟩
  | @absNil il' v s hfilt =>
    cases v with
    | Const _ _ | Comb _ _ | Abs _ _ => simp [toOTSource?] at ht
    | Var nv tyv =>
      simp only [toOTSource?, bind, Option.bind] at ht
      cases hss : toOTSource? ρ s with
      | none => simp [hss] at ht
      | some ss =>
        simp only [hss, pure, Option.some.injEq] at ht; subst ht
        obtain ⟨ms1, hms1, _, hlook1_ne, _⟩ := toOTMaplets?_vsFilter hm nv tyv
        rw [hfilt] at hms1
        simp only [toOTMaplets?, Option.some.injEq] at hms1; subst hms1
        have hnone_ne : ∀ w, w ≠ toOTKey ρ (nv, tyv) → (termSubstitution ms).lookup w = none := by
          intro w hne
          have h1 := hlook1_ne w hne
          exact h1.symm
        refine ⟨.abs (toOTVarName nv) (toOTTy ρ tyv) ss, by simp [toOTSource?, hss], ?_⟩
        simp only [SourceTerm.toDB, sourceTerm_toDB_singleton, TermSubst.applyDB_abs]
        have htye : (termSubstitution ms).types = TypeSubst.empty := rfl
        rw [htye, TypeSubst.apply_empty]
        congr 1
        have hcomm := closeFreeAt_applyDB_comm (σ := termSubstitution ms) (τ := TermSubst.empty)
          rfl rfl (v := toOTKey ρ (nv, tyv)) (v1 := toOTKey ρ (nv, tyv)) (d := ss.toDB [])
          (fun w _ hne => by rw [hnone_ne w hne]; rfl)
          (fun w r _ hne hl => by rw [hnone_ne w hne] at hl; cases hl)
          (fun w _ hne _ => hne)
          (fun _ => Or.inl ⟨rfl, rfl⟩) 0
        rw [applyDB_empty] at hcomm
        simpa [toOTKey] using hcomm
  | @absSame il' v s s1 t0 x0 rest0 hfilt hvs hsame ihs =>
    cases v with
    | Const _ _ | Comb _ _ | Abs _ _ => simp [toOTSource?] at ht
    | Var nv tyv =>
      simp only [toOTSource?, bind, Option.bind] at ht
      cases hss : toOTSource? ρ s with
      | none => simp [hss] at ht
      | some ss =>
        simp only [hss, pure, Option.some.injEq] at ht; subst ht
        have hs1eq : s1 = s := (tmEq_eq_yes_iff s1 s).mp hsame
        subst hs1eq
        obtain ⟨ms1, hms1, hlook1_eq, hlook1_ne, _⟩ := toOTMaplets?_vsFilter hm nv tyv
        rw [hfilt] at hms1
        obtain ⟨ss1, hss1, hdb1⟩ := ihs hms1 hss
        have hss1eq : ss1 = ss := Option.some.inj (hss1.symm.trans hss)
        subst ss1
        have hfix : (termSubstitution ms1).applyDB (ss.toDB []) = ss.toDB [] := hdb1.symm
        refine ⟨.abs (toOTVarName nv) (toOTTy ρ tyv) ss, by simp [toOTSource?, hss], ?_⟩
        simp only [SourceTerm.toDB, sourceTerm_toDB_singleton, TermSubst.applyDB_abs]
        have htye : (termSubstitution ms).types = TypeSubst.empty := rfl
        rw [htye, TypeSubst.apply_empty]
        congr 1
        have hcomm := closeFreeAt_applyDB_comm (σ := termSubstitution ms) (τ := termSubstitution ms1)
          rfl rfl (v := toOTKey ρ (nv, tyv)) (v1 := toOTKey ρ (nv, tyv)) (d := ss.toDB [])
          (fun w _ hne => hlook1_ne w hne)
          (fun w r hocc hne hl => by
            have h1 := applyDB_eq_self_free (σ := termSubstitution ms1) rfl hfix hocc
            have hl1 : (termSubstitution ms1).lookup w = some r := (hlook1_ne w hne).trans hl
            have h1' := TermSubst.applyDB_free_of_lookup_some (termSubstitution ms1) w r
              (by simpa [termSubstitution, TypeSubst.applyVar] using hl1)
            rw [h1'] at h1
            rw [h1]; intro hc
            have hkeq : toOTKey ρ (nv, tyv) = w :=
              (sourceVarSame_eq_true_iff _ _).mp (by simpa [DBTerm.hasFree] using (DBTerm.hasFree_eq_true_iff _ _).mpr hc)
            exact hne hkeq.symm)
          (fun w _ hne _ => hne)
          (fun _ => Or.inl ⟨rfl, hlook1_eq⟩) 0
        rw [hfix] at hcomm
        simpa [toOTKey] using hcomm
  | @absNoCap il' v s s1 t0 x0 rest0 hfilt hvs _ hnc ihs =>
    cases v with
    | Const _ _ | Comb _ _ | Abs _ _ => simp [toOTSource?] at ht
    | Var nv tyv =>
      simp only [toOTSource?, bind, Option.bind] at ht
      cases hss : toOTSource? ρ s with
      | none => simp [hss] at ht
      | some ss =>
        simp only [hss, pure, Option.some.injEq] at ht; subst ht
        obtain ⟨ms1, hms1, hlook1_eq, hlook1_ne, _⟩ := toOTMaplets?_vsFilter hm nv tyv
        rw [hfilt] at hms1
        obtain ⟨ss1, hss1, hdb1⟩ := ihs hms1 hss
        refine ⟨.abs (toOTVarName nv) (toOTTy ρ tyv) ss1, by simp [toOTSource?, hss1], ?_⟩
        simp only [SourceTerm.toDB, sourceTerm_toDB_singleton, TermSubst.applyDB_abs]
        have htye : (termSubstitution ms).types = TypeSubst.empty := rfl
        rw [htye, TypeSubst.apply_empty]
        congr 1
        rw [hdb1]
        simpa [toOTKey] using closeFreeAt_applyDB_comm (σ := termSubstitution ms) (τ := termSubstitution ms1)
          rfl rfl (v := toOTKey ρ (nv, tyv)) (v1 := toOTKey ρ (nv, tyv)) (d := ss.toDB [])
          (fun w _ hne => hlook1_ne w hne)
          (fun w r hocc hne hl =>
            vsCapture_no_spec ρ hms1 hss hnc hocc ((hlook1_ne w hne).trans hl))
          (fun w _ hne _ => hne)
          (fun _ => Or.inl ⟨rfl, hlook1_eq⟩) 0
  | @absCap il' v s s1 v1 s2 t0 x0 rest0 hfilt hvs1 _ _ hvar hvs2 ihs1 ihs2 =>
    cases v with
    | Const _ _ | Comb _ _ | Abs _ _ => simp [toOTSource?] at ht
    | Var nv tyv =>
      simp only [toOTSource?, bind, Option.bind] at ht
      cases hss : toOTSource? ρ s with
      | none => simp [hss] at ht
      | some ss =>
        simp only [hss, pure, Option.some.injEq] at ht; subst ht
        obtain ⟨_, n1, _, hveq, hv1eq, hfresh_s1⟩ := variant_spec hvar
        cases hveq; subst hv1eq
        obtain ⟨ms1, hms1, hlook1_eq, hlook1_ne, _⟩ := toOTMaplets?_vsFilter hm nv tyv
        rw [hfilt] at hms1
        obtain ⟨ss1, hss1, hdb1⟩ := ihs1 hms1 hss
        have hnotfree_s1 : ¬ DBTerm.FreeOccurrence (toOTKey ρ (n1, tyv)) (ss1.toDB []) := by
          have hno : vfreeIn (.Var n1 tyv) s1 = .no :=
            (existsVfreeIn_eq_no_iff (.Var n1 tyv) (.tmcons s1 .tmnil)).mp hfresh_s1 s1 (by simp [tmsToList])
          exact (vfreeIn_eq_no_iff_not_freeOccurrence ρ n1 tyv hss1).mp hno
        rw [hdb1] at hnotfree_s1
        let cv1 : CheckedSourceTerm := CheckedSourceTerm.ofVariable (toOTKey ρ (n1, tyv))
        have hcv1 : checkSourceTerm? ρ (.Var n1 tyv) = some cv1 := checkSourceTerm?_var ρ n1 tyv
        let ms2 : List TermMaplet := (cv1, .var (toOTVarName nv) (toOTTy ρ tyv)) :: ms1
        have hms2 : toOTMaplets? ρ (.cons (.Var n1 tyv) (.Var nv tyv) (.cons t0 x0 rest0)) = some ms2 := by
          unfold toOTMaplets?
          rw [hcv1]
          simp only [toOTSource?, hms1]
          rfl
        obtain ⟨ss2, hss2, hdb2⟩ := ihs2 hms2 hss
        refine ⟨.abs (toOTVarName n1) (toOTTy ρ tyv) ss2, by simp [toOTSource?, hss2], ?_⟩
        simp only [SourceTerm.toDB, sourceTerm_toDB_singleton, TermSubst.applyDB_abs]
        have htye : (termSubstitution ms).types = TypeSubst.empty := rfl
        rw [htye, TypeSubst.apply_empty]
        congr 1
        rw [hdb2]
        have hlook2_ne : ∀ w, w ≠ toOTKey ρ (nv, tyv) →
            (termSubstitution ms2).lookup w = (termSubstitution ms).lookup w := by
          intro w hne
          have hsf : sourceVarSame (toOTKey ρ (nv, tyv)) w = false := by
            cases hc : sourceVarSame (toOTKey ρ (nv, tyv)) w with
            | false => rfl
            | true => exact absurd ((sourceVarSame_eq_true_iff _ _).mp hc).symm hne
          rw [lookup_termSubstitution]
          simp only [ms2, termReplacement]
          rw [show (⟨toOTVarName nv, toOTTy ρ tyv⟩ : SourceVar) = toOTKey ρ (nv, tyv) from rfl, hsf]
          simp only [Bool.false_eq_true, ↓reduceIte, ← lookup_termSubstitution]
          exact hlook1_ne w hne
        have hlook2_eq : (termSubstitution ms2).lookup (toOTKey ρ (nv, tyv)) = some cv1 := by
          rw [lookup_termSubstitution]
          simp [ms2, termReplacement, toOTKey]
        have hcv1_term : cv1.canonical.term = .free (toOTKey ρ (n1, tyv)) := by
          simp [cv1, CheckedSourceTerm.canonical, CheckedSourceTerm.ofVariable, SourceTerm.toDB, boundIndex]
        simpa [toOTKey] using closeFreeAt_applyDB_comm (σ := termSubstitution ms) (τ := termSubstitution ms2)
          rfl rfl (v := toOTKey ρ (nv, tyv)) (v1 := toOTKey ρ (n1, tyv)) (d := ss.toDB [])
          (fun w _ hne => hlook2_ne w hne)
          (fun w r hocc hne hl hcap => by
            have hl1 : (termSubstitution ms1).lookup w = some r := (hlook1_ne w hne).trans hl
            have ha1 : (termSubstitution ms1).applyDB (.free w) = r.canonical.term :=
              TermSubst.applyDB_free_of_lookup_some _ _ r (by simpa [termSubstitution, TypeSubst.applyVar] using hl1)
            exact hnotfree_s1 (freeOccurrence_applyDB_of_free hocc (ha1.symm ▸ hcap)))
          (fun w hocc hne hl heq => by
            have hl1 : (termSubstitution ms1).lookup w = none := (hlook1_ne w hne).trans hl
            have ha1 : (termSubstitution ms1).applyDB (.free w) = .free w := by
              rw [TermSubst.applyDB_free_of_lookup_none _ _ (by simpa [termSubstitution, TypeSubst.applyVar] using hl1)]
              simp [termSubstitution, TypeSubst.applyVar]
            have hhere : DBTerm.FreeOccurrence (toOTKey ρ (n1, tyv)) ((termSubstitution ms1).applyDB (.free w)) := by
              rw [ha1, heq]; exact .here
            exact hnotfree_s1 (freeOccurrence_applyDB_of_free hocc hhere))
          (fun _ => Or.inr ⟨cv1, hlook2_eq, hcv1_term⟩) 0

/-- `VsubstRec` preserves `WTerm` and agrees with `TypeCorrectTermSubstitution.apply`. -/
theorem vsubstRec_wterm {ρ : SymEnv} {il : TmPairs} {t r : HTerm} (hv : VsubstRec il t r)
    {ms : List TermMaplet} (hm : toOTMaplets? ρ il = some ms)
    {sub : TypeCorrectTermSubstitution} (hadm : admitTermSubstitution ms = some sub)
    (wt : WTerm ρ t) :
    ∃ wr : WTerm ρ r, wr.htype = wt.htype ∧ wr.canon = sub.apply wt.canon := by
  obtain ⟨rsrc, hrsrc, hdb⟩ := vsubstRec_toDB ρ hv hm wt.toSrc
  have hraw : sub.raw = termSubstitution ms := admittedTermSubstitution_raw hadm
  have hrchk : rsrc.check = some (sub.apply wt.canon) := by
    rw [SourceTerm.check_eq_some_iff]
    rw [hdb, ← hraw, wt.toDB_eq]
    rfl
  let wr := WTerm.of_check hrsrc hrchk
  have hty : wr.htype = wt.htype := by
    apply toOTTy_injective ρ
    rw [← wr.ty_eq, ← wt.ty_eq]
    show (sub.apply wt.canon).ty = wt.canon.ty
    simp [TypeCorrectTermSubstitution.apply, TermSubst.applyChecked, hraw, termSubstitution]
  exact ⟨wr, hty, rfl⟩

/-- `TermImageVsubst` preserves `WTms`, `SortedAlpha`, and computes the exact `Finset.image`! -/
theorem termImageVsubst_sound {ρ : SymEnv} {il : TmPairs} {l r : Tms} (hi : TermImageVsubst il l r)
    {ms : List TermMaplet} (hm : toOTMaplets? ρ il = some ms)
    {sub : TypeCorrectTermSubstitution} (hadm : admitTermSubstitution ms = some sub)
    (hl : WTms ρ l) (hsl : SortedAlpha l) :
    WTms ρ r ∧ SortedAlpha r ∧ toHypFinset ρ r = (toHypFinset ρ l).image sub.apply := by
  induction hi with
  | nil => exact ⟨hl, hsl, by simp [toHypFinset]⟩
  | @consSame h h1 t t1 hvh hit hsame ih =>
    obtain ⟨wh, hbh⟩ := hl h (by simp [tmsToList])
    have ht : WTms ρ t := fun x hx => hl x (by simp [tmsToList, hx])
    simp only [SortedAlpha, tmsToList, List.pairwise_cons] at hsl
    obtain ⟨_, _, hfin⟩ := ih ht hsl.2
    obtain ⟨wh1, _, hch1⟩ := vsubstRec_wterm hvh hm hadm wh
    have heq := (tmsEq_eq_yes_iff _ _).mp hsame
    cases heq
    have hself : sub.apply wh.canon = wh.canon := hch1.symm.trans (wh1.canon_unique wh)
    refine ⟨hl, List.pairwise_cons.mpr hsl, ?_⟩
    simp only [toHypFinset, wh.canonOf?_eq, Finset.image_insert, hself]
    rw [← hfin]
  | @consDiff h h1 t t1 r' hvh hit _ hu ih =>
    obtain ⟨wh, hbh⟩ := hl h (by simp [tmsToList])
    have ht : WTms ρ t := fun x hx => hl x (by simp [tmsToList, hx])
    simp only [SortedAlpha, tmsToList, List.pairwise_cons] at hsl
    obtain ⟨hwt1, hst1, hfin1⟩ := ih ht hsl.2
    obtain ⟨wh1, hty1, hch1⟩ := vsubstRec_wterm hvh hm hadm wh
    have hwh1_list : WTms ρ (.tmcons h1 .tmnil) := by
      intro x hx; simp only [tmsToList, List.mem_singleton] at hx; subst hx
      exact ⟨wh1, hty1.trans hbh⟩
    have hsh1_list : SortedAlpha (.tmcons h1 .tmnil) := by simp [SortedAlpha, tmsToList]
    obtain ⟨hwr, hsr, hfinr, _⟩ := termUnion_sound hu hwh1_list hwt1 hsh1_list hst1
    refine ⟨hwr, hsr, ?_⟩
    rw [hfinr]
    simp only [toHypFinset, wh1.canonOf?_eq, wh.canonOf?_eq, hfin1, Finset.image_insert, hch1,
      Finset.insert_union, Finset.empty_union]

/-- Binder-environment alignment for `InstRec`. -/
inductive EnvAligned (tyin : TyPairs) : TmPairs → List Key → List Key → Prop
  | nil : EnvAligned tyin .nil [] []
  | cons {env : TmPairs} {before after : List Key} (n : Str) (ty : HTy) :
      EnvAligned tyin env before after →
      EnvAligned tyin (.cons (.Var n ty) (.Var n (typeSubst tyin ty)) env)
        ((n, ty) :: before) ((n, typeSubst tyin ty) :: after)

theorem envAligned_varOk (ρ : SymEnv) {tyin : TyPairs} {env : TmPairs} {before after : List Key}
    (ha : EnvAligned tyin env before after) (n : Str) (ty : HTy)
    (hok : tmEq (tmpRevAssocD (.Var n (typeSubst tyin ty)) env (.Var n ty)) (.Var n ty) = .yes) :
    boundIndex (toOTKey ρ (n, ty)) (before.map (toOTKey ρ)) =
      boundIndex (toOTKey ρ (n, typeSubst tyin ty)) (after.map (toOTKey ρ)) := by
  induction ha with
  | nil => rfl
  | @cons env' b' a' m tym _ ih =>
    simp only [tmpRevAssocD] at hok
    simp only [List.map_cons, boundIndex]
    cases heq : tmEq (.Var m (typeSubst tyin tym)) (.Var n (typeSubst tyin ty)) with
    | yes =>
      rw [heq] at hok
      have hmn0 := (tmEq_eq_yes_iff _ _).mp hok
      have hmn : m = n ∧ tym = ty := by cases hmn0; exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := hmn
      simp [sourceVarSame_eq_true_iff]
    | no =>
      rw [heq] at hok
      have hne1 : toOTKey ρ (n, typeSubst tyin ty) ≠ toOTKey ρ (m, typeSubst tyin tym) := by
        intro h
        obtain ⟨rfl, hty_eq⟩ := Prod.mk.inj (toOTKey_injective ρ h)
        have hself := (tmEq_eq_yes_iff (.Var n (typeSubst tyin ty)) (.Var n (typeSubst tyin ty))).mpr rfl
        rw [← hty_eq] at heq
        rw [heq] at hself; cases hself
      have hne0 : toOTKey ρ (n, ty) ≠ toOTKey ρ (m, tym) := by
        intro h
        have hpair := toOTKey_injective ρ h
        cases hpair
        exact hne1 rfl
      have hsf0 : sourceVarSame (toOTKey ρ (n, ty)) (toOTKey ρ (m, tym)) = false := by
        cases hc : sourceVarSame (toOTKey ρ (n, ty)) (toOTKey ρ (m, tym)) with
        | false => rfl
        | true => exact absurd ((sourceVarSame_eq_true_iff _ _).mp hc) hne0
      have hsf1 : sourceVarSame (toOTKey ρ (n, typeSubst tyin ty)) (toOTKey ρ (m, typeSubst tyin tym)) = false := by
        cases hc : sourceVarSame (toOTKey ρ (n, typeSubst tyin ty)) (toOTKey ρ (m, typeSubst tyin tym)) with
        | false => rfl
        | true => exact absurd ((sourceVarSame_eq_true_iff _ _).mp hc) hne1
      simp only [hsf0, hsf1, Bool.false_eq_true, ↓reduceIte, ih hok]

theorem mem_instFrees_of_mem {tyin : TyPairs} {l ifr : Tms} (h : instFrees tyin l = some ifr)
    {n : Str} {ty : HTy} (hm : (.Var n ty) ∈ tmsToList l) :
    (.Var n (typeSubst tyin ty)) ∈ tmsToList ifr := by
  induction l generalizing ifr with
  | tmnil => simp [tmsToList] at hm
  | tmcons hd tl ih =>
    cases hd with
    | Const _ _ | Comb _ _ | Abs _ _ => simp [instFrees] at h
    | Var m tym =>
      simp only [instFrees, Option.map_eq_some_iff] at h
      obtain ⟨r, hr, rfl⟩ := h
      simp only [tmsToList, List.mem_cons] at hm ⊢
      rcases hm with h1 | h2
      · cases h1; exact Or.inl rfl
      · exact Or.inr (ih hr h2)

/-- **Main `InstRec` theorem:** `InstRec env tyin tm (.ok r)` computes exact OpenTheory
`typeOnlySubstitution` under aligned binder contexts! -/
theorem instRec_toDB (ρ : SymEnv) {env : TmPairs} {tyin : TyPairs} {tm res : HTerm}
    (hi : InstRec env tyin tm (.ok res))
    {before after : List Key} (hal : EnvAligned tyin env before after)
    {tsrc : SourceTerm} (ht : toOTSource? ρ tm = some tsrc) :
    ∃ rsrc, toOTSource? ρ res = some rsrc ∧
      rsrc.toDB (after.map (toOTKey ρ)) =
        (typeOnlySubstitution (toOTTyPairs ρ tyin)).raw.applyDB (tsrc.toDB (before.map (toOTKey ρ))) := by
  generalize hres : InstR.ok res = out at hi
  induction hi generalizing res before after tsrc with
  | @varOk env' tyin' n ty hok =>
    cases hres
    simp only [toOTSource?, Option.some.injEq] at ht; subst ht
    refine ⟨.var (toOTVarName n) (toOTTy ρ (typeSubst tyin' ty)), rfl, ?_⟩
    have hbi := envAligned_varOk ρ hal n ty hok
    simp only [SourceTerm.toDB]
    rw [show (⟨toOTVarName n, toOTTy ρ (typeSubst tyin' ty)⟩ : SourceVar) =
          toOTKey ρ (n, typeSubst tyin' ty) from rfl,
        show (⟨toOTVarName n, toOTTy ρ ty⟩ : SourceVar) = toOTKey ρ (n, ty) from rfl, ← hbi]
    cases boundIndex (toOTKey ρ (n, ty)) (before.map (toOTKey ρ)) with
    | some i => simp
    | none =>
      simp [typeOnlySubstitution, TermSubst.applyDB, TermSubst.lookup, TypeSubst.applyVar,
        toOTKey, toOTTy_typeSubst]
  | varClash _ => cases hres
  | @const env' tyin' n ty =>
    cases hres
    simp only [toOTSource?, Option.some.injEq] at ht; subst ht
    exact ⟨.const (ρ.constSym n) (toOTTy ρ (typeSubst tyin' ty)), rfl, by
      simp [SourceTerm.toDB, typeOnlySubstitution, toOTTy_typeSubst]⟩
  | combClashL _ => cases hres
  | combClashR _ _ => cases hres
  | @combOk env' tyin' f x f1 x1 _ _ ihf ihx =>
    cases hres
    simp only [toOTSource?, bind, Option.bind] at ht
    cases hsf : toOTSource? ρ f with
    | none => simp [hsf] at ht
    | some sf =>
      rw [hsf] at ht
      cases hsx : toOTSource? ρ x with
      | none => simp [hsx] at ht
      | some sx =>
        simp only [hsx, pure, Option.some.injEq] at ht; subst ht
        obtain ⟨sf1, hsf1, hdbf⟩ := ihf hal hsf rfl
        obtain ⟨sx1, hsx1, hdbx⟩ := ihx hal hsx rfl
        exact ⟨.app sf1 sx1, by simp [toOTSource?, hsf1, hsx1],
          by simp [SourceTerm.toDB, hdbf, hdbx]⟩
  | @absOk env' tyin' n ty t t1 _ iht =>
    cases hres
    simp only [toOTSource?, bind, Option.bind] at ht
    cases hst : toOTSource? ρ t with
    | none => simp [hst] at ht
    | some st =>
      simp only [hst, pure, Option.some.injEq] at ht; subst ht
      obtain ⟨st1, hst1, hdbt⟩ := iht (hal.cons n ty) hst rfl
      refine ⟨.abs (toOTVarName n) (toOTTy ρ (typeSubst tyin' ty)) st1,
        by simp [toOTSource?, hst1], ?_⟩
      simp only [SourceTerm.toDB, TermSubst.applyDB_abs, typeOnlySubstitution, toOTTy_typeSubst]
      congr 1
      simpa [toOTKey, toOTTy_typeSubst, typeOnlySubstitution] using hdbt
  | absClashOther _ _ => cases hres
  | @absClashRename env' tyin' n n2 ty ty2 t w t2 ifr r _ _ hifr hvar hvs _ _ ihr =>
    subst hres
    simp only [toOTSource?, bind, Option.bind] at ht
    cases hst : toOTSource? ρ t with
    | none => simp [hst] at ht
    | some st =>
      simp only [hst, pure, Option.some.injEq] at ht; subst ht
      obtain ⟨_, n2', _, hveq, hv2eq, hfresh_ifr⟩ := variant_spec hvar
      cases hveq; cases hv2eq
      -- `Var n2 ty` is NOT free in `t`!
      have hnotfree_t : ¬ DBTerm.FreeOccurrence (toOTKey ρ (n2, ty)) (st.toDB []) := by
        intro hocc
        have hv_yes := (vfreeIn_eq_yes_iff_freeOccurrence ρ n2 ty hst).mpr hocc
        have hmem_fr := (vfreeIn_var_iff_mem_frees n2 ty t).mp hv_yes
        have hmem_ifr := mem_instFrees_of_mem hifr hmem_fr
        have hno := (existsVfreeIn_eq_no_iff (.Var n2 (typeSubst tyin' ty)) ifr).mp hfresh_ifr
          (.Var n2 (typeSubst tyin' ty)) hmem_ifr
        have hyes : vfreeIn (.Var n2 (typeSubst tyin' ty)) (.Var n2 (typeSubst tyin' ty)) = .yes :=
          (tmEq_eq_yes_iff _ _).mpr rfl
        rw [hyes] at hno; cases hno
      -- `VsubstRec [(Var n2 ty, Var n ty)] t t2` produces `st2` alpha-equivalent after abstracting `n2` vs `n`!
      let cv2 : CheckedSourceTerm := CheckedSourceTerm.ofVariable (toOTKey ρ (n2, ty))
      let ms_ren : List TermMaplet := [(cv2, .var (toOTVarName n) (toOTTy ρ ty))]
      have hms_ren : toOTMaplets? ρ (.cons (.Var n2 ty) (.Var n ty) .nil) = some ms_ren := by
        simp [toOTMaplets?, checkSourceTerm?_var ρ n2 ty, toOTSource?, ms_ren, cv2]
      obtain ⟨st2, hst2, hdb2⟩ := vsubstRec_toDB ρ hvs hms_ren hst
      have hsrc2 : toOTSource? ρ (.Abs (.Var n2 ty) t2) =
          some (.abs (toOTVarName n2) (toOTTy ρ ty) st2) := by
        simp [toOTSource?, hst2]
      obtain ⟨rsrc, hrsrc, hdbr⟩ := ihr hal hsrc2 rfl
      -- Show `(.abs n2 ty st2).toDB [] = (.abs n ty st).toDB []` via `closeFreeAt_applyDB_comm`!
      have halpha : (SourceTerm.abs (toOTVarName n2) (toOTTy ρ ty) st2).toDB [] =
          (SourceTerm.abs (toOTVarName n) (toOTTy ρ ty) st).toDB [] := by
        simp only [SourceTerm.toDB, sourceTerm_toDB_singleton]
        congr 1
        rw [hdb2]
        have hcv2_term : cv2.canonical.term = .free (toOTKey ρ (n2, ty)) := by
          simp [cv2, CheckedSourceTerm.canonical, CheckedSourceTerm.ofVariable, SourceTerm.toDB, boundIndex]
        have hcomm := closeFreeAt_applyDB_comm (σ := TermSubst.empty) (τ := termSubstitution ms_ren)
          rfl rfl (v := toOTKey ρ (n, ty)) (v1 := toOTKey ρ (n2, ty)) (d := st.toDB [])
          (fun w _ hne => by
            have hsf : sourceVarSame (toOTKey ρ (n, ty)) w = false := by
              cases hc : sourceVarSame (toOTKey ρ (n, ty)) w with
              | false => rfl
              | true => exact absurd ((sourceVarSame_eq_true_iff _ _).mp hc).symm hne
            rw [lookup_termSubstitution]
            simp only [ms_ren, termReplacement]
            rw [show (⟨toOTVarName n, toOTTy ρ ty⟩ : SourceVar) = toOTKey ρ (n, ty) from rfl, hsf]
            rfl)
          (fun _ _ _ _ hl => by cases hl)
          (fun w hocc _ _ heq => hnotfree_t (heq ▸ hocc))
          (fun _ => Or.inr ⟨cv2, by
            rw [lookup_termSubstitution]; simp [ms_ren, termReplacement, toOTKey], hcv2_term⟩) 0
        rw [applyDB_empty] at hcomm
        simpa [toOTKey] using hcomm
      have halpha_before := toDB_eq_of_toDB_nil_eq halpha (before.map (toOTKey ρ))
      exact ⟨rsrc, hrsrc, hdbr.trans (congrArg _ halpha_before)⟩

/-- `Inst` preserves `WTerm` and agrees with `typeOnlySubstitution.apply`. -/
theorem inst_wterm {ρ : SymEnv} {tyin : TyPairs} {t r : HTerm} (hi : Inst tyin t r)
    (wt : WTerm ρ t) :
    ∃ wr : WTerm ρ r, wr.htype = typeSubst tyin wt.htype ∧
      wr.canon = (typeOnlySubstitution (toOTTyPairs ρ tyin)).apply wt.canon := by
  cases hi with
  | nil =>
    have hts : ∀ ty : HTy, typeSubst .nil ty = ty := by
      intro ty
      apply toOTTy_injective ρ
      rw [toOTTy_typeSubst]
      simp [toOTTyPairs, SourceSubstitution.apply_type, typeAction_nil]
    have hcanon : (typeOnlySubstitution []).apply wt.canon = wt.canon := by
      apply CanonicalTerm.ext_term
      exact applyDB_empty wt.canon.term
    exact ⟨wt, (hts wt.htype).symm, hcanon.symm⟩
  | @cons a b rest _ _ hirec =>
    obtain ⟨rsrc, hrsrc, hdb⟩ := instRec_toDB ρ hirec EnvAligned.nil wt.toSrc
    have hrchk : rsrc.check = some ((typeOnlySubstitution (toOTTyPairs ρ (.cons a b rest))).apply wt.canon) := by
      rw [SourceTerm.check_eq_some_iff]
      simpa [wt.toDB_eq, TypeCorrectTermSubstitution.apply, TermSubst.applyChecked] using hdb
    let wr := WTerm.of_check hrsrc hrchk
    have hty : wr.htype = typeSubst (.cons a b rest) wt.htype := by
      apply toOTTy_injective ρ
      rw [← wr.ty_eq, toOTTy_typeSubst, ← wt.ty_eq]
      rfl
    exact ⟨wr, hty, rfl⟩

/-- `TermImageInst` preserves `WTms`, `SortedAlpha`, and computes exact `Finset.image`! -/
theorem termImageInst_sound {ρ : SymEnv} {tyin : TyPairs} {l r : Tms} (hi : TermImageInst tyin l r)
    (hl : WTms ρ l) (hsl : SortedAlpha l) :
    WTms ρ r ∧ SortedAlpha r ∧
      toHypFinset ρ r = (toHypFinset ρ l).image (typeOnlySubstitution (toOTTyPairs ρ tyin)).apply := by
  induction hi with
  | nil => exact ⟨hl, hsl, by simp [toHypFinset]⟩
  | @consSame h h1 t t1 hih hit hsame ih =>
    obtain ⟨wh, _⟩ := hl h (by simp [tmsToList])
    have ht : WTms ρ t := fun x hx => hl x (by simp [tmsToList, hx])
    simp only [SortedAlpha, tmsToList, List.pairwise_cons] at hsl
    obtain ⟨_, _, hfin⟩ := ih ht hsl.2
    obtain ⟨wh1, _, hch1⟩ := inst_wterm hih wh
    have heq := (tmsEq_eq_yes_iff _ _).mp hsame
    cases heq
    have hself : (typeOnlySubstitution (toOTTyPairs ρ tyin)).apply wh.canon = wh.canon :=
      hch1.symm.trans (wh1.canon_unique wh)
    refine ⟨hl, List.pairwise_cons.mpr hsl, ?_⟩
    simp only [toHypFinset, wh.canonOf?_eq, Finset.image_insert, hself]
    rw [← hfin]
  | @consDiff h h1 t t1 r' hih hit _ hu ih =>
    obtain ⟨wh, hbh⟩ := hl h (by simp [tmsToList])
    have ht : WTms ρ t := fun x hx => hl x (by simp [tmsToList, hx])
    simp only [SortedAlpha, tmsToList, List.pairwise_cons] at hsl
    obtain ⟨hwt1, hst1, hfin1⟩ := ih ht hsl.2
    obtain ⟨wh1, hty1, hch1⟩ := inst_wterm hih wh
    have hbool1 : wh1.htype = boolTy := by
      rw [hty1, hbh]; rfl
    have hwh1_list : WTms ρ (.tmcons h1 .tmnil) := by
      intro x hx; simp only [tmsToList, List.mem_singleton] at hx; subst hx
      exact ⟨wh1, hbool1⟩
    have hsh1_list : SortedAlpha (.tmcons h1 .tmnil) := by simp [SortedAlpha, tmsToList]
    obtain ⟨hwr, hsr, hfinr, _⟩ := termUnion_sound hu hwh1_list hwt1 hsh1_list hst1
    refine ⟨hwr, hsr, ?_⟩
    rw [hfinr]
    simp only [toHypFinset, wh1.canonOf?_eq, wh.canonOf?_eq, hfin1, Finset.image_insert, hch1,
      Finset.insert_union, Finset.empty_union]

end Mettapedia.Languages.HOLLight.RuleModuleKernelSyntax
