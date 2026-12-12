module

public import Mettapedia.Languages.HOLLight.RuleModuleKernelSoundness
public import Mettapedia.Languages.HOLLight.SourceProfileModels

public meta import Mettapedia.Languages.HOLLight.RuleModuleKernelSoundness
import all Mettapedia.Languages.HOLLight.RuleModuleKernelSoundness
public meta import Mettapedia.Languages.HOLLight.SourceProfileModels
import all Mettapedia.Languages.HOLLight.SourceProfileModels
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
public section

/-!
# Soundness and Consistency of `HOLLightKernel.module` under the Standard Policy

This file extends `RuleModuleKernelSoundness` from `host = .sealed` (zero axioms) to
`host = .standard` (HOL Light's three standard axioms `ETA_AX`, `SELECT_AX`, `INFINITY_AX`,
gated by `HOLLightKernel.module`'s `Std` certification of `ind/0`, `@ : ('A -> bool) -> 'A`,
and the nine standard definitions `T`, `/\`, `==>`, `!`, `?`, `F`, `~`, `ONE_ONE`, `ONTO`).

With **no extra premises** and **no phase restrictions** on interleaving primitive declarations,
definitions, type definitions, and standard axioms:

1. **Unrestricted Standard Soundness & Consistency (`holModule_standard_sound_and_consistent`)**:
   Every HOLR v1 stream accepted under `CheckRel .standard decoded (.accepted nr emitted)` has a
   constructed full-domain Henkin model `M` carrying `M.ExtensionalChoiceInfinity indBase` that
   validates every universal definition schema, every admitted standard axiom, and every emitted
   hypothesis-free theorem, and `.bot` is not provable in the resulting background.
2. **Plain Non-Emission of Falsity (`holModule_standard_never_emits_false`)**:
   No accepted standard replay ever emits a hypothesis-free theorem equal to or α-equivalent to
   `holFalse` (`(\p:bool. p) = (\x:bool. (\p:bool. p) = (\p:bool. p))`) or `holFalseRedex`
   (`bool.ml` `F_DEF`).
3. **Non-Emission of Defined Falsity (`holModule_standard_never_emits_defined_false`)**:
   No accepted standard replay can emit both `|- f = holFalse` (or `|- f = holFalseRedex`) and
   `|- f` (or any α-equivalent theorem) with empty hypotheses (covering in particular HOL Light's
   standard constant `F`).
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Mettapedia.Languages.HOLLight.RuleModuleStandardSoundness

open Mettapedia.Logic
open Mettapedia.Languages.OpenTheory
open Mettapedia.Languages.OpenTheory.SignatureFormation
open Mettapedia.Languages.HOLLight
open Mettapedia.Languages.HOLLight.SourceSubstitution
open Mettapedia.Languages.HOLLight.DefinitionAdapters
open Mettapedia.Languages.HOLLight.DefinitionModelFamily
open Mettapedia.Languages.HOLLight.ModelInterpretation
open Mettapedia.Languages.HOLLight.UniversalDefinitionHistory
open Mettapedia.Languages.HOLLight.UniversalDefinitionModels
open Mettapedia.Languages.HOLLight.DefinitionSchemaClosure
open Mettapedia.Languages.HOLLight.DefinitionSchemaInstances
open Mettapedia.Languages.HOLLight.DefinitionSchemaSubstitution
open Mettapedia.Languages.HOLLight.RuleModulePrimitives
open Mettapedia.Languages.HOLLight.RuleModuleComparisonLaws
open Mettapedia.Languages.HOLLight.RuleModuleInterning
open Mettapedia.Languages.HOLLight.RuleModuleAlphaOrder
open Mettapedia.Languages.HOLLight.RuleModuleKernelSyntax
open Mettapedia.Languages.HOLLight.RuleModuleKernelSoundness

/-! ## Section 1: Standard-Policy Symbol Alignment, `indBase`, and `termStd` Alpha-Invariance -/

/-- The OpenTheory type operator assigned to `NEW_TYPE "ind" 0`. -/
def indOp : OpenTheory.TypeOp := .mk (holUserName nmInd) .undefined

theorem indOp_ne_bool : indOp ≠ OpenTheory.TypeOp.bool := fun h =>
  holUserName_ne_global nmInd "bool" (congrArg operatorName h)

theorem indOp_ne_function : indOp ≠ OpenTheory.TypeOp.function := fun h =>
  holUserName_ne_global nmInd "->" (congrArg operatorName h)

/-- The atomic base type `ind` whose carrier is fixed to `ULift Nat` in the standard model. -/
def indBase : OpenTheory.AtomicTy :=
  ⟨.op indOp [], by
    refine ⟨?_, ?_⟩
    · simp [OpenTheory.Ty.destFunction?]
    · simp only [OpenTheory.Ty.isBool]
      exact Bool.eq_false_iff.mpr (fun h => indOp_ne_bool ((TypeOp.same_eq_true_iff _ _).mp h))⟩

theorem indOp_toHOL : (OpenTheory.Ty.op indOp []).toHOL = .base indBase :=
  OpenTheory.Ty.toHOL_of_isAtomic indBase.property

/-- Standard-policy symbol alignment: every module name maps to its canonical OpenTheory printed
name, except that `nmAt` (`"@"`) may map to either `holUserName nmAt` (before/without standard
choice declaration) or `Name.global "@"` (`selectionConstant`, once declared at `stdChoiceType`). -/
structure StdSymEnvAligned (ρ : SymEnv) : Prop where
  typeOp_name : ∀ n, operatorName (ρ.typeOp n) = expectedTypeOpName n
  const_name : ∀ n,
    (n = nmAt ∧ constantName (ρ.constSym n) = OpenTheory.Name.global "@") ∨
    constantName (ρ.constSym n) = expectedConstName n

private theorem nmAt_ne_nmEq : nmAt ≠ nmEq := by decide
private theorem nmFun_ne_nmBool' : nmFun ≠ nmBool := by decide

theorem symEnv_base_stdAligned : StdSymEnvAligned SymEnv.base where
  typeOp_name := symEnv_base_nameAligned.typeOp_name
  const_name n := Or.inr (symEnv_base_nameAligned.const_name n)

private theorem stdConstName_inj {ρ : SymEnv} (hal : StdSymEnvAligned ρ) {a b : Str}
    (h : constantName (ρ.constSym a) = constantName (ρ.constSym b)) : a = b := by
  rcases hal.const_name a with ⟨rfl, ha⟩ | ha
  · rcases hal.const_name b with ⟨rfl, _⟩ | hb
    · rfl
    · rw [ha, hb] at h
      unfold expectedConstName at h
      by_cases hbEq : b = nmEq
      · simp only [hbEq, ↓reduceIte] at h; exact absurd h (by decide)
      · simp only [hbEq, ↓reduceIte] at h
        exact False.elim (holUserName_ne_global b "@" h.symm)
  · rcases hal.const_name b with ⟨rfl, hb⟩ | hb
    · rw [ha, hb] at h
      unfold expectedConstName at h
      by_cases haEq : a = nmEq
      · simp only [haEq, ↓reduceIte] at h; exact absurd h (by decide)
      · simp only [haEq, ↓reduceIte] at h
        exact False.elim (holUserName_ne_global a "@" h)
    · rw [ha, hb] at h
      exact expectedConstName_injective h

/-- Update `ρ` at a non-equality constant name `n` with provenance-bearing `c` having name
`holUserName n`. -/
def symEnvUpdateConstStd (ρ : SymEnv) (hal : StdSymEnvAligned ρ) (n : Str) (hne : n ≠ nmEq)
    (c : OpenTheory.Const) (hcn : constantName c = holUserName n) : SymEnv where
  typeOp := ρ.typeOp
  constSym m := if m = n then c else ρ.constSym m
  bool_eq := ρ.bool_eq
  fun_eq := ρ.fun_eq
  eq_eq := by simp [Ne.symm hne, ρ.eq_eq]
  typeOp_inj := ρ.typeOp_inj
  constSym_inj := by
    intro a b h
    have hn : constantName (if a = n then c else ρ.constSym a) =
        constantName (if b = n then c else ρ.constSym b) := congrArg constantName h
    by_cases ha : a = n
    · subst ha
      by_cases hb : b = a
      · exact hb.symm
      · simp only [↓reduceIte, hb, hcn] at hn
        rcases hal.const_name b with ⟨rfl, hbn⟩ | hbn
        · rw [hbn] at hn; exact False.elim (holUserName_ne_global a "@" hn)
        · rw [hbn] at hn
          have h1 : expectedConstName a = expectedConstName b := by
            simp only [expectedConstName, hne, ↓reduceIte]; exact hn
          exact expectedConstName_injective h1
    · by_cases hb : b = n
      · subst hb
        simp only [ha, ↓reduceIte, hcn] at hn
        rcases hal.const_name a with ⟨rfl, han⟩ | han
        · rw [han] at hn; exact False.elim (holUserName_ne_global b "@" hn.symm)
        · rw [han] at hn
          have h1 : expectedConstName a = expectedConstName b := by
            simp only [expectedConstName, hne, ↓reduceIte]; exact hn
          exact expectedConstName_injective h1
      · simp only [ha, hb, ↓reduceIte] at hn
        exact stdConstName_inj hal hn

theorem symEnvUpdateConstStd_aligned (ρ : SymEnv) (hal : StdSymEnvAligned ρ) (n : Str) (hne : n ≠ nmEq)
    (c : OpenTheory.Const) (hcn : constantName c = holUserName n) :
    StdSymEnvAligned (symEnvUpdateConstStd ρ hal n hne c hcn) where
  typeOp_name := hal.typeOp_name
  const_name m := by
    unfold symEnvUpdateConstStd
    by_cases hm : m = n
    · subst hm; exact Or.inr (by simp [hcn, expectedConstName, hne])
    · simp only [hm, ↓reduceIte]; exact hal.const_name m

/-- Update `ρ` at `nmAt` (`"@"`) to `ModelInterpretation.selectionConstant` (`Name.global "@"`). -/
def symEnvUpdateConstSel (ρ : SymEnv) (hal : StdSymEnvAligned ρ) : SymEnv where
  typeOp := ρ.typeOp
  constSym m := if m = nmAt then selectionConstant else ρ.constSym m
  bool_eq := ρ.bool_eq
  fun_eq := ρ.fun_eq
  eq_eq := by simp [Ne.symm nmAt_ne_nmEq, ρ.eq_eq]
  typeOp_inj := ρ.typeOp_inj
  constSym_inj := by
    intro a b h
    have hn : constantName (if a = nmAt then selectionConstant else ρ.constSym a) =
        constantName (if b = nmAt then selectionConstant else ρ.constSym b) := congrArg constantName h
    by_cases ha : a = nmAt
    · subst ha
      by_cases hb : b = nmAt
      · exact hb.symm
      · simp only [↓reduceIte, hb] at hn
        rcases hal.const_name b with ⟨hbat, _⟩ | hbn
        · exact absurd hbat hb
        · rw [hbn] at hn
          unfold expectedConstName at hn
          by_cases hbEq : b = nmEq
          · simp only [hbEq, ↓reduceIte, constantName, selectionConstant] at hn
            exact absurd hn (by decide)
          · simp only [hbEq, ↓reduceIte, constantName, selectionConstant] at hn
            exact False.elim (holUserName_ne_global b "@" hn.symm)
    · by_cases hb : b = nmAt
      · subst hb
        simp only [ha, ↓reduceIte] at hn
        rcases hal.const_name a with ⟨haat, _⟩ | han
        · exact absurd haat ha
        · rw [han] at hn
          unfold expectedConstName at hn
          by_cases haEq : a = nmEq
          · simp only [haEq, ↓reduceIte, constantName, selectionConstant] at hn
            exact absurd hn (by decide)
          · simp only [haEq, ↓reduceIte, constantName, selectionConstant] at hn
            exact False.elim (holUserName_ne_global a "@" hn)
      · simp only [ha, hb, ↓reduceIte] at hn
        exact stdConstName_inj hal hn

theorem symEnvUpdateConstSel_aligned (ρ : SymEnv) (hal : StdSymEnvAligned ρ) :
    StdSymEnvAligned (symEnvUpdateConstSel ρ hal) where
  typeOp_name := hal.typeOp_name
  const_name m := by
    unfold symEnvUpdateConstSel
    by_cases hm : m = nmAt
    · subst hm; exact Or.inl ⟨rfl, rfl⟩
    · have h := hal.const_name m
      simpa [hm] using h

/-- Update `ρ` at a non-primitive type operator name `n` with provenance-bearing `op`. -/
def symEnvUpdateTypeOpStd (ρ : SymEnv) (hal : StdSymEnvAligned ρ) (n : Str)
    (hb : n ≠ nmBool) (hf : n ≠ nmFun)
    (op : OpenTheory.TypeOp) (hopn : operatorName op = holUserName n) : SymEnv where
  typeOp m := if m = n then op else ρ.typeOp m
  constSym := ρ.constSym
  bool_eq := by simp [Ne.symm hb, ρ.bool_eq]
  fun_eq := by simp [Ne.symm hf, ρ.fun_eq]
  eq_eq := ρ.eq_eq
  typeOp_inj := by
    intro a b h
    have hname : expectedTypeOpName a = expectedTypeOpName b := by
      have hn : operatorName (if a = n then op else ρ.typeOp a) =
          operatorName (if b = n then op else ρ.typeOp b) := congrArg operatorName h
      have hside : ∀ m, operatorName (if m = n then op else ρ.typeOp m) = expectedTypeOpName m := by
        intro m
        by_cases hm : m = n
        · subst hm; simp [hopn, expectedTypeOpName, hb, hf]
        · simp [hm, hal.typeOp_name m]
      rw [hside a, hside b] at hn
      exact hn
    exact expectedTypeOpName_injective hname
  constSym_inj := ρ.constSym_inj

theorem symEnvUpdateTypeOpStd_aligned (ρ : SymEnv) (hal : StdSymEnvAligned ρ) (n : Str)
    (hb : n ≠ nmBool) (hf : n ≠ nmFun)
    (op : OpenTheory.TypeOp) (hopn : operatorName op = holUserName n) :
    StdSymEnvAligned (symEnvUpdateTypeOpStd ρ hal n hb hf op hopn) where
  typeOp_name m := by
    unfold symEnvUpdateTypeOpStd
    by_cases hm : m = n
    · subst hm; simp [hopn, expectedTypeOpName, hb, hf]
    · simp [hm, hal.typeOp_name m]
  const_name := hal.const_name

/-- Standard-policy alignment between `HOLLightKernel.module`'s `Thy`, `TheoryContext`, and `SymEnv`.
Identical to `ThyCtxAligned` plus freshness of `selectionConstant` (`Name.global "@"`) whenever
`nmAt` has not yet been declared in `thy`. -/
structure ThyCtxAlignedStd (thy : Thy) (ctx : TheoryContext) (ρ : SymEnv) : Prop where
  nameAligned : StdSymEnvAligned ρ
  typeOp_reg : ∀ n k, getTypeArity thy.tcs n = some k →
    ctx.signature.typeOperators (ρ.typeOp n) = some (val k)
  const_reg : ∀ n g, getConstType thy.ccs n = some g →
    ctx.signature.constants (ρ.constSym n) = some (toOTTy ρ g)
  typeOp_fresh : ∀ n, getTypeArity thy.tcs n = none →
    .typeOperator (holUserName n) ∉ ctx.names ∧ ρ.typeOp n = .mk (holUserName n) .undefined
  const_fresh : ∀ n, getConstType thy.ccs n = none →
    .constant (holUserName n) ∉ ctx.names ∧ ρ.constSym n = .mk (holUserName n) .undefined
  sel_fresh : getConstType thy.ccs nmAt = none →
    .constant (constantName selectionConstant) ∉ ctx.names

theorem initialTheory_alignedStd_coreContext :
    ThyCtxAlignedStd initialTheory ContextControls.coreContext SymEnv.base where
  nameAligned := symEnv_base_stdAligned
  typeOp_reg := initialTheory_aligned_coreContext.typeOp_reg
  const_reg := initialTheory_aligned_coreContext.const_reg
  typeOp_fresh := initialTheory_aligned_coreContext.typeOp_fresh
  const_fresh := initialTheory_aligned_coreContext.const_fresh
  sel_fresh _ := by
    simp only [ContextControls.coreContext, ContextControls.baseContext, ContextControls.booleanContext,
      TheoryContext.addConstant, TheoryContext.addTypeOperator, TheoryContext.empty,
      constantName, selectionConstant, Finset.mem_insert, Finset.notMem_empty, or_false, not_or]
    refine ⟨?_, (by intro h; cases h), (by intro h; cases h)⟩
    intro h; injection h with h2
    exact absurd h2 (by decide)

/-! Formation of types/terms transfers identically under `ThyCtxAlignedStd`. -/
mutual
theorem formedTy_to_TypeFormed_std {thy : Thy} {ctx : TheoryContext} {ρ : SymEnv}
    (hal : ThyCtxAlignedStd thy ctx ρ) :
    ∀ {ty : HTy}, FormedTyInThy thy ty → TypeFormed ctx.signature (toOTTy ρ ty)
  | .Tyvar _, _ => by simp [toOTTy, TypeFormed]
  | .Tyapp n args, ⟨⟨k, hk, hlen⟩, hargs⟩ => by
    simp only [toOTTy, TypeFormed]
    refine ⟨?_, formedTys_to_TypeFormed_std hal hargs⟩
    rw [toOTTyList_length, ← hlen]
    exact hal.typeOp_reg n k hk

theorem formedTys_to_TypeFormed_std {thy : Thy} {ctx : TheoryContext} {ρ : SymEnv}
    (hal : ThyCtxAlignedStd thy ctx ρ) :
    ∀ {ts : Tys}, FormedTysInThy thy ts →
      ∀ arg ∈ toOTTyList ρ ts, TypeFormed ctx.signature arg
  | .tynil, _, _, hm => by simp [toOTTyList] at hm
  | .tycons a rest, ⟨ha, hr⟩, arg, hm => by
    simp only [toOTTyList, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact formedTy_to_TypeFormed_std hal ha
    · exact formedTys_to_TypeFormed_std hal hr arg hm
end

theorem formedTerm_to_AnnotationsFormed_std_aux {thy : Thy} {ctx : TheoryContext} {ρ : SymEnv}
    (hal : ThyCtxAlignedStd thy ctx ρ) :
    ∀ {tm : HTerm} (bs : List Key) {src : SourceTerm},
      FormedTermInThy thy tm → toOTSource? ρ tm = some src →
      AnnotationsFormed ctx.signature (src.toDB (bs.map (toOTKey ρ)))
  | .Var n ty, bs, src, htf, hsrc => by
    simp only [toOTSource?, Option.some.injEq] at hsrc; subst hsrc
    simp only [SourceTerm.toDB]
    cases boundIndex ⟨toOTVarName n, toOTTy ρ ty⟩ (bs.map (toOTKey ρ)) with
    | some i => exact .bound i
    | none => exact .free (formedTy_to_TypeFormed_std hal htf)
  | .Const n ty, bs, src, ⟨htyf, g, b, hg, hsub⟩, hsrc => by
    simp only [toOTSource?, Option.some.injEq] at hsrc; subst hsrc
    simp only [SourceTerm.toDB]
    refine .constant (formedTy_to_TypeFormed_std hal htyf) ?_
    refine ⟨toOTTy ρ g, typeSubstitution (toOTTyPairs ρ b), hal.const_reg n g hg, ?_⟩
    rw [← toOTTy_typeSubst, hsub]
  | .Comb f x, bs, src, ⟨hff, hxf⟩, hsrc => by
    simp only [toOTSource?, bind, Option.bind] at hsrc
    cases hsf : toOTSource? ρ f with
    | none => simp [hsf] at hsrc
    | some sf =>
      rw [hsf] at hsrc
      cases hsx : toOTSource? ρ x with
      | none => simp [hsx] at hsrc
      | some sx =>
        simp only [hsx, pure, Option.some.injEq] at hsrc; subst hsrc
        simp only [SourceTerm.toDB]
        exact .app (formedTerm_to_AnnotationsFormed_std_aux hal bs hff hsf)
          (formedTerm_to_AnnotationsFormed_std_aux hal bs hxf hsx)
  | .Abs (.Var n ty) b, bs, src, ⟨hvf, hbf⟩, hsrc => by
    simp only [toOTSource?, bind, Option.bind] at hsrc
    cases hsb : toOTSource? ρ b with
    | none => simp [hsb] at hsrc
    | some sb =>
      simp only [hsb, pure, Option.some.injEq] at hsrc; subst hsrc
      have hmap : (⟨toOTVarName n, toOTTy ρ ty⟩ :: bs.map (toOTKey ρ)) = ((n, ty) :: bs).map (toOTKey ρ) := rfl
      simp only [SourceTerm.toDB, hmap]
      exact .abs (formedTy_to_TypeFormed_std hal hvf)
        (formedTerm_to_AnnotationsFormed_std_aux hal ((n, ty) :: bs) hbf hsb)
  | .Abs (.Const _ _) _, _, _, _, hsrc => by simp [toOTSource?] at hsrc
  | .Abs (.Comb _ _) _, _, _, _, hsrc => by simp [toOTSource?] at hsrc
  | .Abs (.Abs _ _) _, _, _, _, hsrc => by simp [toOTSource?] at hsrc

theorem formedTerm_to_AnnotationsFormed_std {thy : Thy} {ctx : TheoryContext} {ρ : SymEnv}
    (hal : ThyCtxAlignedStd thy ctx ρ) {tm : HTerm} (hf : FormedTermInThy thy tm) (w : WTerm ρ tm) :
    AnnotationsFormed ctx.signature w.canon.term := by
  rw [← w.toDB_eq]
  simpa using formedTerm_to_AnnotationsFormed_std_aux hal [] hf w.toSrc

theorem formedTys_of_only_tyvar_std {thy : Thy} :
    ∀ (ts : Tys), (∀ t ∈ tysToList ts, ∃ n, t = .Tyvar n) → FormedTysInThy thy ts
  | .tynil, _ => trivial
  | .tycons a rest, hall => by
    obtain ⟨n, rfl⟩ := hall a (by simp [tysToList])
    exact ⟨trivial, formedTys_of_only_tyvar_std rest (fun t ht => hall t (by simp [tysToList, ht]))⟩

private theorem namedVarOrder_eq_ty {x y : RuleModuleAlphaOrder.Key} :
    ∀ {bs : RuleModuleAlphaOrder.Env},
      (∀ p ∈ bs, p.1.2 = p.2.2) →
      RuleModuleAlphaOrder.namedVarOrder x y bs = .eq → x.2 = y.2
  | [], _, h => by
    change RuleModuleComparisonLaws.cmpTerm (.Var x.1 x.2) (.Var y.1 y.2) = .eq at h
    have heq := (RuleModuleInterning.cmpTerm_eq_iff _ _).mp h
    cases x; cases y; injection heq
  | (a, b) :: rest, hbs, h => by
    change (match tmEq (.Var x.1 x.2) (.Var a.1 a.2), tmEq (.Var y.1 y.2) (.Var b.1 b.2) with
      | .yes, .yes => RuleModulePrimitives.Ord.eq
      | .yes, .no => RuleModulePrimitives.Ord.lt
      | .no, .yes => RuleModulePrimitives.Ord.gt
      | .no, .no => RuleModuleAlphaOrder.namedVarOrder x y rest) = .eq at h
    cases hx : tmEq (.Var x.1 x.2) (.Var a.1 a.2) with
    | yes =>
      cases hy : tmEq (.Var y.1 y.2) (.Var b.1 b.2) with
      | yes =>
        have hxa := (RuleModuleInterning.tmEq_eq_yes_iff _ _).mp hx
        have hyb := (RuleModuleInterning.tmEq_eq_yes_iff _ _).mp hy
        have hab : a.2 = b.2 := hbs (a, b) (List.mem_cons_self)
        injection hxa with _ htx
        injection hyb with _ hty
        exact htx.trans (hab.trans hty.symm)
      | no =>
        rw [hx, hy] at h; cases h
    | no =>
      cases hy : tmEq (.Var y.1 y.2) (.Var b.1 b.2) with
      | yes =>
        rw [hx, hy] at h; cases h
      | no =>
        rw [hx, hy] at h
        exact namedVarOrder_eq_ty (fun p hp => hbs p (List.mem_cons_of_mem _ hp)) h

/-- `termStd` is invariant under α-equivalence (`namedOrder bs a b = some .eq`) when bound
variable pairs in `bs` have equal types (vacuously true for `bs = []`). -/
theorem termStd_eq_of_namedOrder_eq {s : Std} :
    ∀ {bs : RuleModuleAlphaOrder.Env} {a b : HTerm},
      (∀ p ∈ bs, p.1.2 = p.2.2) →
      namedOrder bs a b = some .eq → termStd s a = termStd s b
  | bs, .Var na tya, .Var nb tyb, hbs, h => by
    simp only [namedOrder, Option.some.injEq] at h
    have hty : tya = tyb := namedVarOrder_eq_ty hbs h
    simp [termStd, hty]
  | bs, .Const na tya, .Const nb tyb, _, h => by
    simp only [namedOrder, Option.some.injEq] at h
    obtain ⟨hna, hty⟩ := (RuleModuleInterning.cmpLeaf_eq_iff na tya nb tyb).mp h
    simp [termStd, hna, hty]
  | bs, .Comb fa xa, .Comb fb xb, hbs, h => by
    simp only [namedOrder, bind, Option.bind] at h
    cases hf : namedOrder bs fa fb with
    | none => rw [hf] at h; cases h
    | some o =>
      rw [hf] at h
      cases o with
      | lt => change some RuleModulePrimitives.Ord.lt = some .eq at h; cases h
      | gt => change some RuleModulePrimitives.Ord.gt = some .eq at h; cases h
      | eq =>
        change namedOrder bs xa xb = some .eq at h
        have h1 := termStd_eq_of_namedOrder_eq (s := s) hbs hf
        have h2 := termStd_eq_of_namedOrder_eq (s := s) hbs h
        simp [termStd, h1, h2]
  | bs, .Abs (.Var na tya) ba, .Abs (.Var nb tyb) bb, hbs, h => by
    simp only [namedOrder] at h
    cases ht : cmpType tya tyb with
    | lt => rw [ht] at h; change some RuleModulePrimitives.Ord.lt = some .eq at h; cases h
    | gt => rw [ht] at h; change some RuleModulePrimitives.Ord.gt = some .eq at h; cases h
    | eq =>
      rw [ht] at h
      change namedOrder (((na, tya), (nb, tyb)) :: bs) ba bb = some .eq at h
      have hty : tya = tyb := (RuleModuleInterning.cmpType_eq_iff tya tyb).mp ht
      have hbs' : ∀ p ∈ ((na, tya), (nb, tyb)) :: bs, p.1.2 = p.2.2 := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hty
        · exact hbs p hp
      have hb := termStd_eq_of_namedOrder_eq (s := s) hbs' h
      simp [termStd, hty, hb]
  | _, .Var _ _, .Const _ _, _, h | _, .Var _ _, .Comb _ _, _, h | _, .Var _ _, .Abs _ _, _, h
  | _, .Const _ _, .Var _ _, _, h | _, .Const _ _, .Comb _ _, _, h | _, .Const _ _, .Abs _ _, _, h
  | _, .Comb _ _, .Var _ _, _, h | _, .Comb _ _, .Const _ _, _, h | _, .Comb _ _, .Abs _ _, _, h
  | _, .Abs (.Var _ _) _, .Abs (.Const _ _) _, _, h | _, .Abs (.Var _ _) _, .Abs (.Comb _ _) _, _, h
  | _, .Abs (.Var _ _) _, .Abs (.Abs _ _) _, _, h => by
    cases h
  | _, .Abs v _, .Var _ _, _, h | _, .Abs v _, .Const _ _, _, h | _, .Abs v _, .Comb _ _, _, h => by
    cases v <;> cases h
  | _, .Abs (.Const _ _) _, b, _, h | _, .Abs (.Comb _ _) _, b, _, h | _, .Abs (.Abs _ _) _, b, _, h => by
    cases b <;> cases h

/-! ## Section 2: `StandardHistory` and Constructed Model with `ExtensionalChoiceInfinity` -/

/-- Fix an operator that is already registered in `final.signature` (not necessarily `initial`),
specializing every ambient family table at `fixed` while preserving all `Family` invariants. -/
noncomputable def fixFinalOperator.{w} {initial final : TheoryContext}
    {theory : HOL.ClosedTheorySet OpenTheory.Symbol}
    (prior : Family.{w} initial final theory) (fixed : OpenTheory.TypeOp) (arity : Nat)
    (registered : final.signature.typeOperators fixed = some arity)
    (family : List TypeFamilySemantics.Domain.{w} → TypeFamilySemantics.Domain.{w}) :
    Family.{w} initial final theory where
  includes := prior.includes
  operators := fun other => prior.operators (TypeFamilySemantics.extend other fixed family)
  model := fun other => prior.model (TypeFamilySemantics.extend other fixed family)
  carrier := fun other => prior.carrier (TypeFamilySemantics.extend other fixed family)
  fullDomains := fun other => prior.fullDomains (TypeFamilySemantics.extend other fixed family)
  localSymbols := fun other => prior.localSymbols (TypeFamilySemantics.extend other fixed family)
  equations := fun other => prior.equations (TypeFamilySemantics.extend other fixed family)
  freshOperators := by
    intro other operator replacement notBool notFunction fresh
    have different : operator ≠ fixed := by
      intro same; subst same; rw [registered] at fresh; cases fresh
    have hcomm : TypeFamilySemantics.extend (TypeFamilySemantics.extend other operator replacement) fixed family =
        TypeFamilySemantics.extend (TypeFamilySemantics.extend other fixed family) operator replacement := by
      funext cand args
      by_cases h1 : cand = fixed
      · subst h1; simp [TypeFamilySemantics.extend, Ne.symm different]
      · by_cases h2 : cand = operator
        · subst h2; simp [TypeFamilySemantics.extend, h1]
        · simp [TypeFamilySemantics.extend, h1, h2]
    rw [hcomm]
    exact prior.freshOperators (TypeFamilySemantics.extend other fixed family) operator replacement
      notBool notFunction fresh
  freshModels := by
    intro other operator replacement notBool notFunction fresh assignment
    have different : operator ≠ fixed := by
      intro same; subst same; rw [registered] at fresh; cases fresh
    have hcomm : TypeFamilySemantics.extend (TypeFamilySemantics.extend other operator replacement) fixed family =
        TypeFamilySemantics.extend (TypeFamilySemantics.extend other fixed family) operator replacement := by
      funext cand args
      by_cases h1 : cand = fixed
      · subst h1; simp [TypeFamilySemantics.extend, Ne.symm different]
      · by_cases h2 : cand = operator
        · subst h2; simp [TypeFamilySemantics.extend, h1]
        · simp [TypeFamilySemantics.extend, h1, h2]
    rw [hcomm]
    exact prior.freshModels (TypeFamilySemantics.extend other fixed family) operator replacement
      notBool notFunction fresh assignment
  instances := fun other => prior.instances (TypeFamilySemantics.extend other fixed family)

/-- Unrestricted chronological history for standard-policy HOL Light replays, supporting
arbitrarily interleaved primitive types (including `ind/0`), primitive constants (including
`@ : ('A -> bool) -> 'A`), constant definitions, type definitions, and semantically valid
standard axioms (`ETA_AX`, `SELECT_AX`, `INFINITY_AX`). -/
inductive StandardHistory (initial : TheoryContext) :
    TheoryContext → List OpenTheory.Theorem → List (HOL.ClosedFormula OpenTheory.Symbol) → Bool → Type where
  | nil : StandardHistory initial initial [] [] false
  | primitiveType {before : TheoryContext} {records : List OpenTheory.Theorem}
      {schemas : List (HOL.ClosedFormula OpenTheory.Symbol)} {hasInd : Bool}
      (prior : StandardHistory initial before records schemas hasInd)
      (op : OpenTheory.TypeOp) (arity : Nat)
      (notBool : op ≠ OpenTheory.TypeOp.bool) (notFunction : op ≠ OpenTheory.TypeOp.function)
      (fresh : .typeOperator (operatorName op) ∉ before.names) :
      StandardHistory initial (before.addTypeOperator op arity fresh) records schemas hasInd
  | primitiveInd {before : TheoryContext} {records : List OpenTheory.Theorem}
      {schemas : List (HOL.ClosedFormula OpenTheory.Symbol)} {hasInd : Bool}
      (prior : StandardHistory initial before records schemas hasInd)
      (fresh : .typeOperator (operatorName indOp) ∉ before.names) :
      StandardHistory initial (before.addTypeOperator indOp 0 fresh) records schemas true
  | primitiveConstant {before : TheoryContext} {records : List OpenTheory.Theorem}
      {schemas : List (HOL.ClosedFormula OpenTheory.Symbol)} {hasInd : Bool}
      (prior : StandardHistory initial before records schemas hasInd)
      (c : OpenTheory.Const) (schema : OpenTheory.Ty)
      (formed : TypeFormed before.signature schema)
      (notSel : c ≠ selectionConstant)
      (fresh : .constant (constantName c) ∉ before.names) :
      StandardHistory initial (before.addConstant c schema formed fresh) records schemas hasInd
  | primitiveSelection {before : TheoryContext} {records : List OpenTheory.Theorem}
      {schemas : List (HOL.ClosedFormula OpenTheory.Symbol)} {hasInd : Bool}
      (prior : StandardHistory initial before records schemas hasInd)
      (param : OpenTheory.Name)
      (formed : TypeFormed before.signature (selectionType (.var param)))
      (fresh : .constant (constantName selectionConstant) ∉ before.names) :
      StandardHistory initial
        (before.addConstant selectionConstant (selectionType (.var param)) formed fresh)
        records schemas hasInd
  | constant {before : TheoryContext} {records : List OpenTheory.Theorem}
      {schemas : List (HOL.ClosedFormula OpenTheory.Symbol)} {hasInd : Bool}
      (prior : StandardHistory initial before records schemas hasInd)
      (instances : SignatureFormation.InstanceWitnesses) (name : OpenTheory.Name)
      (notAt : name ≠ OpenTheory.Name.global "@")
      (source : OpenTheory.SourceTerm) (result : DefinitionAdapters.ContextConstantDefinitionResult)
      (accepted : admitConstantInTheory before instances name source = some result) :
      StandardHistory initial result.context
        (records ++ [result.output.definitionTheorem])
        (schemas ++ [DefinitionHistorySchemas.constantSchema result]) hasInd
  | typeDefinition {before : TheoryContext} {records : List OpenTheory.Theorem}
      {schemas : List (HOL.ClosedFormula OpenTheory.Symbol)} {hasInd : Bool}
      (prior : StandardHistory initial before records schemas hasInd)
      (instances : SignatureFormation.InstanceWitnesses)
      (request : OpenTheory.TypeOperatorDefinitionRequest)
      (absNotAt : request.abstractionName ≠ OpenTheory.Name.global "@")
      (repNotAt : request.representationName ≠ OpenTheory.Name.global "@")
      (result : DefinitionAdapters.SourceTypeDefinitionResult)
      (accepted : admitSourceTypeInTheory before instances request = some result)
      (existence : HOL.ClosedTheorySet.Provable (schemaBackground schemas)
        (ModelInterpretation.TypeAdmission.admittedImage accepted).formula) :
      StandardHistory initial result.context
        (records ++ [result.output.abstractionRepresentationTheorem,
                     result.output.representationAbstractionTheorem])
        (schemas ++ [abstractionRepresentationSchema (request := request) (result := result) TypeSubst.empty,
                     representationAbstractionSchema accepted TypeSubst.empty]) hasInd
  | validAxiom {before : TheoryContext} {records : List OpenTheory.Theorem}
      {schemas : List (HOL.ClosedFormula OpenTheory.Symbol)} {hasInd : Bool}
      (prior : StandardHistory initial before records schemas hasInd)
      (thm : OpenTheory.Theorem)
      (hhyp : thm.sequent.hyp = ∅)
      (formula : HOL.ClosedFormula OpenTheory.Symbol)
      (htr : TranslatesCompositionally [] thm.sequent.concl.term .prop formula)
      (hformed : AnnotationsFormed before.signature thm.sequent.concl.term)
      (hclosed : thm.sequent.concl.term.HasNoFreeVariables)
      (hvalid : ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
        M.FullDomains →
        (∀ f ∈ schemaBackground schemas, M.models f) →
        (∀ operand, M.models (selectionFormula operand)) →
        (hasInd = true → M.HasDedekindInfiniteBase indBase) →
        M.models formula) :
      StandardHistory initial before (records ++ [thm]) (schemas ++ [formula]) hasInd

namespace StandardHistory

variable {initial final : TheoryContext} {records : List OpenTheory.Theorem}
  {schemas : List (HOL.ClosedFormula OpenTheory.Symbol)} {hasInd : Bool}

theorem includes (h : StandardHistory initial final records schemas hasInd) :
    initial.signature.Includes final.signature := by
  induction h with
  | nil => exact Signature.Includes.refl _
  | primitiveType _ op arity _ _ fresh ih =>
      exact ih.trans (TheoryContext.addTypeOperator_includes _ op arity fresh)
  | primitiveInd _ fresh ih =>
      exact ih.trans (TheoryContext.addTypeOperator_includes _ indOp 0 fresh)
  | primitiveConstant _ c sch formed _ fresh ih =>
      exact ih.trans (TheoryContext.addConstant_includes _ c sch formed fresh)
  | primitiveSelection _ param formed fresh ih =>
      exact ih.trans (TheoryContext.addConstant_includes _ selectionConstant (selectionType (.var param)) formed fresh)
  | constant _ _ _ _ _ _ acc ih =>
      exact ih.trans (admitConstantInTheory_result acc).2.2.1
  | typeDefinition _ _ _ _ _ _ acc _ ih =>
      exact ih.trans (admitSourceTypeInTheory_result acc).1
  | validAxiom _ _ _ _ _ _ _ _ ih => exact ih

theorem schemas_ordinary (h : StandardHistory initial final records schemas hasInd)
    (primitives : Primitives initial) {formula : HOL.ClosedFormula OpenTheory.Symbol}
    (member : formula ∈ schemas) : OrdinarySymbols formula := by
  induction h with
  | nil => simp at member
  | primitiveType _ _ _ _ _ _ ih => exact ih member
  | primitiveInd _ _ ih => exact ih member
  | primitiveConstant _ _ _ _ _ _ ih => exact ih member
  | primitiveSelection _ _ _ _ ih => exact ih member
  | constant prior _ _ _ _ _ acc ih =>
      rcases List.mem_append.mp member with earlier | added
      · exact ih earlier
      · obtain rfl := List.mem_singleton.mp added
        exact DefinitionHistorySchemas.constantSchema_ordinary acc primitives.equalityParameter
          (prior.includes.2 _ _ primitives.equalityRegistered)
  | typeDefinition prior _ _ _ _ _ acc _ ih =>
      rcases List.mem_append.mp member with earlier | added
      · exact ih earlier
      · rcases List.mem_cons.mp added with rfl | added
        · exact ordinary_abstractionSchema acc
        · obtain rfl := List.mem_singleton.mp added
          exact ordinary_representationSchema acc primitives.equalityParameter
            (prior.includes.2 _ _ primitives.equalityRegistered)
  | validAxiom prior _ _ _ htr hformed hclosed _ ih =>
      rcases List.mem_append.mp member with earlier | added
      · exact ih earlier
      · obtain rfl := List.mem_singleton.mp added
        exact ordinary_of_closed_translation _ primitives.equalityParameter
          (prior.includes.2 _ _ primitives.equalityRegistered) htr hformed hclosed

theorem schemas_licensed (h : StandardHistory initial final records schemas hasInd)
    (primitives : Primitives initial) {formula : HOL.ClosedFormula OpenTheory.Symbol}
    (member : formula ∈ schemas) : DefinitionHistorySchemas.LicensedSchema final.signature formula := by
  induction h with
  | nil => simp at member
  | primitiveType _ op arity _ _ fresh ih =>
      exact (ih member).mono (TheoryContext.addTypeOperator_includes _ op arity fresh)
  | primitiveInd _ fresh ih =>
      exact (ih member).mono (TheoryContext.addTypeOperator_includes _ indOp 0 fresh)
  | primitiveConstant _ c sch formed _ fresh ih =>
      exact (ih member).mono (TheoryContext.addConstant_includes _ c sch formed fresh)
  | primitiveSelection _ param formed fresh ih =>
      exact (ih member).mono (TheoryContext.addConstant_includes _ selectionConstant (selectionType (.var param)) formed fresh)
  | constant prior _ _ _ _ _ acc ih =>
      rcases List.mem_append.mp member with earlier | added
      · exact (ih earlier).mono (admitConstantInTheory_result acc).2.2.1
      · obtain rfl := List.mem_singleton.mp added
        exact DefinitionHistorySchemas.constantSchema_licensed acc
          (prior.includes.1 _ _ primitives.functionArity)
          primitives.equalityParameter (prior.includes.2 _ _ primitives.equalityRegistered)
  | typeDefinition prior _ _ _ _ _ acc _ ih =>
      rcases List.mem_append.mp member with earlier | added
      · exact (ih earlier).mono (admitSourceTypeInTheory_result acc).1
      · rcases List.mem_cons.mp added with rfl | added
        · exact DefinitionHistorySchemas.abstractionSchema_licensed acc
            (prior.includes.1 _ _ primitives.functionArity)
            primitives.equalityParameter (prior.includes.2 _ _ primitives.equalityRegistered)
        · obtain rfl := List.mem_singleton.mp added
          exact DefinitionHistorySchemas.representationSchema_licensed acc
            (prior.includes.1 _ _ primitives.functionArity)
            primitives.equalityParameter (prior.includes.2 _ _ primitives.equalityRegistered)
  | validAxiom _ _ _ _ htr hformed _ _ ih =>
      rcases List.mem_append.mp member with earlier | added
      · exact ih earlier
      · obtain rfl := List.mem_singleton.mp added
        exact ⟨[], _, _, htr, hformed, ContextFormed.nil _, rfl⟩

theorem background_closed (h : StandardHistory initial final records schemas hasInd)
    (primitives : Primitives initial) :
    VariableFreeSubstitutionClosed (schemaBackground schemas) where
  variableFree := by
    rintro formula ⟨schema, member, image⟩ sourceVar
    exact (image.ordinary (h.schemas_ordinary primitives member)).variableFree sourceVar
  substitutionClosed := by
    rintro substitution formula ⟨schema, member, image⟩
    rw [targetMap_eq_typeMap (image.ordinary (h.schemas_ordinary primitives member))]
    exact ⟨schema, member, TypeImageOrbit.image substitution.raw.types image⟩

private theorem background_prefix (first second : List (HOL.ClosedFormula OpenTheory.Symbol)) :
    schemaBackground first ⊆ schemaBackground (first ++ second) := by
  rintro formula ⟨schema, member, image⟩
  exact ⟨schema, List.mem_append_left _ member, image⟩

private theorem translated_mono {first second : HOL.ClosedTheorySet OpenTheory.Symbol}
    (included : first ⊆ second) {sequent : OpenTheory.Sequent}
    (proof : TranslatedProvable first sequent) : TranslatedProvable second sequent := by
  obtain ⟨formula, translated, derivation⟩ := proof
  exact ⟨formula, translated, HOL.ClosedTheorySet.provable_mono
    (fun {_} member => Set.union_subset_union_left (translatedHypotheses sequent.hyp) included member) derivation⟩

theorem record_translated_provable (h : StandardHistory initial final records schemas hasInd)
    {recorded : OpenTheory.Theorem} (member : recorded ∈ records) :
    TranslatedProvable (schemaBackground schemas) recorded.sequent := by
  induction h with
  | nil => simp at member
  | primitiveType _ _ _ _ _ _ ih => exact ih member
  | primitiveInd _ _ ih => exact ih member
  | primitiveConstant _ _ _ _ _ _ ih => exact ih member
  | primitiveSelection _ _ _ _ ih => exact ih member
  | constant _ _ _ _ _ result acc ih =>
      rcases List.mem_append.mp member with earlier | added
      · exact translated_mono (background_prefix _ _) (ih earlier)
      · obtain rfl := List.mem_singleton.mp added
        apply (translatedProvable_iff_compositionallyProvable _ _).mpr
        refine ⟨DefinitionHistorySchemas.constantSchema result,
          DefinitionHistorySchemas.constantSchema_translated acc, ?_⟩
        apply HOL.ClosedTheorySet.provable_of_mem
        exact Or.inl ⟨_, List.mem_append_right _ List.mem_cons_self, TypeImageOrbit.original⟩
  | @typeDefinition _ _ priorSchemas _ _ _ request _ _ result acc _ ih =>
      rcases List.mem_append.mp member with earlier | added
      · exact translated_mono (background_prefix _ _) (ih earlier)
      · have localSubset : typeDefinitionTheory acc ⊆ schemaBackground
          (priorSchemas ++ [abstractionRepresentationSchema (request := request) (result := result) TypeSubst.empty,
            representationAbstractionSchema acc TypeSubst.empty]) := by
          rintro formula (first | second)
          · exact ⟨_, List.mem_append_right _ List.mem_cons_self, first⟩
          · exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), second⟩
        rcases List.mem_cons.mp added with rfl | added
        · exact translated_mono localSubset (definition_rows_translated_provable acc _ List.mem_cons_self)
        · obtain rfl := List.mem_singleton.mp added
          exact translated_mono localSubset (definition_rows_translated_provable acc _
            (List.mem_cons_of_mem _ List.mem_cons_self))
  | validAxiom _ thm _ formula htr _ _ _ ih =>
      rcases List.mem_append.mp member with earlier | added
      · exact translated_mono (background_prefix _ _) (ih earlier)
      · obtain rfl := List.mem_singleton.mp added
        apply (translatedProvable_iff_compositionallyProvable _ _).mpr
        refine ⟨formula, htr, ?_⟩
        apply HOL.ClosedTheorySet.provable_of_mem
        exact Or.inl ⟨formula, List.mem_append_right _ List.mem_cons_self, TypeImageOrbit.original⟩

theorem configured_kernel_provable (h : StandardHistory initial final records schemas hasInd)
    (primitives : Primitives initial) (policy : AxiomPolicy)
    (authorizedRows : ∀ sequent, policy sequent → ∃ recorded ∈ records, recorded.sequent = sequent)
    {out : OpenTheory.Theorem} (derived : Mettapedia.Logic.Derives (HOLLight.Rule policy) out) :
    TranslatedProvable (schemaBackground schemas) out.sequent := by
  apply derives_translatedProvable_of_policy (h.background_closed primitives) _ (derives_shared policy derived)
  intro sequent authorized
  obtain ⟨recorded, member, rfl⟩ := authorizedRows sequent authorized
  exact h.record_translated_provable member

noncomputable def typeOfConfigured (h : StandardHistory initial final records schemas hasInd)
    (primitives : Primitives initial) (policy : AxiomPolicy)
    (authorizedRows : ∀ sequent, policy sequent → ∃ recorded ∈ records, recorded.sequent = sequent)
    (instances : SignatureFormation.InstanceWitnesses)
    (request : OpenTheory.TypeOperatorDefinitionRequest)
    (absNotAt : request.abstractionName ≠ OpenTheory.Name.global "@")
    (repNotAt : request.representationName ≠ OpenTheory.Name.global "@")
    (result : DefinitionAdapters.SourceTypeDefinitionResult)
    (accepted : admitSourceTypeInTheory final instances request = some result)
    (derived : Mettapedia.Logic.Derives (HOLLight.Rule policy) request.existence) :
    StandardHistory initial result.context
      (records ++ [result.output.abstractionRepresentationTheorem,
                   result.output.representationAbstractionTheorem])
      (schemas ++ [abstractionRepresentationSchema (request := request) (result := result) TypeSubst.empty,
                   representationAbstractionSchema accepted TypeSubst.empty]) hasInd := by
  apply StandardHistory.typeDefinition h instances request absNotAt repNotAt result accepted
  have proof := (translatedProvable_iff_compositionallyProvable _ _).mp
    (h.configured_kernel_provable primitives policy authorizedRows derived)
  obtain ⟨formula, translated, proven⟩ := proof
  have same := eq_of_heq (translated.unique (ModelInterpretation.TypeAdmission.admittedImage accepted).conclusionTranslated).2
  subst formula
  apply HOL.ClosedTheorySet.provable_mono _ proven
  rintro sentence (backgroundMember | hypotheses)
  · exact backgroundMember
  · obtain ⟨term, member, _⟩ := hypotheses
    rw [(UniformTypeDefinitionFamily.admitted_parameter_guards accepted).2.2] at member
    exact absurd member (Finset.notMem_empty _)

/-- Invariant 1: every unregistered constant `c ≠ selectionConstant` retains `sourceDefault`. -/
def UndefinedDefault {theory : HOL.ClosedTheorySet OpenTheory.Symbol}
    (F : Family.{0} initial final theory) : Prop :=
  ∀ (other : TypeFamilySemantics.OperatorFamilies.{0})
    (assignment : TypeFamilySemantics.Assignment.{0})
    (c : OpenTheory.Const) (ann : OpenTheory.Ty) {type : HOL.Ty OpenTheory.AtomicTy}
    (typed : ann.toHOL = type),
    final.signature.constants c = none → c ≠ selectionConstant →
    HEq ((F.model other assignment).constDen (.constant c ann typed))
      (ModelInstanceCoherence.sourceDefault (F.operators other) assignment type)

/-- Invariant 2: `selectionConstant` (`Name.global "@"`) always denotes `sourceSelection`. -/
def SelectionSound {theory : HOL.ClosedTheorySet OpenTheory.Symbol}
    (F : Family.{0} initial final theory) : Prop :=
  ∀ (other : TypeFamilySemantics.OperatorFamilies.{0})
    (assignment : TypeFamilySemantics.Assignment.{0})
    (operand : OpenTheory.Ty),
    HEq ((F.model other assignment).constDen
      (.constant selectionConstant (selectionType operand) (selectionType_toHOL operand)))
      (ModelInterpretation.sourceSelection (F.operators other) assignment operand)

/-- Invariant 3: `indOp` maps to `individualDomain = ⟨ULift Nat, .up 0⟩` (unconditionally once
`hasInd = true`, and whenever `other indOp = fun _ => individualDomain` otherwise). -/
def IndNat (hasInd : Bool) {theory : HOL.ClosedTheorySet OpenTheory.Symbol}
    (F : Family.{0} initial final theory) : Prop :=
  (hasInd = true → ∀ other, (F.operators other) indOp = fun _ => SourceProfileModels.individualDomain.{0}) ∧
  (∀ other, other indOp = (fun _ => SourceProfileModels.individualDomain.{0}) →
    (F.operators other) indOp = fun _ => SourceProfileModels.individualDomain.{0})

private theorem selection_models_of_heq {C₁ C₂ : OpenTheory.AtomicTy → Type 1}
    (hC : C₁ = C₂)
    (operand : OpenTheory.Ty)
    (sel₁ : HOL.Ty.denote.{0, 1} C₁ ((operand.toHOL.arr .prop).arr operand.toHOL))
    (sel₂ : HOL.Ty.denote.{0, 1} C₂ ((operand.toHOL.arr .prop).arr operand.toHOL))
    (hsel : HEq sel₁ sel₂)
    (hspec : ∀ (p : HOL.Ty.denote.{0, 1} C₂ (operand.toHOL.arr .prop)),
      (∃ x, (p x).down) → (p (sel₂ p)).down) :
    ∀ (p : HOL.Ty.denote.{0, 1} C₁ (operand.toHOL.arr .prop)),
      (∃ x, (p x).down) → (p (sel₁ p)).down := by
  subst hC
  cases eq_of_heq hsel
  exact hspec

private theorem selection_models_of_sound {theory : HOL.ClosedTheorySet OpenTheory.Symbol}
    {F : Family.{0} initial final theory} (hsel : SelectionSound F)
    (other : TypeFamilySemantics.OperatorFamilies.{0})
    (assignment : TypeFamilySemantics.Assignment.{0})
    (operand : OpenTheory.Ty) :
    (F.model other assignment).models (selectionFormula operand) := by
  change ∀ predicate, (F.model other assignment).adm (.arr operand.toHOL .prop) predicate →
    ∀ value, (F.model other assignment).adm operand.toHOL value →
      (predicate value).down →
      (predicate ((F.model other assignment).constDen
        (.constant selectionConstant (selectionType operand) (selectionType_toHOL operand))
        predicate)).down
  intro predicate _ value _ holds
  exact selection_models_of_heq (F.carrier other assignment) operand
    ((F.model other assignment).constDen
      (.constant selectionConstant (selectionType operand) (selectionType_toHOL operand)))
    (ModelInterpretation.sourceSelection (F.operators other) assignment operand)
    (hsel other assignment operand)
    (ModelInterpretation.sourceSelection_specified (F.operators other) assignment operand)
    predicate ⟨value, holds⟩

private theorem ind_carrier_eq_nat {theory : HOL.ClosedTheorySet OpenTheory.Symbol}
    {F : Family.{0} initial final theory}
    {other : TypeFamilySemantics.OperatorFamilies.{0}}
    (hind : (F.operators other) indOp = fun _ => SourceProfileModels.individualDomain.{0})
    (assignment : TypeFamilySemantics.Assignment.{0}) :
    (F.model other assignment).Carrier indBase = ULift.{1, 0} Nat := by
  rw [F.carrier other assignment]
  simp only [TypeFamilySemantics.atomicCarrier, indBase, TypeFamilySemantics.evaluate,
    TypeFamilySemantics.primitiveFamilies, TypeOp.same_eq_true_iff, indOp_ne_bool,
    indOp_ne_function, ↓reduceIte, hind, SourceProfileModels.individualDomain]

private noncomputable def ind_infinity_of_nat {theory : HOL.ClosedTheorySet OpenTheory.Symbol}
    {F : Family.{0} initial final theory}
    {other : TypeFamilySemantics.OperatorFamilies.{0}}
    (hind : (F.operators other) indOp = fun _ => SourceProfileModels.individualDomain.{0})
    (assignment : TypeFamilySemantics.Assignment.{0}) :
    (F.model other assignment).DedekindInfinityWitness indBase :=
  HOL.HenkinModel.DedekindInfinityWitness.ofNatEquiv
    (F.fullDomains other assignment)
    ((Equiv.cast (ind_carrier_eq_nat hind assignment)).trans Equiv.ulift)

private def defaultOfBase {C : OpenTheory.AtomicTy → Type 1}
    (baseInh : ∀ a, C a) : (τ : HOL.Ty OpenTheory.AtomicTy) → HOL.Ty.denote.{0, 1} C τ
  | .prop => .up True
  | .base a => baseInh a
  | .arr _ τ => fun _ => defaultOfBase baseInh τ

private noncomputable def inhabitedDomains_of_family {theory : HOL.ClosedTheorySet OpenTheory.Symbol}
    (F : Family.{0} initial final theory)
    (other : TypeFamilySemantics.OperatorFamilies.{0})
    (assignment : TypeFamilySemantics.Assignment.{0}) :
    (F.model other assignment).InhabitedDomains where
  witness τ :=
    let M := F.model other assignment
    let baseInh : ∀ a : OpenTheory.AtomicTy, M.Carrier a := fun a =>
      cast (congrArg (fun C => C a) (F.carrier other assignment).symm)
        (TypeFamilySemantics.evaluate (TypeFamilySemantics.primitiveFamilies (F.operators other))
          assignment a.val).inhabitant
    defaultOfBase baseInh τ
  witness_admissible τ := F.fullDomains other assignment τ _

private theorem initialModel_undef_default_std (primitives : Primitives initial) :
    UndefinedDefault (Family.nil.{0} primitives) := by
  intro other assignment c ann type typed _ hne
  change HEq (ModelInterpretation.interpretation other assignment
    (ModelInstanceCoherence.domainMeanings other assignment) (.constant c ann typed)) _
  simp only [ModelInterpretation.interpretation]
  split
  · rfl
  · rename_i operand hrec
    exact False.elim (hne ((selectionOperand?_eq_some_iff _ _ _).mp hrec).1)

private theorem initialModel_selection_sound (primitives : Primitives initial) :
    SelectionSound (Family.nil.{0} primitives) :=
  fun other assignment operand =>
    heq_of_eq (ModelInterpretation.model_selection other assignment
      (ModelInstanceCoherence.domainMeanings other assignment) operand)

theorem constDen_typed_heq {M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol}
    (c : OpenTheory.Const) {a1 a2 : OpenTheory.Ty} (ha : a1 = a2)
    {t1 t2 : HOL.Ty OpenTheory.AtomicTy} (ht1 : a1.toHOL = t1) (ht2 : a2.toHOL = t2) :
    HEq (M.constDen (.constant c a1 ht1)) (M.constDen (.constant c a2 ht2)) := by
  subst ha; subst ht1; subst ht2; rfl

/-- Construct the complete `DefinitionModelFamily.Family` together with `UndefinedDefault`,
`SelectionSound`, and `IndNat` for every `StandardHistory`. -/
noncomputable def buildAll (primitives : Primitives initial)
    (h : StandardHistory initial final records schemas hasInd) :
    Σ' (F : Family.{0} initial final (schemaBackground schemas)),
      UndefinedDefault F ∧ SelectionSound F ∧ IndNat hasInd F := by
  induction h with
  | nil =>
      refine ⟨(Family.nil primitives).retheorize (schemaBackground []) ?_,
        initialModel_undef_default_std primitives,
        initialModel_selection_sound primitives,
        ⟨(fun h => by cases h), (fun _ h => h)⟩⟩
      rintro other assignment formula ⟨schema, member, _⟩
      simp at member
  | @primitiveType before oldRows oldSchemas hInd prior op arity notBool notFun fresh ih =>
      let F := ih.1
      have hinc := before.addTypeOperator_includes op arity fresh
      let F' : Family.{0} initial (before.addTypeOperator op arity fresh) (schemaBackground oldSchemas) :=
        { includes := F.includes.trans hinc
          operators := F.operators
          model := F.model
          carrier := F.carrier
          fullDomains := F.fullDomains
          localSymbols := F.localSymbols
          equations := F.equations
          freshOperators := fun other op' fam nb nf hfr' =>
            F.freshOperators other op' fam nb nf (by
              cases h0 : before.signature.typeOperators op' with
              | none => rfl
              | some k => exact absurd (hinc.1 _ _ h0) (by rw [hfr']; intro hc; cases hc))
          freshModels := fun other op' fam nb nf hfr' assignment =>
            F.freshModels_withTypes other (before.addTypeOperator op arity fresh).signature
              hinc.1 op' fam nb nf hfr' assignment
          instances := fun other later htypes assignment sub =>
            F.instances other later (fun op' k hk => htypes op' k (hinc.1 _ _ hk)) assignment sub }
      exact ⟨F', ih.2⟩
  | @primitiveInd before oldRows oldSchemas hInd prior fresh ih =>
      let F := ih.1
      have hinc := before.addTypeOperator_includes indOp 0 fresh
      have hnone_ind : before.signature.typeOperators indOp = none := before.operator_unregistered indOp fresh
      let F1 : Family.{0} initial (before.addTypeOperator indOp 0 fresh) (schemaBackground oldSchemas) :=
        { includes := F.includes.trans hinc
          operators := F.operators
          model := F.model
          carrier := F.carrier
          fullDomains := F.fullDomains
          localSymbols := F.localSymbols
          equations := F.equations
          freshOperators := fun other op' fam nb nf hfr' =>
            F.freshOperators other op' fam nb nf (by
              cases h0 : before.signature.typeOperators op' with
              | none => rfl
              | some k => exact absurd (hinc.1 _ _ h0) (by rw [hfr']; intro hc; cases hc))
          freshModels := fun other op' fam nb nf hfr' assignment =>
            F.freshModels_withTypes other (before.addTypeOperator indOp 0 fresh).signature
              hinc.1 op' fam nb nf hfr' assignment
          instances := fun other later htypes assignment sub =>
            F.instances other later (fun op' k hk => htypes op' k (hinc.1 _ _ hk)) assignment sub }
      let F2 := fixFinalOperator F1 indOp 0 (before.addTypeOperator_registered indOp 0 fresh)
        (fun _ => SourceProfileModels.individualDomain.{0})
      have hop_ind : ∀ other, (F2.operators other) indOp = fun _ => SourceProfileModels.individualDomain.{0} := by
        intro other
        funext args
        change (F.operators (TypeFamilySemantics.extend other indOp
          (fun _ => SourceProfileModels.individualDomain.{0}))) indOp args = _
        rw [F.freshOperators other indOp (fun _ => SourceProfileModels.individualDomain.{0})
          indOp_ne_bool indOp_ne_function hnone_ind]
        simp [TypeFamilySemantics.extend]
      refine ⟨F2,
        fun other assignment c ann type typed hnone hns =>
          ih.2.1 (TypeFamilySemantics.extend other indOp (fun _ => SourceProfileModels.individualDomain.{0}))
            assignment c ann typed hnone hns,
        fun other assignment operand =>
          ih.2.2.1 (TypeFamilySemantics.extend other indOp (fun _ => SourceProfileModels.individualDomain.{0}))
            assignment operand,
        ⟨fun _ => hop_ind, fun other _ => hop_ind other⟩⟩
  | @primitiveConstant before oldRows oldSchemas hInd prior c sch formed notSel fresh ih =>
      let F := ih.1
      have hinc := before.addConstant_includes c sch formed fresh
      have hnone_c : before.signature.constants c = none := before.constant_unregistered c fresh
      let F' : Family.{0} initial (before.addConstant c sch formed fresh) (schemaBackground oldSchemas) :=
        { includes := F.includes.trans hinc
          operators := F.operators
          model := F.model
          carrier := F.carrier
          fullDomains := F.fullDomains
          localSymbols := F.localSymbols
          equations := F.equations
          freshOperators := F.freshOperators
          freshModels := fun other op' fam nb nf hfr assignment =>
            have priorAg := F.freshModels other op' fam nb nf hfr assignment
            { carriers := fun type htf =>
                priorAg.carriers type
                  ((ModelInstanceCoherence.typeFormed_eq_of_operators
                    (before.addConstant c sch formed fresh).signature before.signature rfl _).mp htf)
              constants := fun c' ann type typed htf hdec => by
                have htf_old : TypeFormed before.signature ann :=
                  (ModelInstanceCoherence.typeFormed_eq_of_operators
                    (before.addConstant c sch formed fresh).signature before.signature rfl ann).mp htf
                by_cases hcc : c' = c
                · subst c'
                  have h1 := ih.2.1 (TypeFamilySemantics.extend other op' fam) assignment c ann typed hnone_c notSel
                  have h2 := ih.2.1 other assignment c ann typed hnone_c notSel
                  rw [F.freshOperators other op' fam nb nf hfr] at h1
                  have htf' : TypeFormed before.signature (OpenTheory.Ty.fromHOL type) := by
                    rw [← typed, OpenTheory.Ty.fromHOL_toHOL]; exact htf_old
                  exact h1.trans ((ModelInstanceCoherence.domainMeanings_extend_formed before.signature
                    (F.operators other) op' fam nb nf hfr assignment (.constant c ann typed) htf').trans h2.symm)
                · obtain ⟨s, sub, hreg, heq⟩ := hdec
                  have hreg' : before.signature.constants c' = some s := by
                    simpa [TheoryContext.addConstant, Signature.addConstant, OpenTheory.Const.same_eq_true_iff, hcc] using hreg
                  exact priorAg.constants c' ann typed htf_old ⟨s, sub, hreg', heq⟩
              variableValues := fun sv _ typed htf =>
                priorAg.variableValues sv typed
                  ((ModelInstanceCoherence.typeFormed_eq_of_operators
                    (before.addConstant c sch formed fresh).signature before.signature rfl _).mp htf) }
          instances := fun other later htypes assignment sub =>
            have priorAg := F.instances other later htypes assignment sub
            { carriers := fun type htf =>
                priorAg.carriers type
                  ((ModelInstanceCoherence.typeFormed_eq_of_operators
                    (ConstantHistoryExpandedTypes.withTypes (before.addConstant c sch formed fresh).signature later)
                    (ConstantHistoryExpandedTypes.withTypes before.signature later) rfl _).mp htf)
              constants := fun c' ann type typed htf hdec => by
                have htf_old : TypeFormed (ConstantHistoryExpandedTypes.withTypes before.signature later) ann :=
                  (ModelInstanceCoherence.typeFormed_eq_of_operators
                    (ConstantHistoryExpandedTypes.withTypes (before.addConstant c sch formed fresh).signature later)
                    (ConstantHistoryExpandedTypes.withTypes before.signature later) rfl ann).mp htf
                by_cases hcc : c' = c
                · subst c'
                  have h1 := ih.2.1 other
                    (TypeFamilySemantics.reindex (TypeFamilySemantics.primitiveFamilies (F.operators other)) sub assignment)
                    c ann typed hnone_c notSel
                  have h2 := ModelInstanceCoherence.domainMeanings_instance (F.operators other) assignment sub
                    (.constant c ann typed)
                  have h3 := ih.2.1 other assignment c (sub.apply ann)
                    (type := HOL.Ty.substitute sub.baseInstance type)
                    (by rw [← TypeSubst.substitute_toHOL, typed]) hnone_c notSel
                  have h4 := HOL.Ty.denoteSubstituteEquiv_symm_apply_heq sub.baseInstance
                    (F.model other assignment).Carrier type
                    ((F.model other assignment).constDen (sub.symbolInstance (.constant c ann typed)))
                  exact h1.trans (h2.trans (h3.symm.trans h4.symm))
                · obtain ⟨s, s2, hreg, heq⟩ := hdec
                  have hreg' : (ConstantHistoryExpandedTypes.withTypes before.signature later).constants c' = some s := by
                    simpa [ConstantHistoryExpandedTypes.withTypes, TheoryContext.addConstant, Signature.addConstant,
                      OpenTheory.Const.same_eq_true_iff, hcc] using hreg
                  exact priorAg.constants c' ann typed htf_old ⟨s, s2, hreg', heq⟩
              variableValues := fun sv _ typed htf =>
                priorAg.variableValues sv typed
                  ((ModelInstanceCoherence.typeFormed_eq_of_operators
                    (ConstantHistoryExpandedTypes.withTypes (before.addConstant c sch formed fresh).signature later)
                    (ConstantHistoryExpandedTypes.withTypes before.signature later) rfl _).mp htf) } }
      refine ⟨F', fun other assignment c' ann type typed hnone' hns => ?_, ih.2.2.1, ih.2.2.2⟩
      have hnone : before.signature.constants c' = none := by
        cases h0 : before.signature.constants c' with
        | none => rfl
        | some s => exact absurd (hinc.2 _ _ h0) (by rw [hnone']; intro hc; cases hc)
      exact ih.2.1 other assignment c' ann typed hnone hns
  | @primitiveSelection before oldRows oldSchemas hInd prior param formed fresh ih =>
      let F := ih.1
      let final' := before.addConstant selectionConstant (selectionType (.var param)) formed fresh
      have hinc := before.addConstant_includes selectionConstant (selectionType (.var param)) formed fresh
      have hsel_reg : final'.signature.constants selectionConstant = some (selectionType (.var param)) :=
        before.addConstant_registered selectionConstant (selectionType (.var param)) formed fresh
      let F' : Family.{0} initial final' (schemaBackground oldSchemas) :=
        { includes := F.includes.trans hinc
          operators := F.operators
          model := F.model
          carrier := F.carrier
          fullDomains := F.fullDomains
          localSymbols := F.localSymbols
          equations := F.equations
          freshOperators := F.freshOperators
          freshModels := fun other op' fam nb nf hfr assignment =>
            have priorAg := F.freshModels other op' fam nb nf hfr assignment
            { carriers := fun type htf =>
                priorAg.carriers type
                  ((ModelInstanceCoherence.typeFormed_eq_of_operators final'.signature before.signature rfl _).mp htf)
              constants := fun c' ann type typed htf hdec => by
                have htf_old : TypeFormed before.signature ann :=
                  (ModelInstanceCoherence.typeFormed_eq_of_operators final'.signature before.signature rfl ann).mp htf
                by_cases hcc : c' = selectionConstant
                · subst c'
                  obtain ⟨operand, rfl⟩ := ModelInstanceCoherence.declared_selection_instance final'.signature param hsel_reg hdec
                  have hop_formed : TypeFormed before.signature operand := (htf_old.function_components _).2
                  have h1 : HEq ((F.model (TypeFamilySemantics.extend other op' fam) assignment).constDen
                      (.constant selectionConstant (selectionType operand) typed))
                      (ModelInterpretation.sourceSelection (F.operators (TypeFamilySemantics.extend other op' fam)) assignment operand) :=
                    (constDen_typed_heq selectionConstant rfl typed (selectionType_toHOL operand)).trans
                      (ih.2.2.1 (TypeFamilySemantics.extend other op' fam) assignment operand)
                  rw [F.freshOperators other op' fam nb nf hfr] at h1
                  have h2 : HEq ((F.model other assignment).constDen
                      (.constant selectionConstant (selectionType operand) typed))
                      (ModelInterpretation.sourceSelection (F.operators other) assignment operand) :=
                    (constDen_typed_heq selectionConstant rfl typed (selectionType_toHOL operand)).trans
                      (ih.2.2.1 other assignment operand)
                  exact h1.trans ((ModelInstanceCoherence.sourceSelection_extend_formed before.signature
                    (F.operators other) op' fam nb nf hfr assignment operand hop_formed).trans h2.symm)
                · obtain ⟨s, sub, hreg, heq⟩ := hdec
                  have hreg' : before.signature.constants c' = some s := by
                    simpa [final', TheoryContext.addConstant, Signature.addConstant, OpenTheory.Const.same_eq_true_iff, hcc] using hreg
                  exact priorAg.constants c' ann typed htf_old ⟨s, sub, hreg', heq⟩
              variableValues := fun sv _ typed htf =>
                priorAg.variableValues sv typed
                  ((ModelInstanceCoherence.typeFormed_eq_of_operators final'.signature before.signature rfl _).mp htf) }
          instances := fun other later htypes assignment sub =>
            have priorAg := F.instances other later htypes assignment sub
            { carriers := fun type htf =>
                priorAg.carriers type
                  ((ModelInstanceCoherence.typeFormed_eq_of_operators
                    (ConstantHistoryExpandedTypes.withTypes final'.signature later)
                    (ConstantHistoryExpandedTypes.withTypes before.signature later) rfl _).mp htf)
              constants := fun c' ann type typed htf hdec => by
                have htf_old : TypeFormed (ConstantHistoryExpandedTypes.withTypes before.signature later) ann :=
                  (ModelInstanceCoherence.typeFormed_eq_of_operators
                    (ConstantHistoryExpandedTypes.withTypes final'.signature later)
                    (ConstantHistoryExpandedTypes.withTypes before.signature later) rfl ann).mp htf
                by_cases hcc : c' = selectionConstant
                · subst c'
                  have hsel_wt : (ConstantHistoryExpandedTypes.withTypes final'.signature later).constants selectionConstant =
                      some (selectionType (.var param)) := hsel_reg
                  obtain ⟨operand, rfl⟩ := ModelInstanceCoherence.declared_selection_instance _ param hsel_wt hdec
                  have h1 : HEq ((F.model other (TypeFamilySemantics.reindex (TypeFamilySemantics.primitiveFamilies (F.operators other)) sub assignment)).constDen
                      (.constant selectionConstant (selectionType operand) typed))
                      (ModelInterpretation.sourceSelection (F.operators other)
                        (TypeFamilySemantics.reindex (TypeFamilySemantics.primitiveFamilies (F.operators other)) sub assignment) operand) :=
                    (constDen_typed_heq selectionConstant rfl typed (selectionType_toHOL operand)).trans
                      (ih.2.2.1 other _ operand)
                  have h2 := ModelInstanceCoherence.sourceSelection_instance (F.operators other) assignment sub operand
                  have h3 : HEq ((F.model other assignment).constDen
                      (sub.symbolInstance (.constant selectionConstant (selectionType operand) typed)))
                      (ModelInterpretation.sourceSelection (F.operators other) assignment (sub.apply operand)) :=
                    (constDen_typed_heq selectionConstant (ModelInstanceCoherence.selectionType_apply sub operand)
                      _ (selectionType_toHOL (sub.apply operand))).trans
                      (ih.2.2.1 other assignment (sub.apply operand))
                  have h4 := HOL.Ty.denoteSubstituteEquiv_symm_apply_heq sub.baseInstance
                    (F.model other assignment).Carrier type
                    ((F.model other assignment).constDen (sub.symbolInstance (.constant selectionConstant (selectionType operand) typed)))
                  exact h1.trans (h2.trans (h3.symm.trans h4.symm))
                · obtain ⟨s, s2, hreg, heq⟩ := hdec
                  have hreg' : (ConstantHistoryExpandedTypes.withTypes before.signature later).constants c' = some s := by
                    simpa [final', ConstantHistoryExpandedTypes.withTypes, TheoryContext.addConstant, Signature.addConstant,
                      OpenTheory.Const.same_eq_true_iff, hcc] using hreg
                  exact priorAg.constants c' ann typed htf_old ⟨s, s2, hreg', heq⟩
              variableValues := fun sv _ typed htf =>
                priorAg.variableValues sv typed
                  ((ModelInstanceCoherence.typeFormed_eq_of_operators
                    (ConstantHistoryExpandedTypes.withTypes final'.signature later)
                    (ConstantHistoryExpandedTypes.withTypes before.signature later) rfl _).mp htf) } }
      refine ⟨F', fun other assignment c' ann type typed hnone' hns => ?_, ih.2.2.1, ih.2.2.2⟩
      have hnone : before.signature.constants c' = none := by
        cases h0 : before.signature.constants c' with
        | none => rfl
        | some s => exact absurd (hinc.2 _ _ h0) (by rw [hnone']; intro hc; cases hc)
      exact ih.2.1 other assignment c' ann typed hnone hns
  | @constant before oldRows oldSchemas hInd prior instances name notAt source result accepted ih =>
      let core := Family.constantCore primitives ih.1 instances name source result accepted
      have hres := admitConstantInTheory_result accepted
      have hne_sel : selectionConstant ≠ result.output.constant := by
        intro h
        have hconst := (ConstantAdmission.source_equation accepted).1
        rw [hconst] at h
        exact notAt (congrArg constantName h).symm
      refine ⟨core.retheorize (schemaBackground (oldSchemas ++ [DefinitionHistorySchemas.constantSchema result])) ?_,
        ?_, ?_, ih.2.2.2⟩
      · intro outputOther outputAssignment
        apply background_models_of_schemas core primitives _ _ _ outputOther outputAssignment
        · intro formula member
          exact schemas_licensed (StandardHistory.constant prior instances name notAt source result accepted) primitives member
        · intro other assignment formula member
          rcases List.mem_append.mp member with earlier | added
          · apply (DefinitionHistorySchemas.LicensedSchema.models_agreement
              (DefinitionHistorySchemas.constant_old_agreement accepted (ih.1.model other assignment))
              (prior.includes.1 _ _ primitives.functionArity)
              (core.fullDomains other assignment) (ih.1.fullDomains other assignment)
              (schemas_licensed prior primitives earlier)).mpr
            exact ih.1.equations other assignment formula ⟨formula, earlier, TypeImageOrbit.original⟩
          · obtain rfl := List.mem_singleton.mp added
            exact ConstantAdmission.sourceExtension_models_source_equation accepted _ TypeSubst.empty
              ((DefinitionHistorySchemas.constantSchema_translated accepted).of_term_eq
                (TermSubst.typeInstance_identity _).symm)
      · intro other assignment c ann type typed hnone' hns
        have hne : c ≠ result.output.constant := by
          intro h; subst h; rw [hres.2.2.2.2.2.1] at hnone'; cases hnone'
        have hnone : before.signature.constants c = none := by
          cases h0 : before.signature.constants c with
          | none => rfl
          | some s => exact absurd (hres.2.2.1.2 _ _ h0) (by rw [hnone']; intro hc; cases hc)
        change HEq ((ConstantAdmission.sourceExtension result (ih.1.model other assignment)).constDen
          (.constant c ann typed)) _
        rw [ConstantAdmission.sourceExtension_constant_other result _ c ann typed hne]
        exact ih.2.1 other assignment c ann typed hnone hns
      · intro other assignment operand
        change HEq ((ConstantAdmission.sourceExtension result (ih.1.model other assignment)).constDen _) _
        rw [ConstantAdmission.sourceExtension_constant_other result _ selectionConstant _ _ hne_sel]
        exact ih.2.2.1 other assignment operand
  | @typeDefinition before oldRows oldSchemas hInd prior instances request absNotAt repNotAt result accepted existence ih =>
      let core := Family.typeDefinitionCore primitives ih.1 instances request result accepted existence
      have hpt := admitSourceTypeInTheory_pointwise accepted
      have hsel_ne_abs : selectionConstant ≠ result.output.abstractionConstant := fun h =>
        absNotAt (by rw [hpt.2.1] at h; exact (congrArg constantName h).symm)
      have hsel_ne_rep : selectionConstant ≠ result.output.representationConstant := fun h =>
        repNotAt (by rw [hpt.2.2.1] at h; exact (congrArg constantName h).symm)
      have hop_ne_ind : SourceTypeDefinitionTransport.operator request ≠ indOp := by
        intro h; simp [SourceTypeDefinitionTransport.operator, indOp] at h
      refine ⟨core.retheorize (schemaBackground (oldSchemas ++
        [abstractionRepresentationSchema (request := request) (result := result) TypeSubst.empty,
         representationAbstractionSchema accepted TypeSubst.empty])) ?_, ?_, ?_, ?_⟩
      · intro outputOther outputAssignment
        apply background_models_of_schemas core primitives _ _ _ outputOther outputAssignment
        · intro formula member
          exact schemas_licensed
            (StandardHistory.typeDefinition prior instances request absNotAt repNotAt result accepted existence)
            primitives member
        · intro other assignment formula member
          rcases List.mem_append.mp member with earlier | added
          · apply (DefinitionHistorySchemas.LicensedSchema.models_agreement
              (TypeDefinitionModels.model_old_agreement ih.1 accepted existence other assignment)
              (prior.includes.1 _ _ primitives.functionArity)
              (core.fullDomains other assignment) (ih.1.fullDomains other assignment)
              (schemas_licensed prior primitives earlier)).mpr
            exact ih.1.equations other assignment formula ⟨formula, earlier, TypeImageOrbit.original⟩
          · rcases List.mem_cons.mp added with rfl | added
            · exact family_models_abstractionRepresentation ih.1 accepted existence other assignment TypeSubst.empty
            · obtain rfl := List.mem_singleton.mp added
              apply family_models_representationAbstraction ih.1 accepted existence other assignment primitives TypeSubst.empty
              have annotation := result.context.constantTypes _ _ (UniformTypeDefinitionInstances.new_constants_registered accepted).1
              simpa only [UniformTypeDefinitionModels.abstractionAnnotation, TypeSubst.apply_empty] using (annotation.function_components _).2
      · intro other assignment c ann type typed hnone' hns
        have hreg := UniformTypeDefinitionInstances.new_constants_registered accepted
        have hne_abs : c ≠ result.output.abstractionConstant := by
          intro h; subst h; rw [hreg.1] at hnone'; cases hnone'
        have hne_rep : c ≠ result.output.representationConstant := by
          intro h; subst h; rw [hreg.2] at hnone'; cases hnone'
        have hnone : before.signature.constants c = none := by
          cases h0 : before.signature.constants c with
          | none => rfl
          | some s => exact absurd ((admitSourceTypeInTheory_result accepted).1.2 _ _ h0) (by rw [hnone']; intro hc; cases hc)
        change HEq ((TypeDefinitionModels.model ih.1 accepted existence other assignment).constDen
          (.constant c ann typed)) _
        rw [TypeDefinitionModels.meanings_other ih.1 accepted existence other assignment typed hne_abs hne_rep]
        have hprior := ih.2.1 (TypeFamilySemantics.extend other (SourceTypeDefinitionTransport.operator request)
          (Witnessed.family ih.1 accepted existence other)) assignment c ann typed hnone hns
        rw [ih.1.freshOperators other (SourceTypeDefinitionTransport.operator request)
          (Witnessed.family ih.1 accepted existence other)
          (ModelInstanceCoherence.sourceOperator_nonprimitive request).1
          (ModelInstanceCoherence.sourceOperator_nonprimitive request).2
          (SourceTypeDefinitionTransport.admitted_operator_fresh accepted)] at hprior
        exact hprior
      · intro other assignment operand
        change HEq ((TypeDefinitionModels.model ih.1 accepted existence other assignment).constDen _) _
        rw [TypeDefinitionModels.meanings_other ih.1 accepted existence other assignment _ hsel_ne_abs hsel_ne_rep]
        have hprior := ih.2.2.1 (TypeFamilySemantics.extend other (SourceTypeDefinitionTransport.operator request)
          (Witnessed.family ih.1 accepted existence other)) assignment operand
        rw [ih.1.freshOperators other (SourceTypeDefinitionTransport.operator request)
          (Witnessed.family ih.1 accepted existence other)
          (ModelInstanceCoherence.sourceOperator_nonprimitive request).1
          (ModelInstanceCoherence.sourceOperator_nonprimitive request).2
          (SourceTypeDefinitionTransport.admitted_operator_fresh accepted)] at hprior
        exact hprior
      · refine ⟨fun hi other => ?_, fun other ho => ?_⟩
        · funext args
          change (TypeFamilySemantics.extend (ih.1.operators other)
            (SourceTypeDefinitionTransport.operator request) _) indOp args = _
          simp only [TypeFamilySemantics.extend, TypeOp.same_eq_true_iff, Ne.symm hop_ne_ind, ↓reduceIte]
          exact congrFun (ih.2.2.2.1 hi other) args
        · funext args
          change (TypeFamilySemantics.extend (ih.1.operators other)
            (SourceTypeDefinitionTransport.operator request) _) indOp args = _
          simp only [TypeFamilySemantics.extend, TypeOp.same_eq_true_iff, Ne.symm hop_ne_ind, ↓reduceIte]
          exact congrFun (ih.2.2.2.2 other ho) args
  | @validAxiom before oldRows oldSchemas hInd prior thm hhyp formula htr hformed hclosed hvalid ih =>
      refine ⟨ih.1.retheorize (schemaBackground (oldSchemas ++ [formula])) ?_, ih.2⟩
      intro outputOther outputAssignment
      apply background_models_of_schemas ih.1 primitives _ _ _ outputOther outputAssignment
      · intro f member
        exact schemas_licensed
          (StandardHistory.validAxiom prior thm hhyp formula htr hformed hclosed hvalid) primitives member
      · intro other assignment f member
        rcases List.mem_append.mp member with earlier | added
        · exact ih.1.equations other assignment f ⟨f, earlier, TypeImageOrbit.original⟩
        · obtain rfl := List.mem_singleton.mp added
          exact hvalid (ih.1.model other assignment) (ih.1.fullDomains other assignment)
            (ih.1.equations other assignment)
            (selection_models_of_sound ih.2.2.1 other assignment)
            (fun hi => ⟨ind_infinity_of_nat (ih.2.2.2.1 hi other) assignment⟩)

noncomputable def build (primitives : Primitives initial)
    (h : StandardHistory initial final records schemas hasInd) :
    Family.{0} initial final (schemaBackground schemas) :=
  (buildAll primitives h).1

/-- Canonical ambient operator table setting `indOp` to `ULift Nat` (`individualDomain`). -/
def standardOther : TypeFamilySemantics.OperatorFamilies.{0} :=
  TypeFamilySemantics.extend TypeFamilySemantics.Controls.initialOther.{0} indOp
    (fun _ => SourceProfileModels.individualDomain.{0})

noncomputable def model (primitives : Primitives initial)
    (h : StandardHistory initial final records schemas hasInd)
    (assignment : TypeFamilySemantics.Assignment.{0}) :
    HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol :=
  (build primitives h).model standardOther assignment

theorem fullDomains (primitives : Primitives initial)
    (h : StandardHistory initial final records schemas hasInd)
    (assignment : TypeFamilySemantics.Assignment.{0}) :
    (model primitives h assignment).FullDomains :=
  (build primitives h).fullDomains standardOther assignment

/-- Every constructed standard model directly inhabits `M.ExtensionalChoiceInfinity indBase`
(extensional full domains, Hilbert choice, and Dedekind-infinite `ind`). -/
noncomputable def extensionalChoiceInfinity (primitives : Primitives initial)
    (h : StandardHistory initial final records schemas hasInd)
    (assignment : TypeFamilySemantics.Assignment.{0}) :
    (model primitives h assignment).ExtensionalChoiceInfinity indBase where
  extensional := HOL.HenkinModel.functionsRespectEqv_of_fullDomains _ (fullDomains primitives h assignment)
  choice := HOL.HenkinModel.HilbertChoice.ofFullInhabitedDomains
    (fullDomains primitives h assignment)
    (inhabitedDomains_of_family (build primitives h) standardOther assignment)
  infinity := ind_infinity_of_nat
    ((buildAll primitives h).2.2.2.2 standardOther (by
      funext args; simp [standardOther]))
    assignment

theorem models_background (primitives : Primitives initial)
    (h : StandardHistory initial final records schemas hasInd)
    (assignment : TypeFamilySemantics.Assignment.{0}) :
    ∀ formula ∈ schemaBackground schemas,
      (model primitives h assignment).models formula :=
  (build primitives h).equations standardOther assignment

theorem models_provable (primitives : Primitives initial)
    (h : StandardHistory initial final records schemas hasInd)
    (assignment : TypeFamilySemantics.Assignment.{0})
    {formula : HOL.ClosedFormula OpenTheory.Symbol}
    (proof : HOL.ClosedTheorySet.Provable (schemaBackground schemas) formula) :
    (model primitives h assignment).models formula :=
  provable_models proof _
    (extensionalChoiceInfinity primitives h assignment).extensional
    (models_background primitives h assignment)

theorem not_provable_falsity (primitives : Primitives initial)
    (h : StandardHistory initial final records schemas hasInd)
    (assignment : TypeFamilySemantics.Assignment.{0}) :
    ¬ HOL.ClosedTheorySet.Provable (schemaBackground schemas)
        (.bot : HOL.ClosedFormula OpenTheory.Symbol) := by
  intro contradiction
  exact models_provable primitives h assignment contradiction

end StandardHistory

/-! ## Section 3: Semantics of the Nine Standard Definitions and Three Standard Axioms -/

/-- OpenTheory type variable names `'A` and `'B` matching `nmA` and `nmB`. -/
def otVarA : OpenTheory.Name := toOTVarName nmA
def otVarB : OpenTheory.Name := toOTVarName nmB

def otTyA : OpenTheory.Ty := .var otVarA
def otTyB : OpenTheory.Ty := .var otVarB

def otAtomicA : OpenTheory.AtomicTy :=
  ⟨otTyA, ⟨rfl, rfl⟩⟩

def otAtomicB : OpenTheory.AtomicTy :=
  ⟨otTyB, ⟨rfl, rfl⟩⟩

theorem otTyA_toHOL : otTyA.toHOL = .base otAtomicA :=
  OpenTheory.Ty.toHOL_of_isAtomic otAtomicA.property

theorem otTyB_toHOL : otTyB.toHOL = .base otAtomicB :=
  OpenTheory.Ty.toHOL_of_isAtomic otAtomicB.property

private theorem nmA_ne_nmB : nmA ≠ nmB := by decide

theorem otVarA_ne_otVarB : otVarA ≠ otVarB := fun h =>
  nmA_ne_nmB (toOTVarName_injective h)

/-- Helper types for polymorphic predicates `(α → bool) → bool` and `(α → β) → bool`. -/
def predTy (α : OpenTheory.Ty) : OpenTheory.Ty := .function (.function α .bool) .bool
def funPredTy (α β : OpenTheory.Ty) : OpenTheory.Ty := .function (.function α β) .bool

theorem predTy_toHOL (α : OpenTheory.Ty) :
    (predTy α).toHOL = .arr (.arr α.toHOL .prop) .prop := by
  simp [predTy, OpenTheory.Ty.toHOL_function, OpenTheory.Ty.toHOL_bool]

theorem funPredTy_toHOL (α β : OpenTheory.Ty) :
    (funPredTy α β).toHOL = .arr (.arr α.toHOL β.toHOL) .prop := by
  simp [funPredTy, OpenTheory.Ty.toHOL_function, OpenTheory.Ty.toHOL_bool]

theorem boolToBool_toHOL : (OpenTheory.Ty.function .bool .bool).toHOL = .arr .prop .prop := by
  simp [OpenTheory.Ty.toHOL_function, OpenTheory.Ty.toHOL_bool]

theorem boolBinOp_toHOL :
    (OpenTheory.Ty.function .bool (.function .bool .bool)).toHOL = .arr .prop (.arr .prop .prop) := by
  simp [OpenTheory.Ty.toHOL_function, OpenTheory.Ty.toHOL_bool]

/-- Unary and binary OpenTheory type substitutions sending `'A ↦ α` (and `'B ↦ β`). -/
def subst1 (α : OpenTheory.Ty) : OpenTheory.TypeSubst := ⟨[(otVarA, α)]⟩
def subst2 (α β : OpenTheory.Ty) : OpenTheory.TypeSubst := ⟨[(otVarA, α), (otVarB, β)]⟩

theorem subst1_apply_A (α : OpenTheory.Ty) : (subst1 α).apply otTyA = α := by
  simp [subst1, otTyA, OpenTheory.TypeSubst.lookup]

theorem subst1_baseInstance_A (α : OpenTheory.Ty) :
    (subst1 α).baseInstance otAtomicA = α.toHOL := by
  simp [OpenTheory.TypeSubst.baseInstance, otAtomicA, subst1_apply_A]

theorem subst2_apply_A (α β : OpenTheory.Ty) : (subst2 α β).apply otTyA = α := by
  simp [subst2, otTyA, OpenTheory.TypeSubst.lookup]

theorem subst2_apply_B (α β : OpenTheory.Ty) : (subst2 α β).apply otTyB = β := by
  have hne : (otVarB == otVarA) = false := beq_eq_false_iff_ne.mpr (Ne.symm otVarA_ne_otVarB)
  simp [subst2, otTyB, OpenTheory.TypeSubst.lookup, List.lookup, hne]

theorem subst2_baseInstance_A (α β : OpenTheory.Ty) :
    (subst2 α β).baseInstance otAtomicA = α.toHOL := by
  simp [OpenTheory.TypeSubst.baseInstance, otAtomicA, subst2_apply_A]

theorem subst2_baseInstance_B (α β : OpenTheory.Ty) :
    (subst2 α β).baseInstance otAtomicB = β.toHOL := by
  simp [OpenTheory.TypeSubst.baseInstance, otAtomicB, subst2_apply_B]

/-- Every name tracked in `std.tys`/`std.cons` is already declared in `thy`. -/
structure StdSubsetThy (thy : Thy) (std : Std) : Prop where
  tys_sub : ∀ n, ssMem n std.tys = .yes → getTypeArity thy.tcs n ≠ none
  cons_sub : ∀ n, ssMem n std.cons = .yes → getConstType thy.ccs n ≠ none

theorem stdSubsetThy_initial : StdSubsetThy initialTheory initialStd where
  tys_sub n h := by
    simp only [initialStd, ssMem] at h
    cases h1 : strEq n nmBool with
    | yes =>
      have := (RuleModulePrimitives.strEq_eq_yes_iff n nmBool).mp h1
      subst this
      have hr : strEq nmBool nmBool = .yes := (RuleModulePrimitives.strEq_eq_yes_iff _ _).mpr rfl
      simp [initialTheory, getTypeArity, hr]
    | no =>
      rw [h1] at h
      cases h2 : strEq n nmFun with
      | yes =>
        have := (RuleModulePrimitives.strEq_eq_yes_iff n nmFun).mp h2
        subst this
        have hnb : strEq nmBool nmFun = .no := by decide
        have hr : strEq nmFun nmFun = .yes := (RuleModulePrimitives.strEq_eq_yes_iff _ _).mpr rfl
        simp [initialTheory, getTypeArity, hnb, hr]
      | no => rw [h2] at h; cases h
  cons_sub n h := by
    simp only [initialStd, ssMem] at h
    cases h1 : strEq n nmEq with
    | yes =>
      have := (RuleModulePrimitives.strEq_eq_yes_iff n nmEq).mp h1
      subst this
      have hr : strEq nmEq nmEq = .yes := (RuleModulePrimitives.strEq_eq_yes_iff _ _).mpr rfl
      simp [initialTheory, getConstType, hr]
    | no => rw [h1] at h; cases h

/-- Semantic certification of all HOL Light standard primitives and definitions tracked in `std`. -/
structure StdCertified (ρ : SymEnv) (std : Std)
    (schemas : List (HOL.ClosedFormula OpenTheory.Symbol)) (hasInd : Bool) : Prop where
  ind_ok : ssMem nmInd std.tys = .yes → hasInd = true ∧ ρ.typeOp nmInd = indOp
  at_ok : ssMem nmAt std.cons = .yes → ρ.constSym nmAt = selectionConstant
  t_ok : ssMem nmT std.cons = .yes →
    ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
      M.FullDomains → (∀ f ∈ schemaBackground schemas, M.models f) →
      M.constDen (.constant (ρ.constSym nmT) .bool OpenTheory.Ty.toHOL_bool) = ULift.up True
  and_ok : ssMem nmAnd std.cons = .yes →
    ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
      M.FullDomains → (∀ f ∈ schemaBackground schemas, M.models f) →
      ∀ p q : ULift.{1, 0} Prop,
        (M.constDen (.constant (ρ.constSym nmAnd) (.function .bool (.function .bool .bool)) boolBinOp_toHOL) p q).down ↔
          p.down ∧ q.down
  imp_ok : ssMem nmImp std.cons = .yes →
    ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
      M.FullDomains → (∀ f ∈ schemaBackground schemas, M.models f) →
      ∀ p q : ULift.{1, 0} Prop,
        (M.constDen (.constant (ρ.constSym nmImp) (.function .bool (.function .bool .bool)) boolBinOp_toHOL) p q).down ↔
          (p.down → q.down)
  all_ok : ssMem nmAll std.cons = .yes →
    ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
      M.FullDomains → (∀ f ∈ schemaBackground schemas, M.models f) →
      ∀ (α : OpenTheory.Ty) (P : HOL.Ty.denote M.Carrier α.toHOL → ULift.{1, 0} Prop),
        (M.constDen (.constant (ρ.constSym nmAll) (predTy α) (predTy_toHOL α)) P).down ↔
          ∀ x, (P x).down
  ex_ok : ssMem nmEx std.cons = .yes →
    ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
      M.FullDomains → (∀ f ∈ schemaBackground schemas, M.models f) →
      ∀ (α : OpenTheory.Ty) (P : HOL.Ty.denote M.Carrier α.toHOL → ULift.{1, 0} Prop),
        (M.constDen (.constant (ρ.constSym nmEx) (predTy α) (predTy_toHOL α)) P).down ↔
          ∃ x, (P x).down
  f_ok : ssMem nmF std.cons = .yes →
    ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
      M.FullDomains → (∀ f ∈ schemaBackground schemas, M.models f) →
      M.constDen (.constant (ρ.constSym nmF) .bool OpenTheory.Ty.toHOL_bool) = ULift.up False
  neg_ok : ssMem nmNeg std.cons = .yes →
    ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
      M.FullDomains → (∀ f ∈ schemaBackground schemas, M.models f) →
      ∀ p : ULift.{1, 0} Prop,
        (M.constDen (.constant (ρ.constSym nmNeg) (.function .bool .bool) boolToBool_toHOL) p).down ↔ ¬ p.down
  oneOne_ok : ssMem nmOneOne std.cons = .yes →
    ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
      M.FullDomains → (∀ f ∈ schemaBackground schemas, M.models f) →
      ∀ (α β : OpenTheory.Ty) (g : HOL.Ty.denote M.Carrier α.toHOL → HOL.Ty.denote M.Carrier β.toHOL),
        (M.constDen (.constant (ρ.constSym nmOneOne) (funPredTy α β) (funPredTy_toHOL α β)) g).down ↔
          Function.Injective g
  onto_ok : ssMem nmOnto std.cons = .yes →
    ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
      M.FullDomains → (∀ f ∈ schemaBackground schemas, M.models f) →
      ∀ (α β : OpenTheory.Ty) (g : HOL.Ty.denote M.Carrier α.toHOL → HOL.Ty.denote M.Carrier β.toHOL),
        (M.constDen (.constant (ρ.constSym nmOnto) (funPredTy α β) (funPredTy_toHOL α β)) g).down ↔
          Function.Surjective g

theorem stdCertified_initial : StdCertified SymEnv.base initialStd [] false where
  ind_ok h := absurd h (by decide)
  at_ok h := absurd h (by decide)
  t_ok h := absurd h (by decide)
  and_ok h := absurd h (by decide)
  imp_ok h := absurd h (by decide)
  all_ok h := absurd h (by decide)
  ex_ok h := absurd h (by decide)
  f_ok h := absurd h (by decide)
  neg_ok h := absurd h (by decide)
  oneOne_ok h := absurd h (by decide)
  onto_ok h := absurd h (by decide)

theorem stdCertified_mono {thy : Thy} {std : Std} {ρ ρ' : SymEnv}
    {schemas schemas' : List (HOL.ClosedFormula OpenTheory.Symbol)} {hasInd hasInd' : Bool}
    (hsub : StdSubsetThy thy std) (hcert : StdCertified ρ std schemas hasInd)
    (hTy : ∀ n, getTypeArity thy.tcs n ≠ none → ρ'.typeOp n = ρ.typeOp n)
    (hCon : ∀ n, getConstType thy.ccs n ≠ none → ρ'.constSym n = ρ.constSym n)
    (hSch : ∀ f ∈ schemas, f ∈ schemas')
    (hInd : hasInd = true → hasInd' = true) :
    StdCertified ρ' std schemas' hasInd' := by
  have hBgMono : ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
      (∀ f ∈ schemaBackground schemas', M.models f) →
      (∀ f ∈ schemaBackground schemas, M.models f) := by
    intro M hBg f ⟨s, hs, horb⟩
    exact hBg f ⟨s, hSch s hs, horb⟩
  exact
    { ind_ok := fun hm =>
        ⟨hInd (hcert.ind_ok hm).1, by rw [hTy nmInd (hsub.tys_sub nmInd hm)]; exact (hcert.ind_ok hm).2⟩
      at_ok := fun hm => by rw [hCon nmAt (hsub.cons_sub nmAt hm)]; exact hcert.at_ok hm
      t_ok := fun hm M hF hBg => by
        rw [hCon nmT (hsub.cons_sub nmT hm)]; exact hcert.t_ok hm M hF (hBgMono M hBg)
      and_ok := fun hm M hF hBg => by
        rw [hCon nmAnd (hsub.cons_sub nmAnd hm)]; exact hcert.and_ok hm M hF (hBgMono M hBg)
      imp_ok := fun hm M hF hBg => by
        rw [hCon nmImp (hsub.cons_sub nmImp hm)]; exact hcert.imp_ok hm M hF (hBgMono M hBg)
      all_ok := fun hm M hF hBg => by
        rw [hCon nmAll (hsub.cons_sub nmAll hm)]; exact hcert.all_ok hm M hF (hBgMono M hBg)
      ex_ok := fun hm M hF hBg => by
        rw [hCon nmEx (hsub.cons_sub nmEx hm)]; exact hcert.ex_ok hm M hF (hBgMono M hBg)
      f_ok := fun hm M hF hBg => by
        rw [hCon nmF (hsub.cons_sub nmF hm)]; exact hcert.f_ok hm M hF (hBgMono M hBg)
      neg_ok := fun hm M hF hBg => by
        rw [hCon nmNeg (hsub.cons_sub nmNeg hm)]; exact hcert.neg_ok hm M hF (hBgMono M hBg)
      oneOne_ok := fun hm M hF hBg => by
        rw [hCon nmOneOne (hsub.cons_sub nmOneOne hm)]; exact hcert.oneOne_ok hm M hF (hBgMono M hBg)
      onto_ok := fun hm M hF hBg => by
        rw [hCon nmOnto (hsub.cons_sub nmOnto hm)]; exact hcert.onto_ok hm M hF (hBgMono M hBg) }

/-- Every reindexed model of a model of `schemaBackground schemas` still models `schemaBackground schemas`. -/
private theorem reindexed_models_bg
    {schemas : List (HOL.ClosedFormula OpenTheory.Symbol)}
    {M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol}
    (hFull : M.FullDomains) (hBg : ∀ f ∈ schemaBackground schemas, M.models f)
    (sub : OpenTheory.TypeSubst) :
    ∀ f ∈ schemaBackground schemas, (TypeFamilySemantics.reindexedModel.{0} sub M).models f := by
  intro f ⟨s, hs, horb⟩
  rw [TypeFamilySemantics.reindexedModel_models.{0} sub M hFull f]
  exact hBg _ ⟨s, hs, DefinitionSchemaSubstitution.TypeImageOrbit.image sub horb⟩

/-- Transport a 1-parameter predicate constant's denotation along `reindexedModel (subst1 α) M`. -/
private theorem constDen_reindexed_pred1_heq
    {M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol}
    (c : OpenTheory.Const) (α : OpenTheory.Ty) :
    HEq ((TypeFamilySemantics.reindexedModel.{0} (subst1 α) M).constDen
      (.constant c (predTy otTyA) (predTy_toHOL otTyA)))
      (M.constDen (.constant c (predTy α) (predTy_toHOL α))) := by
  have hsubA : (subst1 α).apply (predTy otTyA) = predTy α := by
    simp [predTy, OpenTheory.Ty.function, OpenTheory.Ty.bool, subst1_apply_A]
  have h1 := HOL.Ty.denoteSubstituteEquiv_symm_apply_heq (subst1 α).baseInstance M.Carrier
    (.arr (.arr otTyA.toHOL .prop) .prop)
    (M.constDen ((subst1 α).symbolInstance (.constant c (predTy otTyA) (predTy_toHOL otTyA))))
  have h2 : HEq (M.constDen ((subst1 α).symbolInstance (.constant c (predTy otTyA) (predTy_toHOL otTyA))))
      (M.constDen (.constant c (predTy α) (predTy_toHOL α))) :=
    StandardHistory.constDen_typed_heq c hsubA _ (predTy_toHOL α)
  exact h1.trans h2

private theorem pred1_lift_from_heq
    {A B : Type 1} (hAB : A = B)
    {F : (A → ULift.{1, 0} Prop) → ULift.{1, 0} Prop}
    {G : (B → ULift.{1, 0} Prop) → ULift.{1, 0} Prop}
    (hFG : HEq F G)
    (Q : (X : Type 1) → (X → ULift.{1, 0} Prop) → Prop)
    (hF : ∀ P, (F P).down ↔ Q A P) :
    ∀ P, (G P).down ↔ Q B P := by
  subst hAB
  cases eq_of_heq hFG
  exact hF

private theorem pred1_lift
    {schemas : List (HOL.ClosedFormula OpenTheory.Symbol)}
    (c : OpenTheory.Const)
    (Q : (X : Type 1) → (X → ULift.{1, 0} Prop) → Prop)
    (hVar : ∀ (N : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
      N.FullDomains → (∀ f ∈ schemaBackground schemas, N.models f) →
      ∀ P : HOL.Ty.denote N.Carrier otTyA.toHOL → ULift.{1, 0} Prop,
        (N.constDen (.constant c (predTy otTyA) (predTy_toHOL otTyA)) P).down ↔ Q _ P) :
    ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
      M.FullDomains → (∀ f ∈ schemaBackground schemas, M.models f) →
      ∀ (α : OpenTheory.Ty) (P : HOL.Ty.denote M.Carrier α.toHOL → ULift.{1, 0} Prop),
        (M.constDen (.constant c (predTy α) (predTy_toHOL α)) P).down ↔ Q _ P := by
  intro M hFull hBg α
  let N := TypeFamilySemantics.reindexedModel.{0} (subst1 α) M
  have hCar : HOL.Ty.denote.{0, 1} N.Carrier otTyA.toHOL = HOL.Ty.denote.{0, 1} M.Carrier α.toHOL := by
    rw [otTyA_toHOL]
    change HOL.Ty.denote.{0, 1} M.Carrier ((subst1 α).baseInstance otAtomicA) = HOL.Ty.denote.{0, 1} M.Carrier α.toHOL
    rw [subst1_baseInstance_A]
  exact pred1_lift_from_heq hCar (constDen_reindexed_pred1_heq c α) Q
    (hVar N (TypeFamilySemantics.reindexedModel_fullDomains.{0} (subst1 α) M)
      (reindexed_models_bg hFull hBg (subst1 α)))

private theorem constDen_reindexed_funPred2_heq
    {M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol}
    (c : OpenTheory.Const) (α β : OpenTheory.Ty) :
    HEq ((TypeFamilySemantics.reindexedModel.{0} (subst2 α β) M).constDen
      (.constant c (funPredTy otTyA otTyB) (funPredTy_toHOL otTyA otTyB)))
      (M.constDen (.constant c (funPredTy α β) (funPredTy_toHOL α β))) := by
  have hsubAB : (subst2 α β).apply (funPredTy otTyA otTyB) = funPredTy α β := by
    simp [funPredTy, OpenTheory.Ty.function, OpenTheory.Ty.bool, subst2_apply_A, subst2_apply_B]
  have h1 := HOL.Ty.denoteSubstituteEquiv_symm_apply_heq (subst2 α β).baseInstance M.Carrier
    (.arr (.arr otTyA.toHOL otTyB.toHOL) .prop)
    (M.constDen ((subst2 α β).symbolInstance (.constant c (funPredTy otTyA otTyB) (funPredTy_toHOL otTyA otTyB))))
  have h2 : HEq (M.constDen ((subst2 α β).symbolInstance (.constant c (funPredTy otTyA otTyB) (funPredTy_toHOL otTyA otTyB))))
      (M.constDen (.constant c (funPredTy α β) (funPredTy_toHOL α β))) :=
    StandardHistory.constDen_typed_heq c hsubAB _ (funPredTy_toHOL α β)
  exact h1.trans h2

private theorem funPred2_lift_from_heq
    {A₁ A₂ B₁ B₂ : Type 1} (hA : A₁ = A₂) (hB : B₁ = B₂)
    {F : (A₁ → B₁) → ULift.{1, 0} Prop}
    {G : (A₂ → B₂) → ULift.{1, 0} Prop}
    (hFG : HEq F G)
    (Q : (X Y : Type 1) → (X → Y) → Prop)
    (hF : ∀ g, (F g).down ↔ Q A₁ B₁ g) :
    ∀ g, (G g).down ↔ Q A₂ B₂ g := by
  subst hA; subst hB
  cases eq_of_heq hFG
  exact hF

private theorem funPred2_lift
    {schemas : List (HOL.ClosedFormula OpenTheory.Symbol)}
    (c : OpenTheory.Const)
    (Q : (X Y : Type 1) → (X → Y) → Prop)
    (hVar : ∀ (N : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
      N.FullDomains → (∀ f ∈ schemaBackground schemas, N.models f) →
      ∀ g : HOL.Ty.denote N.Carrier otTyA.toHOL → HOL.Ty.denote N.Carrier otTyB.toHOL,
        (N.constDen (.constant c (funPredTy otTyA otTyB) (funPredTy_toHOL otTyA otTyB)) g).down ↔ Q _ _ g) :
    ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
      M.FullDomains → (∀ f ∈ schemaBackground schemas, M.models f) →
      ∀ (α β : OpenTheory.Ty) (g : HOL.Ty.denote M.Carrier α.toHOL → HOL.Ty.denote M.Carrier β.toHOL),
        (M.constDen (.constant c (funPredTy α β) (funPredTy_toHOL α β)) g).down ↔ Q _ _ g := by
  intro M hFull hBg α β
  let N := TypeFamilySemantics.reindexedModel.{0} (subst2 α β) M
  have hCarA : HOL.Ty.denote.{0, 1} N.Carrier otTyA.toHOL = HOL.Ty.denote.{0, 1} M.Carrier α.toHOL := by
    rw [otTyA_toHOL]
    change HOL.Ty.denote.{0, 1} M.Carrier ((subst2 α β).baseInstance otAtomicA) = HOL.Ty.denote.{0, 1} M.Carrier α.toHOL
    rw [subst2_baseInstance_A]
  have hCarB : HOL.Ty.denote.{0, 1} N.Carrier otTyB.toHOL = HOL.Ty.denote.{0, 1} M.Carrier β.toHOL := by
    rw [otTyB_toHOL]
    change HOL.Ty.denote.{0, 1} M.Carrier ((subst2 α β).baseInstance otAtomicB) = HOL.Ty.denote.{0, 1} M.Carrier β.toHOL
    rw [subst2_baseInstance_B]
  exact funPred2_lift_from_heq hCarA hCarB (constDen_reindexed_funPred2_heq c α β) Q
    (hVar N (TypeFamilySemantics.reindexedModel_fullDomains.{0} (subst2 α β) M)
      (reindexed_models_bg hFull hBg (subst2 α β)))

private theorem models_equalityLambda {M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol}
    {σ : HOL.Ty OpenTheory.AtomicTy} (a b : HOL.Term OpenTheory.Symbol [] σ)
    (v : M.Valuation [])
    (h : M.models (.app (.app (equalityLambda σ) a) b)) :
    M.Eqv σ (M.denote a v) (M.denote b v) := by
  simp only [equalityLambda, HOL.HenkinModel.models, HOL.PreModel.models,
    HOL.PreModel.denote, HOL.PreModel.extend] at h
  convert h <;> (rename_i x; exact nomatch x)

/-- Extract the constant-definition equation in any full-domain model `M` from `constantSchema result`
given an explicit compositional translation of `result.definition.term`. -/
private theorem constDen_eq_of_constantSchema
    {schemas : List (HOL.ClosedFormula OpenTheory.Symbol)}
    {result : DefinitionAdapters.ContextConstantDefinitionResult}
    (hMem : DefinitionHistorySchemas.constantSchema result ∈ schemas)
    {ann : OpenTheory.Ty} (hann : result.definition.ty = ann)
    {τ : HOL.Ty OpenTheory.AtomicTy} (ht : ann.toHOL = τ)
    {rhs : HOL.Term OpenTheory.Symbol [] τ}
    (hTr : TranslatesCompositionally [] result.definition.term τ rhs)
    {M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol}
    (hFull : M.FullDomains) (hBg : ∀ f ∈ schemaBackground schemas, M.models f) :
    M.constDen (.constant result.output.constant ann ht) =
      M.denote rhs (fun v => nomatch v) := by
  have hmod : M.models (DefinitionHistorySchemas.constantSchema result) :=
    hBg _ ⟨_, hMem, DefinitionSchemaSubstitution.TypeImageOrbit.original⟩
  have heqv : M.Eqv result.definition.ty.toHOL
      (M.constDen (.constant result.output.constant result.definition.ty rfl))
      (M.denote (ConstantAdmission.body result) (fun v => nomatch v)) :=
    models_equalityLambda _ _ _ hmod
  have heq : M.constDen (.constant result.output.constant result.definition.ty rfl) =
      M.denote (ConstantAdmission.body result) (fun v => nomatch v) :=
    (HOL.HenkinModel.eqv_iff_eq_of_fullDomains M hFull _ _).mp heqv
  have huniq := (ConstantAdmission.body_translated result).unique hTr
  subst hann; subst ht
  have hrhs : ConstantAdmission.body result = rhs := eq_of_heq huniq.2
  rw [← hrhs]
  exact heq

private theorem equalityOperand?_constSym_ne_eq (ρ : SymEnv) {n : Str} (hne : n ≠ nmEq)
    (ann : OpenTheory.Ty) :
    OpenTheory.equalityOperand? (ρ.constSym n) ann = none := by
  have hc : ρ.constSym n ≠ OpenTheory.Const.equality := fun h =>
    hne (ρ.constSym_inj (h.trans ρ.eq_eq.symm))
  simp [OpenTheory.equalityOperand?, OpenTheory.Const.same_eq_true_iff, hc]

private theorem tr_const_of_ne_eq {Γ : HOL.Ctx OpenTheory.AtomicTy} (ρ : SymEnv)
    {n : Str} (hne : n ≠ nmEq) (ann : OpenTheory.Ty) {τ : HOL.Ty OpenTheory.AtomicTy}
    (ht : ann.toHOL = τ) :
    TranslatesCompositionally Γ (.const (ρ.constSym n) ann) τ
      (.const (.constant (ρ.constSym n) ann ht)) :=
  .constant (equalityOperand?_constSym_ne_eq ρ hne ann) ht

private theorem tr_eq_comb {Γ : HOL.Ctx OpenTheory.AtomicTy} (ρ : SymEnv)
    (op : OpenTheory.Ty) {σ : HOL.Ty OpenTheory.AtomicTy} (ht : op.toHOL = σ)
    {l r : OpenTheory.DBTerm} {l' r' : HOL.Term OpenTheory.Symbol Γ σ}
    (hl : TranslatesCompositionally Γ l σ l') (hr : TranslatesCompositionally Γ r σ r') :
    TranslatesCompositionally Γ
      (.app (.app (.const (ρ.constSym nmEq) (.function op (.function op .bool))) l) r) .prop
      (.app (.app (equalityLambda σ) l') r') := by
  rw [ρ.eq_eq]
  exact TranslatesCompositionally.equalityDB ht hl hr

private theorem boundIndex_cons_same (x : OpenTheory.SourceVar) (xs : List OpenTheory.SourceVar) :
    OpenTheory.boundIndex x (x :: xs) = some 0 := by
  simp [OpenTheory.boundIndex]

private theorem boundIndex_cons_ne {x y : OpenTheory.SourceVar} (hne : x ≠ y)
    (xs : List OpenTheory.SourceVar) :
    OpenTheory.boundIndex x (y :: xs) = (OpenTheory.boundIndex x xs).map Nat.succ := by
  simp [OpenTheory.boundIndex, hne]

private theorem sourceVar_ne_of_str_ne {n1 n2 : Str} (hne : n1 ≠ n2) (t1 t2 : OpenTheory.Ty) :
    (⟨toOTVarName n1, t1⟩ : OpenTheory.SourceVar) ≠ ⟨toOTVarName n2, t2⟩ := fun h =>
  hne (toOTVarName_injective (OpenTheory.Var.mk.inj h).1)

/-! Pairwise inequalities for the standard definition and axiom constant/binder names. -/
private theorem nmT_ne_eq : nmT ≠ nmEq := by decide
private theorem nmAnd_ne_eq : nmAnd ≠ nmEq := by decide
private theorem nmImp_ne_eq : nmImp ≠ nmEq := by decide
private theorem nmAll_ne_eq : nmAll ≠ nmEq := by decide
private theorem nmEx_ne_eq : nmEx ≠ nmEq := by decide
private theorem nmF_ne_eq : nmF ≠ nmEq := by decide
private theorem nmNeg_ne_eq : nmNeg ≠ nmEq := by decide
private theorem nmOneOne_ne_eq : nmOneOne ≠ nmEq := by decide
private theorem nmOnto_ne_eq : nmOnto ≠ nmEq := by decide

private theorem nmP_ne_nmQ : nmP ≠ nmQ := by decide
private theorem nmP_ne_nmFSmall : nmP ≠ nmFSmall := by decide
private theorem nmQ_ne_nmFSmall : nmQ ≠ nmFSmall := by decide
private theorem nmBigP_ne_nmQ : nmBigP ≠ nmQ := by decide
private theorem nmBigP_ne_nmX : nmBigP ≠ nmX := by decide
private theorem nmQ_ne_nmX : nmQ ≠ nmX := by decide
private theorem nmG2064_ne_nmX1 : nmG2064 ≠ nmX1 := by decide
private theorem nmG2064_ne_nmX2 : nmG2064 ≠ nmX2 := by decide
private theorem nmX1_ne_nmX2 : nmX1 ≠ nmX2 := by decide
private theorem nmG2069_ne_nmY : nmG2069 ≠ nmY := by decide
private theorem nmG2069_ne_nmX : nmG2069 ≠ nmX := by decide
private theorem nmY_ne_nmX : nmY ≠ nmX := by decide
private theorem nmTSmall_ne_nmX : nmTSmall ≠ nmX := by decide

private theorem check_eq_some_term {src : OpenTheory.SourceTerm} {c : OpenTheory.CanonicalTerm}
    (h : src.check = some c) : c.term = src.toDB [] := by
  dsimp only [OpenTheory.SourceTerm.check] at h
  split at h
  · cases Option.some.inj h; rfl
  · cases h

/-- Helper: under `admitConstantInTheory`, when `d.body` is α-equivalent (`namedOrder [] d.body body = some .eq`)
to the definition body `body` (whose `toOTSource? ρ` is `src`), `result.definition.term` equals the
de Bruijn term of `d.body`. -/
private theorem defTerm_eq_of_namedOrder {ρ : SymEnv} {before : TheoryContext}
    {instances : SignatureFormation.InstanceWitnesses} {name : OpenTheory.Name}
    {body dbody : HTerm} {src dsrc : OpenTheory.SourceTerm}
    {result : DefinitionAdapters.ContextConstantDefinitionResult}
    (hacc : admitConstantInTheory before instances name src = some result)
    (hsrc : toOTSource? ρ body = some src)
    (hdsrc : toOTSource? ρ dbody = some dsrc)
    (hord : namedOrder [] dbody body = some .eq) :
    result.definition.term = dsrc.toDB [] := by
  have h1 : result.definition.term = src.toDB [] :=
    check_eq_some_term (checkSource_sound _ _ (admitConstantInTheory_result hacc).1).1
  have hdb : dsrc.toDB [] = src.toDB [] :=
    (alphaorder_eq_iff_toDB ρ hdsrc hsrc).mp hord
  exact h1.trans hdb.symm

private theorem defTy_eq_of_toOTTy {ρ : SymEnv} {before : TheoryContext}
    {instances : SignatureFormation.InstanceWitnesses} {name : OpenTheory.Name}
    {body : HTerm} {src : OpenTheory.SourceTerm}
    {result : DefinitionAdapters.ContextConstantDefinitionResult}
    (hacc : admitConstantInTheory before instances name src = some result)
    (wbody : WTerm ρ body) (hsrc : toOTSource? ρ body = some src) :
    result.definition.ty = toOTTy ρ wbody.htype := by
  have h1 : result.definition.term = src.toDB [] :=
    check_eq_some_term (checkSource_sound _ _ (admitConstantInTheory_result hacc).1).1
  have hsrc_eq : src = wbody.src := Option.some.inj (hsrc.symm.trans wbody.toSrc)
  subst hsrc_eq
  have hterm_eq : result.definition.term = wbody.canon.term := h1.trans wbody.toDB_eq
  have hty_eq : result.definition.ty = wbody.canon.ty := by
    have hinf1 := result.definition.checked
    rw [hterm_eq] at hinf1
    exact Option.some.inj (hinf1.symm.trans wbody.canon.checked)
  exact hty_eq.trans wbody.ty_eq

private theorem ulift_prop_eq_iff (p q : ULift.{1, 0} Prop) :
    p = q ↔ (p.down ↔ q.down) := by
  constructor
  · rintro rfl; exact Iff.rfl
  · intro h; cases p; cases q; exact congrArg ULift.up (propext h)

/-! ### The 9 Standard Definition Semantic Extractions -/

private theorem stdDef_T_meaning {ρ : SymEnv} {schemas : List (HOL.ClosedFormula OpenTheory.Symbol)}
    {result : DefinitionAdapters.ContextConstantDefinitionResult}
    (hMem : DefinitionHistorySchemas.constantSchema result ∈ schemas)
    (hTy : result.definition.ty = .bool)
    (hTerm : result.definition.term =
      (.app (.app (.const (ρ.constSym nmEq) (.function (.function .bool .bool) (.function (.function .bool .bool) .bool)))
        (.abs .bool (.bound 0))) (.abs .bool (.bound 0)))) :
    ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
      M.FullDomains → (∀ f ∈ schemaBackground schemas, M.models f) →
      M.constDen (.constant result.output.constant .bool OpenTheory.Ty.toHOL_bool) = ULift.up True := by
  intro M hFull hBg
  have hTr : TranslatesCompositionally [] result.definition.term .prop
      (.app (.app (equalityLambda (.arr .prop .prop)) (.lam (.var .vz))) (.lam (.var .vz))) := by
    rw [hTerm]
    exact tr_eq_comb ρ (.function .bool .bool) boolToBool_toHOL
      (.abs OpenTheory.Ty.toHOL_bool (.bound .vz)) (.abs OpenTheory.Ty.toHOL_bool (.bound .vz))
  have heq := constDen_eq_of_constantSchema hMem hTy OpenTheory.Ty.toHOL_bool hTr hFull hBg
  rw [heq]
  apply (ulift_prop_eq_iff _ _).mpr
  change M.Eqv (.arr .prop .prop) (fun p => p) (fun p => p) ↔ True
  exact ⟨fun _ => trivial, fun _ => (HOL.HenkinModel.eqv_iff_eq_of_fullDomains M hFull (a := .arr .prop .prop) (fun p => p) (fun p => p)).mpr rfl⟩

private theorem stdDef_And_meaning {ρ : SymEnv} {schemas : List (HOL.ClosedFormula OpenTheory.Symbol)}
    {result : DefinitionAdapters.ContextConstantDefinitionResult}
    (hMem : DefinitionHistorySchemas.constantSchema result ∈ schemas)
    (hTy : result.definition.ty = .function .bool (.function .bool .bool))
    (hTerm : result.definition.term =
      .abs .bool (.abs .bool
        (.app (.app (.const (ρ.constSym nmEq)
          (.function (.function (.function .bool (.function .bool .bool)) .bool)
            (.function (.function (.function .bool (.function .bool .bool)) .bool) .bool)))
          (.abs (.function .bool (.function .bool .bool))
            (.app (.app (.bound 0) (.bound 2)) (.bound 1))))
          (.abs (.function .bool (.function .bool .bool))
            (.app (.app (.bound 0) (.const (ρ.constSym nmT) .bool)) (.const (ρ.constSym nmT) .bool))))))
    (hT : ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
      M.FullDomains → (∀ f ∈ schemaBackground schemas, M.models f) →
      M.constDen (.constant (ρ.constSym nmT) .bool OpenTheory.Ty.toHOL_bool) = ULift.up True) :
    ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
      M.FullDomains → (∀ f ∈ schemaBackground schemas, M.models f) →
      ∀ p q : ULift.{1, 0} Prop,
        (M.constDen (.constant result.output.constant (.function .bool (.function .bool .bool)) boolBinOp_toHOL) p q).down ↔
          p.down ∧ q.down := by
  intro M hFull hBg p q
  let binTy := OpenTheory.Ty.function .bool (.function .bool .bool)
  let fnTy := OpenTheory.Ty.function binTy .bool
  have hfn : fnTy.toHOL = .arr (.arr .prop (.arr .prop .prop)) .prop := by
    simp [fnTy, binTy, OpenTheory.Ty.toHOL_function, OpenTheory.Ty.toHOL_bool]
  let rhs : HOL.Term OpenTheory.Symbol [] (.arr .prop (.arr .prop .prop)) :=
    .lam (.lam (.app (.app (equalityLambda (.arr (.arr .prop (.arr .prop .prop)) .prop))
      (.lam (.app (.app (.var .vz) (.var (.vs (.vs .vz)))) (.var (.vs .vz)))))
      (.lam (.app (.app (.var .vz) (.const (.constant (ρ.constSym nmT) .bool OpenTheory.Ty.toHOL_bool)))
        (.const (.constant (ρ.constSym nmT) .bool OpenTheory.Ty.toHOL_bool))))))
  have hTr : TranslatesCompositionally [] result.definition.term (.arr .prop (.arr .prop .prop)) rhs := by
    rw [hTerm]
    refine .abs OpenTheory.Ty.toHOL_bool (.abs OpenTheory.Ty.toHOL_bool (tr_eq_comb ρ fnTy hfn ?_ ?_))
    · exact .abs boolBinOp_toHOL (.app (.app (.bound .vz) (.bound (.vs (.vs .vz)))) (.bound (.vs .vz)))
    · exact .abs boolBinOp_toHOL (.app (.app (.bound .vz)
        (tr_const_of_ne_eq ρ nmT_ne_eq .bool OpenTheory.Ty.toHOL_bool))
        (tr_const_of_ne_eq ρ nmT_ne_eq .bool OpenTheory.Ty.toHOL_bool))
  have heq := congrFun (congrFun (constDen_eq_of_constantSchema hMem hTy boolBinOp_toHOL hTr hFull hBg) p) q
  rw [heq]
  change M.Eqv (.arr (.arr .prop (.arr .prop .prop)) .prop)
    (fun f => f p q) (fun f => f (M.constDen (.constant (ρ.constSym nmT) .bool OpenTheory.Ty.toHOL_bool))
      (M.constDen (.constant (ρ.constSym nmT) .bool OpenTheory.Ty.toHOL_bool))) ↔ p.down ∧ q.down
  rw [hT M hFull hBg]
  constructor
  · intro heqv
    have heq' : (fun f : ULift.{1, 0} Prop → ULift.{1, 0} Prop → ULift.{1, 0} Prop => f p q) =
        (fun f => f (.up True) (.up True)) :=
      (HOL.HenkinModel.eqv_iff_eq_of_fullDomains M hFull (a := .arr (.arr .prop (.arr .prop .prop)) .prop) _ _).mp heqv
    have hp := congrFun heq' (fun x _ => x)
    have hq := congrFun heq' (fun _ y => y)
    exact ⟨((ulift_prop_eq_iff p (.up True)).mp hp).mpr trivial,
           ((ulift_prop_eq_iff q (.up True)).mp hq).mpr trivial⟩
  · rintro ⟨hp, hq⟩
    have hp' : p = .up True := (ulift_prop_eq_iff p (.up True)).mpr ⟨fun _ => trivial, fun _ => hp⟩
    have hq' : q = .up True := (ulift_prop_eq_iff q (.up True)).mpr ⟨fun _ => trivial, fun _ => hq⟩
    rw [hp', hq']
    exact (HOL.HenkinModel.eqv_iff_eq_of_fullDomains M hFull (a := .arr (.arr .prop (.arr .prop .prop)) .prop) _ _).mpr rfl

private theorem stdDef_Imp_meaning {ρ : SymEnv} {schemas : List (HOL.ClosedFormula OpenTheory.Symbol)}
    {result : DefinitionAdapters.ContextConstantDefinitionResult}
    (hMem : DefinitionHistorySchemas.constantSchema result ∈ schemas)
    (hTy : result.definition.ty = .function .bool (.function .bool .bool))
    (hTerm : result.definition.term =
      .abs .bool (.abs .bool
        (.app (.app (.const (ρ.constSym nmEq) (.function .bool (.function .bool .bool)))
          (.app (.app (.const (ρ.constSym nmAnd) (.function .bool (.function .bool .bool))) (.bound 1)) (.bound 0)))
          (.bound 1))))
    (hAnd : ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
      M.FullDomains → (∀ f ∈ schemaBackground schemas, M.models f) →
      ∀ p q : ULift.{1, 0} Prop,
        (M.constDen (.constant (ρ.constSym nmAnd) (.function .bool (.function .bool .bool)) boolBinOp_toHOL) p q).down ↔
          p.down ∧ q.down) :
    ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
      M.FullDomains → (∀ f ∈ schemaBackground schemas, M.models f) →
      ∀ p q : ULift.{1, 0} Prop,
        (M.constDen (.constant result.output.constant (.function .bool (.function .bool .bool)) boolBinOp_toHOL) p q).down ↔
          (p.down → q.down) := by
  intro M hFull hBg p q
  let rhs : HOL.Term OpenTheory.Symbol [] (.arr .prop (.arr .prop .prop)) :=
    .lam (.lam (.app (.app (equalityLambda .prop)
      (.app (.app (.const (.constant (ρ.constSym nmAnd) (.function .bool (.function .bool .bool)) boolBinOp_toHOL))
        (.var (.vs .vz))) (.var .vz)))
      (.var (.vs .vz))))
  have hTr : TranslatesCompositionally [] result.definition.term (.arr .prop (.arr .prop .prop)) rhs := by
    rw [hTerm]
    exact .abs OpenTheory.Ty.toHOL_bool (.abs OpenTheory.Ty.toHOL_bool (tr_eq_comb ρ .bool OpenTheory.Ty.toHOL_bool
      (.app (.app (tr_const_of_ne_eq ρ nmAnd_ne_eq _ boolBinOp_toHOL) (.bound (.vs .vz))) (.bound .vz))
      (.bound (.vs .vz))))
  have heq := congrFun (congrFun (constDen_eq_of_constantSchema hMem hTy boolBinOp_toHOL hTr hFull hBg) p) q
  rw [heq]
  change M.Eqv .prop
    (M.constDen (.constant (ρ.constSym nmAnd) (.function .bool (.function .bool .bool)) boolBinOp_toHOL) p q)
    p ↔ (p.down → q.down)
  refine (HOL.HenkinModel.eqv_iff_eq_of_fullDomains M hFull (a := .prop) _ _).trans ?_
  refine (ulift_prop_eq_iff _ _).trans ?_
  rw [hAnd M hFull hBg p q]
  tauto

private theorem stdDef_All_meaning {ρ : SymEnv} {schemas : List (HOL.ClosedFormula OpenTheory.Symbol)}
    {result : DefinitionAdapters.ContextConstantDefinitionResult}
    (hMem : DefinitionHistorySchemas.constantSchema result ∈ schemas)
    (hTy : result.definition.ty = predTy otTyA)
    (hTerm : result.definition.term =
      .abs (.function otTyA .bool)
        (.app (.app (.const (ρ.constSym nmEq) (.function (.function otTyA .bool) (.function (.function otTyA .bool) .bool)))
          (.bound 0))
          (.abs otTyA (.const (ρ.constSym nmT) .bool))))
    (hT : ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
      M.FullDomains → (∀ f ∈ schemaBackground schemas, M.models f) →
      M.constDen (.constant (ρ.constSym nmT) .bool OpenTheory.Ty.toHOL_bool) = ULift.up True) :
    ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
      M.FullDomains → (∀ f ∈ schemaBackground schemas, M.models f) →
      ∀ (α : OpenTheory.Ty) (P : HOL.Ty.denote M.Carrier α.toHOL → ULift.{1, 0} Prop),
        (M.constDen (.constant result.output.constant (predTy α) (predTy_toHOL α)) P).down ↔
          ∀ x, (P x).down := by
  refine pred1_lift result.output.constant (fun X P => ∀ x : X, (P x).down) ?_
  intro M hFull hBg P
  have hab : (OpenTheory.Ty.function otTyA .bool).toHOL = .arr otTyA.toHOL .prop := by
    simp [OpenTheory.Ty.toHOL_function, OpenTheory.Ty.toHOL_bool]
  let rhs : HOL.Term OpenTheory.Symbol [] (.arr (.arr otTyA.toHOL .prop) .prop) :=
    .lam (.app (.app (equalityLambda (.arr otTyA.toHOL .prop))
      (.var .vz))
      (.lam (.const (.constant (ρ.constSym nmT) .bool OpenTheory.Ty.toHOL_bool))))
  have hTr : TranslatesCompositionally [] result.definition.term (.arr (.arr otTyA.toHOL .prop) .prop) rhs := by
    rw [hTerm]
    exact .abs hab (tr_eq_comb ρ (.function otTyA .bool) hab (.bound .vz)
      (.abs rfl (tr_const_of_ne_eq ρ nmT_ne_eq .bool OpenTheory.Ty.toHOL_bool)))
  have heq := congrFun (constDen_eq_of_constantSchema hMem hTy (predTy_toHOL otTyA) hTr hFull hBg) P
  rw [heq]
  change M.Eqv (.arr otTyA.toHOL .prop) P (fun _ => M.constDen (.constant (ρ.constSym nmT) .bool OpenTheory.Ty.toHOL_bool)) ↔
    ∀ x, (P x).down
  rw [hT M hFull hBg]
  constructor
  · intro heqv x
    have heq' : P = (fun _ => ULift.up True) :=
      (HOL.HenkinModel.eqv_iff_eq_of_fullDomains M hFull (a := .arr otTyA.toHOL .prop) _ _).mp heqv
    have hx := congrFun heq' x
    exact ((ulift_prop_eq_iff (P x) (.up True)).mp hx).mpr trivial
  · intro hall
    apply (HOL.HenkinModel.eqv_iff_eq_of_fullDomains M hFull (a := .arr otTyA.toHOL .prop) _ _).mpr
    funext x
    exact (ulift_prop_eq_iff (P x) (.up True)).mpr ⟨fun _ => trivial, fun _ => hall x⟩

private theorem stdDef_Ex_meaning {ρ : SymEnv} {schemas : List (HOL.ClosedFormula OpenTheory.Symbol)}
    {result : DefinitionAdapters.ContextConstantDefinitionResult}
    (hMem : DefinitionHistorySchemas.constantSchema result ∈ schemas)
    (hTy : result.definition.ty = predTy otTyA)
    (hTerm : result.definition.term =
      .abs (.function otTyA .bool)
        (.app (.const (ρ.constSym nmAll) (predTy .bool))
          (.abs .bool
            (.app (.app (.const (ρ.constSym nmImp) (.function .bool (.function .bool .bool)))
              (.app (.const (ρ.constSym nmAll) (predTy otTyA))
                (.abs otTyA
                  (.app (.app (.const (ρ.constSym nmImp) (.function .bool (.function .bool .bool)))
                    (.app (.bound 2) (.bound 0)))
                    (.bound 1)))))
              (.bound 0)))))
    (hAll : ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
      M.FullDomains → (∀ f ∈ schemaBackground schemas, M.models f) →
      ∀ (α : OpenTheory.Ty) (P : HOL.Ty.denote M.Carrier α.toHOL → ULift.{1, 0} Prop),
        (M.constDen (.constant (ρ.constSym nmAll) (predTy α) (predTy_toHOL α)) P).down ↔
          ∀ x, (P x).down)
    (hImp : ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
      M.FullDomains → (∀ f ∈ schemaBackground schemas, M.models f) →
      ∀ p q : ULift.{1, 0} Prop,
        (M.constDen (.constant (ρ.constSym nmImp) (.function .bool (.function .bool .bool)) boolBinOp_toHOL) p q).down ↔
          (p.down → q.down)) :
    ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
      M.FullDomains → (∀ f ∈ schemaBackground schemas, M.models f) →
      ∀ (α : OpenTheory.Ty) (P : HOL.Ty.denote M.Carrier α.toHOL → ULift.{1, 0} Prop),
        (M.constDen (.constant result.output.constant (predTy α) (predTy_toHOL α)) P).down ↔
          ∃ x, (P x).down := by
  refine pred1_lift result.output.constant (fun X P => ∃ x : X, (P x).down) ?_
  intro M hFull hBg P
  have hab : (OpenTheory.Ty.function otTyA .bool).toHOL = .arr otTyA.toHOL .prop := by
    simp [OpenTheory.Ty.toHOL_function, OpenTheory.Ty.toHOL_bool]
  have hpredBool : (predTy .bool).toHOL = .arr (.arr .prop .prop) .prop := by
    rw [predTy_toHOL, OpenTheory.Ty.toHOL_bool]
  let rhs : HOL.Term OpenTheory.Symbol [] (.arr (.arr otTyA.toHOL .prop) .prop) :=
    .lam (.app (.const (.constant (ρ.constSym nmAll) (predTy .bool) hpredBool))
      (.lam (.app (.app (.const (.constant (ρ.constSym nmImp) (.function .bool (.function .bool .bool)) boolBinOp_toHOL))
        (.app (.const (.constant (ρ.constSym nmAll) (predTy otTyA) (predTy_toHOL otTyA)))
          (.lam (.app (.app (.const (.constant (ρ.constSym nmImp) (.function .bool (.function .bool .bool)) boolBinOp_toHOL))
            (.app (.var (.vs (.vs .vz))) (.var .vz)))
            (.var (.vs .vz))))))
        (.var .vz))))
  have hTr : TranslatesCompositionally [] result.definition.term (.arr (.arr otTyA.toHOL .prop) .prop) rhs := by
    rw [hTerm]
    exact .abs hab (.app (tr_const_of_ne_eq ρ nmAll_ne_eq _ hpredBool)
      (.abs OpenTheory.Ty.toHOL_bool (.app (.app (tr_const_of_ne_eq ρ nmImp_ne_eq _ boolBinOp_toHOL)
        (.app (tr_const_of_ne_eq ρ nmAll_ne_eq _ (predTy_toHOL otTyA))
          (.abs rfl (.app (.app (tr_const_of_ne_eq ρ nmImp_ne_eq _ boolBinOp_toHOL)
            (.app (.bound (.vs (.vs .vz))) (.bound .vz)))
            (.bound (.vs .vz))))))
        (.bound .vz))))
  have heq := congrFun (constDen_eq_of_constantSchema hMem hTy (predTy_toHOL otTyA) hTr hFull hBg) P
  rw [heq]
  have hAllB : ∀ Q : ULift.{1, 0} Prop → ULift.{1, 0} Prop,
      (M.constDen (.constant (ρ.constSym nmAll) (predTy .bool) hpredBool) Q).down ↔ ∀ q, (Q q).down := by
    have h1 := hAll M hFull hBg .bool
    have h2 : HEq (M.constDen (.constant (ρ.constSym nmAll) (predTy .bool) (predTy_toHOL .bool)))
        (M.constDen (.constant (ρ.constSym nmAll) (predTy .bool) hpredBool)) :=
      StandardHistory.constDen_typed_heq (ρ.constSym nmAll) rfl (predTy_toHOL .bool) hpredBool
    exact pred1_lift_from_heq (congrArg (HOL.Ty.denote M.Carrier) OpenTheory.Ty.toHOL_bool) h2
      (fun X Q => ∀ x : X, (Q x).down) h1
  change (M.constDen (.constant (ρ.constSym nmAll) (predTy .bool) hpredBool)
    (fun q => M.constDen (.constant (ρ.constSym nmImp) _ boolBinOp_toHOL)
      (M.constDen (.constant (ρ.constSym nmAll) (predTy otTyA) (predTy_toHOL otTyA))
        (fun x => M.constDen (.constant (ρ.constSym nmImp) _ boolBinOp_toHOL) (P x) q)) q)).down ↔
    ∃ x, (P x).down
  constructor
  · intro hall
    have hspec := (hAllB _).mp hall (.up (∃ x, (P x).down))
    have hspec2 := (hImp M hFull hBg _ _).mp hspec
    exact hspec2 ((hAll M hFull hBg otTyA _).mpr (fun x =>
      (hImp M hFull hBg (P x) (.up (∃ x, (P x).down))).mpr (fun hpx => ⟨x, hpx⟩)))
  · rintro ⟨x, hpx⟩
    apply (hAllB _).mpr
    intro q
    apply (hImp M hFull hBg _ _).mpr
    intro hq
    exact ((hImp M hFull hBg (P x) q).mp ((hAll M hFull hBg otTyA _).mp hq x)) hpx

private theorem stdDef_F_meaning {ρ : SymEnv} {schemas : List (HOL.ClosedFormula OpenTheory.Symbol)}
    {result : DefinitionAdapters.ContextConstantDefinitionResult}
    (hMem : DefinitionHistorySchemas.constantSchema result ∈ schemas)
    (hTy : result.definition.ty = .bool)
    (hTerm : result.definition.term =
      .app (.const (ρ.constSym nmAll) (predTy .bool)) (.abs .bool (.bound 0)))
    (hAll : ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
      M.FullDomains → (∀ f ∈ schemaBackground schemas, M.models f) →
      ∀ (α : OpenTheory.Ty) (P : HOL.Ty.denote M.Carrier α.toHOL → ULift.{1, 0} Prop),
        (M.constDen (.constant (ρ.constSym nmAll) (predTy α) (predTy_toHOL α)) P).down ↔
          ∀ x, (P x).down) :
    ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
      M.FullDomains → (∀ f ∈ schemaBackground schemas, M.models f) →
      M.constDen (.constant result.output.constant .bool OpenTheory.Ty.toHOL_bool) = ULift.up False := by
  intro M hFull hBg
  have hpredBool : (predTy .bool).toHOL = .arr (.arr .prop .prop) .prop := by
    rw [predTy_toHOL, OpenTheory.Ty.toHOL_bool]
  let rhs : HOL.Term OpenTheory.Symbol [] .prop :=
    .app (.const (.constant (ρ.constSym nmAll) (predTy .bool) hpredBool)) (.lam (.var .vz))
  have hTr : TranslatesCompositionally [] result.definition.term .prop rhs := by
    rw [hTerm]
    exact .app (tr_const_of_ne_eq ρ nmAll_ne_eq _ hpredBool) (.abs OpenTheory.Ty.toHOL_bool (.bound .vz))
  have heq := constDen_eq_of_constantSchema hMem hTy OpenTheory.Ty.toHOL_bool hTr hFull hBg
  rw [heq]
  apply (ulift_prop_eq_iff _ _).mpr
  have hAllB : ∀ Q : ULift.{1, 0} Prop → ULift.{1, 0} Prop,
      (M.constDen (.constant (ρ.constSym nmAll) (predTy .bool) hpredBool) Q).down ↔ ∀ q, (Q q).down := by
    have h1 := hAll M hFull hBg .bool
    have h2 : HEq (M.constDen (.constant (ρ.constSym nmAll) (predTy .bool) (predTy_toHOL .bool)))
        (M.constDen (.constant (ρ.constSym nmAll) (predTy .bool) hpredBool)) :=
      StandardHistory.constDen_typed_heq (ρ.constSym nmAll) rfl (predTy_toHOL .bool) hpredBool
    exact pred1_lift_from_heq (congrArg (HOL.Ty.denote M.Carrier) OpenTheory.Ty.toHOL_bool) h2
      (fun X Q => ∀ x : X, (Q x).down) h1
  change (M.constDen (.constant (ρ.constSym nmAll) (predTy .bool) hpredBool) (fun p => p)).down ↔ False
  exact ⟨fun h => (hAllB _).mp h (.up False), fun h => False.elim h⟩

private theorem stdDef_Neg_meaning {ρ : SymEnv} {schemas : List (HOL.ClosedFormula OpenTheory.Symbol)}
    {result : DefinitionAdapters.ContextConstantDefinitionResult}
    (hMem : DefinitionHistorySchemas.constantSchema result ∈ schemas)
    (hTy : result.definition.ty = .function .bool .bool)
    (hTerm : result.definition.term =
      .abs .bool (.app (.app (.const (ρ.constSym nmImp) (.function .bool (.function .bool .bool))) (.bound 0))
        (.const (ρ.constSym nmF) .bool)))
    (hImp : ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
      M.FullDomains → (∀ f ∈ schemaBackground schemas, M.models f) →
      ∀ p q : ULift.{1, 0} Prop,
        (M.constDen (.constant (ρ.constSym nmImp) (.function .bool (.function .bool .bool)) boolBinOp_toHOL) p q).down ↔
          (p.down → q.down))
    (hF : ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
      M.FullDomains → (∀ f ∈ schemaBackground schemas, M.models f) →
      M.constDen (.constant (ρ.constSym nmF) .bool OpenTheory.Ty.toHOL_bool) = ULift.up False) :
    ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
      M.FullDomains → (∀ f ∈ schemaBackground schemas, M.models f) →
      ∀ p : ULift.{1, 0} Prop,
        (M.constDen (.constant result.output.constant (.function .bool .bool) boolToBool_toHOL) p).down ↔ ¬ p.down := by
  intro M hFull hBg p
  let rhs : HOL.Term OpenTheory.Symbol [] (.arr .prop .prop) :=
    .lam (.app (.app (.const (.constant (ρ.constSym nmImp) (.function .bool (.function .bool .bool)) boolBinOp_toHOL))
      (.var .vz)) (.const (.constant (ρ.constSym nmF) .bool OpenTheory.Ty.toHOL_bool)))
  have hTr : TranslatesCompositionally [] result.definition.term (.arr .prop .prop) rhs := by
    rw [hTerm]
    exact .abs OpenTheory.Ty.toHOL_bool (.app (.app (tr_const_of_ne_eq ρ nmImp_ne_eq _ boolBinOp_toHOL) (.bound .vz))
      (tr_const_of_ne_eq ρ nmF_ne_eq .bool OpenTheory.Ty.toHOL_bool))
  have heq := congrFun (constDen_eq_of_constantSchema hMem hTy boolToBool_toHOL hTr hFull hBg) p
  rw [heq]
  change (M.constDen (.constant (ρ.constSym nmImp) _ boolBinOp_toHOL) p
    (M.constDen (.constant (ρ.constSym nmF) .bool OpenTheory.Ty.toHOL_bool))).down ↔ ¬ p.down
  refine (hImp M hFull hBg p _).trans ?_
  rw [hF M hFull hBg]

private theorem stdDef_OneOne_meaning {ρ : SymEnv} {schemas : List (HOL.ClosedFormula OpenTheory.Symbol)}
    {result : DefinitionAdapters.ContextConstantDefinitionResult}
    (hMem : DefinitionHistorySchemas.constantSchema result ∈ schemas)
    (hTy : result.definition.ty = funPredTy otTyA otTyB)
    (hTerm : result.definition.term =
      .abs (.function otTyA otTyB)
        (.app (.const (ρ.constSym nmAll) (predTy otTyA))
          (.abs otTyA
            (.app (.const (ρ.constSym nmAll) (predTy otTyA))
              (.abs otTyA
                (.app (.app (.const (ρ.constSym nmImp) (.function .bool (.function .bool .bool)))
                  (.app (.app (.const (ρ.constSym nmEq) (.function otTyB (.function otTyB .bool)))
                    (.app (.bound 2) (.bound 1))) (.app (.bound 2) (.bound 0))))
                  (.app (.app (.const (ρ.constSym nmEq) (.function otTyA (.function otTyA .bool)))
                    (.bound 1)) (.bound 0))))))))
    (hAll : ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
      M.FullDomains → (∀ f ∈ schemaBackground schemas, M.models f) →
      ∀ (α : OpenTheory.Ty) (P : HOL.Ty.denote M.Carrier α.toHOL → ULift.{1, 0} Prop),
        (M.constDen (.constant (ρ.constSym nmAll) (predTy α) (predTy_toHOL α)) P).down ↔
          ∀ x, (P x).down)
    (hImp : ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
      M.FullDomains → (∀ f ∈ schemaBackground schemas, M.models f) →
      ∀ p q : ULift.{1, 0} Prop,
        (M.constDen (.constant (ρ.constSym nmImp) (.function .bool (.function .bool .bool)) boolBinOp_toHOL) p q).down ↔
          (p.down → q.down)) :
    ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
      M.FullDomains → (∀ f ∈ schemaBackground schemas, M.models f) →
      ∀ (α β : OpenTheory.Ty) (g : HOL.Ty.denote M.Carrier α.toHOL → HOL.Ty.denote M.Carrier β.toHOL),
        (M.constDen (.constant result.output.constant (funPredTy α β) (funPredTy_toHOL α β)) g).down ↔
          Function.Injective g := by
  refine funPred2_lift result.output.constant (fun _ _ g => Function.Injective g) ?_
  intro M hFull hBg g
  have hfab : (OpenTheory.Ty.function otTyA otTyB).toHOL = .arr otTyA.toHOL otTyB.toHOL := by
    simp [OpenTheory.Ty.toHOL_function]
  let rhs : HOL.Term OpenTheory.Symbol [] (.arr (.arr otTyA.toHOL otTyB.toHOL) .prop) :=
    .lam (.app (.const (.constant (ρ.constSym nmAll) (predTy otTyA) (predTy_toHOL otTyA)))
      (.lam (.app (.const (.constant (ρ.constSym nmAll) (predTy otTyA) (predTy_toHOL otTyA)))
        (.lam (.app (.app (.const (.constant (ρ.constSym nmImp) (.function .bool (.function .bool .bool)) boolBinOp_toHOL))
          (.app (.app (equalityLambda otTyB.toHOL) (.app (.var (.vs (.vs .vz))) (.var (.vs .vz))))
            (.app (.var (.vs (.vs .vz))) (.var .vz))))
          (.app (.app (equalityLambda otTyA.toHOL) (.var (.vs .vz))) (.var .vz)))))))
  have hTr : TranslatesCompositionally [] result.definition.term (.arr (.arr otTyA.toHOL otTyB.toHOL) .prop) rhs := by
    rw [hTerm]
    exact .abs hfab (.app (tr_const_of_ne_eq ρ nmAll_ne_eq _ (predTy_toHOL otTyA))
      (.abs rfl (.app (tr_const_of_ne_eq ρ nmAll_ne_eq _ (predTy_toHOL otTyA))
        (.abs rfl (.app (.app (tr_const_of_ne_eq ρ nmImp_ne_eq _ boolBinOp_toHOL)
          (tr_eq_comb ρ otTyB rfl (.app (.bound (.vs (.vs .vz))) (.bound (.vs .vz)))
            (.app (.bound (.vs (.vs .vz))) (.bound .vz))))
          (tr_eq_comb ρ otTyA rfl (.bound (.vs .vz)) (.bound .vz)))))))
  have heq := congrFun (constDen_eq_of_constantSchema hMem hTy (funPredTy_toHOL otTyA otTyB) hTr hFull hBg) g
  rw [heq]
  change (M.constDen (.constant (ρ.constSym nmAll) (predTy otTyA) (predTy_toHOL otTyA)) (fun x1 =>
    M.constDen (.constant (ρ.constSym nmAll) (predTy otTyA) (predTy_toHOL otTyA)) (fun x2 =>
      M.constDen (.constant (ρ.constSym nmImp) _ boolBinOp_toHOL)
        (.up (M.Eqv otTyB.toHOL (g x1) (g x2)))
        (.up (M.Eqv otTyA.toHOL x1 x2))))).down ↔ Function.Injective g
  constructor
  · intro h x1 x2 hgx
    have h1 := (hAll M hFull hBg otTyA _).mp ((hAll M hFull hBg otTyA _).mp h x1) x2
    have h2 := (hImp M hFull hBg _ _).mp h1
    exact (HOL.HenkinModel.eqv_iff_eq_of_fullDomains M hFull x1 x2).mp
      (h2 ((HOL.HenkinModel.eqv_iff_eq_of_fullDomains M hFull (g x1) (g x2)).mpr hgx))
  · intro hinj
    apply (hAll M hFull hBg otTyA _).mpr
    intro x1
    apply (hAll M hFull hBg otTyA _).mpr
    intro x2
    apply (hImp M hFull hBg _ _).mpr
    intro hgx
    exact (HOL.HenkinModel.eqv_iff_eq_of_fullDomains M hFull x1 x2).mpr
      (hinj ((HOL.HenkinModel.eqv_iff_eq_of_fullDomains M hFull (g x1) (g x2)).mp hgx))

private theorem stdDef_Onto_meaning {ρ : SymEnv} {schemas : List (HOL.ClosedFormula OpenTheory.Symbol)}
    {result : DefinitionAdapters.ContextConstantDefinitionResult}
    (hMem : DefinitionHistorySchemas.constantSchema result ∈ schemas)
    (hTy : result.definition.ty = funPredTy otTyA otTyB)
    (hTerm : result.definition.term =
      .abs (.function otTyA otTyB)
        (.app (.const (ρ.constSym nmAll) (predTy otTyB))
          (.abs otTyB
            (.app (.const (ρ.constSym nmEx) (predTy otTyA))
              (.abs otTyA
                (.app (.app (.const (ρ.constSym nmEq) (.function otTyB (.function otTyB .bool)))
                  (.bound 1)) (.app (.bound 2) (.bound 0))))))))
    (hAll : ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
      M.FullDomains → (∀ f ∈ schemaBackground schemas, M.models f) →
      ∀ (α : OpenTheory.Ty) (P : HOL.Ty.denote M.Carrier α.toHOL → ULift.{1, 0} Prop),
        (M.constDen (.constant (ρ.constSym nmAll) (predTy α) (predTy_toHOL α)) P).down ↔
          ∀ x, (P x).down)
    (hEx : ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
      M.FullDomains → (∀ f ∈ schemaBackground schemas, M.models f) →
      ∀ (α : OpenTheory.Ty) (P : HOL.Ty.denote M.Carrier α.toHOL → ULift.{1, 0} Prop),
        (M.constDen (.constant (ρ.constSym nmEx) (predTy α) (predTy_toHOL α)) P).down ↔
          ∃ x, (P x).down) :
    ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
      M.FullDomains → (∀ f ∈ schemaBackground schemas, M.models f) →
      ∀ (α β : OpenTheory.Ty) (g : HOL.Ty.denote M.Carrier α.toHOL → HOL.Ty.denote M.Carrier β.toHOL),
        (M.constDen (.constant result.output.constant (funPredTy α β) (funPredTy_toHOL α β)) g).down ↔
          Function.Surjective g := by
  refine funPred2_lift result.output.constant (fun _ _ g => Function.Surjective g) ?_
  intro M hFull hBg g
  have hfab : (OpenTheory.Ty.function otTyA otTyB).toHOL = .arr otTyA.toHOL otTyB.toHOL := by
    simp [OpenTheory.Ty.toHOL_function]
  let rhs : HOL.Term OpenTheory.Symbol [] (.arr (.arr otTyA.toHOL otTyB.toHOL) .prop) :=
    .lam (.app (.const (.constant (ρ.constSym nmAll) (predTy otTyB) (predTy_toHOL otTyB)))
      (.lam (.app (.const (.constant (ρ.constSym nmEx) (predTy otTyA) (predTy_toHOL otTyA)))
        (.lam (.app (.app (equalityLambda otTyB.toHOL) (.var (.vs .vz)))
          (.app (.var (.vs (.vs .vz))) (.var .vz)))))))
  have hTr : TranslatesCompositionally [] result.definition.term (.arr (.arr otTyA.toHOL otTyB.toHOL) .prop) rhs := by
    rw [hTerm]
    exact .abs hfab (.app (tr_const_of_ne_eq ρ nmAll_ne_eq _ (predTy_toHOL otTyB))
      (.abs rfl (.app (tr_const_of_ne_eq ρ nmEx_ne_eq _ (predTy_toHOL otTyA))
        (.abs rfl (tr_eq_comb ρ otTyB rfl (.bound (.vs .vz))
          (.app (.bound (.vs (.vs .vz))) (.bound .vz)))))))
  have heq := congrFun (constDen_eq_of_constantSchema hMem hTy (funPredTy_toHOL otTyA otTyB) hTr hFull hBg) g
  rw [heq]
  change (M.constDen (.constant (ρ.constSym nmAll) (predTy otTyB) (predTy_toHOL otTyB)) (fun y =>
    M.constDen (.constant (ρ.constSym nmEx) (predTy otTyA) (predTy_toHOL otTyA)) (fun x =>
      .up (M.Eqv otTyB.toHOL y (g x))))).down ↔ Function.Surjective g
  constructor
  · intro h y
    obtain ⟨x, hx⟩ := (hEx M hFull hBg otTyA _).mp ((hAll M hFull hBg otTyB _).mp h y)
    exact ⟨x, ((HOL.HenkinModel.eqv_iff_eq_of_fullDomains M hFull y (g x)).mp hx).symm⟩
  · intro h
    apply (hAll M hFull hBg otTyB _).mpr
    intro y
    apply (hEx M hFull hBg otTyA _).mpr
    obtain ⟨x, hx⟩ := h y
    exact ⟨x, (HOL.HenkinModel.eqv_iff_eq_of_fullDomains M hFull y (g x)).mpr hx.symm⟩

/-! ### Certifying `stdAfterNewDefinition` and Validating `stdAxiom` -/

private theorem ssMem_cons_eq_yes_iff (n m : Str) (xs : Strs) :
    ssMem n (.cons m xs) = .yes ↔ n = m ∨ ssMem n xs = .yes := by
  simp only [ssMem]
  cases h : strEq n m with
  | yes =>
    have := (RuleModulePrimitives.strEq_eq_yes_iff n m).mp h
    simp [this]
  | no =>
    have hne : n ≠ m := fun heq => by
      have := (RuleModulePrimitives.strEq_eq_yes_iff n m).mpr heq
      rw [h] at this; cases this
    simp [hne]

/-- Helper for extracting `ssMem` obligations from `termStd std tm = .yes`. -/
private theorem termStd_comb_yes {s : Std} {f x : HTerm} (h : termStd s (.Comb f x) = .yes) :
    termStd s f = .yes ∧ termStd s x = .yes := by
  simp only [termStd] at h
  cases hf : termStd s f with
  | no => rw [hf] at h; cases h
  | yes => rw [hf] at h; exact ⟨rfl, h⟩

private theorem termStd_abs_yes {s : Std} {v b : HTerm} (h : termStd s (.Abs v b) = .yes) :
    termStd s v = .yes ∧ termStd s b = .yes := by
  simp only [termStd] at h
  cases hv : termStd s v with
  | no => rw [hv] at h; cases h
  | yes => rw [hv] at h; exact ⟨rfl, h⟩

private theorem termStd_const_yes {s : Std} {n : Str} {ty : HTy} (h : termStd s (.Const n ty) = .yes) :
    ssMem n s.cons = .yes ∧ typeStd s ty = .yes := by
  simp only [termStd] at h
  cases hm : ssMem n s.cons with
  | no => rw [hm] at h; cases h
  | yes => rw [hm] at h; exact ⟨rfl, h⟩

private theorem typeStd_tyapp_yes {s : Std} {n : Str} {args : Tys}
    (h : typeStd s (.Tyapp n args) = .yes) :
    ssMem n s.tys = .yes ∧ typesStd s args = .yes := by
  simp only [typeStd] at h
  cases hm : ssMem n s.tys with
  | no => rw [hm] at h; cases h
  | yes => rw [hm] at h; exact ⟨rfl, h⟩

private theorem typesStd_tycons_yes {s : Std} {a : HTy} {rest : Tys}
    (h : typesStd s (.tycons a rest) = .yes) :
    typeStd s a = .yes ∧ typesStd s rest = .yes := by
  simp only [typesStd] at h
  cases ha : typeStd s a with
  | no => rw [ha] at h; cases h
  | yes => rw [ha] at h; exact ⟨rfl, h⟩

/-- Updating `StdCertified` across `NEW_DEFINITION` (`stdAfterNewDefinition`). -/
theorem stdCertified_after_newDefinition
    {thy : Thy} {before : TheoryContext} {ρ : SymEnv} {std : Std}
    {schemas : List (HOL.ClosedFormula OpenTheory.Symbol)} {hasInd : Bool}
    {instances : SignatureFormation.InstanceWitnesses}
    {n : Str} {ty : HTy} {body : HTerm} {src : OpenTheory.SourceTerm}
    {result : DefinitionAdapters.ContextConstantDefinitionResult}
    (hal : StdSymEnvAligned ρ)
    (hsub : StdSubsetThy thy std)
    (hcert : StdCertified ρ std schemas hasInd)
    (hfresh : getConstType thy.ccs n = none)
    (hneEq : n ≠ nmEq)
    (wbody : WTerm ρ body) (hty : ty = wbody.htype)
    (hsrc : toOTSource? ρ body = some src)
    (hacc : admitConstantInTheory before instances (holUserName n) src = some result) :
    let hcn : constantName result.output.constant = holUserName n := by
      rw [(ConstantAdmission.source_equation hacc).1]; rfl
    let ρ' := symEnvUpdateConstStd ρ hal n hneEq result.output.constant hcn
    StdCertified ρ' (stdDefLookup stdDefs n ty body std)
      (schemas ++ [DefinitionHistorySchemas.constantSchema result]) hasInd := by
  intro hcn ρ'
  let schemas' := schemas ++ [DefinitionHistorySchemas.constantSchema result]
  have hMemNew : DefinitionHistorySchemas.constantSchema result ∈ schemas' :=
    List.mem_append_right _ List.mem_cons_self
  have hMono : StdCertified ρ' std schemas' hasInd :=
    stdCertified_mono hsub hcert
      (fun _ _ => rfl)
      (fun m hm => by
        have hmn : m ≠ n := fun h => hm (h ▸ hfresh)
        simp [ρ', symEnvUpdateConstStd, hmn])
      (fun _ hf => List.mem_append_left _ hf)
      id
  have hρ'_self : ρ'.constSym n = result.output.constant := by
    simp [ρ', symEnvUpdateConstStd]
  have hρ'_other : ∀ m, m ≠ n → ρ'.constSym m = ρ.constSym m := by
    intro m hm; simp [ρ', symEnvUpdateConstStd, hm]
  have hdefTy : result.definition.ty = toOTTy ρ ty := by
    rw [hty]; exact defTy_eq_of_toOTTy hacc wbody hsrc
  -- Unfold the 9-entry `stdDefs` lookup cleanly case by case.
  unfold stdDefs stdDefLookup
  -- 1. T
  cases h1 : strEq nmT n with
  | yes =>
    have hn : nmT = n := (RuleModulePrimitives.strEq_eq_yes_iff _ _).mp h1
    subst hn
    dsimp only
    split
    · rename_i hty1 hord1
      split
      · rename_i hstd1
        have htyEq : ty = boolTy := (RuleModuleInterning.tyEq_eq_yes_iff _ _).mp hty1
        have hdTy : result.definition.ty = .bool := by rw [hdefTy, htyEq, toOTTy_boolTy]
        have hdTerm : result.definition.term =
            (.app (.app (.const (ρ.constSym nmEq) (.function (.function .bool .bool) (.function (.function .bool .bool) .bool)))
              (.abs .bool (.bound 0))) (.abs .bool (.bound 0))) := by
          have hdsrc : toOTSource? ρ
              (.Comb (.Comb (.Const nmEq (mkFunTy (mkFunTy boolTy boolTy) (mkFunTy (mkFunTy boolTy boolTy) boolTy)))
                (.Abs (.Var nmP boolTy) (.Var nmP boolTy)))
                (.Abs (.Var nmP boolTy) (.Var nmP boolTy))) =
              some (.app (.app (.const (ρ.constSym nmEq) (.function (.function .bool .bool) (.function (.function .bool .bool) .bool)))
                (.abs (toOTVarName nmP) .bool (.var (toOTVarName nmP) .bool)))
                (.abs (toOTVarName nmP) .bool (.var (toOTVarName nmP) .bool))) := by
            simp [toOTSource?, toOTTy_boolTy, toOTTy_mkFunTy]
          have h := defTerm_eq_of_namedOrder hacc hsrc hdsrc hord1
          simpa [OpenTheory.SourceTerm.toDB, boundIndex_cons_same] using h
        refine
          { ind_ok := hMono.ind_ok
            at_ok := fun hm => hMono.at_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            t_ok := fun _ M hF hBg => by
              rw [hρ'_self]; exact stdDef_T_meaning hMemNew hdTy hdTerm M hF hBg
            and_ok := fun hm => hMono.and_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            imp_ok := fun hm => hMono.imp_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            all_ok := fun hm => hMono.all_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            ex_ok := fun hm => hMono.ex_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            f_ok := fun hm => hMono.f_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            neg_ok := fun hm => hMono.neg_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            oneOne_ok := fun hm => hMono.oneOne_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            onto_ok := fun hm => hMono.onto_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide)) }
      · exact hMono
    · exact hMono
  | no =>
  dsimp only [stdDefLookup]
  -- 2. /\
  cases h2 : strEq nmAnd n with
  | yes =>
    have hn : nmAnd = n := (RuleModulePrimitives.strEq_eq_yes_iff _ _).mp h2
    subst hn
    dsimp only
    split
    · rename_i hty2 hord2
      split
      · rename_i hstd2
        have htyEq : ty = mkFunTy boolTy (mkFunTy boolTy boolTy) :=
          (RuleModuleInterning.tyEq_eq_yes_iff _ _).mp hty2
        have hdTy : result.definition.ty = .function .bool (.function .bool .bool) := by
          rw [hdefTy, htyEq, toOTTy_mkFunTy, toOTTy_mkFunTy, toOTTy_boolTy]
        have hbodyStd := (termStd_eq_of_namedOrder_eq (fun _ h => False.elim (List.not_mem_nil h)) hord2).trans hstd2
        have hTmem : ssMem nmT std.cons = .yes := by
          have := (termStd_comb_yes (termStd_comb_yes (termStd_abs_yes (termStd_abs_yes hbodyStd).2).2).2).2
          have := (termStd_abs_yes this).2
          exact (termStd_const_yes this).1
        have hdTerm : result.definition.term =
            .abs .bool (.abs .bool
              (.app (.app (.const (ρ.constSym nmEq)
                (.function (.function (.function .bool (.function .bool .bool)) .bool)
                  (.function (.function (.function .bool (.function .bool .bool)) .bool) .bool)))
                (.abs (.function .bool (.function .bool .bool))
                  (.app (.app (.bound 0) (.bound 2)) (.bound 1))))
                (.abs (.function .bool (.function .bool .bool))
                  (.app (.app (.bound 0) (.const (ρ.constSym nmT) .bool)) (.const (ρ.constSym nmT) .bool))))) := by
          let bbb := mkFunTy boolTy (mkFunTy boolTy boolTy)
          have hdsrc : toOTSource? ρ
              (.Abs (.Var nmP boolTy) (.Abs (.Var nmQ boolTy)
                (.Comb (.Comb (.Const nmEq (mkFunTy (mkFunTy bbb boolTy) (mkFunTy (mkFunTy bbb boolTy) boolTy)))
                  (.Abs (.Var nmFSmall bbb) (.Comb (.Comb (.Var nmFSmall bbb) (.Var nmP boolTy)) (.Var nmQ boolTy))))
                  (.Abs (.Var nmFSmall bbb) (.Comb (.Comb (.Var nmFSmall bbb) (.Const nmT boolTy)) (.Const nmT boolTy)))))) =
              some (.abs (toOTVarName nmP) .bool (.abs (toOTVarName nmQ) .bool
                (.app (.app (.const (ρ.constSym nmEq)
                  (.function (.function (.function .bool (.function .bool .bool)) .bool)
                    (.function (.function (.function .bool (.function .bool .bool)) .bool) .bool)))
                  (.abs (toOTVarName nmFSmall) (.function .bool (.function .bool .bool))
                    (.app (.app (.var (toOTVarName nmFSmall) (.function .bool (.function .bool .bool)))
                      (.var (toOTVarName nmP) .bool)) (.var (toOTVarName nmQ) .bool))))
                  (.abs (toOTVarName nmFSmall) (.function .bool (.function .bool .bool))
                    (.app (.app (.var (toOTVarName nmFSmall) (.function .bool (.function .bool .bool)))
                      (.const (ρ.constSym nmT) .bool)) (.const (ρ.constSym nmT) .bool)))))) := by
            simp [bbb, toOTSource?, toOTTy_boolTy, toOTTy_mkFunTy]
          have h := defTerm_eq_of_namedOrder hacc hsrc hdsrc hord2
          simpa [OpenTheory.SourceTerm.toDB, boundIndex_cons_same,
            boundIndex_cons_ne (sourceVar_ne_of_str_ne nmP_ne_nmFSmall _ _),
            boundIndex_cons_ne (sourceVar_ne_of_str_ne nmP_ne_nmQ _ _),
            boundIndex_cons_ne (sourceVar_ne_of_str_ne nmQ_ne_nmFSmall _ _)] using h
        have hT : ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
            M.FullDomains → (∀ f ∈ schemaBackground schemas', M.models f) →
            M.constDen (.constant (ρ.constSym nmT) .bool OpenTheory.Ty.toHOL_bool) = ULift.up True := by
          intro M hF hBg
          have := hMono.t_ok hTmem M hF hBg
          rwa [hρ'_other nmT (by decide)] at this
        refine
          { ind_ok := hMono.ind_ok
            at_ok := fun hm => hMono.at_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            t_ok := fun hm => hMono.t_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            and_ok := fun _ M hF hBg => by
              rw [hρ'_self]; exact stdDef_And_meaning hMemNew hdTy hdTerm hT M hF hBg
            imp_ok := fun hm => hMono.imp_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            all_ok := fun hm => hMono.all_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            ex_ok := fun hm => hMono.ex_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            f_ok := fun hm => hMono.f_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            neg_ok := fun hm => hMono.neg_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            oneOne_ok := fun hm => hMono.oneOne_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            onto_ok := fun hm => hMono.onto_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide)) }
      · exact hMono
    · exact hMono
  | no =>
  dsimp only [stdDefLookup]
  -- 3. ==>
  cases h3 : strEq nmImp n with
  | yes =>
    have hn : nmImp = n := (RuleModulePrimitives.strEq_eq_yes_iff _ _).mp h3
    subst hn
    dsimp only
    split
    · rename_i hty3 hord3
      split
      · rename_i hstd3
        have htyEq : ty = mkFunTy boolTy (mkFunTy boolTy boolTy) :=
          (RuleModuleInterning.tyEq_eq_yes_iff _ _).mp hty3
        have hdTy : result.definition.ty = .function .bool (.function .bool .bool) := by
          rw [hdefTy, htyEq, toOTTy_mkFunTy, toOTTy_mkFunTy, toOTTy_boolTy]
        have hbodyStd := (termStd_eq_of_namedOrder_eq (fun _ h => False.elim (List.not_mem_nil h)) hord3).trans hstd3
        have hAndMem : ssMem nmAnd std.cons = .yes := by
          have := (termStd_comb_yes (termStd_comb_yes (termStd_abs_yes (termStd_abs_yes hbodyStd).2).2).1).2
          have := (termStd_comb_yes (termStd_comb_yes this).1).1
          exact (termStd_const_yes this).1
        have hdTerm : result.definition.term =
            .abs .bool (.abs .bool
              (.app (.app (.const (ρ.constSym nmEq) (.function .bool (.function .bool .bool)))
                (.app (.app (.const (ρ.constSym nmAnd) (.function .bool (.function .bool .bool))) (.bound 1)) (.bound 0)))
                (.bound 1))) := by
          let bbb := mkFunTy boolTy (mkFunTy boolTy boolTy)
          have hdsrc : toOTSource? ρ
              (.Abs (.Var nmP boolTy) (.Abs (.Var nmQ boolTy)
                (.Comb (.Comb (.Const nmEq bbb)
                  (.Comb (.Comb (.Const nmAnd bbb) (.Var nmP boolTy)) (.Var nmQ boolTy)))
                  (.Var nmP boolTy)))) =
              some (.abs (toOTVarName nmP) .bool (.abs (toOTVarName nmQ) .bool
                (.app (.app (.const (ρ.constSym nmEq) (.function .bool (.function .bool .bool)))
                  (.app (.app (.const (ρ.constSym nmAnd) (.function .bool (.function .bool .bool)))
                    (.var (toOTVarName nmP) .bool)) (.var (toOTVarName nmQ) .bool)))
                  (.var (toOTVarName nmP) .bool)))) := by
            simp [bbb, toOTSource?, toOTTy_boolTy, toOTTy_mkFunTy]
          have h := defTerm_eq_of_namedOrder hacc hsrc hdsrc hord3
          simpa [OpenTheory.SourceTerm.toDB, boundIndex_cons_same,
            boundIndex_cons_ne (sourceVar_ne_of_str_ne nmP_ne_nmQ _ _)] using h
        have hAnd : ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
            M.FullDomains → (∀ f ∈ schemaBackground schemas', M.models f) →
            ∀ p q : ULift.{1, 0} Prop,
              (M.constDen (.constant (ρ.constSym nmAnd) (.function .bool (.function .bool .bool)) boolBinOp_toHOL) p q).down ↔
                p.down ∧ q.down := by
          intro M hF hBg
          have := hMono.and_ok hAndMem M hF hBg
          rwa [hρ'_other nmAnd (by decide)] at this
        refine
          { ind_ok := hMono.ind_ok
            at_ok := fun hm => hMono.at_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            t_ok := fun hm => hMono.t_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            and_ok := fun hm => hMono.and_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            imp_ok := fun _ M hF hBg => by
              rw [hρ'_self]; exact stdDef_Imp_meaning hMemNew hdTy hdTerm hAnd M hF hBg
            all_ok := fun hm => hMono.all_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            ex_ok := fun hm => hMono.ex_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            f_ok := fun hm => hMono.f_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            neg_ok := fun hm => hMono.neg_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            oneOne_ok := fun hm => hMono.oneOne_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            onto_ok := fun hm => hMono.onto_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide)) }
      · exact hMono
    · exact hMono
  | no =>
  dsimp only [stdDefLookup]
  -- 4. !
  cases h4 : strEq nmAll n with
  | yes =>
    have hn : nmAll = n := (RuleModulePrimitives.strEq_eq_yes_iff _ _).mp h4
    subst hn
    dsimp only
    split
    · rename_i hty4 hord4
      split
      · rename_i hstd4
        have htyEq : ty = mkFunTy (mkFunTy aty boolTy) boolTy :=
          (RuleModuleInterning.tyEq_eq_yes_iff _ _).mp hty4
        have hdTy : result.definition.ty = predTy otTyA := by
          rw [hdefTy, htyEq, toOTTy_mkFunTy, toOTTy_mkFunTy, toOTTy_boolTy]
          rfl
        have hbodyStd := (termStd_eq_of_namedOrder_eq (fun _ h => False.elim (List.not_mem_nil h)) hord4).trans hstd4
        have hTmem : ssMem nmT std.cons = .yes :=
          (termStd_const_yes (termStd_abs_yes (termStd_comb_yes (termStd_abs_yes hbodyStd).2).2).2).1
        have hdTerm : result.definition.term =
            .abs (.function otTyA .bool)
              (.app (.app (.const (ρ.constSym nmEq) (.function (.function otTyA .bool) (.function (.function otTyA .bool) .bool)))
                (.bound 0))
                (.abs otTyA (.const (ρ.constSym nmT) .bool))) := by
          let ab := mkFunTy aty boolTy
          have hdsrc : toOTSource? ρ
              (.Abs (.Var nmBigP ab)
                (.Comb (.Comb (.Const nmEq (mkFunTy ab (mkFunTy ab boolTy))) (.Var nmBigP ab))
                  (.Abs (.Var nmX aty) (.Const nmT boolTy)))) =
              some (.abs (toOTVarName nmBigP) (.function otTyA .bool)
                (.app (.app (.const (ρ.constSym nmEq) (.function (.function otTyA .bool) (.function (.function otTyA .bool) .bool)))
                  (.var (toOTVarName nmBigP) (.function otTyA .bool)))
                  (.abs (toOTVarName nmX) otTyA (.const (ρ.constSym nmT) .bool)))) := by
            simp [ab, toOTSource?, toOTTy_boolTy, toOTTy_mkFunTy, aty, otTyA, otVarA, toOTTy]
          have h := defTerm_eq_of_namedOrder hacc hsrc hdsrc hord4
          simpa [OpenTheory.SourceTerm.toDB, boundIndex_cons_same] using h
        have hT : ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
            M.FullDomains → (∀ f ∈ schemaBackground schemas', M.models f) →
            M.constDen (.constant (ρ.constSym nmT) .bool OpenTheory.Ty.toHOL_bool) = ULift.up True := by
          intro M hF hBg
          have := hMono.t_ok hTmem M hF hBg
          rwa [hρ'_other nmT (by decide)] at this
        refine
          { ind_ok := hMono.ind_ok
            at_ok := fun hm => hMono.at_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            t_ok := fun hm => hMono.t_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            and_ok := fun hm => hMono.and_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            imp_ok := fun hm => hMono.imp_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            all_ok := fun _ M hF hBg => by
              rw [hρ'_self]; exact stdDef_All_meaning hMemNew hdTy hdTerm hT M hF hBg
            ex_ok := fun hm => hMono.ex_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            f_ok := fun hm => hMono.f_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            neg_ok := fun hm => hMono.neg_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            oneOne_ok := fun hm => hMono.oneOne_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            onto_ok := fun hm => hMono.onto_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide)) }
      · exact hMono
    · exact hMono
  | no =>
  dsimp only [stdDefLookup]
  -- 5. ?
  cases h5 : strEq nmEx n with
  | yes =>
    have hn : nmEx = n := (RuleModulePrimitives.strEq_eq_yes_iff _ _).mp h5
    subst hn
    dsimp only
    split
    · rename_i hty5 hord5
      split
      · rename_i hstd5
        have htyEq : ty = mkFunTy (mkFunTy aty boolTy) boolTy :=
          (RuleModuleInterning.tyEq_eq_yes_iff _ _).mp hty5
        have hdTy : result.definition.ty = predTy otTyA := by
          rw [hdefTy, htyEq, toOTTy_mkFunTy, toOTTy_mkFunTy, toOTTy_boolTy]; rfl
        have hbodyStd := (termStd_eq_of_namedOrder_eq (fun _ h => False.elim (List.not_mem_nil h)) hord5).trans hstd5
        have hAllMem : ssMem nmAll std.cons = .yes :=
          (termStd_const_yes (termStd_comb_yes (termStd_abs_yes hbodyStd).2).1).1
        have hImpMem : ssMem nmImp std.cons = .yes :=
          (termStd_const_yes (termStd_comb_yes (termStd_comb_yes (termStd_abs_yes
            (termStd_comb_yes (termStd_abs_yes hbodyStd).2).2).2).1).1).1
        have hdTerm : result.definition.term =
            .abs (.function otTyA .bool)
              (.app (.const (ρ.constSym nmAll) (predTy .bool))
                (.abs .bool
                  (.app (.app (.const (ρ.constSym nmImp) (.function .bool (.function .bool .bool)))
                    (.app (.const (ρ.constSym nmAll) (predTy otTyA))
                      (.abs otTyA
                        (.app (.app (.const (ρ.constSym nmImp) (.function .bool (.function .bool .bool)))
                          (.app (.bound 2) (.bound 0)))
                          (.bound 1)))))
                    (.bound 0)))) := by
          have h := defTerm_eq_of_namedOrder hacc hsrc
            (dsrc := .abs (toOTVarName nmBigP) (.function otTyA .bool)
              (.app (.const (ρ.constSym nmAll) (predTy .bool))
                (.abs (toOTVarName nmQ) .bool
                  (.app (.app (.const (ρ.constSym nmImp) (.function .bool (.function .bool .bool)))
                    (.app (.const (ρ.constSym nmAll) (predTy otTyA))
                      (.abs (toOTVarName nmX) otTyA
                        (.app (.app (.const (ρ.constSym nmImp) (.function .bool (.function .bool .bool)))
                          (.app (.var (toOTVarName nmBigP) (.function otTyA .bool)) (.var (toOTVarName nmX) otTyA)))
                          (.var (toOTVarName nmQ) .bool)))))
                    (.var (toOTVarName nmQ) .bool)))))
            (by simp [toOTSource?, toOTTy_boolTy, toOTTy_mkFunTy, predTy, aty, otTyA, otVarA, toOTTy]) hord5
          simpa [OpenTheory.SourceTerm.toDB, boundIndex_cons_same,
            boundIndex_cons_ne (sourceVar_ne_of_str_ne nmBigP_ne_nmX _ _),
            boundIndex_cons_ne (sourceVar_ne_of_str_ne nmBigP_ne_nmQ _ _),
            boundIndex_cons_ne (sourceVar_ne_of_str_ne nmQ_ne_nmX _ _)] using h
        have hAll : ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
            M.FullDomains → (∀ f ∈ schemaBackground schemas', M.models f) →
            ∀ (α : OpenTheory.Ty) (P : HOL.Ty.denote M.Carrier α.toHOL → ULift.{1, 0} Prop),
              (M.constDen (.constant (ρ.constSym nmAll) (predTy α) (predTy_toHOL α)) P).down ↔
                ∀ x, (P x).down := by
          intro M hF hBg
          have := hMono.all_ok hAllMem M hF hBg
          rwa [hρ'_other nmAll (by decide)] at this
        have hImp : ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
            M.FullDomains → (∀ f ∈ schemaBackground schemas', M.models f) →
            ∀ p q : ULift.{1, 0} Prop,
              (M.constDen (.constant (ρ.constSym nmImp) (.function .bool (.function .bool .bool)) boolBinOp_toHOL) p q).down ↔
                (p.down → q.down) := by
          intro M hF hBg
          have := hMono.imp_ok hImpMem M hF hBg
          rwa [hρ'_other nmImp (by decide)] at this
        refine
          { ind_ok := hMono.ind_ok
            at_ok := fun hm => hMono.at_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            t_ok := fun hm => hMono.t_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            and_ok := fun hm => hMono.and_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            imp_ok := fun hm => hMono.imp_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            all_ok := fun hm => hMono.all_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            ex_ok := fun _ M hF hBg => by
              rw [hρ'_self]; exact stdDef_Ex_meaning hMemNew hdTy hdTerm hAll hImp M hF hBg
            f_ok := fun hm => hMono.f_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            neg_ok := fun hm => hMono.neg_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            oneOne_ok := fun hm => hMono.oneOne_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            onto_ok := fun hm => hMono.onto_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide)) }
      · exact hMono
    · exact hMono
  | no =>
  dsimp only [stdDefLookup]
  -- 6. F
  cases h6 : strEq nmF n with
  | yes =>
    have hn : nmF = n := (RuleModulePrimitives.strEq_eq_yes_iff _ _).mp h6
    subst hn
    dsimp only
    split
    · rename_i hty6 hord6
      split
      · rename_i hstd6
        have htyEq : ty = boolTy := (RuleModuleInterning.tyEq_eq_yes_iff _ _).mp hty6
        have hdTy : result.definition.ty = .bool := by rw [hdefTy, htyEq, toOTTy_boolTy]
        have hbodyStd := (termStd_eq_of_namedOrder_eq (fun _ h => False.elim (List.not_mem_nil h)) hord6).trans hstd6
        have hAllMem : ssMem nmAll std.cons = .yes :=
          (termStd_const_yes (termStd_comb_yes hbodyStd).1).1
        have hdTerm : result.definition.term =
            .app (.const (ρ.constSym nmAll) (predTy .bool)) (.abs .bool (.bound 0)) := by
          have h := defTerm_eq_of_namedOrder hacc hsrc
            (dsrc := .app (.const (ρ.constSym nmAll) (predTy .bool))
              (.abs (toOTVarName nmP) .bool (.var (toOTVarName nmP) .bool)))
            (by simp [toOTSource?, toOTTy_boolTy, toOTTy_mkFunTy, predTy]) hord6
          simpa [OpenTheory.SourceTerm.toDB, boundIndex_cons_same] using h
        have hAll : ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
            M.FullDomains → (∀ f ∈ schemaBackground schemas', M.models f) →
            ∀ (α : OpenTheory.Ty) (P : HOL.Ty.denote M.Carrier α.toHOL → ULift.{1, 0} Prop),
              (M.constDen (.constant (ρ.constSym nmAll) (predTy α) (predTy_toHOL α)) P).down ↔
                ∀ x, (P x).down := by
          intro M hF hBg
          have := hMono.all_ok hAllMem M hF hBg
          rwa [hρ'_other nmAll (by decide)] at this
        refine
          { ind_ok := hMono.ind_ok
            at_ok := fun hm => hMono.at_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            t_ok := fun hm => hMono.t_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            and_ok := fun hm => hMono.and_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            imp_ok := fun hm => hMono.imp_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            all_ok := fun hm => hMono.all_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            ex_ok := fun hm => hMono.ex_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            f_ok := fun _ M hF hBg => by
              rw [hρ'_self]; exact stdDef_F_meaning hMemNew hdTy hdTerm hAll M hF hBg
            neg_ok := fun hm => hMono.neg_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            oneOne_ok := fun hm => hMono.oneOne_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            onto_ok := fun hm => hMono.onto_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide)) }
      · exact hMono
    · exact hMono
  | no =>
  dsimp only [stdDefLookup]
  -- 7. ~
  cases h7 : strEq nmNeg n with
  | yes =>
    have hn : nmNeg = n := (RuleModulePrimitives.strEq_eq_yes_iff _ _).mp h7
    subst hn
    dsimp only
    split
    · rename_i hty7 hord7
      split
      · rename_i hstd7
        have htyEq : ty = mkFunTy boolTy boolTy := (RuleModuleInterning.tyEq_eq_yes_iff _ _).mp hty7
        have hdTy : result.definition.ty = .function .bool .bool := by
          rw [hdefTy, htyEq, toOTTy_mkFunTy, toOTTy_boolTy]
        have hbodyStd := (termStd_eq_of_namedOrder_eq (fun _ h => False.elim (List.not_mem_nil h)) hord7).trans hstd7
        have hImpMem : ssMem nmImp std.cons = .yes :=
          (termStd_const_yes (termStd_comb_yes (termStd_comb_yes (termStd_abs_yes hbodyStd).2).1).1).1
        have hFMem : ssMem nmF std.cons = .yes :=
          (termStd_const_yes (termStd_comb_yes (termStd_abs_yes hbodyStd).2).2).1
        have hdTerm : result.definition.term =
            .abs .bool (.app (.app (.const (ρ.constSym nmImp) (.function .bool (.function .bool .bool))) (.bound 0))
              (.const (ρ.constSym nmF) .bool)) := by
          have h := defTerm_eq_of_namedOrder hacc hsrc
            (dsrc := .abs (toOTVarName nmP) .bool
              (.app (.app (.const (ρ.constSym nmImp) (.function .bool (.function .bool .bool)))
                (.var (toOTVarName nmP) .bool)) (.const (ρ.constSym nmF) .bool)))
            (by simp [toOTSource?, toOTTy_boolTy, toOTTy_mkFunTy]) hord7
          simpa [OpenTheory.SourceTerm.toDB, boundIndex_cons_same] using h
        have hImp : ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
            M.FullDomains → (∀ f ∈ schemaBackground schemas', M.models f) →
            ∀ p q : ULift.{1, 0} Prop,
              (M.constDen (.constant (ρ.constSym nmImp) (.function .bool (.function .bool .bool)) boolBinOp_toHOL) p q).down ↔
                (p.down → q.down) := by
          intro M hF hBg
          have := hMono.imp_ok hImpMem M hF hBg
          rwa [hρ'_other nmImp (by decide)] at this
        have hF' : ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
            M.FullDomains → (∀ f ∈ schemaBackground schemas', M.models f) →
            M.constDen (.constant (ρ.constSym nmF) .bool OpenTheory.Ty.toHOL_bool) = ULift.up False := by
          intro M hF hBg
          have := hMono.f_ok hFMem M hF hBg
          rwa [hρ'_other nmF (by decide)] at this
        refine
          { ind_ok := hMono.ind_ok
            at_ok := fun hm => hMono.at_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            t_ok := fun hm => hMono.t_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            and_ok := fun hm => hMono.and_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            imp_ok := fun hm => hMono.imp_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            all_ok := fun hm => hMono.all_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            ex_ok := fun hm => hMono.ex_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            f_ok := fun hm => hMono.f_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            neg_ok := fun _ M hF hBg => by
              rw [hρ'_self]; exact stdDef_Neg_meaning hMemNew hdTy hdTerm hImp hF' M hF hBg
            oneOne_ok := fun hm => hMono.oneOne_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            onto_ok := fun hm => hMono.onto_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide)) }
      · exact hMono
    · exact hMono
  | no =>
  dsimp only [stdDefLookup]
  -- 8. ONE_ONE
  cases h8 : strEq nmOneOne n with
  | yes =>
    have hn : nmOneOne = n := (RuleModulePrimitives.strEq_eq_yes_iff _ _).mp h8
    subst hn
    dsimp only
    split
    · rename_i hty8 hord8
      split
      · rename_i hstd8
        have htyEq : ty = mkFunTy (mkFunTy aty (.Tyvar nmB)) boolTy :=
          (RuleModuleInterning.tyEq_eq_yes_iff _ _).mp hty8
        have hdTy : result.definition.ty = funPredTy otTyA otTyB := by
          rw [hdefTy, htyEq, toOTTy_mkFunTy, toOTTy_mkFunTy, toOTTy_boolTy]; rfl
        have hbodyStd := (termStd_eq_of_namedOrder_eq (fun _ h => False.elim (List.not_mem_nil h)) hord8).trans hstd8
        have hAllMem : ssMem nmAll std.cons = .yes :=
          (termStd_const_yes (termStd_comb_yes (termStd_abs_yes hbodyStd).2).1).1
        have hImpMem : ssMem nmImp std.cons = .yes :=
          (termStd_const_yes (termStd_comb_yes (termStd_comb_yes
            (termStd_abs_yes (termStd_comb_yes (termStd_abs_yes
              (termStd_comb_yes (termStd_abs_yes hbodyStd).2).2).2).2).2).1).1).1
        have hdTerm : result.definition.term =
            .abs (.function otTyA otTyB)
              (.app (.const (ρ.constSym nmAll) (predTy otTyA))
                (.abs otTyA
                  (.app (.const (ρ.constSym nmAll) (predTy otTyA))
                    (.abs otTyA
                      (.app (.app (.const (ρ.constSym nmImp) (.function .bool (.function .bool .bool)))
                        (.app (.app (.const (ρ.constSym nmEq) (.function otTyB (.function otTyB .bool)))
                          (.app (.bound 2) (.bound 1))) (.app (.bound 2) (.bound 0))))
                        (.app (.app (.const (ρ.constSym nmEq) (.function otTyA (.function otTyA .bool)))
                          (.bound 1)) (.bound 0))))))) := by
          let fab := mkFunTy aty (.Tyvar nmB)
          let tyAll := mkFunTy (mkFunTy aty boolTy) boolTy
          let bbb := mkFunTy boolTy (mkFunTy boolTy boolTy)
          have hdsrc : toOTSource? ρ
              (.Abs (.Var nmG2064 fab) (.Comb (.Const nmAll tyAll) (.Abs (.Var nmX1 aty)
                (.Comb (.Const nmAll tyAll) (.Abs (.Var nmX2 aty)
                  (.Comb (.Comb (.Const nmImp bbb)
                    (.Comb (.Comb (.Const nmEq (mkFunTy (.Tyvar nmB) (mkFunTy (.Tyvar nmB) boolTy)))
                      (.Comb (.Var nmG2064 fab) (.Var nmX1 aty))) (.Comb (.Var nmG2064 fab) (.Var nmX2 aty))))
                    (.Comb (.Comb (.Const nmEq (mkFunTy aty (mkFunTy aty boolTy)))
                      (.Var nmX1 aty)) (.Var nmX2 aty)))))))) =
              some (.abs (toOTVarName nmG2064) (.function otTyA otTyB)
                (.app (.const (ρ.constSym nmAll) (predTy otTyA))
                  (.abs (toOTVarName nmX1) otTyA
                    (.app (.const (ρ.constSym nmAll) (predTy otTyA))
                      (.abs (toOTVarName nmX2) otTyA
                        (.app (.app (.const (ρ.constSym nmImp) (.function .bool (.function .bool .bool)))
                          (.app (.app (.const (ρ.constSym nmEq) (.function otTyB (.function otTyB .bool)))
                            (.app (.var (toOTVarName nmG2064) (.function otTyA otTyB)) (.var (toOTVarName nmX1) otTyA)))
                            (.app (.var (toOTVarName nmG2064) (.function otTyA otTyB)) (.var (toOTVarName nmX2) otTyA))))
                          (.app (.app (.const (ρ.constSym nmEq) (.function otTyA (.function otTyA .bool)))
                            (.var (toOTVarName nmX1) otTyA)) (.var (toOTVarName nmX2) otTyA)))))))) := by
            simp [fab, tyAll, bbb, toOTSource?, toOTTy_boolTy, toOTTy_mkFunTy, predTy, aty, otTyA, otTyB, otVarA, otVarB, toOTTy]
          have h := defTerm_eq_of_namedOrder hacc hsrc hdsrc hord8
          simpa [OpenTheory.SourceTerm.toDB, boundIndex_cons_same,
            boundIndex_cons_ne (sourceVar_ne_of_str_ne nmG2064_ne_nmX2 _ _),
            boundIndex_cons_ne (sourceVar_ne_of_str_ne nmG2064_ne_nmX1 _ _),
            boundIndex_cons_ne (sourceVar_ne_of_str_ne nmX1_ne_nmX2 _ _)] using h
        have hAll : ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
            M.FullDomains → (∀ f ∈ schemaBackground schemas', M.models f) →
            ∀ (α : OpenTheory.Ty) (P : HOL.Ty.denote M.Carrier α.toHOL → ULift.{1, 0} Prop),
              (M.constDen (.constant (ρ.constSym nmAll) (predTy α) (predTy_toHOL α)) P).down ↔
                ∀ x, (P x).down := by
          intro M hF hBg
          have := hMono.all_ok hAllMem M hF hBg
          rwa [hρ'_other nmAll (by decide)] at this
        have hImp : ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
            M.FullDomains → (∀ f ∈ schemaBackground schemas', M.models f) →
            ∀ p q : ULift.{1, 0} Prop,
              (M.constDen (.constant (ρ.constSym nmImp) (.function .bool (.function .bool .bool)) boolBinOp_toHOL) p q).down ↔
                (p.down → q.down) := by
          intro M hF hBg
          have := hMono.imp_ok hImpMem M hF hBg
          rwa [hρ'_other nmImp (by decide)] at this
        refine
          { ind_ok := hMono.ind_ok
            at_ok := fun hm => hMono.at_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            t_ok := fun hm => hMono.t_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            and_ok := fun hm => hMono.and_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            imp_ok := fun hm => hMono.imp_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            all_ok := fun hm => hMono.all_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            ex_ok := fun hm => hMono.ex_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            f_ok := fun hm => hMono.f_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            neg_ok := fun hm => hMono.neg_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            oneOne_ok := fun _ M hF hBg => by
              rw [hρ'_self]; exact stdDef_OneOne_meaning hMemNew hdTy hdTerm hAll hImp M hF hBg
            onto_ok := fun hm => hMono.onto_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide)) }
      · exact hMono
    · exact hMono
  | no =>
  dsimp only [stdDefLookup]
  -- 9. ONTO
  cases h9 : strEq nmOnto n with
  | yes =>
    have hn : nmOnto = n := (RuleModulePrimitives.strEq_eq_yes_iff _ _).mp h9
    subst hn
    dsimp only
    split
    · rename_i hty9 hord9
      split
      · rename_i hstd9
        have htyEq : ty = mkFunTy (mkFunTy aty (.Tyvar nmB)) boolTy :=
          (RuleModuleInterning.tyEq_eq_yes_iff _ _).mp hty9
        have hdTy : result.definition.ty = funPredTy otTyA otTyB := by
          rw [hdefTy, htyEq, toOTTy_mkFunTy, toOTTy_mkFunTy, toOTTy_boolTy]; rfl
        have hbodyStd := (termStd_eq_of_namedOrder_eq (fun _ h => False.elim (List.not_mem_nil h)) hord9).trans hstd9
        have hAllMem : ssMem nmAll std.cons = .yes :=
          (termStd_const_yes (termStd_comb_yes (termStd_abs_yes hbodyStd).2).1).1
        have hExMem : ssMem nmEx std.cons = .yes :=
          (termStd_const_yes (termStd_comb_yes (termStd_abs_yes
            (termStd_comb_yes (termStd_abs_yes hbodyStd).2).2).2).1).1
        have hdTerm : result.definition.term =
            .abs (.function otTyA otTyB)
              (.app (.const (ρ.constSym nmAll) (predTy otTyB))
                (.abs otTyB
                  (.app (.const (ρ.constSym nmEx) (predTy otTyA))
                    (.abs otTyA
                      (.app (.app (.const (ρ.constSym nmEq) (.function otTyB (.function otTyB .bool)))
                        (.bound 1)) (.app (.bound 2) (.bound 0))))))) := by
          let fab := mkFunTy aty (.Tyvar nmB)
          let allb2 := mkFunTy (mkFunTy (.Tyvar nmB) boolTy) boolTy
          let tyAll := mkFunTy (mkFunTy aty boolTy) boolTy
          have hdsrc : toOTSource? ρ
              (.Abs (.Var nmG2069 fab) (.Comb (.Const nmAll allb2) (.Abs (.Var nmY (.Tyvar nmB))
                (.Comb (.Const nmEx tyAll) (.Abs (.Var nmX aty)
                  (.Comb (.Comb (.Const nmEq (mkFunTy (.Tyvar nmB) (mkFunTy (.Tyvar nmB) boolTy)))
                    (.Var nmY (.Tyvar nmB))) (.Comb (.Var nmG2069 fab) (.Var nmX aty)))))))) =
              some (.abs (toOTVarName nmG2069) (.function otTyA otTyB)
                (.app (.const (ρ.constSym nmAll) (predTy otTyB))
                  (.abs (toOTVarName nmY) otTyB
                    (.app (.const (ρ.constSym nmEx) (predTy otTyA))
                      (.abs (toOTVarName nmX) otTyA
                        (.app (.app (.const (ρ.constSym nmEq) (.function otTyB (.function otTyB .bool)))
                          (.var (toOTVarName nmY) otTyB))
                          (.app (.var (toOTVarName nmG2069) (.function otTyA otTyB)) (.var (toOTVarName nmX) otTyA)))))))) := by
            simp [fab, allb2, tyAll, toOTSource?, toOTTy_boolTy, toOTTy_mkFunTy, predTy, aty, otTyA, otTyB, otVarA, otVarB, toOTTy]
          have h := defTerm_eq_of_namedOrder hacc hsrc hdsrc hord9
          simpa [OpenTheory.SourceTerm.toDB, boundIndex_cons_same,
            boundIndex_cons_ne (sourceVar_ne_of_str_ne nmG2069_ne_nmX _ _),
            boundIndex_cons_ne (sourceVar_ne_of_str_ne nmG2069_ne_nmY _ _),
            boundIndex_cons_ne (sourceVar_ne_of_str_ne nmY_ne_nmX _ _)] using h
        have hAll : ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
            M.FullDomains → (∀ f ∈ schemaBackground schemas', M.models f) →
            ∀ (α : OpenTheory.Ty) (P : HOL.Ty.denote M.Carrier α.toHOL → ULift.{1, 0} Prop),
              (M.constDen (.constant (ρ.constSym nmAll) (predTy α) (predTy_toHOL α)) P).down ↔
                ∀ x, (P x).down := by
          intro M hF hBg
          have := hMono.all_ok hAllMem M hF hBg
          rwa [hρ'_other nmAll (by decide)] at this
        have hEx : ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
            M.FullDomains → (∀ f ∈ schemaBackground schemas', M.models f) →
            ∀ (α : OpenTheory.Ty) (P : HOL.Ty.denote M.Carrier α.toHOL → ULift.{1, 0} Prop),
              (M.constDen (.constant (ρ.constSym nmEx) (predTy α) (predTy_toHOL α)) P).down ↔
                ∃ x, (P x).down := by
          intro M hF hBg
          have := hMono.ex_ok hExMem M hF hBg
          rwa [hρ'_other nmEx (by decide)] at this
        refine
          { ind_ok := hMono.ind_ok
            at_ok := fun hm => hMono.at_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            t_ok := fun hm => hMono.t_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            and_ok := fun hm => hMono.and_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            imp_ok := fun hm => hMono.imp_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            all_ok := fun hm => hMono.all_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            ex_ok := fun hm => hMono.ex_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            f_ok := fun hm => hMono.f_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            neg_ok := fun hm => hMono.neg_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            oneOne_ok := fun hm => hMono.oneOne_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
            onto_ok := fun _ M hF hBg => by
              rw [hρ'_self]; exact stdDef_Onto_meaning hMemNew hdTy hdTerm hAll hEx M hF hBg }
      · exact hMono
    · exact hMono
  | no =>
    exact hMono

/-- Every term certified by `stdAxiom std x = .yes` translates to a closed HOL formula that holds
in every full-domain model `M` validating `schemaBackground schemas`, `selectionFormula`, and
(when `hasInd = true`) `M.HasDedekindInfiniteBase indBase`. -/
theorem stdAxiom_valid
    {ρ : SymEnv} {std : Std}
    {schemas : List (HOL.ClosedFormula OpenTheory.Symbol)} {hasInd : Bool}
    (hcert : StdCertified ρ std schemas hasInd)
    {x : HTerm} (hStdAx : stdAxiom std x = .yes) (wx : WTerm ρ x) :
    wx.canon.term.HasNoFreeVariables ∧
    ∃ formula : HOL.ClosedFormula OpenTheory.Symbol,
      TranslatesCompositionally [] wx.canon.term .prop formula ∧
      ∀ (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol),
        M.FullDomains →
        (∀ f ∈ schemaBackground schemas, M.models f) →
        (∀ operand, M.models (selectionFormula operand)) →
        (hasInd = true → M.HasDedekindInfiniteBase indBase) →
        M.models formula := by
  let hfab := mkFunTy aty (.Tyvar nmB)
  let etaH : HTerm := .Comb (.Const nmAll (mkFunTy (mkFunTy hfab boolTy) boolTy))
    (.Abs (.Var nmTSmall hfab)
      (.Comb (.Comb (.Const nmEq (mkFunTy hfab (mkFunTy hfab boolTy)))
        (.Abs (.Var nmX aty) (.Comb (.Var nmTSmall hfab) (.Var nmX aty))))
        (.Var nmTSmall hfab)))
  let hab := mkFunTy aty boolTy
  let selH : HTerm := .Comb (.Const nmAll (mkFunTy (mkFunTy hab boolTy) boolTy))
    (.Abs (.Var nmBigP hab)
      (.Comb (.Const nmAll (mkFunTy hab boolTy))
        (.Abs (.Var nmX aty)
          (.Comb (.Comb (.Const nmImp (mkFunTy boolTy (mkFunTy boolTy boolTy)))
            (.Comb (.Var nmBigP hab) (.Var nmX aty)))
            (.Comb (.Var nmBigP hab)
              (.Comb (.Const nmAt (mkFunTy hab aty)) (.Var nmBigP hab)))))))
  let hind : HTy := .Tyapp nmInd .tynil
  let hiiH := mkFunTy hind hind
  let hiib := mkFunTy hiiH boolTy
  let infH : HTerm := .Comb (.Const nmEx (mkFunTy hiib boolTy))
    (.Abs (.Var nmFSmall hiiH)
      (.Comb (.Comb (.Const nmAnd (mkFunTy boolTy (mkFunTy boolTy boolTy)))
        (.Comb (.Const nmOneOne hiib) (.Var nmFSmall hiiH)))
        (.Comb (.Const nmNeg (mkFunTy boolTy boolTy))
          (.Comb (.Const nmOnto hiib) (.Var nmFSmall hiiH)))))
  have hStdAx' : stdAxiomAux (.tmcons etaH (.tmcons selH (.tmcons infH .tmnil))) std x = .yes := hStdAx
  unfold stdAxiomAux at hStdAx'
  -- Branch 1: ETA_AX
  cases h1 : namedOrder [] etaH x with
  | none =>
    have hvb_eta : ValidBinders etaH := by simp [etaH, ValidBinders]
    obtain ⟨o, ho⟩ := namedOrder_total_of_validBinders hvb_eta wx.validBinders
    rw [h1] at ho; cases ho
  | some o1 =>
    cases o1 with
    | eq =>
      rw [h1] at hStdAx'
      dsimp only at hStdAx'
      have hAxStd := (termStd_eq_of_namedOrder_eq (fun _ h => False.elim (List.not_mem_nil h)) h1).trans hStdAx'
      have hAllMem : ssMem nmAll std.cons = .yes :=
        (termStd_const_yes (termStd_comb_yes hAxStd).1).1
      let fab := OpenTheory.Ty.function otTyA otTyB
      have hfab_hol : fab.toHOL = .arr otTyA.toHOL otTyB.toHOL := by
        simp [fab, OpenTheory.Ty.toHOL_function]
      have hpredFab : (predTy fab).toHOL = .arr (.arr (.arr otTyA.toHOL otTyB.toHOL) .prop) .prop := by
        rw [predTy_toHOL, hfab_hol]
      have hdb : wx.canon.term =
          .app (.const (ρ.constSym nmAll) (predTy fab))
            (.abs fab (.app (.app (.const (ρ.constSym nmEq) (.function fab (.function fab .bool)))
              (.abs otTyA (.app (.bound 1) (.bound 0)))) (.bound 0))) := by
        have hsrc : toOTSource? ρ etaH = some
            (.app (.const (ρ.constSym nmAll) (predTy fab))
              (.abs (toOTVarName nmTSmall) fab
                (.app (.app (.const (ρ.constSym nmEq) (.function fab (.function fab .bool)))
                  (.abs (toOTVarName nmX) otTyA
                    (.app (.var (toOTVarName nmTSmall) fab) (.var (toOTVarName nmX) otTyA))))
                  (.var (toOTVarName nmTSmall) fab)))) := by
          simp [etaH, hfab, toOTSource?, toOTTy_boolTy, toOTTy_mkFunTy, predTy, fab, aty, otTyA, otTyB, otVarA, otVarB, toOTTy]
        have heq := (alphaorder_eq_iff_toDB ρ hsrc wx.toSrc).mp h1
        rw [← wx.toDB_eq, ← heq]
        simp [OpenTheory.SourceTerm.toDB, boundIndex_cons_same,
          boundIndex_cons_ne (sourceVar_ne_of_str_ne nmTSmall_ne_nmX _ _)]
      refine ⟨?_, ?_⟩
      · rw [hdb]; exact .app .const (.abs (.app (.app .const (.abs (.app .bound .bound))) .bound))
      · let formula : HOL.ClosedFormula OpenTheory.Symbol :=
          .app (.const (.constant (ρ.constSym nmAll) (predTy fab) hpredFab))
            (.lam (.app (.app (equalityLambda (.arr otTyA.toHOL otTyB.toHOL)) (.lam (.app (.var (.vs .vz)) (.var .vz)))) (.var .vz)))
        refine ⟨formula, ?_, ?_⟩
        · rw [hdb]
          exact .app (tr_const_of_ne_eq ρ nmAll_ne_eq _ hpredFab)
            (.abs hfab_hol (tr_eq_comb ρ fab hfab_hol (.abs rfl (.app (.bound (.vs .vz)) (.bound .vz))) (.bound .vz)))
        · intro M hFull hBg _ _
          have hAllFab : ∀ P : (HOL.Ty.denote M.Carrier otTyA.toHOL → HOL.Ty.denote M.Carrier otTyB.toHOL) → ULift.{1, 0} Prop,
              (M.constDen (.constant (ρ.constSym nmAll) (predTy fab) hpredFab) P).down ↔ ∀ t, (P t).down := by
            have h1 := hcert.all_ok hAllMem M hFull hBg fab
            have h2 := StandardHistory.constDen_typed_heq (M := M) (ρ.constSym nmAll) rfl (predTy_toHOL fab) hpredFab
            exact pred1_lift_from_heq (congrArg (HOL.Ty.denote M.Carrier) hfab_hol) h2
              (fun X P => ∀ x : X, (P x).down) h1
          change (M.constDen (.constant (ρ.constSym nmAll) (predTy fab) hpredFab)
            (fun t => .up (M.Eqv (.arr otTyA.toHOL otTyB.toHOL) (fun x => t x) t))).down
          apply (hAllFab _).mpr
          intro t
          exact (HOL.HenkinModel.eqv_iff_eq_of_fullDomains M hFull (a := .arr otTyA.toHOL otTyB.toHOL) (fun x => t x) t).mpr rfl
    | lt | gt =>
      rw [h1] at hStdAx'
      dsimp only [stdAxiomAux] at hStdAx'
      -- Branch 2: SELECT_AX
      cases h2 : namedOrder [] selH x with
      | none =>
        have hvb_sel : ValidBinders selH := by simp [selH, ValidBinders]
        obtain ⟨o, ho⟩ := namedOrder_total_of_validBinders hvb_sel wx.validBinders
        rw [h2] at ho; cases ho
      | some o2 =>
        cases o2 with
        | eq =>
          rw [h2] at hStdAx'
          dsimp only at hStdAx'
          have hAxStd := (termStd_eq_of_namedOrder_eq (fun _ h => False.elim (List.not_mem_nil h)) h2).trans hStdAx'
          have hAllMem : ssMem nmAll std.cons = .yes :=
            (termStd_const_yes (termStd_comb_yes hAxStd).1).1
          have hInner := (termStd_abs_yes (termStd_comb_yes (termStd_abs_yes (termStd_comb_yes hAxStd).2).2).2).2
          have hImpMem : ssMem nmImp std.cons = .yes :=
            (termStd_const_yes (termStd_comb_yes (termStd_comb_yes hInner).1).1).1
          have hAtMem : ssMem nmAt std.cons = .yes :=
            (termStd_const_yes (termStd_comb_yes (termStd_comb_yes (termStd_comb_yes hInner).2).2).1).1
          let ab := OpenTheory.Ty.function otTyA .bool
          have hab_hol : ab.toHOL = .arr otTyA.toHOL .prop := by
            simp [ab, OpenTheory.Ty.toHOL_function, OpenTheory.Ty.toHOL_bool]
          have hpredAb : (predTy ab).toHOL = .arr (.arr (.arr otTyA.toHOL .prop) .prop) .prop := by
            rw [predTy_toHOL, hab_hol]
          have hdb : wx.canon.term =
              .app (.const (ρ.constSym nmAll) (predTy ab))
                (.abs ab
                  (.app (.const (ρ.constSym nmAll) (predTy otTyA))
                    (.abs otTyA
                      (.app (.app (.const (ρ.constSym nmImp) (.function .bool (.function .bool .bool)))
                        (.app (.bound 1) (.bound 0)))
                        (.app (.bound 1)
                          (.app (.const (ρ.constSym nmAt) (selectionType otTyA)) (.bound 1))))))) := by
            have hsrc : toOTSource? ρ selH = some
                (.app (.const (ρ.constSym nmAll) (predTy ab))
                  (.abs (toOTVarName nmBigP) ab
                    (.app (.const (ρ.constSym nmAll) (predTy otTyA))
                      (.abs (toOTVarName nmX) otTyA
                        (.app (.app (.const (ρ.constSym nmImp) (.function .bool (.function .bool .bool)))
                          (.app (.var (toOTVarName nmBigP) ab) (.var (toOTVarName nmX) otTyA)))
                          (.app (.var (toOTVarName nmBigP) ab)
                            (.app (.const (ρ.constSym nmAt) (selectionType otTyA))
                              (.var (toOTVarName nmBigP) ab)))))))) := by
              simp [selH, hab, toOTSource?, toOTTy_boolTy, toOTTy_mkFunTy, predTy, ab, selectionType, aty, otTyA, otVarA, toOTTy]
            have heq := (alphaorder_eq_iff_toDB ρ hsrc wx.toSrc).mp h2
            rw [← wx.toDB_eq, ← heq]
            simp [OpenTheory.SourceTerm.toDB, boundIndex_cons_same,
              boundIndex_cons_ne (sourceVar_ne_of_str_ne nmBigP_ne_nmX _ _)]
          refine ⟨?_, ?_⟩
          · rw [hdb]; exact .app .const (.abs (.app .const (.abs (.app (.app .const (.app .bound .bound))
              (.app .bound (.app .const .bound))))))
          · let formula : HOL.ClosedFormula OpenTheory.Symbol :=
              .app (.const (.constant (ρ.constSym nmAll) (predTy ab) hpredAb))
                (.lam (.app (.const (.constant (ρ.constSym nmAll) (predTy otTyA) (predTy_toHOL otTyA)))
                  (.lam (.app (.app (.const (.constant (ρ.constSym nmImp) (.function .bool (.function .bool .bool)) boolBinOp_toHOL))
                    (.app (.var (.vs .vz)) (.var .vz)))
                    (.app (.var (.vs .vz))
                      (.app (.const (.constant (ρ.constSym nmAt) (selectionType otTyA) (selectionType_toHOL otTyA)))
                        (.var (.vs .vz))))))))
            refine ⟨formula, ?_, ?_⟩
            · rw [hdb]
              exact .app (tr_const_of_ne_eq ρ nmAll_ne_eq _ hpredAb)
                (.abs hab_hol (.app (tr_const_of_ne_eq ρ nmAll_ne_eq _ (predTy_toHOL otTyA))
                  (.abs rfl (.app (.app (tr_const_of_ne_eq ρ nmImp_ne_eq _ boolBinOp_toHOL)
                    (.app (.bound (.vs .vz)) (.bound .vz)))
                    (.app (.bound (.vs .vz))
                      (.app (tr_const_of_ne_eq ρ nmAt_ne_nmEq _ (selectionType_toHOL otTyA))
                        (.bound (.vs .vz))))))))
            · intro M hFull hBg hSel _
              have hAllAb : ∀ Q : (HOL.Ty.denote M.Carrier otTyA.toHOL → ULift.{1, 0} Prop) → ULift.{1, 0} Prop,
                  (M.constDen (.constant (ρ.constSym nmAll) (predTy ab) hpredAb) Q).down ↔ ∀ P, (Q P).down := by
                have h1 := hcert.all_ok hAllMem M hFull hBg ab
                have h2 := StandardHistory.constDen_typed_heq (M := M) (ρ.constSym nmAll) rfl (predTy_toHOL ab) hpredAb
                exact pred1_lift_from_heq (congrArg (HOL.Ty.denote M.Carrier) hab_hol) h2
                  (fun X Q => ∀ P : X, (Q P).down) h1
              change (M.constDen (.constant (ρ.constSym nmAll) (predTy ab) hpredAb) (fun P =>
                M.constDen (.constant (ρ.constSym nmAll) (predTy otTyA) (predTy_toHOL otTyA)) (fun x =>
                  M.constDen (.constant (ρ.constSym nmImp) _ boolBinOp_toHOL) (P x)
                    (P (M.constDen (.constant (ρ.constSym nmAt) (selectionType otTyA) (selectionType_toHOL otTyA)) P))))).down
              apply (hAllAb _).mpr
              intro P
              apply (hcert.all_ok hAllMem M hFull hBg otTyA _).mpr
              intro x
              apply (hcert.imp_ok hImpMem M hFull hBg _ _).mpr
              rw [hcert.at_ok hAtMem]
              intro hPx
              exact hSel otTyA P (hFull _ _) x (hFull _ _) hPx
        | lt | gt =>
          rw [h2] at hStdAx'
          dsimp only [stdAxiomAux] at hStdAx'
          -- Branch 3: INFINITY_AX
          cases h3 : namedOrder [] infH x with
          | none => rw [h3] at hStdAx'; cases hStdAx'
          | some o3 =>
            cases o3 with
            | lt | gt => rw [h3] at hStdAx'; cases hStdAx'
            | eq =>
              rw [h3] at hStdAx'
              dsimp only at hStdAx'
              have hAxStd := (termStd_eq_of_namedOrder_eq (fun _ h => False.elim (List.not_mem_nil h)) h3).trans hStdAx'
              have hExC := termStd_const_yes (termStd_comb_yes hAxStd).1
              have hExMem : ssMem nmEx std.cons = .yes := hExC.1
              have hIndMem : ssMem nmInd std.tys = .yes := by
                have ht1 := (typesStd_tycons_yes (typeStd_tyapp_yes hExC.2).2).1
                have ht2 := (typesStd_tycons_yes (typeStd_tyapp_yes ht1).2).1
                have ht3 := (typesStd_tycons_yes (typeStd_tyapp_yes ht2).2).1
                exact (typeStd_tyapp_yes ht3).1
              have hBody := (termStd_abs_yes (termStd_comb_yes hAxStd).2).2
              have hAndMem : ssMem nmAnd std.cons = .yes :=
                (termStd_const_yes (termStd_comb_yes (termStd_comb_yes hBody).1).1).1
              have hOneOneMem : ssMem nmOneOne std.cons = .yes :=
                (termStd_const_yes (termStd_comb_yes (termStd_comb_yes (termStd_comb_yes hBody).1).2).1).1
              have hNegMem : ssMem nmNeg std.cons = .yes :=
                (termStd_const_yes (termStd_comb_yes (termStd_comb_yes hBody).2).1).1
              have hOntoMem : ssMem nmOnto std.cons = .yes :=
                (termStd_const_yes (termStd_comb_yes (termStd_comb_yes (termStd_comb_yes hBody).2).2).1).1
              obtain ⟨hHasInd, hRhoInd⟩ := hcert.ind_ok hIndMem
              let otInd : OpenTheory.Ty := .op indOp []
              let ii : OpenTheory.Ty := .function otInd otInd
              have hIndTy : toOTTy ρ (.Tyapp nmInd .tynil) = otInd := by
                simp [toOTTy, toOTTyList, hRhoInd, otInd]
              have hii_hol : ii.toHOL = .arr otInd.toHOL otInd.toHOL := by
                simp [ii, OpenTheory.Ty.toHOL_function]
              have hpredII : (predTy ii).toHOL = .arr (.arr (.arr otInd.toHOL otInd.toHOL) .prop) .prop := by
                rw [predTy_toHOL, hii_hol]
              have hdb : wx.canon.term =
                  .app (.const (ρ.constSym nmEx) (predTy ii))
                    (.abs ii
                      (.app (.app (.const (ρ.constSym nmAnd) (.function .bool (.function .bool .bool)))
                        (.app (.const (ρ.constSym nmOneOne) (funPredTy otInd otInd)) (.bound 0)))
                        (.app (.const (ρ.constSym nmNeg) (.function .bool .bool))
                          (.app (.const (ρ.constSym nmOnto) (funPredTy otInd otInd)) (.bound 0))))) := by
                have hsrc : toOTSource? ρ infH = some
                    (.app (.const (ρ.constSym nmEx) (predTy ii))
                      (.abs (toOTVarName nmFSmall) ii
                        (.app (.app (.const (ρ.constSym nmAnd) (.function .bool (.function .bool .bool)))
                          (.app (.const (ρ.constSym nmOneOne) (funPredTy otInd otInd))
                            (.var (toOTVarName nmFSmall) ii)))
                          (.app (.const (ρ.constSym nmNeg) (.function .bool .bool))
                            (.app (.const (ρ.constSym nmOnto) (funPredTy otInd otInd))
                              (.var (toOTVarName nmFSmall) ii)))))) := by
                  simp [infH, hiib, hiiH, hind, toOTSource?, toOTTy_boolTy, toOTTy_mkFunTy, hIndTy, predTy, funPredTy, ii, otInd]
                have heq := (alphaorder_eq_iff_toDB ρ hsrc wx.toSrc).mp h3
                rw [← wx.toDB_eq, ← heq]
                simp [OpenTheory.SourceTerm.toDB, boundIndex_cons_same]
              refine ⟨?_, ?_⟩
              · rw [hdb]; exact .app .const (.abs (.app (.app .const (.app .const .bound))
                  (.app .const (.app .const .bound))))
              · let formula : HOL.ClosedFormula OpenTheory.Symbol :=
                  .app (.const (.constant (ρ.constSym nmEx) (predTy ii) hpredII))
                    (.lam (.app (.app (.const (.constant (ρ.constSym nmAnd) (.function .bool (.function .bool .bool)) boolBinOp_toHOL))
                      (.app (.const (.constant (ρ.constSym nmOneOne) (funPredTy otInd otInd) (funPredTy_toHOL otInd otInd))) (.var .vz)))
                      (.app (.const (.constant (ρ.constSym nmNeg) (.function .bool .bool) boolToBool_toHOL))
                        (.app (.const (.constant (ρ.constSym nmOnto) (funPredTy otInd otInd) (funPredTy_toHOL otInd otInd))) (.var .vz)))))
                refine ⟨formula, ?_, ?_⟩
                · rw [hdb]
                  exact .app (tr_const_of_ne_eq ρ nmEx_ne_eq _ hpredII)
                    (.abs hii_hol (.app (.app (tr_const_of_ne_eq ρ nmAnd_ne_eq _ boolBinOp_toHOL)
                      (.app (tr_const_of_ne_eq ρ nmOneOne_ne_eq _ (funPredTy_toHOL otInd otInd)) (.bound .vz)))
                      (.app (tr_const_of_ne_eq ρ nmNeg_ne_eq _ boolToBool_toHOL)
                        (.app (tr_const_of_ne_eq ρ nmOnto_ne_eq _ (funPredTy_toHOL otInd otInd)) (.bound .vz)))))
                · intro M hFull hBg _ hInf
                  have hExII : ∀ Q : (HOL.Ty.denote M.Carrier otInd.toHOL → HOL.Ty.denote M.Carrier otInd.toHOL) → ULift.{1, 0} Prop,
                      (M.constDen (.constant (ρ.constSym nmEx) (predTy ii) hpredII) Q).down ↔ ∃ f, (Q f).down := by
                    have h1 := hcert.ex_ok hExMem M hFull hBg ii
                    have h2 := StandardHistory.constDen_typed_heq (M := M) (ρ.constSym nmEx) rfl (predTy_toHOL ii) hpredII
                    exact pred1_lift_from_heq (congrArg (HOL.Ty.denote M.Carrier) hii_hol) h2
                      (fun X Q => ∃ f : X, (Q f).down) h1
                  change (M.constDen (.constant (ρ.constSym nmEx) (predTy ii) hpredII) (fun f =>
                    M.constDen (.constant (ρ.constSym nmAnd) _ boolBinOp_toHOL)
                      (M.constDen (.constant (ρ.constSym nmOneOne) (funPredTy otInd otInd) (funPredTy_toHOL otInd otInd)) f)
                      (M.constDen (.constant (ρ.constSym nmNeg) _ boolToBool_toHOL)
                        (M.constDen (.constant (ρ.constSym nmOnto) (funPredTy otInd otInd) (funPredTy_toHOL otInd otInd)) f)))).down
                  apply (hExII _).mpr
                  obtain ⟨w⟩ := hInf hHasInd
                  have hIndHol : HOL.Ty.denote.{0, 1} M.Carrier otInd.toHOL = M.Carrier indBase := by
                    simp [otInd, indOp_toHOL, HOL.Ty.denote]
                  have hcast : ∀ (X Y : Type 1) (hXY : X = Y) (g : Y → Y),
                      Function.Injective g → (∃ y, ∀ x, g x ≠ y) →
                      ∃ f : X → X, Function.Injective f ∧ ¬ Function.Surjective f := by
                    rintro X _ rfl g hinj ⟨y, hy⟩
                    exact ⟨g, hinj, fun hsurj => let ⟨x, hx⟩ := hsurj y; hy x hx⟩
                  obtain ⟨f, hinj, hnsurj⟩ := hcast (HOL.Ty.denote.{0, 1} M.Carrier otInd.toHOL) (M.Carrier indBase)
                    hIndHol w.successor w.successor_injective ⟨w.omitted, w.omitted_not_image⟩
                  refine ⟨f, ?_⟩
                  apply (hcert.and_ok hAndMem M hFull hBg _ _).mpr
                  refine ⟨(hcert.oneOne_ok hOneOneMem M hFull hBg otInd otInd f).mpr hinj, ?_⟩
                  apply (hcert.neg_ok hNegMem M hFull hBg _).mpr
                  intro hsurj
                  exact hnsurj ((hcert.onto_ok hOntoMem M hFull hBg otInd otInd f).mp hsurj)

/-! ## Section 4: Unrestricted Standard-Policy Replay Invariant and Step Preservation -/

private theorem stdReplayInv_getType {ρ : SymEnv} {P : AxiomPolicy} {rp : Replay}
    (h : SealedReplayInv ρ P rp) {y : BNat} {ty : HTy} (hg : getType? rp.tables y = some ty) :
    FormedTyInThy rp.kern.thy ty := by
  unfold getType? at hg
  cases hc : tableGet rp.tables.types y with
  | none | failed | dropped => simp [hc] at hg
  | ok o =>
    cases o with
    | type ty' => simp [hc] at hg; subst hg; exact h.types_ok y ty' hc
    | _ => simp [hc] at hg

private theorem stdReplayInv_getTerm {ρ : SymEnv} {P : AxiomPolicy} {rp : Replay}
    (h : SealedReplayInv ρ P rp) {t : BNat} {tm : HTerm} (hg : getTerm? rp.tables t = some tm) :
    Nonempty (WTerm ρ tm) ∧ FormedTermInThy rp.kern.thy tm := by
  unfold getTerm? at hg
  cases hc : tableGet rp.tables.terms t with
  | none | failed | dropped => simp [hc] at hg
  | ok o =>
    cases o with
    | term tm' => simp [hc] at hg; subst hg; exact h.terms_ok t tm' hc
    | _ => simp [hc] at hg

private theorem stdReplayInv_getThm {ρ : SymEnv} {P : AxiomPolicy} {rp : Replay}
    (h : SealedReplayInv ρ P rp) {idx : BNat} {th : HThm} {d : Ids}
    (hg : getThm? rp.tables idx = some (th, d)) :
    WThm ρ rp.kern.thy th ∧ DerivesThm P ρ th := by
  unfold getThm? at hg
  cases hc : tableGet rp.tables.thms idx with
  | none | failed | dropped => simp [hc] at hg
  | ok o =>
    cases o with
    | thm th' d' => simp [hc] at hg; obtain ⟨rfl, rfl⟩ := hg; exact h.thms_ok idx th' d' hc
    | _ => simp [hc] at hg

private theorem stdReplayInv_putThm {ρ : SymEnv} {P : AxiomPolicy} {rp : Replay}
    (h : SealedReplayInv ρ P rp) {th : HThm} {d : Ids}
    (hw : WThm ρ rp.kern.thy th) (hd : DerivesThm P ρ th) :
    SealedReplayInv ρ P (putThm rp th d) where
  thy_wf := h.thy_wf
  types_ok := h.types_ok
  terms_ok := h.terms_ok
  thms_ok := by
    intro i t d' ht
    simp only [putThm, tableGet_tablePut] at ht
    split at ht
    · cases ht; exact ⟨hw, hd⟩
    · exact h.thms_ok i t d' ht
  emitted_ok := h.emitted_ok

private theorem stdReplayInv_of_agree {ρ ρ' : SymEnv} {P P' : AxiomPolicy} {rp : Replay}
    {thy2 : Thy} {st2 : Std}
    (hinv : SealedReplayInv ρ P rp)
    (hext : ThyExtends rp.kern.thy thy2) (hw2 : ThyWellFormed thy2)
    (hag : SymEnvAgreeOnThy rp.kern.thy ρ ρ')
    (hsub : ∀ s, P s → P' s) :
    SealedReplayInv ρ' P' ⟨⟨thy2, rp.kern.pol, st2⟩, rp.tables, rp.book⟩ where
  thy_wf := hw2
  types_ok := fun i ty ht => (hinv.types_ok i ty ht).mono hext
  terms_ok := fun i tm ht =>
    let ⟨⟨wt⟩, hf⟩ := hinv.terms_ok i tm ht
    ⟨⟨wtermOfAgree hag hf wt⟩, hf.mono hext⟩
  thms_ok := fun i th d ht =>
    let ⟨hw, hd⟩ := hinv.thms_ok i th d ht
    ⟨(hw.of_agree hag).mono hext, (hd.of_agree hag hw.asl_formed hw.concl_formed).mono hsub⟩
  emitted_ok := fun th hm =>
    let ⟨hw, hd⟩ := hinv.emitted_ok th hm
    ⟨(hw.of_agree hag).mono hext, (hd.of_agree hag hw.asl_formed hw.concl_formed).mono hsub⟩

private theorem stdReplayInv_commitOk {ρ : SymEnv} {P : AxiomPolicy} {rp : Replay}
    (h : SealedReplayInv ρ P rp) : SealedReplayInv ρ P (commitOk rp) :=
  ⟨h.thy_wf, h.types_ok, h.terms_ok, h.thms_ok, h.emitted_ok⟩

private theorem stdReplayInv_commitFailed {ρ : SymEnv} {P : AxiomPolicy} {rp : Replay}
    (h : SealedReplayInv ρ P rp) (o : Out) (lr2 : Flag) :
    SealedReplayInv ρ P (commitFailed rp o lr2) := by
  cases o with
  | none => exact ⟨h.thy_wf, h.types_ok, h.terms_ok, h.thms_ok, h.emitted_ok⟩
  | type =>
    refine ⟨h.thy_wf, ?_, h.terms_ok, h.thms_ok, h.emitted_ok⟩
    intro i ty ht
    simp only [commitFailed, putFailed, tableGet_tablePut] at ht
    split at ht
    · cases ht
    · exact h.types_ok i ty ht
  | term =>
    refine ⟨h.thy_wf, h.types_ok, ?_, h.thms_ok, h.emitted_ok⟩
    intro i tm ht
    simp only [commitFailed, putFailed, tableGet_tablePut] at ht
    split at ht
    · cases ht
    · exact h.terms_ok i tm ht
  | thm =>
    refine ⟨h.thy_wf, h.types_ok, h.terms_ok, ?_, h.emitted_ok⟩
    intro i th d ht
    simp only [commitFailed, putFailed, tableGet_tablePut] at ht
    split at ht
    · cases ht
    · exact h.thms_ok i th d ht
  | thm2 =>
    refine ⟨h.thy_wf, h.types_ok, h.terms_ok, ?_, h.emitted_ok⟩
    intro i th d ht
    simp only [commitFailed, putFailed, tableGet_tablePut] at ht
    split at ht
    · cases ht
    · split at ht
      · cases ht
      · exact h.thms_ok i th d ht

/-- Unrestricted chronological invariant for every standard-policy HOLR v1 replay state
(arbitrary interleaving of `NEW_TYPE`, `NEW_CONSTANT`, `NEW_DEFINITION`, `NEW_TYPEDEF`,
`NEW_AXIOM`, `POLICY` tightening, and kernel inference). -/
structure StandardHistoryInv (rp : Replay) : Prop where
  pol_ok : rp.kern.pol = .standard ∨ rp.kern.pol = .sealed
  state_exists : ∃ (final : TheoryContext)
      (ρ : SymEnv)
      (records : List OpenTheory.Theorem)
      (schemas : List (HOL.ClosedFormula OpenTheory.Symbol))
      (hasInd : Bool),
      Nonempty (StandardHistory ContextControls.coreContext final records schemas hasInd) ∧
      ThyCtxAlignedStd rp.kern.thy final ρ ∧
      StdSubsetThy rp.kern.thy rp.kern.std ∧
      StdCertified ρ rp.kern.std schemas hasInd ∧
      SealedReplayInv ρ (fun s => ∃ rec ∈ records, rec.sequent = s) rp

private theorem standard_execRel_ok_same_thy {ρ : SymEnv} {P : AxiomPolicy} {rp rp2 : Replay} {r : Record}
    (hinv : SealedReplayInv ρ P rp) (hpol : rp.kern.pol = .standard ∨ rp.kern.pol = .sealed)
    (hnot_thy : ¬ (∃ n k, r = .newType n k) ∧ ¬ (∃ n y, r = .newConstant n y) ∧
      ¬ (∃ t, r = .newDefinition t) ∧ ¬ (∃ a b c h, r = .newTypedef a b c h) ∧
      ¬ (∃ t, r = .newAxiom t))
    (hex : ExecRel rp r (.ok rp2)) :
    rp2.kern.thy = rp.kern.thy ∧ rp2.kern.std = rp.kern.std ∧
      (rp2.kern.pol = .standard ∨ rp2.kern.pol = .sealed) ∧ SealedReplayInv ρ P rp2 := by
  generalize hx_eq : Exec.ok rp2 = x at hex
  have getTy : ∀ {y ty}, getType? rp.tables y = some ty → FormedTyInThy rp.kern.thy ty :=
    fun hg => stdReplayInv_getType hinv hg
  have getTys : ∀ {ns args}, getTypes? rp.tables ns = some args → FormedTysInThy rp.kern.thy args := by
    intro ns; induction ns with
    | nil => intro args h; cases h; trivial
    | cons n rest ih =>
      intro args h; simp only [getTypes?, bind, Option.bind] at h
      cases h1 : getType? rp.tables n with
      | none => simp [h1] at h
      | some ty =>
        rw [h1] at h
        cases h2 : getTypes? rp.tables rest with
        | none => simp [h2] at h
        | some rs => simp only [h2, pure, Option.some.injEq] at h; subst h; exact ⟨getTy h1, ih h2⟩
  have getTm : ∀ {t tm}, getTerm? rp.tables t = some tm → Nonempty (WTerm ρ tm) ∧ FormedTermInThy rp.kern.thy tm :=
    fun hg => stdReplayInv_getTerm hinv hg
  have getTh : ∀ {i th d}, getThm? rp.tables i = some (th, d) → WThm ρ rp.kern.thy th ∧ DerivesThm P ρ th :=
    fun hg => stdReplayInv_getThm hinv hg
  have getTyPs : ∀ {ps theta}, getTyPairs? rp.tables ps = some theta → FormedTyPairsInThy rp.kern.thy theta := by
    intro ps; induction ps with
    | nil => intro _ h; cases h; trivial
    | cons a b rest ih =>
      intro _ h; simp only [getTyPairs?, bind, Option.bind] at h
      cases h1 : getType? rp.tables a with
      | none => simp [h1] at h
      | some ta =>
        rw [h1] at h
        cases h2 : getType? rp.tables b with
        | none => simp [h2] at h
        | some tb =>
          rw [h2] at h
          cases h3 : getTyPairs? rp.tables rest with
          | none => simp [h3] at h
          | some rs => simp only [h3, pure, Option.some.injEq] at h; subst h; exact ⟨getTy h1, ih h3⟩
  have getTmPs : ∀ {ps theta}, getTmPairs? rp.tables ps = some theta → WTmPairs ρ theta ∧ FormedTmPairsInThy rp.kern.thy theta := by
    intro ps; induction ps with
    | nil => intro _ h; cases h; exact ⟨trivial, trivial⟩
    | cons a b rest ih =>
      intro _ h; simp only [getTmPairs?, bind, Option.bind] at h
      cases h1 : getTerm? rp.tables a with
      | none => simp [h1] at h
      | some ta =>
        rw [h1] at h
        cases h2 : getTerm? rp.tables b with
        | none => simp [h2] at h
        | some tb =>
          rw [h2] at h
          cases h3 : getTmPairs? rp.tables rest with
          | none => simp [h3] at h
          | some rs =>
            simp only [h3, pure, Option.some.injEq] at h; subst h
            have hta := getTm h1; have htb := getTm h2; have hrs := ih h3
            exact ⟨⟨hta.1, htb.1, hrs.1⟩, ⟨hta.2, hrs.2⟩⟩
  have putTy : ∀ {ty}, FormedTyInThy rp.kern.thy ty → SealedReplayInv ρ P (putType rp ty) := fun hty =>
    ⟨hinv.thy_wf, fun i t ht => by
      simp only [putType, tableGet_tablePut] at ht
      split at ht
      · cases ht; exact hty
      · exact hinv.types_ok i t ht,
     hinv.terms_ok, hinv.thms_ok, hinv.emitted_ok⟩
  have putTm : ∀ {tm}, WTerm ρ tm → FormedTermInThy rp.kern.thy tm → SealedReplayInv ρ P (putTerm rp tm) := fun wt hf =>
    ⟨hinv.thy_wf, hinv.types_ok,
     fun i t ht => by
      simp only [putTerm, tableGet_tablePut] at ht
      split at ht
      · cases ht; exact ⟨⟨wt⟩, hf⟩
      · exact hinv.terms_ok i t ht,
     hinv.thms_ok, hinv.emitted_ok⟩
  cases hex with
  | name => cases hx_eq; exact ⟨rfl, rfl, hpol, ⟨hinv.thy_wf, hinv.types_ok, hinv.terms_ok, hinv.thms_ok, hinv.emitted_ok⟩⟩
  | tyvar _ => cases hx_eq; exact ⟨rfl, rfl, hpol, putTy trivial⟩
  | @tyapp _ _ s args _ hargs =>
    cases hmk : mkType rp.kern.thy s args with
    | fail _ => simp [execTy, hmk] at hx_eq
    | ok ty =>
      simp only [execTy, hmk, Exec.ok.injEq] at hx_eq; subst hx_eq
      exact ⟨rfl, rfl, hpol, putTy (mkType_formed (getTys hargs) hmk)⟩
  | @var _ _ s ty _ hty => cases hx_eq; exact ⟨rfl, rfl, hpol, putTm (WTerm.mkVar ρ s ty) (getTy hty)⟩
  | @const _ _ s ty _ hty =>
    cases hmk : mkConstAt rp.kern.thy s ty with
    | fail _ => simp [execTm, hmk] at hx_eq
    | ok tm =>
      simp only [execTm, hmk, Exec.ok.injEq] at hx_eq; subst hx_eq
      have hcf := mkConstAt_formed (getTy hty) hmk
      unfold mkConstAt at hmk
      cases hg : getConstType rp.kern.thy.ccs s with
      | none => simp [hg] at hmk
      | some g =>
        simp only [hg] at hmk
        cases hm : tyMatch g ty .nil with
        | fail => simp [hm] at hmk
        | ok _ => simp only [hm, TR.ok.injEq] at hmk; subst hmk; exact ⟨rfl, rfl, hpol, putTm (WTerm.mkConst ρ s ty) hcf⟩
  | @comb _ _ f x tr hf hx hmk =>
    cases tr with
    | fail _ => simp [execTm] at hx_eq
    | ok tm =>
      simp only [execTm, Exec.ok.injEq] at hx_eq; subst hx_eq
      obtain ⟨⟨wf⟩, hff⟩ := getTm hf; obtain ⟨⟨wx⟩, hxf⟩ := getTm hx
      unfold mkComb? at hmk; simp only [wf.typeOf_eq] at hmk
      cases hdf : destFunTy wf.htype with
      | notFun => simp [hdf] at hmk
      | funParts d rr =>
        simp only [hdf, wx.typeOf_eq] at hmk
        cases hdom : tyEq d wx.htype with
        | no => simp [hdom] at hmk
        | yes =>
          simp only [hdom, Option.some.injEq, TR.ok.injEq] at hmk; subst hmk
          exact ⟨rfl, rfl, hpol, putTm (WTerm.mkComb wf wx hdf hdom) ⟨hff, hxf⟩⟩
  | @abs _ _ v x hv hx =>
    cases v with
    | Const _ _ | Comb _ _ | Abs _ _ => simp [mkAbs, execTm] at hx_eq
    | Var n ty =>
      simp only [mkAbs, execTm, Exec.ok.injEq] at hx_eq; subst hx_eq
      obtain ⟨_, hvf⟩ := getTm hv; obtain ⟨⟨wx⟩, hxf⟩ := getTm hx
      exact ⟨rfl, rfl, hpol, putTm (WTerm.mkAbs n ty wx) ⟨hvf, hxf⟩⟩
  | @refl _ x th hx hr =>
    cases hx_eq; obtain ⟨⟨wx⟩, hxf⟩ := getTm hx
    obtain ⟨hwth, hdth⟩ := reflRule_sound (P := P) hinv.thy_wf hr wx hxf
    exact ⟨rfl, rfl, hpol, stdReplayInv_putThm hinv hwth hdth⟩
  | @trans _ _ t1 t2 d1 d2 kr h1 h2 hr =>
    cases kr with
    | fail _ => simp [execKr] at hx_eq
    | ok th =>
      simp only [execKr, Exec.ok.injEq] at hx_eq; subst hx_eq
      obtain ⟨hw1, hd1⟩ := getTh h1; obtain ⟨hw2, hd2⟩ := getTh h2
      obtain ⟨hwth, hdth⟩ := transRule_sound hinv.thy_wf hr hw1 hw2 hd1 hd2
      exact ⟨rfl, rfl, hpol, stdReplayInv_putThm hinv hwth hdth⟩
  | @mkComb _ _ t1 t2 d1 d2 kr h1 h2 hr =>
    cases kr with
    | fail _ => simp [execKr] at hx_eq
    | ok th =>
      simp only [execKr, Exec.ok.injEq] at hx_eq; subst hx_eq
      obtain ⟨hw1, hd1⟩ := getTh h1; obtain ⟨hw2, hd2⟩ := getTh h2
      obtain ⟨hwth, hdth⟩ := mkCombRule_sound hinv.thy_wf hr hw1 hw2 hd1 hd2
      exact ⟨rfl, rfl, hpol, stdReplayInv_putThm hinv hwth hdth⟩
  | @eqMp _ _ t1 t2 d1 d2 kr h1 h2 hr =>
    cases kr with
    | fail _ => simp [execKr] at hx_eq
    | ok th =>
      simp only [execKr, Exec.ok.injEq] at hx_eq; subst hx_eq
      obtain ⟨hw1, hd1⟩ := getTh h1; obtain ⟨hw2, hd2⟩ := getTh h2
      obtain ⟨hwth, hdth⟩ := eqMpRule_sound hinv.thy_wf hr hw1 hw2 hd1 hd2
      exact ⟨rfl, rfl, hpol, stdReplayInv_putThm hinv hwth hdth⟩
  | @deductAntisym _ _ t1 t2 th d1 d2 h1 h2 hr =>
    cases hx_eq
    obtain ⟨hw1, hd1⟩ := getTh h1; obtain ⟨hw2, hd2⟩ := getTh h2
    obtain ⟨hwth, hdth⟩ := deductAntisymRule_sound hinv.thy_wf hr hw1 hw2 hd1 hd2
    exact ⟨rfl, rfl, hpol, stdReplayInv_putThm hinv hwth hdth⟩
  | @absRule _ _ v th d kr hv hth hr =>
    cases kr with
    | fail _ => simp [execKr] at hx_eq
    | ok th' =>
      simp only [execKr, Exec.ok.injEq] at hx_eq; subst hx_eq
      obtain ⟨_, hvf⟩ := getTm hv; obtain ⟨hw1, hd1⟩ := getTh hth
      obtain ⟨hwth, hdth⟩ := absRule_sound hinv.thy_wf hr hvf hw1 hd1
      exact ⟨rfl, rfl, hpol, stdReplayInv_putThm hinv hwth hdth⟩
  | @beta _ x kr hx hr =>
    cases kr with
    | fail _ => simp [execKr] at hx_eq
    | ok th' =>
      simp only [execKr, Exec.ok.injEq] at hx_eq; subst hx_eq
      obtain ⟨⟨wx⟩, hxf⟩ := getTm hx
      obtain ⟨hwth, hdth⟩ := betaRule_sound (P := P) hinv.thy_wf hr wx hxf
      exact ⟨rfl, rfl, hpol, stdReplayInv_putThm hinv hwth hdth⟩
  | @assume _ x kr hx hr =>
    cases kr with
    | fail _ => simp [execKr] at hx_eq
    | ok th' =>
      simp only [execKr, Exec.ok.injEq] at hx_eq; subst hx_eq
      obtain ⟨⟨wx⟩, hxf⟩ := getTm hx
      obtain ⟨hwth, hdth⟩ := assumeRule_sound (P := P) hr wx hxf
      exact ⟨rfl, rfl, hpol, stdReplayInv_putThm hinv hwth hdth⟩
  | @instType _ _ theta th th2 d hps hth hr =>
    cases hx_eq
    obtain ⟨hw1, hd1⟩ := getTh hth
    obtain ⟨hwth, hdth⟩ := instTypeRule_sound hr (getTyPs hps) hw1 hd1
    exact ⟨rfl, rfl, hpol, stdReplayInv_putThm hinv hwth hdth⟩
  | @inst _ _ theta th d kr hps hth hr =>
    cases kr with
    | fail _ => simp [execKr] at hx_eq
    | ok th' =>
      simp only [execKr, Exec.ok.injEq] at hx_eq; subst hx_eq
      obtain ⟨hwt, hft⟩ := getTmPs hps; obtain ⟨hw1, hd1⟩ := getTh hth
      obtain ⟨hwth, hdth⟩ := instRule_sound hr hwt hft hw1 hd1
      exact ⟨rfl, rfl, hpol, stdReplayInv_putThm hinv hwth hdth⟩
  | newTypeOk _ _ => exact absurd ⟨_, _, rfl⟩ hnot_thy.1
  | newTypeFail _ _ => cases hx_eq
  | newConstantOk _ _ _ => exact absurd ⟨_, _, rfl⟩ hnot_thy.2.1
  | newConstantFail _ _ _ => cases hx_eq
  | newAxiomFail _ _ => cases hx_eq
  | newAxiomSealed _ _ _ => cases hx_eq
  | newAxiomOpen _ _ _ => exact absurd ⟨_, rfl⟩ hnot_thy.2.2.2.2
  | newAxiomStandardOk _ _ _ _ => exact absurd ⟨_, rfl⟩ hnot_thy.2.2.2.2
  | newAxiomStandardFail _ _ _ _ => cases hx_eq
  | newDefinitionOk _ _ => exact absurd ⟨_, rfl⟩ hnot_thy.2.2.1
  | newDefinitionFail _ _ => cases hx_eq
  | newTypedefOk _ _ _ _ _ => exact absurd ⟨_, _, _, _, rfl⟩ hnot_thy.2.2.2.1
  | newTypedefFail _ _ _ _ _ => cases hx_eq
  | newTypedefPartial _ _ _ _ _ => cases hx_eq
  | policyBad _ => cases hx_eq
  | @policyTighten _ p _ _ hgt =>
    cases hx_eq
    have hp_sealed : p = .sealed := by
      rcases hpol with hp | hp <;> rw [hp] at hgt <;> cases p <;> first | rfl | exact absurd hgt (by decide)
    exact ⟨rfl, rfl, Or.inr hp_sealed, ⟨hinv.thy_wf, hinv.types_ok, hinv.terms_ok, hinv.thms_ok, hinv.emitted_ok⟩⟩
  | policyKeep _ _ _ => cases hx_eq; exact ⟨rfl, rfl, hpol, hinv⟩
  | expect _ _ _ => unfold execCheck at hx_eq; split at hx_eq <;> cases hx_eq; exact ⟨rfl, rfl, hpol, hinv⟩
  | expectAlpha _ _ _ => unfold execCheck at hx_eq; split at hx_eq <;> cases hx_eq; exact ⟨rfl, rfl, hpol, hinv⟩
  | expectAxioms _ => unfold execCheck at hx_eq; split at hx_eq <;> cases hx_eq; exact ⟨rfl, rfl, hpol, hinv⟩
  | expectRefused => unfold execCheck at hx_eq; split at hx_eq <;> cases hx_eq; exact ⟨rfl, rfl, hpol, hinv⟩
  | label _ => cases hx_eq; exact ⟨rfl, rfl, hpol, ⟨hinv.thy_wf, hinv.types_ok, hinv.terms_ok, hinv.thms_ok, hinv.emitted_ok⟩⟩
  | @emit h th d hth =>
    cases hx_eq
    obtain ⟨hwth, hdth⟩ := getTh hth
    refine ⟨rfl, rfl, hpol, ⟨hinv.thy_wf, hinv.types_ok, hinv.terms_ok, hinv.thms_ok, ?_⟩⟩
    intro t hm; simp only [thmsToList, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact ⟨hwth, hdth⟩
    · exact hinv.emitted_ok t hm
  | @dropType i =>
    cases hx_eq
    refine ⟨rfl, rfl, hpol, ⟨hinv.thy_wf, ?_, hinv.terms_ok, hinv.thms_ok, hinv.emitted_ok⟩⟩
    intro j ty hj
    simp only [tableGet_tableSet] at hj
    split at hj
    · cases hj
    · exact hinv.types_ok j ty hj
  | @dropTerm i =>
    cases hx_eq
    refine ⟨rfl, rfl, hpol, ⟨hinv.thy_wf, hinv.types_ok, ?_, hinv.thms_ok, hinv.emitted_ok⟩⟩
    intro j tm hj
    simp only [tableGet_tableSet] at hj
    split at hj
    · cases hj
    · exact hinv.terms_ok j tm hj
  | @dropThm i =>
    cases hx_eq
    refine ⟨rfl, rfl, hpol, ⟨hinv.thy_wf, hinv.types_ok, hinv.terms_ok, ?_, hinv.emitted_ok⟩⟩
    intro j th d hj
    simp only [tableGet_tableSet] at hj
    split at hj
    · cases hj
    · exact hinv.thms_ok j th d hj

private theorem stdDefLookup_subset {thy : Thy} {n : Str} {ty : HTy} {body : HTerm} {std : Std}
    (hsub : StdSubsetThy thy std) (hn : getConstType thy.ccs n ≠ none) :
    StdSubsetThy thy (stdDefLookup stdDefs n ty body std) := by
  have aux : ∀ ds : List StdDef, StdSubsetThy thy (stdDefLookup ds n ty body std) := by
    intro ds
    induction ds with
    | nil => exact hsub
    | cons d rest ih =>
      unfold stdDefLookup
      cases h1 : strEq d.name n with
      | no => exact ih
      | yes =>
        dsimp only
        split
        · split
          · refine ⟨hsub.tys_sub, fun m hm => ?_⟩
            rcases (ssMem_cons_eq_yes_iff m n std.cons).mp hm with rfl | hm
            · exact hn
            · exact hsub.cons_sub m hm
          · exact hsub
        · exact hsub
  exact aux stdDefs

theorem standardHistoryInv_step_ok {rp rp2 : Replay} {r : Record}
    (hinv : StandardHistoryInv rp)
    (hex : ExecRel rp r (.ok rp2)) :
    StandardHistoryInv rp2 := by
  obtain ⟨final, ρ, records, schemas, hasInd, ⟨hist⟩, halign, hsub, hcert, hrep⟩ := hinv.state_exists
  by_cases hthy : (∃ n k, r = .newType n k) ∨ (∃ n y, r = .newConstant n y) ∨
      (∃ t, r = .newDefinition t) ∨ (∃ a b c h, r = .newTypedef a b c h) ∨ (∃ t, r = .newAxiom t)
  · rcases hthy with ⟨nId, kVal, rfl⟩ | ⟨nId, yId, rfl⟩ | ⟨tId, rfl⟩ | ⟨aId, bId, cId, hId, rfl⟩ | ⟨tId, rfl⟩
    · -- `NEW_TYPE` (arbitrarily interleaved; special-cases `ind/0`)
      cases hex with
      | @newTypeOk _ _ s thy2 _ hnt =>
        obtain ⟨hext, hw2, hnone, hget_s⟩ := newType_sound hrep.thy_wf hnt
        obtain ⟨hfresh, hop_eq⟩ := halign.typeOp_fresh s hnone
        let op : OpenTheory.TypeOp := .mk (holUserName s) .undefined
        have hnb : op ≠ OpenTheory.TypeOp.bool := fun h =>
          holUserName_ne_global s "bool" (congrArg operatorName h)
        have hnf : op ≠ OpenTheory.TypeOp.function := fun h =>
          holUserName_ne_global s "->" (congrArg operatorName h)
        let final' := final.addTypeOperator op (val kVal) hfresh
        have hinc' : final.signature.Includes final'.signature := final.addTypeOperator_includes op (val kVal) hfresh
        have halign' : ThyCtxAlignedStd thy2 final' ρ := by
          unfold newType at hnt; rw [hnone] at hnt; cases hnt
          refine ⟨halign.nameAligned, ?_, ?_, ?_, ?_, ?_⟩
          · intro m km hm
            simp only [getTypeArity] at hm
            cases heq : strEq s m with
            | yes =>
              have hsm := (RuleModulePrimitives.strEq_eq_yes_iff s m).mp heq; subst hsm
              simp only [heq, Option.some.injEq] at hm; subst hm
              rw [hop_eq]; exact final.addTypeOperator_registered op (val kVal) hfresh
            | no => simp only [heq] at hm; exact hinc'.1 _ _ (halign.typeOp_reg m km hm)
          · intro m g hg; exact hinc'.2 _ _ (halign.const_reg m g hg)
          · intro m hm
            simp only [getTypeArity] at hm
            cases heq : strEq s m with
            | yes => simp [heq] at hm
            | no =>
              simp only [heq] at hm
              have hne : s ≠ m := fun h => by
                subst h; have := (RuleModulePrimitives.strEq_eq_yes_iff s s).mpr rfl; rw [this] at heq; cases heq
              obtain ⟨hfm, hopm⟩ := halign.typeOp_fresh m hm
              refine ⟨?_, hopm⟩
              simp only [final', TheoryContext.addTypeOperator, operatorName, op, Finset.mem_insert, not_or]
              exact ⟨fun h => hne (holUserName_injective (by injection h)).symm, hfm⟩
          · intro m hm
            obtain ⟨hfm, hcm⟩ := halign.const_fresh m hm
            refine ⟨?_, hcm⟩
            simp only [final', TheoryContext.addTypeOperator, Finset.mem_insert, not_or]
            exact ⟨(by intro h; cases h), hfm⟩
          · intro hm
            have hfs := halign.sel_fresh hm
            simp only [final', TheoryContext.addTypeOperator, Finset.mem_insert, not_or]
            exact ⟨(by intro h; cases h), hfs⟩
        have hrep' := stdReplayInv_of_agree (st2 := stdAfterNewType rp.kern.std s kVal) hrep hext hw2
          ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩ (fun _ h => h)
        have hsub_base : StdSubsetThy thy2 rp.kern.std :=
          ⟨fun m hm hnone' => hsub.tys_sub m hm (by
            cases h0 : getTypeArity rp.kern.thy.tcs m with
            | none => rfl
            | some k => exact absurd (hext.1 m k h0) (by rw [hnone']; intro hc; cases hc)),
           fun m hm hnone' => hsub.cons_sub m hm (by
            cases h0 : getConstType rp.kern.thy.ccs m with
            | none => rfl
            | some g => exact absurd (hext.2 m g h0) (by rw [hnone']; intro hc; cases hc))⟩
        by_cases hind : s = nmInd ∧ kVal = .nz
        · obtain ⟨rfl, rfl⟩ := hind
          have hstd_eq : stdAfterNewType rp.kern.std nmInd .nz = ⟨.cons nmInd rp.kern.std.tys, rp.kern.std.cons⟩ := by
            have hs1 : strEq nmInd nmInd = .yes := (RuleModulePrimitives.strEq_eq_yes_iff _ _).mpr rfl
            simp [stdAfterNewType, flAnd, hs1, RuleModuleKernelSoundness.ordIsEq, cmpNat]
          have hsub' : StdSubsetThy thy2 (stdAfterNewType rp.kern.std nmInd .nz) := by
            rw [hstd_eq]
            refine ⟨fun m hm => ?_, hsub_base.cons_sub⟩
            rcases (ssMem_cons_eq_yes_iff m nmInd rp.kern.std.tys).mp hm with rfl | hm
            · rw [hget_s]; intro hc; cases hc
            · exact hsub_base.tys_sub m hm
          have hcert' : StdCertified ρ (stdAfterNewType rp.kern.std nmInd .nz) schemas true := by
            rw [hstd_eq]
            exact
              { ind_ok := fun _ => ⟨rfl, hop_eq⟩
                at_ok := hcert.at_ok
                t_ok := hcert.t_ok
                and_ok := hcert.and_ok
                imp_ok := hcert.imp_ok
                all_ok := hcert.all_ok
                ex_ok := hcert.ex_ok
                f_ok := hcert.f_ok
                neg_ok := hcert.neg_ok
                oneOne_ok := hcert.oneOne_ok
                onto_ok := hcert.onto_ok }
          have hfin_eq : final' = final.addTypeOperator indOp 0 hfresh := rfl
          exact ⟨hinv.pol_ok, final.addTypeOperator indOp 0 hfresh, ρ, records, schemas, true,
            ⟨StandardHistory.primitiveInd hist hfresh⟩, hfin_eq ▸ halign', hsub', hcert', hrep'⟩
        · have hstd_eq : stdAfterNewType rp.kern.std s kVal = rp.kern.std := by
            unfold stdAfterNewType
            cases h1 : strEq s nmInd with
            | no => simp [flAnd]
            | yes =>
              have hsn := (RuleModulePrimitives.strEq_eq_yes_iff s nmInd).mp h1
              have hk_ne : kVal ≠ .nz := fun h0 => hind ⟨hsn, h0⟩
              have hk_no : RuleModuleKernelSoundness.ordIsEq (cmpNat kVal .nz) = .no := by
                cases hcmp : cmpNat kVal .nz with
                | lt | gt => rfl
                | eq => exact absurd ((RuleModulePrimitives.cmpNat_eq_iff kVal .nz).mp hcmp) hk_ne
              simp [flAnd, hk_no]
          exact ⟨hinv.pol_ok, final', ρ, records, schemas, hasInd,
            ⟨StandardHistory.primitiveType hist op (val kVal) hnb hnf hfresh⟩,
            halign', hstd_eq.symm ▸ hsub_base, hstd_eq.symm ▸ hcert, hrep'⟩
    · -- `NEW_CONSTANT` (arbitrarily interleaved; special-cases `"@" : ('A -> bool) -> 'A`)
      cases hex with
      | @newConstantOk _ _ s ty thy2 _ hty hnc =>
        have htyf := stdReplayInv_getType hrep hty
        obtain ⟨hext, hw2, hnone, hget_s⟩ := newConstant_sound hrep.thy_wf htyf hnc
        obtain ⟨hfresh, hcs_eq⟩ := halign.const_fresh s hnone
        have htf_ot : TypeFormed final.signature (toOTTy ρ ty) := formedTy_to_TypeFormed_std halign htyf
        have hsub_base : StdSubsetThy thy2 rp.kern.std :=
          ⟨fun m hm hnone' => hsub.tys_sub m hm (by
            cases h0 : getTypeArity rp.kern.thy.tcs m with
            | none => rfl
            | some k => exact absurd (hext.1 m k h0) (by rw [hnone']; intro hc; cases hc)),
           fun m hm hnone' => hsub.cons_sub m hm (by
            cases h0 : getConstType rp.kern.thy.ccs m with
            | none => rfl
            | some g => exact absurd (hext.2 m g h0) (by rw [hnone']; intro hc; cases hc))⟩
        by_cases hsel : s = nmAt ∧ ty = stdChoiceType
        · obtain ⟨rfl, rfl⟩ := hsel
          have hfresh_sel : .constant (constantName selectionConstant) ∉ final.names := halign.sel_fresh hnone
          have hty_sel : toOTTy ρ stdChoiceType = selectionType (.var otVarA) := by
            simp [stdChoiceType, selectionType, toOTTy_mkFunTy, toOTTy_boolTy, aty, otVarA, toOTTy]
          have htf_sel : TypeFormed final.signature (selectionType (.var otVarA)) := hty_sel ▸ htf_ot
          let final' := final.addConstant selectionConstant (selectionType (.var otVarA)) htf_sel hfresh_sel
          have hinc' : final.signature.Includes final'.signature :=
            final.addConstant_includes selectionConstant (selectionType (.var otVarA)) htf_sel hfresh_sel
          let ρ' := symEnvUpdateConstSel ρ halign.nameAligned
          have hag : SymEnvAgreeOnThy rp.kern.thy ρ ρ' := by
            refine ⟨fun _ _ _ => rfl, fun m g hg => ?_⟩
            have hne : m ≠ nmAt := fun h => by subst h; rw [hnone] at hg; cases hg
            simp [ρ', symEnvUpdateConstSel, hne]
          have halign' : ThyCtxAlignedStd thy2 final' ρ' := by
            unfold newConstant at hnc; rw [hnone] at hnc; cases hnc
            refine ⟨symEnvUpdateConstSel_aligned ρ halign.nameAligned, ?_, ?_, ?_, ?_, ?_⟩
            · intro m km hm; exact hinc'.1 _ _ (halign.typeOp_reg m km hm)
            · intro m g hg
              simp only [getConstType] at hg
              cases heq : strEq nmAt m with
              | yes =>
                have hsm := (RuleModulePrimitives.strEq_eq_yes_iff nmAt m).mp heq; subst hsm
                simp only [heq, Option.some.injEq] at hg; subst hg
                have hty_sel' : toOTTy ρ' stdChoiceType = selectionType (.var otVarA) := by
                  simp [stdChoiceType, selectionType, toOTTy_mkFunTy, toOTTy_boolTy, aty, otVarA, toOTTy]
                rw [hty_sel']
                simpa [ρ', symEnvUpdateConstSel] using
                  final.addConstant_registered selectionConstant (selectionType (.var otVarA)) htf_sel hfresh_sel
              | no =>
                simp only [heq] at hg
                have hne : m ≠ nmAt := fun h => by
                  subst h; have := (RuleModulePrimitives.strEq_eq_yes_iff nmAt nmAt).mpr rfl; rw [this] at heq; cases heq
                rw [toOTTy_eq_of_agree hag (hrep.thy_wf.constsFormed m g hg)]
                simpa [ρ', symEnvUpdateConstSel, hne] using hinc'.2 _ _ (halign.const_reg m g hg)
            · intro m hm
              obtain ⟨hfm, hopm⟩ := halign.typeOp_fresh m hm
              refine ⟨?_, hopm⟩
              simp only [final', TheoryContext.addConstant, Finset.mem_insert, not_or]
              exact ⟨(by intro h; cases h), hfm⟩
            · intro m hm
              simp only [getConstType] at hm
              cases heq : strEq nmAt m with
              | yes => simp [heq] at hm
              | no =>
                simp only [heq] at hm
                have hne : m ≠ nmAt := fun h => by
                  subst h; have := (RuleModulePrimitives.strEq_eq_yes_iff nmAt nmAt).mpr rfl; rw [this] at heq; cases heq
                obtain ⟨hfm, hcm⟩ := halign.const_fresh m hm
                refine ⟨?_, by simp [ρ', symEnvUpdateConstSel, hne, hcm]⟩
                simp only [final', TheoryContext.addConstant, constantName, selectionConstant, Finset.mem_insert, not_or]
                exact ⟨fun h => holUserName_ne_global m "@" (by injection h), hfm⟩
            · intro hm
              have hhr : strEq nmAt nmAt = .yes := (RuleModulePrimitives.strEq_eq_yes_iff _ _).mpr rfl
              simp [getConstType, hhr] at hm
          have hstd_eq : stdAfterNewConstant rp.kern.std nmAt stdChoiceType =
              ⟨rp.kern.std.tys, .cons nmAt rp.kern.std.cons⟩ := by
            have h1 : strEq nmAt nmAt = .yes := (RuleModulePrimitives.strEq_eq_yes_iff _ _).mpr rfl
            have h2 : tyEq stdChoiceType stdChoiceType = .yes := (RuleModuleInterning.tyEq_eq_yes_iff _ _).mpr rfl
            simp [stdAfterNewConstant, flAnd, h1, h2]
          have hsub' : StdSubsetThy thy2 (stdAfterNewConstant rp.kern.std nmAt stdChoiceType) := by
            rw [hstd_eq]
            refine ⟨hsub_base.tys_sub, fun m hm => ?_⟩
            rcases (ssMem_cons_eq_yes_iff m nmAt rp.kern.std.cons).mp hm with rfl | hm
            · rw [hget_s]; intro hc; cases hc
            · exact hsub_base.cons_sub m hm
          have hMono : StdCertified ρ' rp.kern.std schemas hasInd :=
            stdCertified_mono hsub hcert
              (fun _ _ => rfl)
              (fun m hm => by
                have hne : m ≠ nmAt := fun h => hm (h ▸ hnone)
                simp [ρ', symEnvUpdateConstSel, hne])
              (fun _ hf => hf) id
          have hcert' : StdCertified ρ' (stdAfterNewConstant rp.kern.std nmAt stdChoiceType) schemas hasInd := by
            rw [hstd_eq]
            exact
              { ind_ok := hMono.ind_ok
                at_ok := fun _ => by simp [ρ', symEnvUpdateConstSel]
                t_ok := fun hm => hMono.t_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
                and_ok := fun hm => hMono.and_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
                imp_ok := fun hm => hMono.imp_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
                all_ok := fun hm => hMono.all_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
                ex_ok := fun hm => hMono.ex_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
                f_ok := fun hm => hMono.f_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
                neg_ok := fun hm => hMono.neg_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
                oneOne_ok := fun hm => hMono.oneOne_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide))
                onto_ok := fun hm => hMono.onto_ok ((ssMem_cons_eq_yes_iff _ _ _).mp hm |>.resolve_left (by decide)) }
          have hrep' := stdReplayInv_of_agree (st2 := stdAfterNewConstant rp.kern.std nmAt stdChoiceType)
            hrep hext hw2 hag (fun _ h => h)
          exact ⟨hinv.pol_ok, final', ρ', records, schemas, hasInd,
            ⟨StandardHistory.primitiveSelection hist otVarA htf_sel hfresh_sel⟩,
            halign', hsub', hcert', hrep'⟩
        · let c : OpenTheory.Const := .mk (holUserName s) .undefined
          have hne_sel : c ≠ selectionConstant := fun h =>
            holUserName_ne_global s "@" (congrArg constantName h)
          let final' := final.addConstant c (toOTTy ρ ty) htf_ot hfresh
          have hinc' : final.signature.Includes final'.signature := final.addConstant_includes c (toOTTy ρ ty) htf_ot hfresh
          have halign' : ThyCtxAlignedStd thy2 final' ρ := by
            unfold newConstant at hnc; rw [hnone] at hnc; cases hnc
            refine ⟨halign.nameAligned, ?_, ?_, ?_, ?_, ?_⟩
            · intro m km hm; exact hinc'.1 _ _ (halign.typeOp_reg m km hm)
            · intro m g hg
              simp only [getConstType] at hg
              cases heq : strEq s m with
              | yes =>
                have hsm := (RuleModulePrimitives.strEq_eq_yes_iff s m).mp heq; subst hsm
                simp only [heq, Option.some.injEq] at hg; subst hg
                rw [hcs_eq]; exact final.addConstant_registered c (toOTTy ρ ty) htf_ot hfresh
              | no => simp only [heq] at hg; exact hinc'.2 _ _ (halign.const_reg m g hg)
            · intro m hm
              obtain ⟨hfm, hopm⟩ := halign.typeOp_fresh m hm
              refine ⟨?_, hopm⟩
              simp only [final', TheoryContext.addConstant, Finset.mem_insert, not_or]
              exact ⟨(by intro h; cases h), hfm⟩
            · intro m hm
              simp only [getConstType] at hm
              cases heq : strEq s m with
              | yes => simp [heq] at hm
              | no =>
                simp only [heq] at hm
                have hne : s ≠ m := fun h => by
                  subst h; have := (RuleModulePrimitives.strEq_eq_yes_iff s s).mpr rfl; rw [this] at heq; cases heq
                obtain ⟨hfm, hcm⟩ := halign.const_fresh m hm
                refine ⟨?_, hcm⟩
                simp only [final', TheoryContext.addConstant, constantName, c, Finset.mem_insert, not_or]
                exact ⟨fun h => hne (holUserName_injective (by injection h)).symm, hfm⟩
            · intro hm
              simp only [getConstType] at hm
              cases heq : strEq s nmAt with
              | yes => simp [heq] at hm
              | no =>
                simp only [heq] at hm
                have hfs := halign.sel_fresh hm
                simp only [final', TheoryContext.addConstant, constantName, c, selectionConstant, Finset.mem_insert, not_or]
                exact ⟨fun h => holUserName_ne_global s "@" (by injection h with h1; exact h1.symm), hfs⟩
          have hstd_eq : stdAfterNewConstant rp.kern.std s ty = rp.kern.std := by
            unfold stdAfterNewConstant
            cases h1 : strEq s nmAt with
            | no => simp [flAnd]
            | yes =>
              have hsn := (RuleModulePrimitives.strEq_eq_yes_iff s nmAt).mp h1
              have hty_ne : ty ≠ stdChoiceType := fun h => hsel ⟨hsn, h⟩
              have h2 : tyEq ty stdChoiceType = .no := by
                cases ht : tyEq ty stdChoiceType with
                | no => rfl
                | yes => exact absurd ((RuleModuleInterning.tyEq_eq_yes_iff _ _).mp ht) hty_ne
              simp [flAnd, h2]
          have hrep' := stdReplayInv_of_agree (st2 := stdAfterNewConstant rp.kern.std s ty) hrep hext hw2
            ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩ (fun _ h => h)
          exact ⟨hinv.pol_ok, final', ρ, records, schemas, hasInd,
            ⟨StandardHistory.primitiveConstant hist c (toOTTy ρ ty) htf_ot hne_sel hfresh⟩,
            halign', hstd_eq.symm ▸ hsub_base, hstd_eq.symm ▸ hcert, hrep'⟩
    · -- `NEW_DEFINITION`
      cases hex with
      | @newDefinitionOk _ x thy2 th hx hnd =>
        obtain ⟨⟨wx⟩, hxf⟩ := stdReplayInv_getTerm hrep hx
        unfold newBasicDefinition? at hnd
        cases hsp : splitEq x with
        | noEqn => simp [hsp] at hnd
        | eqn op l r =>
          simp only [hsp] at hnd
          cases l with
          | Const _ _ | Comb _ _ | Abs _ _ => simp at hnd
          | Var n ty =>
            cases hfr : freesin .tmnil r with
            | no => simp [hfr] at hnd
            | yes =>
              simp only [hfr] at hnd
              cases hsub_tv : tySubset (typeVarsInTerm r) (tyvars ty) with
              | no => simp [hsub_tv] at hnd
              | yes =>
                simp only [hsub_tv] at hnd
                cases hnc : newConstant rp.kern.thy n ty with
                | fail _ => simp [hnc] at hnd
                | ok thy1 =>
                  simp only [hnc] at hnd
                  cases hsafe : safeMkEq? (.Const n ty) r with
                  | none => simp [hsafe] at hnd
                  | some e =>
                    simp only [hsafe, Option.some.injEq, ThyThmR.ok.injEq] at hnd
                    obtain ⟨rfl, rfl⟩ := hnd
                    obtain ⟨eqTy, rfl, rfl⟩ := splitEq_eq_eqn_iff.mp hsp
                    obtain ⟨wl, wr, hlr, _, _⟩ := wx.destEq (formedTerm_eqConst_shape hrep.thy_wf hxf.1.1)
                    have hwl_ty : wl.htype = ty := Option.some.inj wl.typeOf_eq.symm
                    have hty_r : ty = wr.htype := hwl_ty.symm.trans hlr
                    obtain ⟨hext1, hw1, hnone_n, hget1⟩ := newConstant_sound hrep.thy_wf hxf.1.2 hnc
                    obtain ⟨hfresh_n, _⟩ := halign.const_fresh n hnone_n
                    have hn_ne_eq : n ≠ nmEq := by
                      intro h; subst h; rw [hrep.thy_wf.eqDecl] at hnone_n; cases hnone_n
                    have hrf_ann : AnnotationsFormed final.signature wr.canon.term :=
                      formedTerm_to_AnnotationsFormed_std halign hxf.2 wr
                    obtain ⟨witnesses, hchk_src⟩ := checkSource_complete final.signature wr.checked hrf_ann
                    have hclosed : wr.canon.term.HasNoFreeVariables := by
                      rw [← wr.toDB_eq]; exact hasNoFreeVariables_of_freesin_nil ρ wr.toSrc hfr
                    have htv_sub : wr.canon.term.typeVariables ⊆ wr.canon.ty.typeVariables := by
                      rw [← wr.toDB_eq, wr.ty_eq, ← hty_r]
                      exact typeVariables_subset_of_tySubset ρ wr.toSrc hsub_tv
                    have hadm_some : (admitConstantInTheory final witnesses (holUserName n) wr.src).isSome = true := by
                      rw [admitConstantInTheory_isSome_iff]
                      refine ⟨wr.canon, hchk_src, ?_, hfresh_n, wr.canon, wr.checked, hclosed, htv_sub⟩
                      rw [wr.ty_eq, ← hty_r]; exact formedTy_to_TypeFormed_std halign hxf.1.2
                    obtain ⟨res, hacc⟩ := Option.isSome_iff_exists.mp hadm_some
                    have hres := admitConstantInTheory_result hacc
                    obtain ⟨def_c, eq_c, hdef_chk, _, _, hconst_eq, heq_sem, hparts⟩ :=
                      checkConstantDefinition_result hres.2.2.2.2.1
                    have hdef_eq : def_c = wr.canon := Option.some.inj (hdef_chk.symm.trans wr.checked)
                    subst hdef_eq
                    have hres_def : res.definition = wr.canon :=
                      Option.some.inj ((checkSource_sound _ _ hres.1).1.symm.trans wr.checked)
                    have hcn : constantName res.output.constant = holUserName n := by rw [hconst_eq]; rfl
                    let ρ' := symEnvUpdateConstStd ρ halign.nameAligned n hn_ne_eq res.output.constant hcn
                    have hag : SymEnvAgreeOnThy rp.kern.thy ρ ρ' := by
                      refine ⟨fun _ _ _ => rfl, fun m g hg => ?_⟩
                      have hne : m ≠ n := fun h => by subst h; rw [hnone_n] at hg; cases hg
                      simp [ρ', symEnvUpdateConstStd, hne]
                    let thy_new : Thy := ⟨thy1.tcs, thy1.ccs, thy1.axioms, .cons ⟨.tmnil, e⟩ thy1.defs⟩
                    have hext12 : ThyExtends thy1 thy_new := ⟨fun _ _ h => h, fun _ _ h => h⟩
                    have hext2 : ThyExtends rp.kern.thy thy_new := hext1.trans hext12
                    have hw2 : ThyWellFormed thy_new :=
                      ⟨hw1.boolDecl, hw1.funDecl, hw1.eqDecl, fun m g hg => (hw1.constsFormed m g hg).mono hext12⟩
                    have halign' : ThyCtxAlignedStd thy_new res.context ρ' := by
                      have hthy1_eq : thy1 = ⟨rp.kern.thy.tcs, .cons n ty rp.kern.thy.ccs, rp.kern.thy.axioms, rp.kern.thy.defs⟩ := by
                        unfold newConstant at hnc; rw [hnone_n] at hnc; cases hnc; rfl
                      refine ⟨symEnvUpdateConstStd_aligned ρ halign.nameAligned n hn_ne_eq res.output.constant hcn,
                        ?_, ?_, ?_, ?_, ?_⟩
                      · intro m km hm
                        have hm0 : getTypeArity rp.kern.thy.tcs m = some km := by simpa [thy_new, hthy1_eq] using hm
                        exact hres.2.2.1.1 _ _ (halign.typeOp_reg m km hm0)
                      · intro m g hg
                        simp only [thy_new, hthy1_eq, getConstType] at hg
                        cases heq : strEq n m with
                        | yes =>
                          have hnm := (RuleModulePrimitives.strEq_eq_yes_iff n m).mp heq; subst hnm
                          simp only [heq, Option.some.injEq] at hg; subst hg
                          have hty_ag : toOTTy ρ' ty = res.definition.ty := by
                            rw [toOTTy_eq_of_agree hag hxf.1.2, hres_def, wr.ty_eq, ← hty_r]
                          rw [hty_ag]; simpa [ρ', symEnvUpdateConstStd] using hres.2.2.2.2.2.1
                        | no =>
                          simp only [heq] at hg
                          have hne : m ≠ n := fun h => by
                            subst h; have := (RuleModulePrimitives.strEq_eq_yes_iff m m).mpr rfl; rw [this] at heq; cases heq
                          rw [toOTTy_eq_of_agree hag (hrep.thy_wf.constsFormed m g hg)]
                          simpa [ρ', symEnvUpdateConstStd, hne] using hres.2.2.1.2 _ _ (halign.const_reg m g hg)
                      · intro m hm
                        have hm0 : getTypeArity rp.kern.thy.tcs m = none := by simpa [thy_new, hthy1_eq] using hm
                        obtain ⟨hfm, hopm⟩ := halign.typeOp_fresh m hm0
                        refine ⟨?_, hopm⟩
                        rw [hres.2.2.2.1]; simp only [Finset.mem_insert, not_or]; exact ⟨(by intro h; cases h), hfm⟩
                      · intro m hm
                        simp only [thy_new, hthy1_eq, getConstType] at hm
                        cases heq : strEq n m with
                        | yes => simp [heq] at hm
                        | no =>
                          simp only [heq] at hm
                          have hne : m ≠ n := fun h => by
                            subst h; have := (RuleModulePrimitives.strEq_eq_yes_iff m m).mpr rfl; rw [this] at heq; cases heq
                          obtain ⟨hfm, hcm⟩ := halign.const_fresh m hm
                          refine ⟨?_, by simp [ρ', symEnvUpdateConstStd, hne, hcm]⟩
                          rw [hres.2.2.2.1]; simp only [Finset.mem_insert, not_or]
                          exact ⟨fun h => hne (holUserName_injective (by injection h)), hfm⟩
                      · intro hm
                        simp only [thy_new, hthy1_eq, getConstType] at hm
                        cases heq : strEq n nmAt with
                        | yes => simp [heq] at hm
                        | no =>
                          simp only [heq] at hm
                          have hfs := halign.sel_fresh hm
                          rw [hres.2.2.2.1]; simp only [constantName, selectionConstant, Finset.mem_insert, not_or]
                          exact ⟨fun h => holUserName_ne_global n "@" (by injection h with h1; exact h1.symm), hfs⟩
                    let hwc' : WTerm ρ' (.Const n ty) := WTerm.mkConst ρ' n ty
                    let wr' : WTerm ρ' r := wtermOfAgree hag hxf.2 wr
                    have hwr'_ty : wr'.htype = wr.htype := wtermOfAgree_htype hag hxf.2 wr
                    have he_eq' := safeMkEq_eq_mkSafeEq hwc' wr' hsafe
                    let we' : WTerm ρ' e := he_eq' ▸ WTerm.mkSafeEq hwc' wr' (hty_r.trans hwr'_ty.symm)
                    have hwe'_bool : we'.htype = boolTy := by subst he_eq'; rfl
                    have hwe'_canon : we'.canon = res.output.definitionTheorem.sequent.concl := by
                      apply CanonicalTerm.ext_term
                      have hsem_e := WTerm.mkSafeEq_semantics hwc' wr' (hty_r.trans hwr'_ty.symm)
                      have hterm_we : we'.canon.term =
                          CanonicalTerm.equalityDB hwc'.canon.ty hwc'.canon.term wr'.canon.term := by
                        subst he_eq'; exact hsem_e.2
                      rw [hterm_we, hparts.2.2, heq_sem.2]
                      have hty_c : hwc'.canon.ty = wr.canon.ty := by
                        simp only [hwc', WTerm.mkConst]
                        rw [toOTTy_eq_of_agree hag hxf.1.2, wr.ty_eq, ← hty_r]
                      have htm_c : hwc'.canon.term = .const res.output.constant wr.canon.ty := by
                        have hty1 : toOTTy ρ' ty = wr.canon.ty := by
                          rw [toOTTy_eq_of_agree hag hxf.1.2, wr.ty_eq, ← hty_r]
                        simp only [hwc', WTerm.mkConst, hty1]
                        simp only [ρ', symEnvUpdateConstStd, ↓reduceIte]
                      have hwr'_c : wr'.canon.term = wr.canon.term := rfl
                      rw [hty_c, htm_c, hwr'_c]; rfl
                    have hseq_def : OpenTheory.Sequent.mk ∅ we'.canon = res.output.definitionTheorem.sequent := by
                      cases hsq : res.output.definitionTheorem.sequent with
                      | mk hyp concl =>
                        have hhyp : hyp = ∅ := by simpa [hsq] using hres.2.2.2.2.2.2.2
                        have hconcl : we'.canon = concl := by simpa [hsq] using hwe'_canon
                        simp [hhyp, hconcl]
                    have hcf_n : FormedTermInThy thy_new (.Const n ty) := by
                      refine ⟨(hxf.1.2 : FormedTyInThy rp.kern.thy ty).mono hext2, ty, .nil, hget1, ?_⟩
                      exact toOTTy_injective ρ' _ _ (by rw [toOTTy_typeSubst]; simp [toOTTyPairs, SourceSubstitution.apply_type, typeAction_nil])
                    have hfe : FormedTermInThy thy_new e := formedTerm_safeMkEq hw2 hcf_n (hxf.2.mono hext2) hsafe
                    let records' := records ++ [res.output.definitionTheorem]
                    let schemas' := schemas ++ [DefinitionHistorySchemas.constantSchema res]
                    let P' : AxiomPolicy := fun s => ∃ rec ∈ records', rec.sequent = s
                    have hsubP : ∀ s, (∃ rec ∈ records, rec.sequent = s) → P' s :=
                      fun s ⟨rec, hm, hs⟩ => ⟨rec, List.mem_append_left _ hm, hs⟩
                    have hstd_def : stdAfterNewDefinition rp.kern.std (.Comb (.Comb (.Const nmEq eqTy) (.Var n ty)) r) =
                        stdDefLookup stdDefs n ty r rp.kern.std := by
                      unfold stdAfterNewDefinition; rw [hsp]
                    have hsub_base : StdSubsetThy thy_new rp.kern.std :=
                      ⟨fun m hm hnone' => hsub.tys_sub m hm (by
                        cases h0 : getTypeArity rp.kern.thy.tcs m with
                        | none => rfl
                        | some k => exact absurd (hext2.1 m k h0) (by rw [hnone']; intro hc; cases hc)),
                       fun m hm hnone' => hsub.cons_sub m hm (by
                        cases h0 : getConstType rp.kern.thy.ccs m with
                        | none => rfl
                        | some g => exact absurd (hext2.2 m g h0) (by rw [hnone']; intro hc; cases hc))⟩
                    have hsub' : StdSubsetThy thy_new (stdAfterNewDefinition rp.kern.std (.Comb (.Comb (.Const nmEq eqTy) (.Var n ty)) r)) := by
                      rw [hstd_def]
                      exact stdDefLookup_subset hsub_base (by rw [hext12.2 _ _ hget1]; intro hc; cases hc)
                    have hcert' : StdCertified ρ' (stdAfterNewDefinition rp.kern.std (.Comb (.Comb (.Const nmEq eqTy) (.Var n ty)) r)) schemas' hasInd := by
                      rw [hstd_def]
                      exact stdCertified_after_newDefinition halign.nameAligned hsub hcert hnone_n hn_ne_eq wr hty_r wr.toSrc hacc
                    have hrep1 := stdReplayInv_of_agree
                      (st2 := stdAfterNewDefinition rp.kern.std (.Comb (.Comb (.Const nmEq eqTy) (.Var n ty)) r))
                      hrep hext2 hw2 hag hsubP
                    have hwth : WThm ρ' thy_new ⟨.tmnil, e⟩ :=
                      wthm_mk (fun _ h => by simp [tmsToList] at h) (by simp [SortedAlpha, tmsToList])
                        (fun _ h => by simp [tmsToList] at h) we' hwe'_bool hfe
                    have hdth : DerivesThm P' ρ' ⟨.tmnil, e⟩ :=
                      derivesThm_of_axiom (P := P') we' hwe'_bool
                        ⟨res.output.definitionTheorem, List.mem_append_right _ List.mem_cons_self, hseq_def.symm⟩
                    have hist' : StandardHistory ContextControls.coreContext res.context records' schemas' hasInd :=
                      StandardHistory.constant hist witnesses (holUserName n) (holUserName_ne_global n "@") wr.src res hacc
                    exact ⟨hinv.pol_ok, res.context, ρ', records', schemas', hasInd, ⟨hist'⟩,
                      halign', hsub', hcert', stdReplayInv_putThm hrep1 hwth hdth⟩
    · -- `NEW_TYPEDEF`
      cases hex with
      | @newTypedefOk _ _ _ _ tn an rn th t1 t2 d thy2 _ _ _ hth hntd =>
        obtain ⟨hwth, hdth⟩ := stdReplayInv_getThm hrep hth
        unfold newBasicTypeDefinition? at hntd
        cases hcan : flOr (canGetConst rp.kern.thy.ccs an) (canGetConst rp.kern.thy.ccs rn) with
        | yes => simp [hcan] at hntd
        | no =>
          simp only [hcan] at hntd
          cases hasl : th.asl with
          | tmcons _ _ => simp [hasl] at hntd
          | tmnil =>
            simp only [hasl] at hntd
            cases hc : th.concl with
            | Var _ _ | Const _ _ | Abs _ _ => simp [hc] at hntd
            | Comb p x =>
              simp only [hc] at hntd
              cases hfr : freesin .tmnil p with
              | no => simp [hfr] at hntd
              | yes =>
                simp only [hfr] at hntd
                set stvs := tySort (typeVarsInTerm p)
                set k := tyLength stvs
                cases hnt : newType rp.kern.thy tn k with
                | fail _ => simp [hnt] at hntd
                | ok thy1 =>
                  simp only [hnt] at hntd
                  cases htx : typeOf? x with
                  | none => simp [htx] at hntd
                  | some rty =>
                    simp only [htx] at hntd
                    set aty' : HTy := .Tyapp tn stvs
                    set absty := mkFunTy rty aty'
                    cases hnc1 : newConstant thy1 an absty with
                    | fail _ => simp [hnc1] at hntd
                    | ok thy2' =>
                      simp only [hnc1] at hntd
                      set repty := mkFunTy aty' rty
                      cases hnc2 : newConstant thy2' rn repty with
                      | fail _ => simp [hnc2] at hntd
                      | ok thy3 =>
                        simp only [hnc2] at hntd
                        set absTm : HTerm := .Const an absty
                        set repTm : HTerm := .Const rn repty
                        set va : HTerm := .Var nmSmallA aty'
                        set vr : HTerm := .Var nmSmallR rty
                        cases he1 : safeMkEq? (.Comb absTm (.Comb repTm va)) va with
                        | none => simp [he1] at hntd
                        | some e1 =>
                          simp only [he1] at hntd
                          cases hinner : safeMkEq? (.Comb repTm (.Comb absTm vr)) vr with
                          | none => simp [hinner] at hntd
                          | some inner =>
                            simp only [hinner] at hntd
                            cases he2 : safeMkEq? (.Comb p vr) inner with
                            | none => simp [he2] at hntd
                            | some e2 =>
                              simp only [he2, Option.some.injEq, TydefR.ok.injEq] at hntd
                              obtain ⟨rfl, rfl, rfl⟩ := hntd
                              rcases th with ⟨asl', concl'⟩; dsimp only at hasl hc; subst hasl; subst hc
                              have hpxf : FormedTermInThy rp.kern.thy (.Comb p x) := hwth.concl_formed
                              obtain ⟨wpx⟩ := hwth.concl_wt
                              have hpx_bool : wpx.htype = boolTy := hwth.concl_bool wpx
                              obtain ⟨wp, wx, dp, rp_ty, hpfun, hdp, hrp, happ⟩ := wpx.destComb
                              have hrty_eq : wx.htype = rty := wterm_typeOf_eq wx htx
                              have hwp_ty : wp.htype = mkFunTy rty boolTy := by
                                rw [destFunTy_eq_funParts_iff.mp hpfun, hdp, hrty_eq, hrp, hpx_bool]
                              obtain ⟨Texist, hTexist_seq, hTexist_der⟩ := hdth
                              have hTexist_eq : Texist.sequent = ⟨∅, wpx.canon⟩ := by
                                have h1 := toOTSequent?_eq_some wpx
                                simp only [toHypFinset] at h1
                                exact Option.some.inj (hTexist_seq.symm.trans h1)
                              obtain ⟨hext1, hw1, hnone_tn, hget_tn⟩ := newType_sound hrep.thy_wf hnt
                              have hstvs_f : FormedTysInThy thy1 stvs :=
                                formedTys_of_only_tyvar_std stvs (fun t ht => typeVarsInTerm_only_var p t ((mem_tysToList_tySort t _).mp ht))
                              have haty_f : FormedTyInThy thy1 aty' := ⟨⟨k, hget_tn, tyLength_val stvs⟩, hstvs_f⟩
                              have hrty_f : FormedTyInThy thy1 rty := (formedTy_typeOf? hrep.thy_wf hpxf.2 htx).mono hext1
                              have habsty_f : FormedTyInThy thy1 absty := formedTy_mkFunTy hw1 hrty_f haty_f
                              obtain ⟨hext2, hw2, hnone_an1, hget_an⟩ := newConstant_sound hw1 habsty_f hnc1
                              have hrepty_f : FormedTyInThy thy2' repty :=
                                formedTy_mkFunTy hw2 (haty_f.mono hext2) (hrty_f.mono hext2)
                              obtain ⟨hext3, hw3, hnone_rn2, hget_rn⟩ := newConstant_sound hw2 hrepty_f hnc2
                              have hext13 : ThyExtends rp.kern.thy thy3 := hext1.trans (hext2.trans hext3)
                              have hnone_an : getConstType rp.kern.thy.ccs an = none := by
                                unfold newType at hnt; rw [hnone_tn] at hnt; cases hnt; exact hnone_an1
                              have hnone_rn : getConstType rp.kern.thy.ccs rn = none := by
                                cases hget : getConstType rp.kern.thy.ccs rn with
                                | none => rfl
                                | some g =>
                                  have h1 := (hext1.trans hext2).2 rn g hget
                                  rw [hnone_rn2] at h1; cases h1
                              have han_ne_rn : an ≠ rn := by
                                intro h; subst h; rw [hget_an] at hnone_rn2; cases hnone_rn2
                              have htn_nb : tn ≠ nmBool := by
                                intro h; subst h; rw [hrep.thy_wf.boolDecl] at hnone_tn; cases hnone_tn
                              have htn_nf : tn ≠ nmFun := by
                                intro h; subst h; rw [hrep.thy_wf.funDecl] at hnone_tn; cases hnone_tn
                              have han_ne : an ≠ nmEq := by
                                intro h; subst h; rw [hrep.thy_wf.eqDecl] at hnone_an; cases hnone_an
                              have hrn_ne : rn ≠ nmEq := by
                                intro h; subst h; rw [hrep.thy_wf.eqDecl] at hnone_rn; cases hnone_rn
                              obtain ⟨hfresh_tn, _⟩ := halign.typeOp_fresh tn hnone_tn
                              obtain ⟨hfresh_an, _⟩ := halign.const_fresh an hnone_an
                              obtain ⟨hfresh_rn, _⟩ := halign.const_fresh rn hnone_rn
                              obtain ⟨hsort, htymap, htvlen, htvnd⟩ := tySort_eq_sortedParameters ρ wp.toSrc
                              let tvNames := (tyVarStrs stvs).map OpenTheory.Name.global
                              let request : TypeOperatorDefinitionRequest :=
                                { typeName := holUserName tn
                                  abstractionName := holUserName an
                                  representationName := holUserName rn
                                  typeVariables := tvNames
                                  predicateSource := wp.src
                                  existence := Texist }
                              have happ_req : CanonicalTerm.ApplicationSemantics wp.canon wx.canon request.existence.sequent.concl := by
                                simpa [request, hTexist_eq] using happ
                              obtain ⟨witnesses, hreal⟩ := exists_instanceWitnesses final.signature
                              have hadm_some : (admitSourceTypeInTheory final witnesses request).isSome = true := by
                                rw [admitSourceTypeInTheory_isSome_eq,
                                  admitTypeInTheory_eq_fromApplication final witnesses request wp.canon wx.canon happ_req,
                                  admitTypeInTheoryFromApplication_isSome_iff]
                                refine ⟨annotationsFormedB_complete final.signature witnesses hreal (formedTerm_to_AnnotationsFormed_std halign hpxf.1 wp),
                                  annotationsFormedB_complete final.signature witnesses hreal (formedTerm_to_AnnotationsFormed_std halign hpxf.2 wx),
                                  ?_, ?_, ?_, ?_, hsort⟩
                                · rw [wx.ty_eq, hrty_eq]
                                  exact formedTy_to_TypeFormed_std halign (formedTy_typeOf? hrep.thy_wf hpxf.2 htx)
                                · have hfun := halign.typeOp_reg nmFun (.nb0 (.nb1 .nz)) hrep.thy_wf.funDecl
                                  simpa [ρ.fun_eq, val] using hfun
                                · exact ⟨hfresh_tn, hfresh_an, hfresh_rn, fun h => han_ne_rn (holUserName_injective h)⟩
                                · refine ⟨wp.canon, wx.canon, happ_req, wp.checked, by simp [request, hTexist_eq], ?_, ?_, ?_, ?_⟩
                                  · show request.existence.sequent.concl.ty = OpenTheory.Ty.bool
                                    rw [show request.existence.sequent.concl = wpx.canon by simp [request, hTexist_eq],
                                      wpx.ty_eq, hpx_bool, toOTTy_boolTy]
                                  · rw [← wp.toDB_eq]; exact hasNoFreeVariables_of_freesin_nil ρ wp.toSrc hfr
                                  · exact htvnd.map (fun a b h => congrArg OpenTheory.Name.component h)
                                  · rw [← wp.toDB_eq]
                                    show tvNames.toFinset = (wp.src.toDB []).typeVariables
                                    rw [show tvNames = DefinitionAdapters.sortedParameters wp.src from hsort]
                                    exact DefinitionAdapters.sortedParameters_support wp.src
                              obtain ⟨res, hacc⟩ := Option.isSome_iff_exists.mp hadm_some
                              have hres := admitSourceTypeInTheory_result hacc
                              have hpt := admitSourceTypeInTheory_pointwise hacc
                              have hcore_eq : admitTypeInTheoryFromApplication final witnesses request wp.canon wx.canon happ_req = some res.core := by
                                rw [← admitTypeInTheory_eq_fromApplication]; exact hres.2.1
                              have hcore_res := admitTypeInTheoryFromApplication_result hcore_eq
                              have hreg := admitTypeInTheoryFromApplication_registered hcore_eq
                              have hopn : operatorName res.output.typeOperator = holUserName tn := by rw [hpt.1]; rfl
                              have habsn : constantName res.output.abstractionConstant = holUserName an := by rw [hpt.2.1]; rfl
                              have hrepn : constantName res.output.representationConstant = holUserName rn := by rw [hpt.2.2.1]; rfl
                              let ρ1 := symEnvUpdateTypeOpStd ρ halign.nameAligned tn htn_nb htn_nf res.output.typeOperator hopn
                              have hal1 := symEnvUpdateTypeOpStd_aligned ρ halign.nameAligned tn htn_nb htn_nf res.output.typeOperator hopn
                              let ρ2 := symEnvUpdateConstStd ρ1 hal1 an han_ne res.output.abstractionConstant habsn
                              have hal2 := symEnvUpdateConstStd_aligned ρ1 hal1 an han_ne res.output.abstractionConstant habsn
                              let ρ' := symEnvUpdateConstStd ρ2 hal2 rn hrn_ne res.output.representationConstant hrepn
                              have hal' := symEnvUpdateConstStd_aligned ρ2 hal2 rn hrn_ne res.output.representationConstant hrepn
                              have hag : SymEnvAgreeOnThy rp.kern.thy ρ ρ' := by
                                refine ⟨fun m km hm => ?_, fun m g hg => ?_⟩
                                · have hne : m ≠ tn := fun h => by subst h; rw [hnone_tn] at hm; cases hm
                                  simp [ρ', ρ2, ρ1, symEnvUpdateConstStd, symEnvUpdateTypeOpStd, hne]
                                · have hne1 : m ≠ an := fun h => by subst h; rw [hnone_an] at hg; cases hg
                                  have hne2 : m ≠ rn := fun h => by subst h; rw [hnone_rn] at hg; cases hg
                                  simp [ρ', ρ2, ρ1, symEnvUpdateConstStd, symEnvUpdateTypeOpStd, hne1, hne2]
                              have hstvs_ag : toOTTyList ρ' stvs = tvNames.map OpenTheory.Ty.var := by
                                have aux : ∀ l : Tys, (∀ t ∈ tysToList l, ∃ m, t = .Tyvar m) → toOTTyList ρ' l = toOTTyList ρ l :=
                                  fun l hl => toOTTyList_eq_of_agree hag (formedTys_of_only_tyvar_std l hl)
                                rw [aux stvs (fun t ht => typeVarsInTerm_only_var p t ((mem_tysToList_tySort t _).mp ht)), htymap]
                              have hcarrier : toOTTy ρ' aty' = OpenTheory.Ty.op res.output.typeOperator (tvNames.map OpenTheory.Ty.var) := by
                                rw [show aty' = .Tyapp tn stvs from rfl, toOTTy, hstvs_ag]
                                simp only [ρ', ρ2, ρ1, symEnvUpdateConstStd, symEnvUpdateTypeOpStd, ↓reduceIte]
                              have hrty_ag : toOTTy ρ' rty = wx.canon.ty := by
                                rw [toOTTy_eq_of_agree hag (formedTy_typeOf? hrep.thy_wf hpxf.2 htx), ← hrty_eq, wx.ty_eq]
                              have halign' : ThyCtxAlignedStd thy3 res.context ρ' := by
                                have hthy1_eq : thy1 = ⟨.cons tn k rp.kern.thy.tcs, rp.kern.thy.ccs, rp.kern.thy.axioms, rp.kern.thy.defs⟩ := by
                                  unfold newType at hnt; rw [hnone_tn] at hnt; cases hnt; rfl
                                have hthy2_eq : thy2' = ⟨thy1.tcs, .cons an absty thy1.ccs, thy1.axioms, thy1.defs⟩ := by
                                  unfold newConstant at hnc1; rw [hnone_an1] at hnc1; cases hnc1; rfl
                                have hthy3_eq : thy3 = ⟨thy2'.tcs, .cons rn repty thy2'.ccs, thy2'.axioms, thy2'.defs⟩ := by
                                  unfold newConstant at hnc2; rw [hnone_rn2] at hnc2; cases hnc2; rfl
                                have hres_out_op : res.core.output.typeOperator = res.output.typeOperator := by
                                  obtain ⟨sp, sw, sapp, sbool, _, _, _, _, _, heqo⟩ := checkTypeOperatorDefinition_result hcore_res.2.2.2.2.2.2.1
                                  have hpv := makeTypeOperatorDefinition_provenance request sp sw sapp sbool
                                  rw [← heqo] at hpv; rw [hpv.1, hpt.1]
                                have hres_out_abs : res.core.output.abstractionConstant = res.output.abstractionConstant := by
                                  obtain ⟨sp, sw, sapp, sbool, _, _, _, _, _, heqo⟩ := checkTypeOperatorDefinition_result hcore_res.2.2.2.2.2.2.1
                                  have hpv := makeTypeOperatorDefinition_provenance request sp sw sapp sbool
                                  rw [← heqo] at hpv; rw [hpv.2.1, hpt.2.1, hres_out_op, hpt.1]
                                have hres_out_rep : res.core.output.representationConstant = res.output.representationConstant := by
                                  obtain ⟨sp, sw, sapp, sbool, _, _, _, _, _, heqo⟩ := checkTypeOperatorDefinition_result hcore_res.2.2.2.2.2.2.1
                                  have hpv := makeTypeOperatorDefinition_provenance request sp sw sapp sbool
                                  rw [← heqo] at hpv; rw [hpv.2.2.1, hpt.2.2.1, hres_out_op, hpt.1]
                                refine ⟨hal', ?_, ?_, ?_, ?_, ?_⟩
                                · intro m km hm
                                  simp only [hthy3_eq, hthy2_eq, hthy1_eq, getTypeArity] at hm
                                  cases heq : strEq tn m with
                                  | yes =>
                                    have htm := (RuleModulePrimitives.strEq_eq_yes_iff tn m).mp heq; subst htm
                                    simp only [heq, Option.some.injEq] at hm; subst hm
                                    have hkval : val k = tvNames.length := by
                                      simp only [k, tyLength_val, tvNames, List.length_map]; exact htvlen.symm
                                    rw [hkval]
                                    simpa [ρ', ρ2, ρ1, symEnvUpdateConstStd, symEnvUpdateTypeOpStd, hres_out_op, request] using hreg.1
                                  | no =>
                                    simp only [heq] at hm
                                    have hne : m ≠ tn := fun h => by
                                      subst h; have := (RuleModulePrimitives.strEq_eq_yes_iff m m).mpr rfl; rw [this] at heq; cases heq
                                    simpa [ρ', ρ2, ρ1, symEnvUpdateConstStd, symEnvUpdateTypeOpStd, hne] using
                                      hres.1.1 _ _ (halign.typeOp_reg m km hm)
                                · intro m g hg
                                  simp only [hthy3_eq, hthy2_eq, hthy1_eq, getConstType] at hg
                                  cases heq1 : strEq rn m with
                                  | yes =>
                                    have hrm := (RuleModulePrimitives.strEq_eq_yes_iff rn m).mp heq1; subst hrm
                                    simp only [heq1, Option.some.injEq] at hg; subst hg
                                    have hrepty_ot : toOTTy ρ' repty = .function (OpenTheory.Ty.op res.output.typeOperator (tvNames.map OpenTheory.Ty.var)) wx.canon.ty := by
                                      simp only [repty, toOTTy_mkFunTy, hcarrier, hrty_ag]
                                    rw [hrepty_ot]
                                    simpa [ρ', ρ2, ρ1, symEnvUpdateConstStd, symEnvUpdateTypeOpStd, hres_out_rep, hres_out_op, hcore_res.2.1, request] using hreg.2.2
                                  | no =>
                                    simp only [heq1] at hg
                                    have hne_rn : m ≠ rn := fun h => by
                                      subst h; have := (RuleModulePrimitives.strEq_eq_yes_iff m m).mpr rfl; rw [this] at heq1; cases heq1
                                    cases heq2 : strEq an m with
                                    | yes =>
                                      have ham := (RuleModulePrimitives.strEq_eq_yes_iff an m).mp heq2; subst ham
                                      simp only [heq2, Option.some.injEq] at hg; subst hg
                                      have habsty_ot : toOTTy ρ' absty = .function wx.canon.ty (OpenTheory.Ty.op res.output.typeOperator (tvNames.map OpenTheory.Ty.var)) := by
                                        simp only [absty, toOTTy_mkFunTy, hcarrier, hrty_ag]
                                      rw [habsty_ot]
                                      simpa [ρ', ρ2, ρ1, symEnvUpdateConstStd, symEnvUpdateTypeOpStd, hne_rn, hres_out_abs, hres_out_op, hcore_res.2.1, request] using hreg.2.1
                                    | no =>
                                      simp only [heq2] at hg
                                      have hne_an : m ≠ an := fun h => by
                                        subst h; have := (RuleModulePrimitives.strEq_eq_yes_iff m m).mpr rfl; rw [this] at heq2; cases heq2
                                      rw [toOTTy_eq_of_agree hag (hrep.thy_wf.constsFormed m g hg)]
                                      simpa [ρ', ρ2, ρ1, symEnvUpdateConstStd, symEnvUpdateTypeOpStd, hne_rn, hne_an] using
                                        hres.1.2 _ _ (halign.const_reg m g hg)
                                · intro m hm
                                  simp only [hthy3_eq, hthy2_eq, hthy1_eq, getTypeArity] at hm
                                  cases heq : strEq tn m with
                                  | yes => simp [heq] at hm
                                  | no =>
                                    simp only [heq] at hm
                                    have hne : m ≠ tn := fun h => by
                                      subst h; have := (RuleModulePrimitives.strEq_eq_yes_iff m m).mpr rfl; rw [this] at heq; cases heq
                                    obtain ⟨hfm, hopm⟩ := halign.typeOp_fresh m hm
                                    refine ⟨?_, by simp [ρ', ρ2, ρ1, symEnvUpdateConstStd, symEnvUpdateTypeOpStd, hne, hopm]⟩
                                    rw [hcore_res.2.2.2.2.2.1]
                                    simp only [extendTypeNames, request, Finset.mem_insert, not_or]
                                    exact ⟨fun h => hne (holUserName_injective (by injection h)),
                                      (by intro h; cases h), (by intro h; cases h), hfm⟩
                                · intro m hm
                                  simp only [hthy3_eq, hthy2_eq, hthy1_eq, getConstType] at hm
                                  cases heq1 : strEq rn m with
                                  | yes => simp [heq1] at hm
                                  | no =>
                                    simp only [heq1] at hm
                                    have hne_rn : m ≠ rn := fun h => by
                                      subst h; have := (RuleModulePrimitives.strEq_eq_yes_iff m m).mpr rfl; rw [this] at heq1; cases heq1
                                    cases heq2 : strEq an m with
                                    | yes => simp [heq2] at hm
                                    | no =>
                                      simp only [heq2] at hm
                                      have hne_an : m ≠ an := fun h => by
                                        subst h; have := (RuleModulePrimitives.strEq_eq_yes_iff m m).mpr rfl; rw [this] at heq2; cases heq2
                                      obtain ⟨hfm, hcm⟩ := halign.const_fresh m hm
                                      refine ⟨?_, by simp [ρ', ρ2, ρ1, symEnvUpdateConstStd, symEnvUpdateTypeOpStd, hne_rn, hne_an, hcm]⟩
                                      rw [hcore_res.2.2.2.2.2.1]
                                      simp only [extendTypeNames, request, Finset.mem_insert, not_or]
                                      exact ⟨(by intro h; cases h),
                                        fun h => hne_an (holUserName_injective (by injection h)),
                                        fun h => hne_rn (holUserName_injective (by injection h)), hfm⟩
                                · intro hm
                                  simp only [hthy3_eq, hthy2_eq, hthy1_eq, getConstType] at hm
                                  cases heq1 : strEq rn nmAt with
                                  | yes => simp [heq1] at hm
                                  | no =>
                                    simp only [heq1] at hm
                                    cases heq2 : strEq an nmAt with
                                    | yes => simp [heq2] at hm
                                    | no =>
                                      simp only [heq2] at hm
                                      have hfs := halign.sel_fresh hm
                                      rw [hcore_res.2.2.2.2.2.1]
                                      simp only [extendTypeNames, request, constantName, selectionConstant, Finset.mem_insert, not_or]
                                      exact ⟨(by intro h; cases h),
                                        fun h => holUserName_ne_global an "@" (by injection h with h1; exact h1.symm),
                                        fun h => holUserName_ne_global rn "@" (by injection h with h1; exact h1.symm), hfs⟩
                              have hts_nil : ∀ t : HTy, typeSubst .nil t = t := fun t =>
                                toOTTy_injective ρ' _ _ (by rw [toOTTy_typeSubst]; simp [toOTTyPairs, SourceSubstitution.apply_type, typeAction_nil])
                              have habs_f : FormedTermInThy thy3 absTm :=
                                ⟨habsty_f.mono (hext2.trans hext3), absty, .nil, hext3.2 _ _ hget_an, hts_nil absty⟩
                              have hrep_f : FormedTermInThy thy3 repTm :=
                                ⟨hrepty_f.mono hext3, repty, .nil, hget_rn, hts_nil repty⟩
                              have hva_f : FormedTermInThy thy3 va := haty_f.mono (hext2.trans hext3)
                              have hvr_f : FormedTermInThy thy3 vr := hrty_f.mono (hext2.trans hext3)
                              have hfe1 : FormedTermInThy thy3 e1 :=
                                formedTerm_safeMkEq hw3 (l := .Comb absTm (.Comb repTm va)) (r := va)
                                  ⟨habs_f, ⟨hrep_f, hva_f⟩⟩ hva_f he1
                              have hfinner : FormedTermInThy thy3 inner :=
                                formedTerm_safeMkEq hw3 (l := .Comb repTm (.Comb absTm vr)) (r := vr)
                                  ⟨hrep_f, ⟨habs_f, hvr_f⟩⟩ hvr_f hinner
                              have hfe2 : FormedTermInThy thy3 e2 :=
                                formedTerm_safeMkEq hw3 (l := .Comb p vr) (r := inner)
                                  ⟨hpxf.1.mono hext13, hvr_f⟩ hfinner he2
                              let wp' : WTerm ρ' p := wtermOfAgree hag hpxf.1 wp
                              have hwp'_ty : wp'.htype = mkFunTy rty boolTy := (wtermOfAgree_htype hag hpxf.1 wp).trans hwp_ty
                              let wabs := WTerm.mkConst ρ' an absty
                              let wrep := WTerm.mkConst ρ' rn repty
                              let wva := WTerm.mkVar ρ' nmSmallA aty'
                              let wvr := WTerm.mkVar ρ' nmSmallR rty
                              let wrepa := WTerm.mkComb wrep wva (destFunTy_eq_funParts_iff.mpr rfl) (tyEq_refl _)
                              let wabsrepa := WTerm.mkComb wabs wrepa (destFunTy_eq_funParts_iff.mpr rfl) (tyEq_refl _)
                              have he1_eq := safeMkEq_eq_mkSafeEq wabsrepa wva he1
                              let we1 : WTerm ρ' e1 := he1_eq ▸ WTerm.mkSafeEq wabsrepa wva rfl
                              have hwe1_bool : we1.htype = boolTy := by subst he1_eq; rfl
                              let wabsr := WTerm.mkComb wabs wvr (destFunTy_eq_funParts_iff.mpr rfl) (tyEq_refl _)
                              let wrepabsr := WTerm.mkComb wrep wabsr (destFunTy_eq_funParts_iff.mpr rfl) (tyEq_refl _)
                              have hinner_eq := safeMkEq_eq_mkSafeEq wrepabsr wvr hinner
                              let winner : WTerm ρ' inner := hinner_eq ▸ WTerm.mkSafeEq wrepabsr wvr rfl
                              have hwinner_bool : winner.htype = boolTy := by subst hinner_eq; rfl
                              let wpr := WTerm.mkComb wp' wvr (destFunTy_eq_funParts_iff.mpr hwp'_ty) (tyEq_refl _)
                              have he2_eq := safeMkEq_eq_mkSafeEq wpr winner he2
                              let we2 : WTerm ρ' e2 := he2_eq ▸ WTerm.mkSafeEq wpr winner hwinner_bool.symm
                              have hwe2_bool : we2.htype = boolTy := by subst he2_eq; rfl
                              have hnm_a : toOTVarName nmSmallA = OpenTheory.Name.global "a" := by decide
                              have hnm_r : toOTVarName nmSmallR = OpenTheory.Name.global "r" := by decide
                              have habs_sym : ρ'.constSym an = res.output.abstractionConstant := by
                                simp [ρ', ρ2, ρ1, symEnvUpdateConstStd, han_ne_rn]
                              have hrep_sym : ρ'.constSym rn = res.output.representationConstant := by
                                simp [ρ', ρ2, ρ1, symEnvUpdateConstStd]
                              have hwe1_canon : we1.canon = res.output.abstractionRepresentationTheorem.sequent.concl := by
                                apply CanonicalTerm.ext_term
                                have h1 : we1.canon.term =
                                    CanonicalTerm.equalityDB wabsrepa.canon.ty wabsrepa.canon.term wva.canon.term := by
                                  subst he1_eq; exact (WTerm.mkSafeEq_semantics wabsrepa wva rfl).2
                                rw [h1, hpt.2.2.2.1]
                                simp only [wabsrepa, wrepa, wabs, wrep, wva, WTerm.mkComb, WTerm.mkConst, WTerm.mkVar,
                                  absty, repty, toOTTy_mkFunTy, hcarrier, hrty_ag, hnm_a, habs_sym, hrep_sym,
                                  hpt.1, hpt.2.1, hpt.2.2.1, hcore_res.2.1, request]
                              have hwe2_canon : we2.canon = res.output.representationAbstractionTheorem.sequent.concl := by
                                apply CanonicalTerm.ext_term
                                have h2 : we2.canon.term =
                                    CanonicalTerm.equalityDB wpr.canon.ty wpr.canon.term winner.canon.term := by
                                  subst he2_eq; exact (WTerm.mkSafeEq_semantics wpr winner hwinner_bool.symm).2
                                have hi : winner.canon.term =
                                    CanonicalTerm.equalityDB wrepabsr.canon.ty wrepabsr.canon.term wvr.canon.term := by
                                  subst hinner_eq; exact (WTerm.mkSafeEq_semantics wrepabsr wvr rfl).2
                                rw [h2, hi, hpt.2.2.2.2]
                                have hwp'_term : wp'.canon.term = res.core.predicate.term := by
                                  rw [hcore_res.1]; rfl
                                simp only [wpr, wrepabsr, wabsr, wabs, wrep, wvr, WTerm.mkComb, WTerm.mkConst, WTerm.mkVar,
                                  absty, repty, toOTTy_mkFunTy, toOTTy_boolTy, hcarrier, hrty_ag, hnm_r,
                                  habs_sym, hrep_sym, hpt.1, hpt.2.1, hpt.2.2.1, hcore_res.2.1, hwp'_term, request]
                              have hseq1 : OpenTheory.Sequent.mk ∅ we1.canon = res.output.abstractionRepresentationTheorem.sequent := by
                                cases hsq : res.output.abstractionRepresentationTheorem.sequent with
                                | mk hyp concl =>
                                  have hhyp : hyp = ∅ := by
                                    have h1 := hres.2.2.2.2.1; rw [hsq] at h1
                                    simpa [request, hTexist_eq] using h1
                                  have hconcl : we1.canon = concl := by simpa [hsq] using hwe1_canon
                                  simp [hhyp, hconcl]
                              have hseq2 : OpenTheory.Sequent.mk ∅ we2.canon = res.output.representationAbstractionTheorem.sequent := by
                                cases hsq : res.output.representationAbstractionTheorem.sequent with
                                | mk hyp concl =>
                                  have hhyp : hyp = ∅ := by
                                    have h1 := hres.2.2.2.2.2; rw [hsq] at h1
                                    simpa [request, hTexist_eq] using h1
                                  have hconcl : we2.canon = concl := by simpa [hsq] using hwe2_canon
                                  simp [hhyp, hconcl]
                              let records' := records ++
                                [res.output.abstractionRepresentationTheorem, res.output.representationAbstractionTheorem]
                              let schemas' := schemas ++
                                [abstractionRepresentationSchema (request := request) (result := res) TypeSubst.empty,
                                 representationAbstractionSchema hacc TypeSubst.empty]
                              let P' : AxiomPolicy := fun s => ∃ rec ∈ records', rec.sequent = s
                              have hsubP : ∀ s, (∃ rec ∈ records, rec.sequent = s) → P' s :=
                                fun s ⟨rec, hm, hs⟩ => ⟨rec, List.mem_append_left _ hm, hs⟩
                              have hsub' : StdSubsetThy thy3 rp.kern.std :=
                                ⟨fun m hm hnone' => hsub.tys_sub m hm (by
                                  cases h0 : getTypeArity rp.kern.thy.tcs m with
                                  | none => rfl
                                  | some k => exact absurd (hext13.1 m k h0) (by rw [hnone']; intro hc; cases hc)),
                                 fun m hm hnone' => hsub.cons_sub m hm (by
                                  cases h0 : getConstType rp.kern.thy.ccs m with
                                  | none => rfl
                                  | some g => exact absurd (hext13.2 m g h0) (by rw [hnone']; intro hc; cases hc))⟩
                              have hcert' : StdCertified ρ' rp.kern.std schemas' hasInd :=
                                stdCertified_mono hsub hcert
                                  (fun m hm => by
                                    cases h0 : getTypeArity rp.kern.thy.tcs m with
                                    | none => exact absurd h0 hm
                                    | some km => exact hag.1 m km h0)
                                  (fun m hm => by
                                    cases h0 : getConstType rp.kern.thy.ccs m with
                                    | none => exact absurd h0 hm
                                    | some g => exact hag.2 m g h0)
                                  (fun _ hf => List.mem_append_left _ hf) id
                              have hrep1 := stdReplayInv_of_agree (st2 := rp.kern.std) hrep hext13 hw3 hag hsubP
                              have hwt1 : WThm ρ' thy3 ⟨.tmnil, e1⟩ :=
                                wthm_mk (fun _ h => by simp [tmsToList] at h) (by simp [SortedAlpha, tmsToList])
                                  (fun _ h => by simp [tmsToList] at h) we1 hwe1_bool hfe1
                              have hwt2 : WThm ρ' thy3 ⟨.tmnil, e2⟩ :=
                                wthm_mk (fun _ h => by simp [tmsToList] at h) (by simp [SortedAlpha, tmsToList])
                                  (fun _ h => by simp [tmsToList] at h) we2 hwe2_bool hfe2
                              have hdt1 : DerivesThm P' ρ' ⟨.tmnil, e1⟩ :=
                                derivesThm_of_axiom (P := P') we1 hwe1_bool
                                  ⟨res.output.abstractionRepresentationTheorem,
                                   List.mem_append_right _ List.mem_cons_self, hseq1.symm⟩
                              have hdt2 : DerivesThm P' ρ' ⟨.tmnil, e2⟩ :=
                                derivesThm_of_axiom (P := P') we2 hwe2_bool
                                  ⟨res.output.representationAbstractionTheorem,
                                   List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), hseq2.symm⟩
                              have hist' : StandardHistory ContextControls.coreContext res.context records' schemas' hasInd :=
                                StandardHistory.typeOfConfigured hist corePrimitives
                                  (fun s => ∃ rec ∈ records, rec.sequent = s) (fun _ h => h)
                                  witnesses request (holUserName_ne_global an "@") (holUserName_ne_global rn "@")
                                  res hacc hTexist_der
                              exact ⟨hinv.pol_ok, res.context, ρ', records', schemas', hasInd, ⟨hist'⟩,
                                halign', hsub', hcert', stdReplayInv_putThm (stdReplayInv_putThm hrep1 hwt1 hdt1) hwt2 hdt2⟩
    · -- `NEW_AXIOM` (`newAxiomStandardOk`: certified `ETA_AX`, `SELECT_AX`, or `INFINITY_AX`)
      cases hex with
      | newAxiomOpen _ _ hp =>
        rcases hinv.pol_ok with h1 | h1 <;> rw [h1] at hp <;> cases hp
      | @newAxiomStandardOk _ x thy2 th hx hna _ hstd =>
        obtain ⟨⟨wx⟩, hxf⟩ := stdReplayInv_getTerm hrep hx
        unfold newAxiom? at hna
        simp only [wx.typeOf_eq] at hna
        cases hb : tyEq wx.htype boolTy with
        | no => simp [hb] at hna
        | yes =>
          simp only [hb, Option.some.injEq, ThyThmR.ok.injEq] at hna
          obtain ⟨rfl, rfl⟩ := hna
          have hwb : wx.htype = boolTy := (RuleModuleInterning.tyEq_eq_yes_iff _ _).mp hb
          obtain ⟨hclosed, formula, htr, hvalid⟩ := stdAxiom_valid hcert hstd wx
          have hformed : AnnotationsFormed final.signature wx.canon.term :=
            formedTerm_to_AnnotationsFormed_std halign hxf wx
          let thmOT : OpenTheory.Theorem :=
            ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), ⟨∅, wx.canon⟩⟩
          let thy_new : Thy := ⟨rp.kern.thy.tcs, rp.kern.thy.ccs, .cons ⟨.tmnil, x⟩ rp.kern.thy.axioms, rp.kern.thy.defs⟩
          have hext : ThyExtends rp.kern.thy thy_new := ⟨fun _ _ h => h, fun _ _ h => h⟩
          have hw2 : ThyWellFormed thy_new :=
            ⟨hrep.thy_wf.boolDecl, hrep.thy_wf.funDecl, hrep.thy_wf.eqDecl,
             fun m g hg => (hrep.thy_wf.constsFormed m g hg).mono hext⟩
          let records' := records ++ [thmOT]
          let schemas' := schemas ++ [formula]
          let P' : AxiomPolicy := fun s => ∃ rec ∈ records', rec.sequent = s
          have hsubP : ∀ s, (∃ rec ∈ records, rec.sequent = s) → P' s :=
            fun s ⟨rec, hm, hs⟩ => ⟨rec, List.mem_append_left _ hm, hs⟩
          have hrep1 := stdReplayInv_of_agree (st2 := rp.kern.std) hrep hext hw2
            ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩ hsubP
          have hwth : WThm ρ thy_new ⟨.tmnil, x⟩ :=
            wthm_mk (fun _ h => by simp [tmsToList] at h) (by simp [SortedAlpha, tmsToList])
              (fun _ h => by simp [tmsToList] at h) wx hwb (hxf.mono hext)
          have hdth : DerivesThm P' ρ ⟨.tmnil, x⟩ :=
            derivesThm_of_axiom (P := P') wx hwb
              ⟨thmOT, List.mem_append_right _ List.mem_cons_self, rfl⟩
          have hcert' : StdCertified ρ rp.kern.std schemas' hasInd :=
            stdCertified_mono hsub hcert (fun _ _ => rfl) (fun _ _ => rfl)
              (fun _ hf => List.mem_append_left _ hf) id
          have hist' : StandardHistory ContextControls.coreContext final records' schemas' hasInd :=
            StandardHistory.validAxiom hist thmOT rfl formula htr hformed hclosed hvalid
          have halign_ax : ThyCtxAlignedStd thy_new final ρ :=
            ⟨halign.nameAligned, halign.typeOp_reg, halign.const_reg, halign.typeOp_fresh, halign.const_fresh, halign.sel_fresh⟩
          have hsub_ax : StdSubsetThy thy_new rp.kern.std := ⟨hsub.tys_sub, hsub.cons_sub⟩
          exact ⟨hinv.pol_ok, final, ρ, records', schemas', hasInd, ⟨hist'⟩,
            halign_ax, hsub_ax, hcert', stdReplayInv_putThm hrep1 hwth hdth⟩
  · -- All other records preserve `thy`, `std`, `final`, `ρ`, `hist`, `records`, `schemas`, `hasInd`
    have hnot : ¬ (∃ n k, r = .newType n k) ∧ ¬ (∃ n y, r = .newConstant n y) ∧
        ¬ (∃ t, r = .newDefinition t) ∧ ¬ (∃ a b c h, r = .newTypedef a b c h) ∧
        ¬ (∃ t, r = .newAxiom t) :=
      ⟨fun h => hthy (Or.inl h),
       fun h => hthy (Or.inr (Or.inl h)),
       fun h => hthy (Or.inr (Or.inr (Or.inl h))),
       fun h => hthy (Or.inr (Or.inr (Or.inr (Or.inl h)))),
       fun h => hthy (Or.inr (Or.inr (Or.inr (Or.inr h))))⟩
    obtain ⟨hthy_eq, hstd_eq, hpol', hrep'⟩ := standard_execRel_ok_same_thy hrep hinv.pol_ok hnot hex
    exact ⟨hpol', final, ρ, records, schemas, hasInd, ⟨hist⟩,
      hthy_eq.symm ▸ halign, hthy_eq.symm ▸ hstd_eq.symm ▸ hsub, hstd_eq.symm ▸ hcert, hrep'⟩

private theorem standardHistoryInv_step_continue {rp rp2 : Replay} {r : Record}
    (hinv : StandardHistoryInv rp)
    (hstep : StepRel rp r (.continue rp2)) :
    StandardHistoryInv rp2 := by
  cases hstep with
  | depfail _ | refusedProbe _ _ _ | checkFailedProbe _ _ _ =>
    obtain ⟨final, ρ, records, schemas, hasInd, ⟨hist⟩, halign, hsub, hcert, hrep⟩ := hinv.state_exists
    exact ⟨hinv.pol_ok, final, ρ, records, schemas, hasInd, ⟨hist⟩, halign, hsub, hcert,
      stdReplayInv_commitFailed hrep _ _⟩
  | ok _ hex =>
    have h1 := standardHistoryInv_step_ok hinv hex
    obtain ⟨final, ρ, records, schemas, hasInd, ⟨hist⟩, halign, hsub, hcert, hrep⟩ := h1.state_exists
    exact ⟨h1.pol_ok, final, ρ, records, schemas, hasInd, ⟨hist⟩, halign, hsub, hcert,
      stdReplayInv_commitOk hrep⟩

private theorem standard_runRel_accepted {rp : Replay} {rs : Records} {t : Terminal}
    {nr : BNat} {emitted : Thms}
    (hinv : StandardHistoryInv rp)
    (hrun : RunRel rp rs t (.accepted nr emitted)) :
    ∃ (final : TheoryContext)
      (ρ : SymEnv)
      (records : List OpenTheory.Theorem)
      (schemas : List (HOL.ClosedFormula OpenTheory.Symbol))
      (hasInd : Bool),
      Nonempty (StandardHistory ContextControls.coreContext final records schemas hasInd) ∧
      StdSymEnvAligned ρ ∧
      ∀ th ∈ thmsToList emitted,
        Nonempty (WTerm ρ th.concl) ∧
        ∃ seq : OpenTheory.Sequent,
          toOTSequent? ρ th = some seq ∧
          TranslatedProvable (schemaBackground schemas) seq := by
  generalize hv : Verdict.accepted nr emitted = v at hrun
  induction hrun with
  | @nilOk rp' =>
    unfold finish at hv
    cases hord : RuleModuleKernelSoundness.ordIsEq (cmpNat rp'.book.nfailed .nz) with
    | no => rw [hord] at hv; cases hv
    | yes =>
      rw [hord] at hv; cases hv
      obtain ⟨final, ρ, records, schemas, hasInd, ⟨hist⟩, halign, _, _, hrep⟩ := hinv.state_exists
      refine ⟨final, ρ, records, schemas, hasInd, ⟨hist⟩, halign.nameAligned, ?_⟩
      intro th hm
      rw [thmsToList_thmsRev, thmsToList, List.append_nil, List.mem_reverse] at hm
      obtain ⟨hwth, T, hseq, hder⟩ := hrep.emitted_ok th hm
      exact ⟨hwth.concl_wt, T.sequent, hseq,
        hist.configured_kernel_provable corePrimitives (fun s => ∃ rec ∈ records, rec.sequent = s) (fun _ h => h) hder⟩
  | nilMalformed => cases hv
  | @consContinue rp1 rp2 r rest t' v' hstep _ ih =>
    exact ih (standardHistoryInv_step_continue hinv hstep) hv
  | consStop hstep =>
    cases hstep <;> cases hv

/-! ## Section 5: Headline Soundness, Model, and Never-Emits-False Theorems (Standard Policy) -/

/-- **Headline Theorem 1 (`holModule_standard_sound_and_consistent`):**
For **every** decoded HOLR v1 stream accepted by `HOLLightKernel.module` under `host = .standard`
(with **no** fixed-prefix assumption and **no** phase restrictions on `NEW_TYPE`, `NEW_CONSTANT`,
`NEW_DEFINITION`, `NEW_TYPEDEF`, or `NEW_AXIOM`), there exist a `StandardHistory` from
`coreContext`, a standard-aligned symbol environment `ρ`, and constructed full-domain Henkin
models `M` explicitly inhabiting `M.ExtensionalChoiceInfinity indBase` such that:
1. Every emitted theorem is syntactically provable in `schemaBackground schemas`;
2. Every constructed model `M` has `FullDomains`, `HasExtensionalChoiceInfinity indBase`,
   validates `schemaBackground schemas`, and satisfies the translation of every emitted
   hypothesis-free theorem;
3. Falsity `.bot` is NOT provable in `schemaBackground schemas`. -/
theorem holModule_standard_sound_and_consistent (decoded : Decoded)
    {nr : BNat} {emitted : Thms}
    (hchk : CheckRel .standard decoded (.accepted nr emitted)) :
    ∃ (final : TheoryContext)
      (ρ : SymEnv)
      (records : List OpenTheory.Theorem)
      (schemas : List (HOL.ClosedFormula OpenTheory.Symbol))
      (hasInd : Bool)
      (hist : StandardHistory ContextControls.coreContext final records schemas hasInd),
      StdSymEnvAligned ρ ∧
      (∀ th ∈ thmsToList emitted,
        Nonempty (WTerm ρ th.concl) ∧
        ∃ seq : OpenTheory.Sequent,
          toOTSequent? ρ th = some seq ∧
          TranslatedProvable (schemaBackground schemas) seq) ∧
      (∀ (assignment : TypeFamilySemantics.Assignment.{0}),
        let M := StandardHistory.model corePrimitives hist assignment
        M.FullDomains ∧
        M.HasExtensionalChoiceInfinity indBase ∧
        (∀ formula ∈ schemaBackground schemas, M.models formula) ∧
        (∀ th ∈ thmsToList emitted, th.asl = .tmnil →
          ∀ seq formula, toOTSequent? ρ th = some seq →
            TranslatesCompositionally [] seq.concl.term .prop formula →
            M.models formula)) ∧
      ¬ HOL.ClosedTheorySet.Provable (schemaBackground schemas)
          (.bot : HOL.ClosedFormula OpenTheory.Symbol) := by
  cases hchk with
  | ok hrun =>
    rename_i pol mode rs t
    have hpol_ok : policyMax .standard pol = .standard ∨ policyMax .standard pol = .sealed := by
      cases pol <;> simp [policyMax]
    have hinit_rep : SealedReplayInv SymEnv.base (fun s => ∃ rec ∈ ([] : List OpenTheory.Theorem), rec.sequent = s)
        (initialReplay (policyMax .standard pol) mode) :=
      { thy_wf := initialTheory_wellFormed
        types_ok := fun _ _ h => by
          simp [initialReplay, RuleModuleKernelSoundness.emptyTable, RuleModuleKernelSoundness.tableGet,
            RuleModuleKernelSoundness.trieGet] at h
        terms_ok := fun _ _ h => by
          simp [initialReplay, RuleModuleKernelSoundness.emptyTable, RuleModuleKernelSoundness.tableGet,
            RuleModuleKernelSoundness.trieGet] at h
        thms_ok := fun _ _ _ h => by
          simp [initialReplay, RuleModuleKernelSoundness.emptyTable, RuleModuleKernelSoundness.tableGet,
            RuleModuleKernelSoundness.trieGet] at h
        emitted_ok := fun _ h => by simp [initialReplay, thmsToList] at h }
    have hinit : StandardHistoryInv (initialReplay (policyMax .standard pol) mode) :=
      ⟨hpol_ok, ContextControls.coreContext, SymEnv.base, [], [], false, ⟨.nil⟩,
       initialTheory_alignedStd_coreContext, stdSubsetThy_initial, stdCertified_initial, hinit_rep⟩
    obtain ⟨final, ρ, records, schemas, hasInd, ⟨hist⟩, hname, hem⟩ := standard_runRel_accepted hinit hrun
    have hcons : ¬ HOL.ClosedTheorySet.Provable (schemaBackground schemas)
        (.bot : HOL.ClosedFormula OpenTheory.Symbol) :=
      StandardHistory.not_provable_falsity corePrimitives hist (fun _ => TypeFamilySemantics.Controls.natural.{0})
    refine ⟨final, ρ, records, schemas, hasInd, hist, hname, hem, ?_, hcons⟩
    intro assignment
    refine ⟨StandardHistory.fullDomains corePrimitives hist assignment,
      ⟨StandardHistory.extensionalChoiceInfinity corePrimitives hist assignment⟩,
      StandardHistory.models_background corePrimitives hist assignment, ?_⟩
    intro th hm hasl seq formula hseq htr
    obtain ⟨_, seq', hseq', hprov⟩ := hem th hm
    have hsq : seq' = seq := Option.some.inj (hseq'.symm.trans hseq)
    subst seq'
    obtain ⟨f', htr', hder⟩ := (translatedProvable_iff_compositionallyProvable _ _).mp hprov
    have hfeq : f' = formula := eq_of_heq (htr'.unique htr).2
    subst f'
    have hhyp_emp : seq.hyp = ∅ := by
      simp only [toOTSequent?, hasl, toHypFinset] at hseq
      cases hc : canonOf? ρ th.concl with
      | none => simp [hc] at hseq
      | some c => simp only [hc, Option.map_some, Option.some.injEq] at hseq; rw [← hseq]
    apply StandardHistory.models_provable corePrimitives hist assignment
    apply HOL.ClosedTheorySet.provable_mono _ hder
    rintro f (hbg | ⟨h, hmem, _⟩)
    · exact hbg
    · rw [hhyp_emp] at hmem; exact absurd hmem (Finset.notMem_empty h)

/-- Helper equality-application builder matching `HOLLightKernel.module`'s `mk-eq`. -/
abbrev mkEqTerm (ty : HTy) (l r : HTerm) : HTerm :=
  .Comb (.Comb (.Const nmEq (mkFunTy ty (mkFunTy ty boolTy))) l) r

private def stdHolFalseFormula : HOL.ClosedFormula OpenTheory.Symbol :=
  .app (.app (equalityLambda (.arr .prop .prop))
    (.lam (.var (.vz : HOL.Var [.prop] .prop))))
    (.lam (.app (.app (equalityLambda (.arr .prop .prop))
      (.lam (.var (.vz : HOL.Var [.prop, .prop] .prop))))
      (.lam (.var .vz))))

private def stdHolFalseRedexFormula : HOL.ClosedFormula OpenTheory.Symbol :=
  .app (.lam (.app (.app (equalityLambda (.arr .prop .prop))
    (.var (.vz : HOL.Var [.arr .prop .prop] (.arr .prop .prop))))
    (.lam (.app (.app (equalityLambda (.arr .prop .prop))
      (.lam (.var (.vz : HOL.Var [.prop, .prop, .arr .prop .prop] .prop))))
      (.lam (.var .vz))))))
    (.lam (.var (.vz : HOL.Var [.prop] .prop)))

private theorem std_wterm_holFalse (ρ : SymEnv) :
    ∃ (w : WTerm ρ holFalse),
      TranslatesCompositionally [] w.canon.term .prop stdHolFalseFormula := by
  let wId : WTerm ρ (.Abs (.Var nmP boolTy) (.Var nmP boolTy)) :=
    WTerm.mkAbs nmP boolTy (WTerm.mkVar ρ nmP boolTy)
  let wT : WTerm ρ (mkEqTerm (mkFunTy boolTy boolTy)
      (.Abs (.Var nmP boolTy) (.Var nmP boolTy))
      (.Abs (.Var nmP boolTy) (.Var nmP boolTy))) :=
    WTerm.mkSafeEq wId wId rfl
  let wConstT : WTerm ρ (.Abs (.Var nmX boolTy)
      (mkEqTerm (mkFunTy boolTy boolTy)
        (.Abs (.Var nmP boolTy) (.Var nmP boolTy))
        (.Abs (.Var nmP boolTy) (.Var nmP boolTy)))) :=
    WTerm.mkAbs nmX boolTy wT
  let wF : WTerm ρ holFalse := WTerm.mkSafeEq wId wConstT rfl
  refine ⟨wF, ?_⟩
  rw [← wF.toDB_eq]
  have hsrc : toOTSource? ρ holFalse = some
      (.app (.app (.const OpenTheory.Const.equality
        (.function (.function .bool .bool) (.function (.function .bool .bool) .bool)))
        (.abs (toOTVarName nmP) .bool (.var (toOTVarName nmP) .bool)))
        (.abs (toOTVarName nmX) .bool
          (.app (.app (.const OpenTheory.Const.equality
            (.function (.function .bool .bool) (.function (.function .bool .bool) .bool)))
            (.abs (toOTVarName nmP) .bool (.var (toOTVarName nmP) .bool)))
            (.abs (toOTVarName nmP) .bool (.var (toOTVarName nmP) .bool))))) := by
    change toOTSource? ρ (mkEqTerm (mkFunTy boolTy boolTy)
      (.Abs (.Var nmP boolTy) (.Var nmP boolTy))
      (.Abs (.Var nmX boolTy) (mkEqTerm (mkFunTy boolTy boolTy)
        (.Abs (.Var nmP boolTy) (.Var nmP boolTy))
        (.Abs (.Var nmP boolTy) (.Var nmP boolTy))))) = _
    simp [toOTSource?, toOTTy_mkFunTy, toOTTy_boolTy, ρ.eq_eq]
  have hsrc_eq : wF.src = _ := Option.some.inj (wF.toSrc.symm.trans hsrc)
  rw [hsrc_eq]
  have hdb : (OpenTheory.SourceTerm.app
      (.app (.const OpenTheory.Const.equality
        (.function (.function .bool .bool) (.function (.function .bool .bool) .bool)))
        (.abs (toOTVarName nmP) .bool (.var (toOTVarName nmP) .bool)))
      (.abs (toOTVarName nmX) .bool
        (.app (.app (.const OpenTheory.Const.equality
          (.function (.function .bool .bool) (.function (.function .bool .bool) .bool)))
          (.abs (toOTVarName nmP) .bool (.var (toOTVarName nmP) .bool)))
          (.abs (toOTVarName nmP) .bool (.var (toOTVarName nmP) .bool))))).toDB [] =
      CanonicalTerm.equalityDB (.function .bool .bool) (.abs .bool (.bound 0))
        (.abs .bool (CanonicalTerm.equalityDB (.function .bool .bool) (.abs .bool (.bound 0)) (.abs .bool (.bound 0)))) := by
    simp [OpenTheory.SourceTerm.toDB, boundIndex_cons_same, CanonicalTerm.equalityDB, OpenTheory.Ty.equality]
  rw [hdb]
  exact .equalityDB boolToBool_toHOL (.abs OpenTheory.Ty.toHOL_bool (.bound .vz))
    (.abs OpenTheory.Ty.toHOL_bool
      (.equalityDB boolToBool_toHOL (.abs OpenTheory.Ty.toHOL_bool (.bound .vz))
        (.abs OpenTheory.Ty.toHOL_bool (.bound .vz))))

private theorem std_wterm_holFalseRedex (ρ : SymEnv) :
    ∃ (w : WTerm ρ holFalseRedex),
      TranslatesCompositionally [] w.canon.term .prop stdHolFalseRedexFormula := by
  let wId : WTerm ρ (.Abs (.Var nmP boolTy) (.Var nmP boolTy)) :=
    WTerm.mkAbs nmP boolTy (WTerm.mkVar ρ nmP boolTy)
  let wT := WTerm.mkSafeEq wId wId rfl
  let wConstT := WTerm.mkAbs nmX boolTy wT
  let wVarP : WTerm ρ (.Var nmP (mkFunTy boolTy boolTy)) :=
    WTerm.mkVar ρ nmP (mkFunTy boolTy boolTy)
  let wBody := WTerm.mkSafeEq wVarP wConstT rfl
  let wAll := WTerm.mkAbs nmP (mkFunTy boolTy boolTy) wBody
  let wRed : WTerm ρ holFalseRedex :=
    WTerm.mkComb wAll wId (destFunTy_eq_funParts_iff.mpr rfl) (tyEq_refl _)
  refine ⟨wRed, ?_⟩
  rw [← wRed.toDB_eq]
  have hsrc : toOTSource? ρ holFalseRedex = some
      (.app
        (.abs (toOTVarName nmP) (.function .bool .bool)
          (.app (.app (.const OpenTheory.Const.equality
            (.function (.function .bool .bool) (.function (.function .bool .bool) .bool)))
            (.var (toOTVarName nmP) (.function .bool .bool)))
            (.abs (toOTVarName nmX) .bool
              (.app (.app (.const OpenTheory.Const.equality
                (.function (.function .bool .bool) (.function (.function .bool .bool) .bool)))
                (.abs (toOTVarName nmP) .bool (.var (toOTVarName nmP) .bool)))
                (.abs (toOTVarName nmP) .bool (.var (toOTVarName nmP) .bool))))))
        (.abs (toOTVarName nmP) .bool (.var (toOTVarName nmP) .bool))) := by
    change toOTSource? ρ (.Comb
      (.Abs (.Var nmP (mkFunTy boolTy boolTy))
        (mkEqTerm (mkFunTy boolTy boolTy) (.Var nmP (mkFunTy boolTy boolTy))
          (.Abs (.Var nmX boolTy) (mkEqTerm (mkFunTy boolTy boolTy)
            (.Abs (.Var nmP boolTy) (.Var nmP boolTy))
            (.Abs (.Var nmP boolTy) (.Var nmP boolTy))))))
      (.Abs (.Var nmP boolTy) (.Var nmP boolTy))) = _
    simp [toOTSource?, toOTTy_mkFunTy, toOTTy_boolTy, ρ.eq_eq]
  have hsrc_eq : wRed.src = _ := Option.some.inj (wRed.toSrc.symm.trans hsrc)
  rw [hsrc_eq]
  have hdb : (OpenTheory.SourceTerm.app
      (.abs (toOTVarName nmP) (.function .bool .bool)
        (.app (.app (.const OpenTheory.Const.equality
          (.function (.function .bool .bool) (.function (.function .bool .bool) .bool)))
          (.var (toOTVarName nmP) (.function .bool .bool)))
          (.abs (toOTVarName nmX) .bool
            (.app (.app (.const OpenTheory.Const.equality
              (.function (.function .bool .bool) (.function (.function .bool .bool) .bool)))
              (.abs (toOTVarName nmP) .bool (.var (toOTVarName nmP) .bool)))
              (.abs (toOTVarName nmP) .bool (.var (toOTVarName nmP) .bool))))))
      (.abs (toOTVarName nmP) .bool (.var (toOTVarName nmP) .bool))).toDB [] =
      .app (.abs (.function .bool .bool)
        (CanonicalTerm.equalityDB (.function .bool .bool) (.bound 0)
          (.abs .bool (CanonicalTerm.equalityDB (.function .bool .bool) (.abs .bool (.bound 0)) (.abs .bool (.bound 0))))))
        (.abs .bool (.bound 0)) := by
    simp [OpenTheory.SourceTerm.toDB, boundIndex_cons_same, CanonicalTerm.equalityDB, OpenTheory.Ty.equality]
  rw [hdb]
  exact .app
    (.abs boolToBool_toHOL (.equalityDB boolToBool_toHOL (.bound .vz)
      (.abs OpenTheory.Ty.toHOL_bool
        (.equalityDB boolToBool_toHOL (.abs OpenTheory.Ty.toHOL_bool (.bound .vz))
          (.abs OpenTheory.Ty.toHOL_bool (.bound .vz))))))
    (.abs OpenTheory.Ty.toHOL_bool (.bound .vz))

private theorem std_not_models_holFalseFormula
    (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol) :
    ¬ M.models stdHolFalseFormula := by
  intro hm
  simp only [stdHolFalseFormula, equalityLambda, HOL.HenkinModel.models, HOL.PreModel.models,
    HOL.PreModel.denote, HOL.PreModel.extend, HOL.PreModel.Eqv] at hm
  have h0 := hm (ULift.up False) (M.prop_mem _)
  exact h0.mpr (fun _ _ => trivial)

private theorem std_not_models_holFalseRedexFormula
    (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol) :
    ¬ M.models stdHolFalseRedexFormula := by
  intro hm
  simp only [stdHolFalseRedexFormula, equalityLambda, HOL.HenkinModel.models, HOL.PreModel.models,
    HOL.PreModel.denote, HOL.PreModel.extend, HOL.PreModel.Eqv] at hm
  have h0 := hm (ULift.up False) (M.prop_mem _)
  exact h0.mpr (fun _ _ => trivial)

/-- **Headline Theorem 2 (`holModule_standard_never_emits_false`):**
A HOLR v1 replay accepted by `HOLLightKernel.module` under the `standard` policy
(with HOL Light's three standard axioms `ETA_AX`, `SELECT_AX`, `INFINITY_AX`, and zero extra
premises or phase restrictions) **never** emits a hypothesis-free theorem saying `False` —
neither pure core HOL Light falsity `holFalse` nor any α-equivalent term, nor the unreduced
`bool.ml` `F_DEF` encoding `holFalseRedex` nor any α-equivalent term. -/
theorem holModule_standard_never_emits_false (decoded : Decoded)
    {nr : BNat} {emitted : Thms}
    (hchk : CheckRel .standard decoded (.accepted nr emitted)) :
    ∀ th ∈ thmsToList emitted, th.asl = .tmnil →
      th.concl ≠ holFalse ∧
      namedOrder [] th.concl holFalse ≠ some .eq ∧
      th.concl ≠ holFalseRedex ∧
      namedOrder [] th.concl holFalseRedex ≠ some .eq := by
  obtain ⟨final, ρ, records, schemas, hasInd, hist, _, hem, hmod, _⟩ :=
    holModule_standard_sound_and_consistent decoded hchk
  have hM := hmod (fun _ => TypeFamilySemantics.Controls.natural.{0})
  intro th hm hasl
  obtain ⟨⟨wc⟩, seq, hseq, _⟩ := hem th hm
  have hconcl_canon : seq.concl = wc.canon := by
    have h1 := toOTSequent?_eq_some (th := th) wc
    exact congrArg OpenTheory.Sequent.concl (Option.some.inj (hseq.symm.trans h1))
  have hno_alpha : ∀ {bad : HTerm} {F : HOL.ClosedFormula OpenTheory.Symbol}
      (wb : WTerm ρ bad),
      TranslatesCompositionally [] wb.canon.term .prop F →
      ¬ (StandardHistory.model corePrimitives hist
          (fun _ => TypeFamilySemantics.Controls.natural.{0})).models F →
      namedOrder [] th.concl bad ≠ some .eq := by
    intro bad F wb htr hnot hord
    have hceq : wc.canon = wb.canon := (namedOrder_eq_iff_canon_eq wc wb).mp hord
    have htr_seq : TranslatesCompositionally [] seq.concl.term .prop F := by
      rw [hconcl_canon, hceq]; exact htr
    exact hnot (hM.2.2.2 th hm hasl seq F hseq htr_seq)
  obtain ⟨wF, htrF⟩ := std_wterm_holFalse ρ
  obtain ⟨wR, htrR⟩ := std_wterm_holFalseRedex ρ
  have hnaF := hno_alpha wF htrF (std_not_models_holFalseFormula _)
  have hnaR := hno_alpha wR htrR (std_not_models_holFalseRedexFormula _)
  refine ⟨?_, hnaF, ?_, hnaR⟩
  · intro heq
    have wcF : WTerm ρ holFalse := heq ▸ wc
    have hord := (namedOrder_eq_iff_canon_eq wcF wF).mpr (wcF.canon_unique wF)
    rw [heq] at hnaF; exact hnaF hord
  · intro heq
    have wcR : WTerm ρ holFalseRedex := heq ▸ wc
    have hord := (namedOrder_eq_iff_canon_eq wcR wR).mpr (wcR.canon_unique wR)
    rw [heq] at hnaR; exact hnaR hord

/-- **Headline Theorem 3 (`holModule_standard_never_emits_defined_false`):**
If an accepted `standard`-policy HOLR v1 stream emits `|- f = holFalse` (or `|- f = holFalseRedex`,
e.g., via `NEW_DEFINITION` or derived from HOL Light's `T_DEF`/`FORALL_DEF`/`F_DEF`), then it
cannot also emit `|- f` (or any α-equivalent theorem) with empty hypotheses. -/
theorem holModule_standard_never_emits_defined_false (decoded : Decoded)
    {nr : BNat} {emitted : Thms}
    (hchk : CheckRel .standard decoded (.accepted nr emitted))
    {f : HTerm} {thEq thF : HThm}
    (hmemEq : thEq ∈ thmsToList emitted) (haslEq : thEq.asl = .tmnil)
    (hconclEq : thEq.concl = mkEqTerm boolTy f holFalse ∨
                thEq.concl = mkEqTerm boolTy f holFalseRedex)
    (hmemF : thF ∈ thmsToList emitted) (haslF : thF.asl = .tmnil)
    (hconclF : namedOrder [] thF.concl f = some .eq) :
    False := by
  obtain ⟨final, ρ, records, schemas, hasInd, hist, _, hem, hmod, _⟩ :=
    holModule_standard_sound_and_consistent decoded hchk
  have hM := hmod (fun _ => TypeFamilySemantics.Controls.natural.{0})
  let M := StandardHistory.model corePrimitives hist (fun _ => TypeFamilySemantics.Controls.natural.{0})
  obtain ⟨⟨wcEq⟩, seqEq, hseqEq, _⟩ := hem thEq hmemEq
  obtain ⟨⟨wcF⟩, seqF, hseqF, hprovF⟩ := hem thF hmemF
  obtain ⟨fF, htrF, _⟩ := (translatedProvable_iff_compositionallyProvable _ _).mp hprovF
  have hM_F : M.models fF := hM.2.2.2 thF hmemF haslF seqF fF hseqF htrF
  have hconclEq_canon : seqEq.concl = wcEq.canon := by
    have h1 := toOTSequent?_eq_some (th := thEq) wcEq
    exact congrArg OpenTheory.Sequent.concl (Option.some.inj (hseqEq.symm.trans h1))
  have hconclF_canon : seqF.concl = wcF.canon := by
    have h1 := toOTSequent?_eq_some (th := thF) wcF
    exact congrArg OpenTheory.Sequent.concl (Option.some.inj (hseqF.symm.trans h1))
  have handle : ∀ {bad : HTerm} {badF : HOL.ClosedFormula OpenTheory.Symbol}
      (wbad : WTerm ρ bad), wbad.htype = boolTy →
      thEq.concl = mkEqTerm boolTy f bad →
      TranslatesCompositionally [] wbad.canon.term .prop badF →
      ¬ M.models badF → False := by
    intro bad badF wbad hwbad_bool hceq htrBad hnotBad
    let heq_w : WTerm ρ (mkEqTerm boolTy f bad) := hceq ▸ wcEq
    obtain ⟨wf, wbad', hfb, _, _⟩ := heq_w.destEq ⟨boolTy, rfl⟩
    have hcanon_f : wcF.canon = wf.canon := (namedOrder_eq_iff_canon_eq wcF wf).mp hconclF
    have htr_f : TranslatesCompositionally [] wf.canon.term .prop fF := by
      rw [← hcanon_f, ← hconclF_canon]; exact htrF
    have hwf_bool : wf.htype = boolTy :=
      hfb.trans ((toOTTy_injective ρ wbad'.htype wbad.htype
        (wbad'.ty_eq.symm.trans ((congrArg CanonicalTerm.ty (wbad'.canon_unique wbad)).trans wbad.ty_eq))).trans hwbad_bool)
    let hweq_mk : WTerm ρ (mkEqTerm boolTy f bad) := hwf_bool ▸ WTerm.mkSafeEq wf wbad' hfb
    have heq_canon : seqEq.concl.term = CanonicalTerm.equalityDB .bool wf.canon.term wbad.canon.term := by
      have hcast_eq : ∀ {a b : HTerm} (h : a = b) (w : WTerm ρ a), (h ▸ w : WTerm ρ b).canon = w.canon := by
        intro a b h w; subst h; rfl
      have h0 : wcEq.canon = heq_w.canon := (hcast_eq hceq wcEq).symm
      have h1 : heq_w.canon = hweq_mk.canon := heq_w.canon_unique hweq_mk
      have h2 : hweq_mk.canon.term = CanonicalTerm.equalityDB wf.canon.ty wf.canon.term wbad'.canon.term := by
        have hcast_ty : ∀ {t1 t2 : HTy} (ht : t1 = t2) (w : WTerm ρ (mkEqTerm t1 f bad)),
            (ht ▸ w : WTerm ρ (mkEqTerm t2 f bad)).canon = w.canon := by
          intro t1 t2 ht w; subst ht; rfl
        have hc := hcast_ty hwf_bool (WTerm.mkSafeEq wf wbad' hfb)
        rw [show hweq_mk.canon = (WTerm.mkSafeEq wf wbad' hfb).canon from hc]
        exact (WTerm.mkSafeEq_semantics wf wbad' hfb).2
      have h3 : wbad'.canon = wbad.canon := wbad'.canon_unique wbad
      rw [hconclEq_canon, h0, h1, h2, h3, wf.ty_eq, hwf_bool, toOTTy_boolTy]
    have htrEq : TranslatesCompositionally [] seqEq.concl.term .prop
        (.app (.app (equalityLambda .prop) fF) badF) := by
      rw [heq_canon]; exact .equalityDB OpenTheory.Ty.toHOL_bool htr_f htrBad
    have hM_Eq : M.models (.app (.app (equalityLambda .prop) fF) badF) :=
      hM.2.2.2 thEq hmemEq haslEq seqEq _ hseqEq htrEq
    have hiff : M.models fF ↔ M.models badF := by
      simpa [equalityLambda, HOL.HenkinModel.models, HOL.PreModel.models,
        HOL.PreModel.denote, HOL.PreModel.extend, HOL.PreModel.Eqv] using hM_Eq
    exact hnotBad (hiff.mp hM_F)
  rcases hconclEq with h1 | h2
  · obtain ⟨wF, htrBad⟩ := std_wterm_holFalse ρ
    have hwF_bool : wF.htype = boolTy := wterm_typeOf_eq wF (by decide)
    exact handle wF hwF_bool h1 htrBad (std_not_models_holFalseFormula M)
  · obtain ⟨wR, htrBad⟩ := std_wterm_holFalseRedex ρ
    have hwR_bool : wR.htype = boolTy := wterm_typeOf_eq wR (by decide)
    exact handle wR hwR_bool h2 htrBad (std_not_models_holFalseRedexFormula M)

/-! ## Section 6: Positive & Negative Controls and Axiom Audit -/

namespace Controls

/-- Computable single-record executor covering all record constructors used by the controls,
sound with respect to `ExecRel`. -/
def execCtrl? (rp : Replay) : Record → Option Exec
  | .name s =>
      some (.ok ⟨rp.kern, ⟨tablePut rp.tables.names (.ok (.name s)),
        rp.tables.types, rp.tables.terms, rp.tables.thms⟩, rp.book⟩)
  | .tyvar n =>
      match getName? rp.tables n with
      | some s => some (.ok (putType rp (.Tyvar s)))
      | none => none
  | .tyapp n ns =>
      match getName? rp.tables n, getTypes? rp.tables ns with
      | some s, some args => some (execTy (mkType rp.kern.thy s args) rp)
      | _, _ => none
  | .var n y =>
      match getName? rp.tables n, getType? rp.tables y with
      | some s, some ty => some (.ok (putTerm rp (.Var s ty)))
      | _, _ => none
  | .const n y =>
      match getName? rp.tables n, getType? rp.tables y with
      | some s, some ty => some (execTm (mkConstAt rp.kern.thy s ty) rp)
      | _, _ => none
  | .comb f x =>
      match getTerm? rp.tables f, getTerm? rp.tables x with
      | some ft, some xt =>
        match mkComb? ft xt with
        | some tr => some (execTm tr rp)
        | none => none
      | _, _ => none
  | .abs v x =>
      match getTerm? rp.tables v, getTerm? rp.tables x with
      | some vt, some xt => some (execTm (mkAbs vt xt) rp)
      | _, _ => none
  | .newType n k =>
      match getName? rp.tables n with
      | some s =>
        match newType rp.kern.thy s k with
        | .ok thy2 => some (.ok ⟨⟨thy2, rp.kern.pol, stdAfterNewType rp.kern.std s k⟩, rp.tables, rp.book⟩)
        | .fail r => some (.refused .refused r)
      | none => none
  | .newConstant n y =>
      match getName? rp.tables n, getType? rp.tables y with
      | some s, some ty =>
        match newConstant rp.kern.thy s ty with
        | .ok thy2 => some (.ok ⟨⟨thy2, rp.kern.pol, stdAfterNewConstant rp.kern.std s ty⟩, rp.tables, rp.book⟩)
        | .fail r => some (.refused .refused r)
      | _, _ => none
  | .newAxiom t =>
      match getTerm? rp.tables t with
      | some x =>
        match newAxiom? rp.kern.thy x with
        | some (.fail r) => some (.refused .refused r)
        | some (.ok thy2 th) =>
          match rp.kern.pol with
          | .sealed => some (.refused .policy .axiomPolicy)
          | .openPol =>
            some (.ok (putThm ⟨⟨thy2, rp.kern.pol, rp.kern.std⟩, rp.tables, rp.book⟩ th
              (.cons rp.tables.thms.next .nil)))
          | .standard =>
            match stdAxiom rp.kern.std x with
            | .yes =>
              some (.ok (putThm ⟨⟨thy2, rp.kern.pol, rp.kern.std⟩, rp.tables, rp.book⟩ th
                (.cons rp.tables.thms.next .nil)))
            | .no => some (.refused .policy .axiomPolicy)
        | none => none
      | none => none
  | .newDefinition t =>
      match getTerm? rp.tables t with
      | some x =>
        match newBasicDefinition? rp.kern.thy x with
        | some (.ok thy2 th) =>
          some (.ok (putThm ⟨⟨thy2, rp.kern.pol, stdAfterNewDefinition rp.kern.std x⟩, rp.tables, rp.book⟩ th .nil))
        | some (.fail r) => some (.refused .refused r)
        | none => none
      | none => none
  | .emit h =>
      match getThm? rp.tables h with
      | some (th, _) =>
        some (.ok ⟨rp.kern, rp.tables,
          ⟨rp.book.mode, rp.book.lastref, .cons th rp.book.emitted, rp.book.labels, rp.book.nrec, rp.book.nfailed⟩⟩)
      | none => none
  | _ => none

theorem execCtrl?_sound {rp : Replay} {r : Record} {e : Exec}
    (h : execCtrl? rp r = some e) : ExecRel rp r e := by
  cases r with
  | name s => simp [execCtrl?] at h; subst h; exact .name
  | tyvar n =>
    simp only [execCtrl?] at h
    cases hn : getName? rp.tables n with
    | none => simp [hn] at h
    | some s => simp only [hn, Option.some.injEq] at h; subst h; exact .tyvar hn
  | tyapp n ns =>
    simp only [execCtrl?] at h
    cases hn : getName? rp.tables n with
    | none => simp [hn] at h
    | some s =>
      cases hns : getTypes? rp.tables ns with
      | none => simp [hn, hns] at h
      | some args => simp only [hn, hns, Option.some.injEq] at h; subst h; exact .tyapp hn hns
  | var n y =>
    simp only [execCtrl?] at h
    cases hn : getName? rp.tables n with
    | none => simp [hn] at h
    | some s =>
      cases hy : getType? rp.tables y with
      | none => simp [hn, hy] at h
      | some ty => simp only [hn, hy, Option.some.injEq] at h; subst h; exact .var hn hy
  | const n y =>
    simp only [execCtrl?] at h
    cases hn : getName? rp.tables n with
    | none => simp [hn] at h
    | some s =>
      cases hy : getType? rp.tables y with
      | none => simp [hn, hy] at h
      | some ty => simp only [hn, hy, Option.some.injEq] at h; subst h; exact .const hn hy
  | comb f x =>
    simp only [execCtrl?] at h
    cases hf : getTerm? rp.tables f with
    | none => simp [hf] at h
    | some ft =>
      cases hx : getTerm? rp.tables x with
      | none => simp [hf, hx] at h
      | some xt =>
        simp only [hf, hx] at h
        cases hmk : mkComb? ft xt with
        | none => simp [hmk] at h
        | some tr => simp only [hmk, Option.some.injEq] at h; subst h; exact .comb hf hx hmk
  | abs v x =>
    simp only [execCtrl?] at h
    cases hv : getTerm? rp.tables v with
    | none => simp [hv] at h
    | some vt =>
      cases hx : getTerm? rp.tables x with
      | none => simp [hv, hx] at h
      | some xt => simp only [hv, hx, Option.some.injEq] at h; subst h; exact .abs hv hx
  | newType n k =>
    simp only [execCtrl?] at h
    cases hn : getName? rp.tables n with
    | none => simp [hn] at h
    | some s =>
      simp only [hn] at h
      cases hnt : newType rp.kern.thy s k with
      | ok thy2 => simp only [hnt, Option.some.injEq] at h; subst h; exact .newTypeOk hn hnt
      | fail rs => simp only [hnt, Option.some.injEq] at h; subst h; exact .newTypeFail hn hnt
  | newConstant n y =>
    simp only [execCtrl?] at h
    cases hn : getName? rp.tables n with
    | none => simp [hn] at h
    | some s =>
      cases hy : getType? rp.tables y with
      | none => simp [hn, hy] at h
      | some ty =>
        simp only [hn, hy] at h
        cases hnc : newConstant rp.kern.thy s ty with
        | ok thy2 => simp only [hnc, Option.some.injEq] at h; subst h; exact .newConstantOk hn hy hnc
        | fail rs => simp only [hnc, Option.some.injEq] at h; subst h; exact .newConstantFail hn hy hnc
  | newAxiom t =>
    simp only [execCtrl?] at h
    cases ht : getTerm? rp.tables t with
    | none => simp [ht] at h
    | some x =>
      simp only [ht] at h
      cases hna : newAxiom? rp.kern.thy x with
      | none => simp [hna] at h
      | some res =>
        cases res with
        | fail rs => simp only [hna, Option.some.injEq] at h; subst h; exact .newAxiomFail ht hna
        | ok thy2 th =>
          simp only [hna] at h
          cases hp : rp.kern.pol with
          | sealed => simp only [hp, Option.some.injEq] at h; subst h; exact .newAxiomSealed ht hna hp
          | openPol =>
            simp only [hp, Option.some.injEq] at h; subst h
            simpa [hp] using (ExecRel.newAxiomOpen ht hna hp)
          | standard =>
            simp only [hp] at h
            cases hst : stdAxiom rp.kern.std x with
            | yes =>
              simp only [hst, Option.some.injEq] at h; subst h
              simpa [hp] using (ExecRel.newAxiomStandardOk ht hna hp hst)
            | no => simp only [hst, Option.some.injEq] at h; subst h; exact .newAxiomStandardFail ht hna hp hst
  | newDefinition t =>
    simp only [execCtrl?] at h
    cases ht : getTerm? rp.tables t with
    | none => simp [ht] at h
    | some x =>
      simp only [ht] at h
      cases hnd : newBasicDefinition? rp.kern.thy x with
      | none => simp [hnd] at h
      | some res =>
        cases res with
        | ok thy2 th => simp only [hnd, Option.some.injEq] at h; subst h; exact .newDefinitionOk ht hnd
        | fail rs => simp only [hnd, Option.some.injEq] at h; subst h; exact .newDefinitionFail ht hnd
  | emit ht =>
    simp only [execCtrl?] at h
    cases hg : getThm? rp.tables ht with
    | none => simp [hg] at h
    | some p =>
      rcases p with ⟨th, d⟩
      simp only [hg, Option.some.injEq] at h; subst h; exact .emit hg
  | _ => simp [execCtrl?] at h

/-- Computable strict-mode stream runner, sound with respect to `RunRel`. -/
def runCtrl? (rp : Replay) : Records → Option Verdict
  | .nil => some (finish rp)
  | .cons r rest =>
    match validate rp.tables r with
    | .valid =>
      match execCtrl? rp r with
      | some (.ok rp2) => runCtrl? (commitOk rp2) rest
      | some (.refused k rs) =>
        match rp.book.mode with
        | .strict => some (.refused k rs rp.book.nrec)
        | .probe => none
      | _ => none
    | _ => none

theorem runCtrl?_sound {rp : Replay} {rs : Records} {v : Verdict}
    (h : runCtrl? rp rs = some v) : RunRel rp rs .ok v := by
  induction rs generalizing rp with
  | nil =>
    simp only [runCtrl?, Option.some.injEq] at h; subst h; exact .nilOk
  | cons r rest ih =>
    simp only [runCtrl?] at h
    cases hv : validate rp.tables r with
    | invalid _ => simp [hv] at h
    | depfail => simp [hv] at h
    | valid =>
      simp only [hv] at h
      cases hex : execCtrl? rp r with
      | none => simp [hex] at h
      | some e =>
        cases e with
        | ok rp2 =>
          simp only [hex] at h
          exact .consContinue (.ok hv (execCtrl?_sound hex)) (ih h)
        | refused k reason =>
          simp only [hex] at h
          cases hm : rp.book.mode with
          | probe => simp [hm] at h
          | strict =>
            simp only [hm, Option.some.injEq] at h; subst h
            exact .consStop (.refusedStrict hv (execCtrl?_sound hex) hm)
        | checkFailed => simp [hex] at h
        | malformed _ => simp [hex] at h

private theorem accepted_length_of_runCtrl? {host pol : Policy} {rs : Records} {k : Nat}
    (h : (match runCtrl? (initialReplay (policyMax host pol) .strict) rs with
          | some (.accepted _ em) => (thmsToList em).length == k
          | _ => false) = true) :
    ∃ nr emitted, CheckRel host ⟨rs, .ok pol .strict, .ok⟩ (.accepted nr emitted) ∧
      (thmsToList emitted).length = k := by
  cases hrun : runCtrl? (initialReplay (policyMax host pol) .strict) rs with
  | none => simp [hrun] at h
  | some v =>
    cases v with
    | accepted nr em =>
      simp only [hrun, beq_iff_eq] at h
      exact ⟨nr, em, .ok (runCtrl?_sound hrun), h⟩
    | _ => simp [hrun] at h

private theorem refused_policy_axiom_of_runCtrl? {host pol : Policy} {rs : Records}
    (h : (match runCtrl? (initialReplay (policyMax host pol) .strict) rs with
          | some (.refused .policy .axiomPolicy _) => true
          | _ => false) = true) :
    ∃ idx, CheckRel host ⟨rs, .ok pol .strict, .ok⟩ (.refused .policy .axiomPolicy idx) := by
  cases hrun : runCtrl? (initialReplay (policyMax host pol) .strict) rs with
  | none => simp [hrun] at h
  | some v =>
    cases v with
    | refused st why idx =>
      cases st <;> cases why <;> simp [hrun] at h
      exact ⟨idx, .ok (runCtrl?_sound hrun)⟩
    | _ => simp [hrun] at h

/-- Lightweight pure builder for HOLR v1 control streams (tracks next table ids automatically). -/
structure StreamBuilder where
  revRecs : List Record := []
  nName : Nat := 0
  nType : Nat := 0
  nTerm : Nat := 0
  nThm : Nat := 0

namespace StreamBuilder

def toRecords (b : StreamBuilder) : Records :=
  b.revRecs.reverse.foldr Records.cons Records.nil

def pushName (s : Str) (b : StreamBuilder) : BNat × StreamBuilder :=
  (RuleModulePrimitives.enc b.nName, { b with revRecs := .name s :: b.revRecs, nName := b.nName + 1 })

def pushTyvar (nId : BNat) (b : StreamBuilder) : BNat × StreamBuilder :=
  (RuleModulePrimitives.enc b.nType, { b with revRecs := .tyvar nId :: b.revRecs, nType := b.nType + 1 })

def pushTyapp (nId : BNat) (args : Ids) (b : StreamBuilder) : BNat × StreamBuilder :=
  (RuleModulePrimitives.enc b.nType, { b with revRecs := .tyapp nId args :: b.revRecs, nType := b.nType + 1 })

def pushVar (nId yId : BNat) (b : StreamBuilder) : BNat × StreamBuilder :=
  (RuleModulePrimitives.enc b.nTerm, { b with revRecs := .var nId yId :: b.revRecs, nTerm := b.nTerm + 1 })

def pushConst (nId yId : BNat) (b : StreamBuilder) : BNat × StreamBuilder :=
  (RuleModulePrimitives.enc b.nTerm, { b with revRecs := .const nId yId :: b.revRecs, nTerm := b.nTerm + 1 })

def pushComb (fId xId : BNat) (b : StreamBuilder) : BNat × StreamBuilder :=
  (RuleModulePrimitives.enc b.nTerm, { b with revRecs := .comb fId xId :: b.revRecs, nTerm := b.nTerm + 1 })

def pushAbs (vId xId : BNat) (b : StreamBuilder) : BNat × StreamBuilder :=
  (RuleModulePrimitives.enc b.nTerm, { b with revRecs := .abs vId xId :: b.revRecs, nTerm := b.nTerm + 1 })

def pushNewType (nId k : BNat) (b : StreamBuilder) : StreamBuilder :=
  { b with revRecs := .newType nId k :: b.revRecs }

def pushNewConstant (nId yId : BNat) (b : StreamBuilder) : StreamBuilder :=
  { b with revRecs := .newConstant nId yId :: b.revRecs }

def pushNewDefinition (tId : BNat) (b : StreamBuilder) : BNat × StreamBuilder :=
  (RuleModulePrimitives.enc b.nThm, { b with revRecs := .newDefinition tId :: b.revRecs, nThm := b.nThm + 1 })

def pushNewAxiom (tId : BNat) (b : StreamBuilder) : BNat × StreamBuilder :=
  (RuleModulePrimitives.enc b.nThm, { b with revRecs := .newAxiom tId :: b.revRecs, nThm := b.nThm + 1 })

def pushEmit (hId : BNat) (b : StreamBuilder) : StreamBuilder :=
  { b with revRecs := .emit hId :: b.revRecs }

def pushFunTy (funNm d r : BNat) (b : StreamBuilder) : BNat × StreamBuilder :=
  b.pushTyapp funNm (.cons d (.cons r .nil))

def pushEq (funNm eqNm tyId lId rId : BNat) (b : StreamBuilder) (boolTyId : BNat) : BNat × StreamBuilder :=
  let (tyToBool, b) := b.pushFunTy funNm tyId boolTyId
  let (eqTyId, b) := b.pushFunTy funNm tyId tyToBool
  let (cEq, b) := b.pushConst eqNm eqTyId
  let (c1, b) := b.pushComb cEq lId
  b.pushComb c1 rId

end StreamBuilder

/-- Shared name and type IDs for building the 9-definition + 3-axiom standard stream cleanly. -/
private structure StdStreamIds where
  nBool : BNat
  nFun : BNat
  nEq : BNat
  nA : BNat
  nB : BNat
  nT : BNat
  nAnd : BNat
  nImp : BNat
  nAll : BNat
  nEx : BNat
  nF : BNat
  nNeg : BNat
  nOneOne : BNat
  nOnto : BNat
  nAt : BNat
  nInd : BNat
  nP : BNat
  nQ : BNat
  nFSmall : BNat
  nBigP : BNat
  nX : BNat
  nTSmall : BNat
  nX1 : BNat
  nX2 : BNat
  nY : BNat
  nG1 : BNat
  nG2 : BNat
  tyBool : BNat
  tyBB : BNat
  tyBBB : BNat
  tyA : BNat
  tyB : BNat
  tyAB : BNat
  tyAllA : BNat
  tyAllB : BNat
  tyFAB : BNat
  tyPredFAB : BNat
  tyBB2 : BNat
  tyAllB2 : BNat
  tyBBBF : BNat

private def pushStdHeader (b : StreamBuilder) : StdStreamIds × StreamBuilder :=
  let (nBool, b) := b.pushName nmBool
  let (nFun, b) := b.pushName nmFun
  let (nEq, b) := b.pushName nmEq
  let (nA, b) := b.pushName nmA
  let (nB, b) := b.pushName nmB
  let (nT, b) := b.pushName nmT
  let (nAnd, b) := b.pushName nmAnd
  let (nImp, b) := b.pushName nmImp
  let (nAll, b) := b.pushName nmAll
  let (nEx, b) := b.pushName nmEx
  let (nF, b) := b.pushName nmF
  let (nNeg, b) := b.pushName nmNeg
  let (nOneOne, b) := b.pushName nmOneOne
  let (nOnto, b) := b.pushName nmOnto
  let (nAt, b) := b.pushName nmAt
  let (nInd, b) := b.pushName nmInd
  let (nP, b) := b.pushName nmP
  let (nQ, b) := b.pushName nmQ
  let (nFSmall, b) := b.pushName nmFSmall
  let (nBigP, b) := b.pushName nmBigP
  let (nX, b) := b.pushName nmX
  let (nTSmall, b) := b.pushName nmTSmall
  let (nX1, b) := b.pushName nmX1
  let (nX2, b) := b.pushName nmX2
  let (nY, b) := b.pushName nmY
  let (nG1, b) := b.pushName nmG2064
  let (nG2, b) := b.pushName nmG2069
  let (tyBool, b) := b.pushTyapp nBool .nil
  let (tyBB, b) := b.pushFunTy nFun tyBool tyBool
  let (tyBBB, b) := b.pushFunTy nFun tyBool tyBB
  let (tyA, b) := b.pushTyvar nA
  let (tyB, b) := b.pushTyvar nB
  let (tyAB, b) := b.pushFunTy nFun tyA tyBool
  let (tyAllA, b) := b.pushFunTy nFun tyAB tyBool
  let (tyAllB, b) := b.pushFunTy nFun tyBB tyBool
  let (tyFAB, b) := b.pushFunTy nFun tyA tyB
  let (tyPredFAB, b) := b.pushFunTy nFun tyFAB tyBool
  let (tyBB2, b) := b.pushFunTy nFun tyB tyBool
  let (tyAllB2, b) := b.pushFunTy nFun tyBB2 tyBool
  let (tyBBBF, b) := b.pushFunTy nFun tyBBB tyBool
  (⟨nBool, nFun, nEq, nA, nB, nT, nAnd, nImp, nAll, nEx, nF, nNeg, nOneOne, nOnto, nAt, nInd,
    nP, nQ, nFSmall, nBigP, nX, nTSmall, nX1, nX2, nY, nG1, nG2,
    tyBool, tyBB, tyBBB, tyA, tyB, tyAB, tyAllA, tyAllB, tyFAB, tyPredFAB, tyBB2, tyAllB2, tyBBBF⟩, b)

private structure StdDefTerms where
  vP : BNat
  vQ : BNat
  vBigP : BNat
  vX : BNat
  idBool : BNat
  cT : BNat
  cAnd : BNat
  cImp : BNat
  cAllA : BNat
  cAllB : BNat
  impPx : BNat

private def pushStdDefs1to5 (ids : StdStreamIds) (b : StreamBuilder) : StdDefTerms × StreamBuilder :=
  -- 1. NEW_DEFINITION T
  let (vP, b) := b.pushVar ids.nP ids.tyBool
  let (idBool, b) := b.pushAbs vP vP
  let (rhsT, b) := b.pushEq ids.nFun ids.nEq ids.tyBB idBool idBool ids.tyBool
  let (vT, b) := b.pushVar ids.nT ids.tyBool
  let (defT, b) := b.pushEq ids.nFun ids.nEq ids.tyBool vT rhsT ids.tyBool
  let (_, b) := b.pushNewDefinition defT
  -- 2. NEW_DEFINITION /\
  let (cT, b) := b.pushConst ids.nT ids.tyBool
  let (vQ, b) := b.pushVar ids.nQ ids.tyBool
  let (vF, b) := b.pushVar ids.nFSmall ids.tyBBB
  let (fp, b) := b.pushComb vF vP
  let (fpq, b) := b.pushComb fp vQ
  let (lhsAnd, b) := b.pushAbs vF fpq
  let (fT, b) := b.pushComb vF cT
  let (fTT, b) := b.pushComb fT cT
  let (rhsAndIn, b) := b.pushAbs vF fTT
  let (eqAnd, b) := b.pushEq ids.nFun ids.nEq ids.tyBBBF lhsAnd rhsAndIn ids.tyBool
  let (lamQAnd, b) := b.pushAbs vQ eqAnd
  let (rhsAnd, b) := b.pushAbs vP lamQAnd
  let (vAnd, b) := b.pushVar ids.nAnd ids.tyBBB
  let (defAnd, b) := b.pushEq ids.nFun ids.nEq ids.tyBBB vAnd rhsAnd ids.tyBool
  let (_, b) := b.pushNewDefinition defAnd
  -- 3. NEW_DEFINITION ==>
  let (cAnd, b) := b.pushConst ids.nAnd ids.tyBBB
  let (andP, b) := b.pushComb cAnd vP
  let (andPQ, b) := b.pushComb andP vQ
  let (eqImp, b) := b.pushEq ids.nFun ids.nEq ids.tyBool andPQ vP ids.tyBool
  let (lamQImp, b) := b.pushAbs vQ eqImp
  let (rhsImp, b) := b.pushAbs vP lamQImp
  let (vImp, b) := b.pushVar ids.nImp ids.tyBBB
  let (defImp, b) := b.pushEq ids.nFun ids.nEq ids.tyBBB vImp rhsImp ids.tyBool
  let (_, b) := b.pushNewDefinition defImp
  -- 4. NEW_DEFINITION !
  let (vBigP, b) := b.pushVar ids.nBigP ids.tyAB
  let (vX, b) := b.pushVar ids.nX ids.tyA
  let (constT, b) := b.pushAbs vX cT
  let (eqAll, b) := b.pushEq ids.nFun ids.nEq ids.tyAB vBigP constT ids.tyBool
  let (rhsAll, b) := b.pushAbs vBigP eqAll
  let (vAll, b) := b.pushVar ids.nAll ids.tyAllA
  let (defAll, b) := b.pushEq ids.nFun ids.nEq ids.tyAllA vAll rhsAll ids.tyBool
  let (_, b) := b.pushNewDefinition defAll
  -- 5. NEW_DEFINITION ?
  let (cAllB, b) := b.pushConst ids.nAll ids.tyAllB
  let (cAllA, b) := b.pushConst ids.nAll ids.tyAllA
  let (cImp, b) := b.pushConst ids.nImp ids.tyBBB
  let (px, b) := b.pushComb vBigP vX
  let (impPx, b) := b.pushComb cImp px
  let (impPxQ, b) := b.pushComb impPx vQ
  let (lamXEx, b) := b.pushAbs vX impPxQ
  let (allXEx, b) := b.pushComb cAllA lamXEx
  let (impAll, b) := b.pushComb cImp allXEx
  let (impAllQ, b) := b.pushComb impAll vQ
  let (lamQEx, b) := b.pushAbs vQ impAllQ
  let (allQEx, b) := b.pushComb cAllB lamQEx
  let (rhsEx, b) := b.pushAbs vBigP allQEx
  let (vEx, b) := b.pushVar ids.nEx ids.tyAllA
  let (defEx, b) := b.pushEq ids.nFun ids.nEq ids.tyAllA vEx rhsEx ids.tyBool
  let (_, b) := b.pushNewDefinition defEx
  (⟨vP, vQ, vBigP, vX, idBool, cT, cAnd, cImp, cAllA, cAllB, impPx⟩, b)

private def pushStdDefs6to9 (ids : StdStreamIds) (t : StdDefTerms) (b : StreamBuilder) : StreamBuilder :=
  -- 6. NEW_DEFINITION F
  let (rhsF, b) := b.pushComb t.cAllB t.idBool
  let (vFConst, b) := b.pushVar ids.nF ids.tyBool
  let (defF, b) := b.pushEq ids.nFun ids.nEq ids.tyBool vFConst rhsF ids.tyBool
  let (_, b) := b.pushNewDefinition defF
  -- 7. NEW_DEFINITION ~
  let (cF, b) := b.pushConst ids.nF ids.tyBool
  let (impP, b) := b.pushComb t.cImp t.vP
  let (impPF, b) := b.pushComb impP cF
  let (rhsNeg, b) := b.pushAbs t.vP impPF
  let (vNeg, b) := b.pushVar ids.nNeg ids.tyBB
  let (defNeg, b) := b.pushEq ids.nFun ids.nEq ids.tyBB vNeg rhsNeg ids.tyBool
  let (_, b) := b.pushNewDefinition defNeg
  -- 8. NEW_DEFINITION ONE_ONE
  let (vG1, b) := b.pushVar ids.nG1 ids.tyFAB
  let (vX1, b) := b.pushVar ids.nX1 ids.tyA
  let (vX2, b) := b.pushVar ids.nX2 ids.tyA
  let (gx1, b) := b.pushComb vG1 vX1
  let (gx2, b) := b.pushComb vG1 vX2
  let (eqG, b) := b.pushEq ids.nFun ids.nEq ids.tyB gx1 gx2 ids.tyBool
  let (eqX, b) := b.pushEq ids.nFun ids.nEq ids.tyA vX1 vX2 ids.tyBool
  let (impG, b) := b.pushComb t.cImp eqG
  let (impGX, b) := b.pushComb impG eqX
  let (lamX2, b) := b.pushAbs vX2 impGX
  let (allX2, b) := b.pushComb t.cAllA lamX2
  let (lamX1, b) := b.pushAbs vX1 allX2
  let (allX1, b) := b.pushComb t.cAllA lamX1
  let (rhsOO, b) := b.pushAbs vG1 allX1
  let (vOO, b) := b.pushVar ids.nOneOne ids.tyPredFAB
  let (defOO, b) := b.pushEq ids.nFun ids.nEq ids.tyPredFAB vOO rhsOO ids.tyBool
  let (_, b) := b.pushNewDefinition defOO
  -- 9. NEW_DEFINITION ONTO
  let (cAllB2, b) := b.pushConst ids.nAll ids.tyAllB2
  let (cExA, b) := b.pushConst ids.nEx ids.tyAllA
  let (vG2, b) := b.pushVar ids.nG2 ids.tyFAB
  let (vY, b) := b.pushVar ids.nY ids.tyB
  let (gx, b) := b.pushComb vG2 t.vX
  let (eqYGx, b) := b.pushEq ids.nFun ids.nEq ids.tyB vY gx ids.tyBool
  let (lamXOn, b) := b.pushAbs t.vX eqYGx
  let (exXOn, b) := b.pushComb cExA lamXOn
  let (lamYOn, b) := b.pushAbs vY exXOn
  let (allYOn, b) := b.pushComb cAllB2 lamYOn
  let (rhsOn, b) := b.pushAbs vG2 allYOn
  let (vOn, b) := b.pushVar ids.nOnto ids.tyPredFAB
  let (defOn, b) := b.pushEq ids.nFun ids.nEq ids.tyPredFAB vOn rhsOn ids.tyBool
  let (_, b) := b.pushNewDefinition defOn
  b

private def pushPostDefPrimsAndAxioms (ids : StdStreamIds) (t : StdDefTerms) (b : StreamBuilder) : StreamBuilder :=
  -- Post-definition primitives (unrestricted interleaving!): NEW_CONSTANT "@" + NEW_TYPE "ind" 0
  let (tyChoice, b) := b.pushFunTy ids.nFun ids.tyAB ids.tyA
  let b := b.pushNewConstant ids.nAt tyChoice
  let b := b.pushNewType ids.nInd .nz
  -- Axiom 1: ETA_AX
  let (tyEta, b) := b.pushFunTy ids.nFun ids.tyPredFAB ids.tyBool
  let (cAllEta, b) := b.pushConst ids.nAll tyEta
  let (vTSm, b) := b.pushVar ids.nTSmall ids.tyFAB
  let (tx, b) := b.pushComb vTSm t.vX
  let (lamTx, b) := b.pushAbs t.vX tx
  let (eqEta, b) := b.pushEq ids.nFun ids.nEq ids.tyFAB lamTx vTSm ids.tyBool
  let (lamEta, b) := b.pushAbs vTSm eqEta
  let (tmEta, b) := b.pushComb cAllEta lamEta
  let (hEta, b) := b.pushNewAxiom tmEta
  -- Axiom 2: SELECT_AX
  let (tySel, b) := b.pushFunTy ids.nFun ids.tyAllA ids.tyBool
  let (cAllSel, b) := b.pushConst ids.nAll tySel
  let (cAt, b) := b.pushConst ids.nAt tyChoice
  let (atP, b) := b.pushComb cAt t.vBigP
  let (pAtP, b) := b.pushComb t.vBigP atP
  let (impSel, b) := b.pushComb t.impPx pAtP
  let (lamXSel, b) := b.pushAbs t.vX impSel
  let (allXSel, b) := b.pushComb t.cAllA lamXSel
  let (lamPSel, b) := b.pushAbs t.vBigP allXSel
  let (tmSel, b) := b.pushComb cAllSel lamPSel
  let (hSel, b) := b.pushNewAxiom tmSel
  -- Axiom 3: INFINITY_AX
  let (tyInd, b) := b.pushTyapp ids.nInd .nil
  let (tyII, b) := b.pushFunTy ids.nFun tyInd tyInd
  let (tyIIB, b) := b.pushFunTy ids.nFun tyII ids.tyBool
  let (tyInf, b) := b.pushFunTy ids.nFun tyIIB ids.tyBool
  let (cExInf, b) := b.pushConst ids.nEx tyInf
  let (cOOInf, b) := b.pushConst ids.nOneOne tyIIB
  let (cNeg, b) := b.pushConst ids.nNeg ids.tyBB
  let (cOnInf, b) := b.pushConst ids.nOnto tyIIB
  let (vFInf, b) := b.pushVar ids.nFSmall tyII
  let (ooF, b) := b.pushComb cOOInf vFInf
  let (onF, b) := b.pushComb cOnInf vFInf
  let (negOnF, b) := b.pushComb cNeg onF
  let (andOO, b) := b.pushComb t.cAnd ooF
  let (andBoth, b) := b.pushComb andOO negOnF
  let (lamInf, b) := b.pushAbs vFInf andBoth
  let (tmInf, b) := b.pushComb cExInf lamInf
  let (hInf, b) := b.pushNewAxiom tmInf
  -- Emit all 3 standard axioms!
  let b := b.pushEmit hEta
  let b := b.pushEmit hSel
  b.pushEmit hInf

/-- Concrete standard-policy HOLR v1 stream exercising ALL 9 standard definitions
(`T`, `/\`, `==>`, `!`, `?`, `F`, `~`, `ONE_ONE`, `ONTO`), **post-definition**
`NEW_CONSTANT "@" stdChoiceType` and `NEW_TYPE "ind" 0` (proving unrestricted interleaving),
ALL 3 standard axioms (`ETA_AX`, `SELECT_AX`, `INFINITY_AX`) via `NEW_AXIOM`, and emitting
all 3 axioms. -/
def standardThreeAxiomsRecords : Records :=
  let (ids, b) := pushStdHeader {}
  let (t, b) := pushStdDefs1to5 ids b
  let b := pushStdDefs6to9 ids t b
  let b := pushPostDefPrimsAndAxioms ids t b
  b.toRecords

def standardThreeAxiomsDecoded : Decoded :=
  ⟨standardThreeAxiomsRecords, .ok .standard .strict, .ok⟩

/-- Positive control 1: a standard-policy HOLR v1 stream defining all 9 standard definitions,
declaring `@` and `ind/0` post-definition, asserting all 3 standard axioms (`ETA_AX`, `SELECT_AX`,
`INFINITY_AX`), and emitting all 3 is accepted under `CheckRel .standard`. -/
theorem positive_standard_three_axioms_accepted :
    ∃ nr emitted, CheckRel .standard standardThreeAxiomsDecoded (.accepted nr emitted) ∧
      (thmsToList emitted).length = 3 :=
  accepted_length_of_runCtrl? (by decide +kernel)

/-- Positive control 2: instantiating `holModule_standard_sound_and_consistent` on
`standardThreeAxiomsDecoded` yields a constructed full-domain Henkin model explicitly inhabiting
`M.HasExtensionalChoiceInfinity indBase` in which falsity is unprovable. -/
theorem positive_standard_three_axioms_sound :
    ∃ (final : TheoryContext)
      (_ρ : SymEnv)
      (records : List OpenTheory.Theorem)
      (schemas : List (HOL.ClosedFormula OpenTheory.Symbol))
      (hasInd : Bool)
      (hist : StandardHistory ContextControls.coreContext final records schemas hasInd),
      let M := StandardHistory.model corePrimitives hist (fun _ => TypeFamilySemantics.Controls.natural.{0})
      M.FullDomains ∧
      M.HasExtensionalChoiceInfinity indBase ∧
      ¬ HOL.ClosedTheorySet.Provable (schemaBackground schemas)
          (.bot : HOL.ClosedFormula OpenTheory.Symbol) := by
  obtain ⟨nr, emitted, hchk, _⟩ := positive_standard_three_axioms_accepted
  obtain ⟨final, ρ, records, schemas, hasInd, hist, _, _, hmod, hcons⟩ :=
    holModule_standard_sound_and_consistent standardThreeAxiomsDecoded hchk
  have hM := hmod (fun _ => TypeFamilySemantics.Controls.natural.{0})
  exact ⟨final, ρ, records, schemas, hasInd, hist, hM.1, hM.2.1, hcons⟩

/-- Negative control 1: a non-standard `NEW_AXIOM` (`Var "x" boolTy`) is refused with
`.policy`/`.axiomPolicy` under `host = .standard`, even when the stream header asks for `.openPol`. -/
theorem standard_refuses_nonStandard_axiom :
    let rs : Records :=
      let b : StreamBuilder := {}
      let (nBool, b) := b.pushName nmBool
      let (nX, b) := b.pushName nmX
      let (tyBool, b) := b.pushTyapp nBool .nil
      let (vX, b) := b.pushVar nX tyBool
      let (_, b) := b.pushNewAxiom vX
      b.toRecords
    ∃ idx, CheckRel .standard ⟨rs, .ok .openPol .strict, .ok⟩ (.refused .policy .axiomPolicy idx) :=
  refused_policy_axiom_of_runCtrl? (by decide +kernel)

/-- Negative control 2: `NEW_AXIOM` asserting `holFalse` is refused with `.policy`/`.axiomPolicy`
under `host = .standard`. -/
theorem standard_refuses_false_axiom :
    let rs : Records :=
      let b : StreamBuilder := {}
      let (nBool, b) := b.pushName nmBool
      let (nFun, b) := b.pushName nmFun
      let (nEq, b) := b.pushName nmEq
      let (nP, b) := b.pushName nmP
      let (nX, b) := b.pushName nmX
      let (tyBool, b) := b.pushTyapp nBool .nil
      let (tyBB, b) := b.pushFunTy nFun tyBool tyBool
      let (vP, b) := b.pushVar nP tyBool
      let (vX, b) := b.pushVar nX tyBool
      let (idB, b) := b.pushAbs vP vP
      let (tmT, b) := b.pushEq nFun nEq tyBB idB idB tyBool
      let (constT, b) := b.pushAbs vX tmT
      let (tmF, b) := b.pushEq nFun nEq tyBB idB constT tyBool
      let (_, b) := b.pushNewAxiom tmF
      b.toRecords
    ∃ idx, CheckRel .standard ⟨rs, .ok .standard .strict, .ok⟩ (.refused .policy .axiomPolicy idx) :=
  refused_policy_axiom_of_runCtrl? (by decide +kernel)

/-- Negative control 3: asserting `ETA_AX` when `"!"` was declared as an uninterpreted
`NEW_CONSTANT` (not via the certified standard definition) is refused with `.policy`/`.axiomPolicy`. -/
theorem standard_refuses_premature_eta :
    let rs : Records :=
      let b : StreamBuilder := {}
      let (nBool, b) := b.pushName nmBool
      let (nFun, b) := b.pushName nmFun
      let (nEq, b) := b.pushName nmEq
      let (nA, b) := b.pushName nmA
      let (nB, b) := b.pushName nmB
      let (nAll, b) := b.pushName nmAll
      let (nTSm, b) := b.pushName nmTSmall
      let (nX, b) := b.pushName nmX
      let (tyBool, b) := b.pushTyapp nBool .nil
      let (tyA, b) := b.pushTyvar nA
      let (tyB, b) := b.pushTyvar nB
      let (tyAB, b) := b.pushFunTy nFun tyA tyBool
      let (tyAllA, b) := b.pushFunTy nFun tyAB tyBool
      let b := b.pushNewConstant nAll tyAllA
      let (tyFAB, b) := b.pushFunTy nFun tyA tyB
      let (tyPredFAB, b) := b.pushFunTy nFun tyFAB tyBool
      let (tyEta, b) := b.pushFunTy nFun tyPredFAB tyBool
      let (cAllEta, b) := b.pushConst nAll tyEta
      let (vTSm, b) := b.pushVar nTSm tyFAB
      let (vX, b) := b.pushVar nX tyA
      let (tx, b) := b.pushComb vTSm vX
      let (lamTx, b) := b.pushAbs vX tx
      let (eqEta, b) := b.pushEq nFun nEq tyFAB lamTx vTSm tyBool
      let (lamEta, b) := b.pushAbs vTSm eqEta
      let (tmEta, b) := b.pushComb cAllEta lamEta
      let (_, b) := b.pushNewAxiom tmEta
      b.toRecords
    ∃ idx, CheckRel .standard ⟨rs, .ok .standard .strict, .ok⟩ (.refused .policy .axiomPolicy idx) :=
  refused_policy_axiom_of_runCtrl? (by decide +kernel)

/-- Negative control 4: asserting `SELECT_AX` when `"@"` was declared with the wrong type
`('A -> 'B)` (matching `('A -> bool) -> 'A` as a term, but NOT `stdChoiceType`) is refused with
`.policy`/`.axiomPolicy`. -/
theorem standard_refuses_fake_select :
    let rs : Records :=
      let b : StreamBuilder := {}
      let (nBool, b) := b.pushName nmBool
      let (nFun, b) := b.pushName nmFun
      let (nA, b) := b.pushName nmA
      let (nB, b) := b.pushName nmB
      let (nAll, b) := b.pushName nmAll
      let (nImp, b) := b.pushName nmImp
      let (nAt, b) := b.pushName nmAt
      let (nBigP, b) := b.pushName nmBigP
      let (nX, b) := b.pushName nmX
      let (tyBool, b) := b.pushTyapp nBool .nil
      let (tyBB, b) := b.pushFunTy nFun tyBool tyBool
      let (tyBBB, b) := b.pushFunTy nFun tyBool tyBB
      let (tyA, b) := b.pushTyvar nA
      let (tyB, b) := b.pushTyvar nB
      let (tyAB, b) := b.pushFunTy nFun tyA tyBool
      let (tyAllA, b) := b.pushFunTy nFun tyAB tyBool
      let (tySel, b) := b.pushFunTy nFun tyAllA tyBool
      let (tyFakeAt, b) := b.pushFunTy nFun tyA tyB
      let (tyChoice, b) := b.pushFunTy nFun tyAB tyA
      let b := b.pushNewConstant nAll tyAllA
      let b := b.pushNewConstant nImp tyBBB
      let b := b.pushNewConstant nAt tyFakeAt
      let (cAllSel, b) := b.pushConst nAll tySel
      let (cAllA, b) := b.pushConst nAll tyAllA
      let (cImp, b) := b.pushConst nImp tyBBB
      let (cAt, b) := b.pushConst nAt tyChoice
      let (vBigP, b) := b.pushVar nBigP tyAB
      let (vX, b) := b.pushVar nX tyA
      let (px, b) := b.pushComb vBigP vX
      let (atP, b) := b.pushComb cAt vBigP
      let (pAtP, b) := b.pushComb vBigP atP
      let (impPx, b) := b.pushComb cImp px
      let (impSel, b) := b.pushComb impPx pAtP
      let (lamXSel, b) := b.pushAbs vX impSel
      let (allXSel, b) := b.pushComb cAllA lamXSel
      let (lamPSel, b) := b.pushAbs vBigP allXSel
      let (tmSel, b) := b.pushComb cAllSel lamPSel
      let (_, b) := b.pushNewAxiom tmSel
      b.toRecords
    ∃ idx, CheckRel .standard ⟨rs, .ok .standard .strict, .ok⟩ (.refused .policy .axiomPolicy idx) :=
  refused_policy_axiom_of_runCtrl? (by decide +kernel)

/-- Negative control 5: asserting `INFINITY_AX` with `NEW_TYPE "ind" 0` declared, when
`?`, `/\`, `ONE_ONE`, `~`, `ONTO` are uninterpreted `NEW_CONSTANT`s (not certified standard
definitions), is refused with `.policy`/`.axiomPolicy`. -/
theorem standard_refuses_uncertified_infinity :
    let rs : Records :=
      let b : StreamBuilder := {}
      let (nBool, b) := b.pushName nmBool
      let (nFun, b) := b.pushName nmFun
      let (nA, b) := b.pushName nmA
      let (nB, b) := b.pushName nmB
      let (nInd, b) := b.pushName nmInd
      let (nEx, b) := b.pushName nmEx
      let (nAnd, b) := b.pushName nmAnd
      let (nOneOne, b) := b.pushName nmOneOne
      let (nNeg, b) := b.pushName nmNeg
      let (nOnto, b) := b.pushName nmOnto
      let (nFSm, b) := b.pushName nmFSmall
      let (tyBool, b) := b.pushTyapp nBool .nil
      let (tyBB, b) := b.pushFunTy nFun tyBool tyBool
      let (tyBBB, b) := b.pushFunTy nFun tyBool tyBB
      let (tyA, b) := b.pushTyvar nA
      let (tyB, b) := b.pushTyvar nB
      let (tyAB, b) := b.pushFunTy nFun tyA tyBool
      let (tyAllA, b) := b.pushFunTy nFun tyAB tyBool
      let (tyFAB, b) := b.pushFunTy nFun tyA tyB
      let (tyPredFAB, b) := b.pushFunTy nFun tyFAB tyBool
      let b := b.pushNewType nInd .nz
      let b := b.pushNewConstant nEx tyAllA
      let b := b.pushNewConstant nAnd tyBBB
      let b := b.pushNewConstant nOneOne tyPredFAB
      let b := b.pushNewConstant nNeg tyBB
      let b := b.pushNewConstant nOnto tyPredFAB
      let (tyInd, b) := b.pushTyapp nInd .nil
      let (tyII, b) := b.pushFunTy nFun tyInd tyInd
      let (tyIIB, b) := b.pushFunTy nFun tyII tyBool
      let (tyInf, b) := b.pushFunTy nFun tyIIB tyBool
      let (cExInf, b) := b.pushConst nEx tyInf
      let (cAnd, b) := b.pushConst nAnd tyBBB
      let (cOOInf, b) := b.pushConst nOneOne tyIIB
      let (cNeg, b) := b.pushConst nNeg tyBB
      let (cOnInf, b) := b.pushConst nOnto tyIIB
      let (vFInf, b) := b.pushVar nFSm tyII
      let (ooF, b) := b.pushComb cOOInf vFInf
      let (onF, b) := b.pushComb cOnInf vFInf
      let (negOnF, b) := b.pushComb cNeg onF
      let (andOO, b) := b.pushComb cAnd ooF
      let (andBoth, b) := b.pushComb andOO negOnF
      let (lamInf, b) := b.pushAbs vFInf andBoth
      let (tmInf, b) := b.pushComb cExInf lamInf
      let (_, b) := b.pushNewAxiom tmInf
      b.toRecords
    ∃ idx, CheckRel .standard ⟨rs, .ok .standard .strict, .ok⟩ (.refused .policy .axiomPolicy idx) :=
  refused_policy_axiom_of_runCtrl? (by decide +kernel)

end Controls

#print axioms Mettapedia.Languages.HOLLight.RuleModuleStandardSoundness.StandardHistory.extensionalChoiceInfinity
#print axioms Mettapedia.Languages.HOLLight.RuleModuleStandardSoundness.holModule_standard_sound_and_consistent
#print axioms Mettapedia.Languages.HOLLight.RuleModuleStandardSoundness.holModule_standard_never_emits_false
#print axioms Mettapedia.Languages.HOLLight.RuleModuleStandardSoundness.holModule_standard_never_emits_defined_false
#print axioms Mettapedia.Languages.HOLLight.RuleModuleStandardSoundness.Controls.positive_standard_three_axioms_accepted
#print axioms Mettapedia.Languages.HOLLight.RuleModuleStandardSoundness.Controls.positive_standard_three_axioms_sound
#print axioms Mettapedia.Languages.HOLLight.RuleModuleStandardSoundness.Controls.standard_refuses_nonStandard_axiom
#print axioms Mettapedia.Languages.HOLLight.RuleModuleStandardSoundness.Controls.standard_refuses_false_axiom
#print axioms Mettapedia.Languages.HOLLight.RuleModuleStandardSoundness.Controls.standard_refuses_premature_eta
#print axioms Mettapedia.Languages.HOLLight.RuleModuleStandardSoundness.Controls.standard_refuses_fake_select
#print axioms Mettapedia.Languages.HOLLight.RuleModuleStandardSoundness.Controls.standard_refuses_uncertified_infinity

end Mettapedia.Languages.HOLLight.RuleModuleStandardSoundness

end
