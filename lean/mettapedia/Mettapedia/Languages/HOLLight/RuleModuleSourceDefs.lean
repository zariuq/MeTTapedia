module

public import Mettapedia.Languages.HOLLight.HOLLightKernelSource
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
public import Mettapedia.Languages.HOLLight.RuleModuleKernelSoundness

/-!
# Full Source-Bound Value Decoder and Head Specifications for `HOLLightKernel.module`

Imports the `#module_file`-loaded `HOLLightKernel.module` from `HOLLightKernelSource` (zero
hand-copied rules), certifies all 792 rewrite rules in a single fused `O(N)` kernel pass
(`allModuleWellFormed_of_bool`), defines the complete 60-category value universe (`HLVal`), the
flat O(1)-projection constructor decoder (`hlEvalCon`, all 212 constructors), and the complete
head-indexed soundness specification (`HLHeadSound`) covering **all 318 judgment heads** with
real mathematical statements and a **`| _, _, _ => False`** catch-all (zero heads fall through to
`True`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.HOLLight.RuleModuleSourceDefs

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL.Syntax (GrammarRule RewriteRule)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.HOLLight.RuleModulePrimitives
open Mettapedia.Languages.HOLLight.RuleModuleComparisonLaws
open Mettapedia.Languages.HOLLight.RuleModuleAlphaOrder
open Mettapedia.Languages.HOLLight.RuleModuleKernelSyntax
open Mettapedia.Languages.HOLLight.RuleModuleKernelSoundness
open Mettapedia.Languages.HOLLight.HOLLightKernelSource

/-! ## Section 1: Extracted Rules and Single-Pass Structural Certification -/

/-- Extracted `(constructors, rewriteRows)` from the real `HOLLightKernel.module` file. -/
def hlTable? : Option (List GrammarRule × List RewriteRule) :=
  extractSingleTheory? HOLLightKernel.module "HOLLightKernel" "Kernel"

theorem hlTable_isSome : hlTable?.isSome = true := by decide +kernel

/-- All 792 rewrite rules of `HOLLightKernel.module`, straight from `#module_file`. -/
def hlRows : List RewriteRule := (hlTable?.map Prod.snd).getD []

theorem hlRows_length : hlRows.length = 792 := by decide +kernel

/-- On-demand `ModuleReading` rule table indexed directly by `Fin hlRows.length`. -/
abbrev hlRule : Fin hlRows.length → FModuleRule (Fin hlRows.length) :=
  rowRule hlRows

/-- Helper converting a raw `Nat` index `< 792` into `Fin hlRows.length`. -/
def hlIdx (n : Nat) (h : n < hlRows.length := by rw [hlRows_length]; omega) : Fin hlRows.length :=
  ⟨n, h⟩

/-- Single fused kernel pass certifying all 4 structural invariants across all 792 rows. -/
theorem hl_allWellFormed :
    (∀ i : Fin hlRows.length, (rewriteRuleToModuleRule? (L := Fin hlRows.length) (hlRows.get i)).isSome = true) ∧
    (∀ i : Fin hlRows.length, termHead? (hlRule i).lhs ≠ none) ∧
    (∀ i : Fin hlRows.length, RangeRestricted (hlRule i)) ∧
    (∀ i : Fin hlRows.length, QueriesBound (hlRule i)) :=
  allModuleWellFormed_of_bool (by decide +kernel)

theorem hl_allAppLhs : ∀ i : Fin hlRows.length, termHead? (hlRule i).lhs ≠ none :=
  hl_allWellFormed.2.1

theorem hl_allRangeRestricted : ∀ i : Fin hlRows.length, RangeRestricted (hlRule i) :=
  hl_allWellFormed.2.2.1

theorem hl_allQueriesBound : ∀ i : Fin hlRows.length, QueriesBound (hlRule i) :=
  hl_allWellFormed.2.2.2

/-! ## Section 2: Auxiliary Data & Exact Continuation Helpers -/

/-- `hl:not` (unreachable from `hl:check`, still given its exact specification). -/
def flNot : Flag → Flag
  | .yes => .no
  | .no => .yes

/-- `hl:freesl` (unreachable from `hl:check`, still given its exact specification). -/
def freesl : Tms → Tms
  | .tmnil => .tmnil
  | .tmcons h t => tmUnion (frees h) (freesl t)

/-- Result type `VsR` for `hl:vsubst` (`"hl:vs-ok"` / `"hl:vs-bad"`). -/
inductive VsR where
  | ok (tm : HTerm)
  | bad
  deriving DecidableEq, Repr

/-- Exact specification of `hl:vsubst`, matching `VsubstRec` and `vsubstGood`. -/
def VsubstSpec : TmPairs → HTerm → VsR → Prop
  | .nil, tm, r => r = .ok tm
  | .cons t x rest, tm, .ok r =>
      vsubstGood (.cons t x rest) = .yes ∧ VsubstRec (.cons t x rest) tm r
  | .cons t x rest, _, .bad => vsubstGood (.cons t x rest) = .no

/-- Bridge between the two identical `ordIsEq` definitions in `RuleModulePrimitives` and
`RuleModuleKernelSoundness`. -/
theorem ksOrdIsEq_eq (o : Ord) :
    RuleModuleKernelSoundness.ordIsEq o = RuleModulePrimitives.ordIsEq o := by
  cases o <;> rfl

/-- `hl:ss-mem-k`. -/
def ssMemK : Flag → Str → Strs → Flag
  | .yes, _, _ => .yes
  | .no, x, ys => ssMem x ys

theorem ssMem_cons (x y : Str) (ys : Strs) :
    ssMem x (.cons y ys) = ssMemK (strEq x y) x ys := by
  simp only [ssMem]; cases strEq x y <;> rfl

/-- `hl:ids-merge-k`. -/
def idsMergeK : Ord → BNat → Ids → BNat → Ids → Ids
  | .lt, x, xs, y, ys => .cons x (idsMerge xs (.cons y ys))
  | .eq, x, xs, _, ys => .cons x (idsMerge xs ys)
  | .gt, x, xs, y, ys => .cons y (idsMerge (.cons x xs) ys)

theorem idsMerge_cons_cons (x y : BNat) (xs ys : Ids) :
    idsMerge (.cons x xs) (.cons y ys) = idsMergeK (cmpNat x y) x xs y ys := by
  simp only [idsMerge]; cases cmpNat x y <;> rfl

/-- `hl:ids-eq-k`. -/
def idsEqK : Ord → Ids → Ids → Flag
  | .lt, _, _ => .no
  | .gt, _, _ => .no
  | .eq, xs, ys => idsEq xs ys

theorem idsEq_cons_cons (x y : BNat) (xs ys : Ids) :
    idsEq (.cons x xs) (.cons y ys) = idsEqK (cmpNat x y) xs ys := by
  simp only [idsEq]; cases cmpNat x y <;> rfl

/-- `hl:dest-fun-k`. -/
def destFunK : Flag → HTy → HTy → FunTy
  | .yes, d, r => .funParts d r
  | .no, _, _ => .notFun

theorem destFunTy_two (n : Str) (d r : HTy) :
    destFunTy (.Tyapp n (.tycons d (.tycons r .tynil))) = destFunK (strEq n nmFun) d r := by
  simp only [destFunTy]; cases strEq n nmFun <;> rfl

/-- `hl:ty-mem-k` .. `hl:ty-sort-insert-k`. -/
def tyMemK : Flag → HTy → Tys → Flag
  | .yes, _, _ => .yes
  | .no, x, ys => tyMem x ys

theorem tyMem_tycons (x y : HTy) (ys : Tys) :
    tyMem x (.tycons y ys) = tyMemK (tyEq x y) x ys := by
  simp only [tyMem]; cases tyEq x y <;> rfl

def tyInsertK : Flag → HTy → Tys → Tys
  | .yes, _, l => l
  | .no, x, l => .tycons x l

theorem tyInsert_eq_k (x : HTy) (l : Tys) :
    tyInsert x l = tyInsertK (tyMem x l) x l := by
  simp only [tyInsert]; cases tyMem x l <;> rfl

def tySubsetK : Flag → Tys → Tys → Flag
  | .no, _, _ => .no
  | .yes, t, l2 => tySubset t l2

theorem tySubset_tycons (h : HTy) (t l2 : Tys) :
    tySubset (.tycons h t) l2 = tySubsetK (tyMem h l2) t l2 := by
  simp only [tySubset]; cases tyMem h l2 <;> rfl

def tySortInsertK : Ord → HTy → HTy → Tys → Tys
  | .lt, x, y, ys => .tycons x (.tycons y ys)
  | .eq, x, y, ys => .tycons x (.tycons y ys)
  | .gt, x, y, ys => .tycons y (tySortInsert x ys)

theorem tySortInsert_tycons (x y : HTy) (ys : Tys) :
    tySortInsert x (.tycons y ys) = tySortInsertK (cmpType x y) x y ys := by
  simp only [tySortInsert]; cases cmpType x y <;> rfl

/-- `hl:typ-rev-assocd-k`. -/
def typRevAssocDK : Flag → HTy → HTy → TyPairs → HTy → HTy
  | .yes, _, val, _, _ => val
  | .no, key, _, xs, d => typRevAssocD key xs d

theorem typRevAssocD_cons (key val k2 : HTy) (xs : TyPairs) (d : HTy) :
    typRevAssocD key (.cons val k2 xs) d = typRevAssocDK (tyEq k2 key) key val xs d := by
  simp only [typRevAssocD]; cases tyEq k2 key <;> rfl

/-- `hl:tm-mem-k` .. `hl:tmp-rev-assocd-k`. -/
def tmMemK : Flag → HTerm → Tms → Flag
  | .yes, _, _ => .yes
  | .no, x, ys => tmMem x ys

theorem tmMem_tmcons (x y : HTerm) (ys : Tms) :
    tmMem x (.tmcons y ys) = tmMemK (tmEq x y) x ys := by
  simp only [tmMem]; cases tmEq x y <;> rfl

def tmInsertK : Flag → HTerm → Tms → Tms
  | .yes, _, l => l
  | .no, x, l => .tmcons x l

theorem tmInsert_eq_k (x : HTerm) (l : Tms) :
    tmInsert x l = tmInsertK (tmMem x l) x l := by
  simp only [tmInsert]; cases tmMem x l <;> rfl

def tmSubtractK : Flag → HTerm → Tms → Tms
  | .yes, _, rest => rest
  | .no, x, rest => .tmcons x rest

theorem tmSubtract_tmcons (h : HTerm) (t l2 : Tms) :
    tmSubtract (.tmcons h t) l2 = tmSubtractK (tmMem h l2) h (tmSubtract t l2) := by
  simp only [tmSubtract]; cases tmMem h l2 <;> rfl

def tmpRevAssocDK : Flag → HTerm → HTerm → TmPairs → HTerm → HTerm
  | .yes, _, val, _, _ => val
  | .no, key, _, xs, d => tmpRevAssocD key xs d

theorem tmpRevAssocD_cons (key val k2 : HTerm) (xs : TmPairs) (d : HTerm) :
    tmpRevAssocD key (.cons val k2 xs) d = tmpRevAssocDK (tmEq k2 key) key val xs d := by
  simp only [tmpRevAssocD]; cases tmEq k2 key <;> rfl

/-- `hl:freesin-k`, `hl:vfree-in-*-k`, `hl:exists-vfree-in-k`. -/
def freesinK : Flag → Tms → HTerm → Flag
  | .no, _, _ => .no
  | .yes, acc, t => freesin acc t

theorem freesin_comb (acc : Tms) (s t : HTerm) :
    freesin acc (.Comb s t) = freesinK (freesin acc s) acc t := by
  simp only [freesin]; cases freesin acc s <;> rfl

def vfreeInAbsK : Flag → HTerm → HTerm → Flag
  | .yes, _, _ => .no
  | .no, v, bod => vfreeIn v bod

theorem vfreeIn_abs (v bv bod : HTerm) :
    vfreeIn v (.Abs bv bod) = vfreeInAbsK (tmEq v bv) v bod := by
  simp only [vfreeIn]; cases tmEq v bv <;> rfl

def vfreeInCombK : Flag → HTerm → HTerm → Flag
  | .yes, _, _ => .yes
  | .no, v, t => vfreeIn v t

theorem vfreeIn_comb (v s t : HTerm) :
    vfreeIn v (.Comb s t) = vfreeInCombK (vfreeIn v s) v t := by
  simp only [vfreeIn]; cases vfreeIn v s <;> rfl

def existsVfreeInK : Flag → HTerm → Tms → Flag
  | .yes, _, _ => .yes
  | .no, v, t => existsVfreeIn v t

theorem existsVfreeIn_tmcons (v h : HTerm) (t : Tms) :
    existsVfreeIn v (.tmcons h t) = existsVfreeInK (vfreeIn v h) v t := by
  simp only [existsVfreeIn]; cases vfreeIn v h <;> rfl

/-- `hl:vsubst-good-k`, `hl:vs-filter-k`, `hl:vs-capture-k`, `hl:vs-capture-k2`. -/
def vsubstGoodK : Flag → TmPairs → Flag
  | .no, _ => .no
  | .yes, rest => vsubstGood rest

theorem vsubstGood_cons (t x : HTerm) (rest : TmPairs) :
    vsubstGood (.cons t x rest) = vsubstGoodK (vsubstPairGood t x) rest := by
  simp only [vsubstGood]; cases vsubstPairGood t x <;> rfl

def vsFilterK : Flag → HTerm → HTerm → TmPairs → HTerm → TmPairs
  | .yes, _, _, rest, v => vsFilter rest v
  | .no, t, x, rest, v => .cons t x (vsFilter rest v)

theorem vsFilter_cons (t x : HTerm) (rest : TmPairs) (v : HTerm) :
    vsFilter (.cons t x rest) v = vsFilterK (tmEq x v) t x rest v := by
  simp only [vsFilter]; cases tmEq x v <;> rfl

def vsCaptureK2 : Flag → TmPairs → HTerm → HTerm → Flag
  | .yes, _, _, _ => .yes
  | .no, rest, v, s => vsCapture rest v s

def vsCaptureK : Flag → HTerm → TmPairs → HTerm → HTerm → Flag
  | .no, _, rest, v, s => vsCapture rest v s
  | .yes, x, rest, v, s => vsCaptureK2 (vfreeIn x s) rest v s

theorem vsCapture_cons (t x : HTerm) (rest : TmPairs) (v s : HTerm) :
    vsCapture (.cons t x rest) v s = vsCaptureK (vfreeIn v t) x rest v s := by
  simp only [vsCapture]
  cases vfreeIn v t
  · simp only [vsCaptureK]; cases vfreeIn x s <;> rfl
  · rfl

/-- `hl:split-eq-k`. -/
def splitEqK : Flag → Str → HTy → HTerm → HTerm → SplitEq
  | .yes, n, ty, l, r => .eqn (.Const n ty) l r
  | .no, _, _, _, _ => .noEqn

theorem splitEq_comb_comb_const (n : Str) (ty : HTy) (l r : HTerm) :
    splitEq (.Comb (.Comb (.Const n ty) l) r) = splitEqK (strEq n nmEq) n ty l r := by
  simp only [splitEq]; cases strEq n nmEq <;> rfl

/-- `hl:ordav`, `hl:ordav-k`, `hl:orda`, `hl:orda-comb-k`, `hl:orda-abs-k`, bridged to
`RuleModuleAlphaOrder.namedOrder`. -/
def ordavSpec : TmPairs → HTerm → HTerm → Ord
  | .nil, a, b => cmpTerm a b
  | .cons t1 t2 rest, a, b =>
    match tmEq a t1, tmEq b t2 with
    | .yes, .yes => .eq
    | .yes, .no => .lt
    | .no, .yes => .gt
    | .no, .no => ordavSpec rest a b

def ordavK : Flag → Flag → TmPairs → HTerm → HTerm → Ord
  | .yes, .yes, _, _, _ => .eq
  | .yes, .no, _, _, _ => .lt
  | .no, .yes, _, _, _ => .gt
  | .no, .no, rest, a, b => ordavSpec rest a b

theorem ordavSpec_cons (t1 t2 : HTerm) (rest : TmPairs) (a b : HTerm) :
    ordavSpec (.cons t1 t2 rest) a b = ordavK (tmEq a t1) (tmEq b t2) rest a b := by
  simp only [ordavSpec]; cases tmEq a t1 <;> cases tmEq b t2 <;> rfl

def ordaSpec (env : TmPairs) : HTerm → HTerm → Option Ord
  | .Var n1 t1, .Var n2 t2 => some (ordavSpec env (.Var n1 t1) (.Var n2 t2))
  | .Const n1 t1, .Const n2 t2 => some (cmpLeaf n1 t1 n2 t2)
  | .Comb s1 t1, .Comb s2 t2 =>
    match ordaSpec env s1 s2 with
    | none => none
    | some .lt => some .lt
    | some .gt => some .gt
    | some .eq => ordaSpec env t1 t2
  | .Abs (.Var n1 ty1) b1, .Abs (.Var n2 ty2) b2 =>
    match cmpType ty1 ty2 with
    | .lt => some .lt
    | .gt => some .gt
    | .eq => ordaSpec (.cons (.Var n1 ty1) (.Var n2 ty2) env) b1 b2
  | .Abs _ _, .Abs _ _ => none
  | .Const _ _, .Var _ _ | .Const _ _, .Comb _ _ | .Const _ _, .Abs _ _
  | .Var _ _, .Comb _ _ | .Var _ _, .Abs _ _ | .Comb _ _, .Abs _ _ => some .lt
  | _, _ => some .gt

def ordaContK? : Ord → TmPairs → HTerm → HTerm → Option Ord
  | .lt, _, _, _ => some .lt
  | .gt, _, _, _ => some .gt
  | .eq, env, a, b => ordaSpec env a b

theorem ordaSpec_comb_of {env : TmPairs} {s1 t1 s2 t2 : HTerm} {o : Ord}
    (h : ordaSpec env s1 s2 = some o) :
    ordaSpec env (.Comb s1 t1) (.Comb s2 t2) = ordaContK? o env t1 t2 := by
  simp only [ordaSpec, h]; cases o <;> rfl

theorem ordaSpec_abs_var (env : TmPairs) (n1 : Str) (ty1 : HTy) (b1 : HTerm)
    (n2 : Str) (ty2 : HTy) (b2 : HTerm) :
    ordaSpec env (.Abs (.Var n1 ty1) b1) (.Abs (.Var n2 ty2) b2) =
      ordaContK? (cmpType ty1 ty2) (.cons (.Var n1 ty1) (.Var n2 ty2) env) b1 b2 := by
  simp only [ordaSpec]; cases cmpType ty1 ty2 <;> rfl

private def alphaEnvToTmPairs : RuleModuleAlphaOrder.Env → TmPairs
  | [] => .nil
  | ((n1, t1), (n2, t2)) :: rest => .cons (.Var n1 t1) (.Var n2 t2) (alphaEnvToTmPairs rest)

private theorem ordavSpec_alphaEnvToTmPairs (env : RuleModuleAlphaOrder.Env)
    (n1 : Str) (t1 : HTy) (n2 : Str) (t2 : HTy) :
    ordavSpec (alphaEnvToTmPairs env) (.Var n1 t1) (.Var n2 t2) =
      namedVarOrder (n1, t1) (n2, t2) env := by
  induction env with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨⟨a1, at1⟩, ⟨a2, at2⟩⟩
    change (match tmEq (.Var n1 t1) (.Var a1 at1), tmEq (.Var n2 t2) (.Var a2 at2) with
      | .yes, .yes => Ord.eq
      | .yes, .no => Ord.lt
      | .no, .yes => Ord.gt
      | .no, .no => ordavSpec (alphaEnvToTmPairs rest) (.Var n1 t1) (.Var n2 t2)) =
      (match tmEq (.Var n1 t1) (.Var a1 at1), tmEq (.Var n2 t2) (.Var a2 at2) with
      | .yes, .yes => Ord.eq
      | .yes, .no => Ord.lt
      | .no, .yes => Ord.gt
      | .no, .no => namedVarOrder (n1, t1) (n2, t2) rest)
    cases tmEq (.Var n1 t1) (.Var a1 at1) <;> cases tmEq (.Var n2 t2) (.Var a2 at2) <;>
      first | rfl | exact ih

private theorem ordaSpec_alphaEnvToTmPairs (a b : HTerm) :
    ∀ env : RuleModuleAlphaOrder.Env,
      ordaSpec (alphaEnvToTmPairs env) a b = namedOrder env a b := by
  induction a generalizing b with
  | Var n1 t1 =>
    intro env; cases b with
    | Var n2 t2 =>
      simp only [ordaSpec, namedOrder, ordavSpec_alphaEnvToTmPairs]
    | Const _ _ | Comb _ _ | Abs _ _ => rfl
  | Const n1 t1 =>
    intro env; cases b <;> rfl
  | Comb s1 t1 ihs iht =>
    intro env; cases b with
    | Comb s2 t2 =>
      simp only [ordaSpec, namedOrder, ihs s2 env, bind, Option.bind]
      cases h : namedOrder env s1 s2 with
      | none => rfl
      | some o =>
        cases o with
        | lt => rfl
        | gt => rfl
        | eq => exact iht t2 env
    | Var _ _ | Const _ _ | Abs _ _ => rfl
  | Abs v1 b1 _ ihb =>
    intro env; cases b with
    | Abs v2 b2 =>
      cases v1 with
      | Var n1 ty1 =>
        cases v2 with
        | Var n2 ty2 =>
          simp only [ordaSpec, namedOrder]
          cases cmpType ty1 ty2 with
          | lt => rfl
          | gt => rfl
          | eq => exact ihb b2 (((n1, ty1), (n2, ty2)) :: env)
        | Const _ _ | Comb _ _ | Abs _ _ => rfl
      | Const _ _ | Comb _ _ | Abs _ _ => rfl
    | Var _ _ | Const _ _ | Comb _ _ => cases v1 <;> rfl

/-- `hl:alphaorder` (`orda [] a b`) coincides identically with `RuleModuleAlphaOrder.namedOrder [] a b`. -/
theorem ordaSpec_nil (a b : HTerm) : ordaSpec .nil a b = namedOrder [] a b :=
  ordaSpec_alphaEnvToTmPairs a b []

/-- `hl:exists-aconv-k`, `hl:forall-exists-aconv-k`. -/
def existsAconvK : Ord → HTerm → Tms → Flag
  | .eq, _, _ => .yes
  | .lt, x, ys => existsAconv x ys
  | .gt, x, ys => existsAconv x ys

theorem existsAconv_tmcons_of_namedOrder {x y : HTerm} {ys : Tms} {o : Ord}
    (h : namedOrder [] x y = some o) :
    existsAconv x (.tmcons y ys) = existsAconvK o x ys := by
  simp only [existsAconv, h]; cases o <;> rfl

def forallExistsAconvK : Flag → Tms → Tms → Flag
  | .no, _, _ => .no
  | .yes, xs, ys => forallExistsAconv xs ys

theorem forallExistsAconv_tmcons (x : HTerm) (xs ys : Tms) :
    forallExistsAconv (.tmcons x xs) ys = forallExistsAconvK (existsAconv x ys) xs ys := by
  simp only [forallExistsAconv]; cases existsAconv x ys <;> rfl

/-- `hl:mk-type-k`, `hl:mk-type-k2`, `hl:mk-const-k`, `hl:mk-const-k2`. -/
def mkTypeK2 : Ord → Str → Tys → YR
  | .eq, n, args => .ok (.Tyapp n args)
  | .lt, _, _ => .fail .mkTypeArity
  | .gt, _, _ => .fail .mkTypeArity

def mkTypeK : Option BNat → Str → Tys → YR
  | none, _, _ => .fail .mkTypeUndeclared
  | some k, n, args => mkTypeK2 (cmpNat k (tyLength args)) n args

theorem mkType_eq_k (tcs : TyCons) (ccs : Cons) (ax df : Thms) (n : Str) (args : Tys) :
    mkType ⟨tcs, ccs, ax, df⟩ n args = mkTypeK (getTypeArity tcs n) n args := by
  simp only [mkType]
  cases getTypeArity tcs n
  · rfl
  · simp only [mkTypeK]; cases cmpNat _ (tyLength args) <;> rfl

def mkConstK2 : MatchR → Str → HTy → TR
  | .ok _, n, ty => .ok (.Const n ty)
  | .fail, _, _ => .fail .constNotInstance

def mkConstK : Option HTy → Str → HTy → TR
  | none, _, _ => .fail .mkConstUndeclared
  | some g, n, ty => mkConstK2 (tyMatch g ty .nil) n ty

theorem mkConstAt_eq_k (tcs : TyCons) (ccs : Cons) (ax df : Thms) (n : Str) (ty : HTy) :
    mkConstAt ⟨tcs, ccs, ax, df⟩ n ty = mkConstK (getConstType ccs n) n ty := by
  simp only [mkConstAt]
  cases getConstType ccs n
  · rfl
  · simp only [mkConstK]; cases tyMatch _ ty .nil <;> rfl

/-- `hl:ty-match-*` and `hl:typ-lookup-k`. -/
def tyMatchVarK : Flag → TyPairs → MatchR
  | .yes, b => .ok b
  | .no, _ => .fail

def tyMatchVar : Option HTy → HTy → HTy → TyPairs → MatchR
  | none, pat, ty, b => .ok (.cons ty pat b)
  | some x, _, ty, b => tyMatchVarK (tyEq x ty) b

def tyMatchApp : Flag → Tys → Tys → TyPairs → MatchR
  | .no, _, _, _ => .fail
  | .yes, pa, ta, b => tyMatchList pa ta b

def tyMatchListK : MatchR → Tys → Tys → MatchR
  | .fail, _, _ => .fail
  | .ok b, ps, ts => tyMatchList ps ts b

theorem tyMatch_Tyvar (v : Str) (ty : HTy) (b : TyPairs) :
    tyMatch (.Tyvar v) ty b = tyMatchVar (typLookup (.Tyvar v) b) (.Tyvar v) ty b := by
  simp only [tyMatch]
  cases typLookup (.Tyvar v) b
  · rfl
  · simp only [tyMatchVar]; cases tyEq _ ty <;> rfl

theorem tyMatch_Tyapp_Tyapp (n : Str) (pa : Tys) (m : Str) (ta : Tys) (b : TyPairs) :
    tyMatch (.Tyapp n pa) (.Tyapp m ta) b = tyMatchApp (strEq n m) pa ta b := by
  simp only [tyMatch]; cases strEq n m <;> rfl

theorem tyMatchList_tycons_tycons (p : HTy) (ps : Tys) (t : HTy) (ts : Tys) (b : TyPairs) :
    tyMatchList (.tycons p ps) (.tycons t ts) b = tyMatchListK (tyMatch p t b) ps ts := by
  simp only [tyMatchList]; cases tyMatch p t b <;> rfl

def typLookupK : Flag → HTy → HTy → TyPairs → Option HTy
  | .yes, val, _, _ => some val
  | .no, _, key, xs => typLookup key xs

theorem typLookup_cons (key val k2 : HTy) (xs : TyPairs) :
    typLookup key (.cons val k2 xs) = typLookupK (tyEq k2 key) val key xs := by
  simp only [typLookup]; cases tyEq k2 key <;> rfl

/-- `hl:mk-comb-k`, `hl:mk-comb-k2`. -/
def mkCombK2 : Flag → HTerm → HTerm → TR
  | .yes, f, a => .ok (.Comb f a)
  | .no, _, _ => .fail .mkCombTypes

def mkCombK? : FunTy → HTerm → HTerm → Option TR
  | .notFun, _, _ => some (.fail .mkCombTypes)
  | .funParts d _, f, a =>
    match typeOf? a with
    | none => none
    | some aty' => some (mkCombK2 (tyEq d aty') f a)

theorem mkComb?_of_typeOf {f a : HTerm} {ft : HTy} (h : typeOf? f = some ft) :
    mkComb? f a = mkCombK? (destFunTy ft) f a := by
  simp only [mkComb?, h]
  cases destFunTy ft with
  | notFun => rfl
  | funParts d _ =>
    simp only [mkCombK?]
    cases typeOf? a with
    | none => rfl
    | some aty' => cases hty : tyEq d aty' <;> simp [mkCombK2, hty]

/-- Theory-operation continuation helpers (`get-type-arity-k`, `get-const-type-k`, `can-get-const-k`,
`new-type-k`, `new-constant-k`, `new-axiom-k`, `new-def-k*`, `tydef-*`). -/
def getTypeArityK : Flag → BNat → TyCons → Str → Option BNat
  | .yes, k, _, _ => some k
  | .no, _, xs, n => getTypeArity xs n

theorem getTypeArity_cons (m : Str) (k : BNat) (xs : TyCons) (n : Str) :
    getTypeArity (.cons m k xs) n = getTypeArityK (strEq m n) k xs n := by
  simp only [getTypeArity]; cases strEq m n <;> rfl

def getConstTypeK : Flag → HTy → Cons → Str → Option HTy
  | .yes, ty, _, _ => some ty
  | .no, _, xs, n => getConstType xs n

theorem getConstType_cons (m : Str) (ty : HTy) (xs : Cons) (n : Str) :
    getConstType (.cons m ty xs) n = getConstTypeK (strEq m n) ty xs n := by
  simp only [getConstType]; cases strEq m n <;> rfl

def canGetConstK : Option HTy → Flag
  | some _ => .yes
  | none => .no

theorem canGetConst_eq_k (xs : Cons) (n : Str) :
    canGetConst xs n = canGetConstK (getConstType xs n) := by
  simp only [canGetConst]; cases getConstType xs n <;> rfl

def newTypeK : Option BNat → Thy → Str → BNat → ThyR
  | some _, _, _, _ => .fail .typeExists
  | none, thy, n, k => .ok ⟨.cons n k thy.tcs, thy.ccs, thy.axioms, thy.defs⟩

theorem newType_eq_k (tcs : TyCons) (ccs : Cons) (ax df : Thms) (n : Str) (k : BNat) :
    newType ⟨tcs, ccs, ax, df⟩ n k = newTypeK (getTypeArity tcs n) ⟨tcs, ccs, ax, df⟩ n k := by
  simp only [newType]; cases getTypeArity tcs n <;> rfl

def newConstantK : Option HTy → Thy → Str → HTy → ThyR
  | some _, _, _, _ => .fail .constExists
  | none, thy, n, ty => .ok ⟨thy.tcs, .cons n ty thy.ccs, thy.axioms, thy.defs⟩

theorem newConstant_eq_k (tcs : TyCons) (ccs : Cons) (ax df : Thms) (n : Str) (ty : HTy) :
    newConstant ⟨tcs, ccs, ax, df⟩ n ty =
      newConstantK (getConstType ccs n) ⟨tcs, ccs, ax, df⟩ n ty := by
  simp only [newConstant]; cases getConstType ccs n <;> rfl

def newAxiomK : Flag → Thy → HTerm → ThyThmR
  | .no, _, _ => .fail .axiomNotBool
  | .yes, thy, tm =>
      let th : HThm := ⟨.tmnil, tm⟩
      .ok ⟨thy.tcs, thy.ccs, .cons th thy.axioms, thy.defs⟩ th

theorem newAxiom?_of_typeOf {thy : Thy} {tm : HTerm} {ty : HTy} (h : typeOf? tm = some ty) :
    newAxiom? thy tm = some (newAxiomK (tyEq ty boolTy) thy tm) := by
  simp only [newAxiom?, h]; cases tyEq ty boolTy <;> rfl

def newDefK4? : ThyR → Str → HTy → HTerm → Option ThyThmR
  | .fail rs, _, _, _ => some (.fail rs)
  | .ok thy1, n, ty, r =>
    match safeMkEq? (.Const n ty) r with
    | none => none
    | some e =>
      let th : HThm := ⟨.tmnil, e⟩
      some (.ok ⟨thy1.tcs, thy1.ccs, thy1.axioms, .cons th thy1.defs⟩ th)

def newDefK3? : Flag → Thy → Str → HTy → HTerm → Option ThyThmR
  | .no, _, _, _, _ => some (.fail .defTyvars)
  | .yes, thy, n, ty, r => newDefK4? (newConstant thy n ty) n ty r

def newDefK2? : Flag → Thy → Str → HTy → HTerm → Option ThyThmR
  | .no, _, _, _, _ => some (.fail .defNotClosed)
  | .yes, thy, n, ty, r => newDefK3? (tySubset (typeVarsInTerm r) (tyvars ty)) thy n ty r

def newDefK? : SplitEq → Thy → Option ThyThmR
  | .noEqn, _ => some (.fail .defShape)
  | .eqn _ (.Const _ _) _, _ => some (.fail .defAlreadyConst)
  | .eqn _ (.Comb _ _) _, _ => some (.fail .defShape)
  | .eqn _ (.Abs _ _) _, _ => some (.fail .defShape)
  | .eqn _ (.Var n ty) r, thy => newDefK2? (freesin .tmnil r) thy n ty r

theorem newBasicDefinition?_eq_k (thy : Thy) (tm : HTerm) :
    newBasicDefinition? thy tm = newDefK? (splitEq tm) thy := by
  simp only [newBasicDefinition?]
  cases splitEq tm with
  | noEqn => rfl
  | eqn op l r =>
    cases l with
    | Const _ _ | Comb _ _ | Abs _ _ => rfl
    | Var n ty =>
      simp only [newDefK?]
      cases freesin .tmnil r
      · simp only [newDefK2?]
        cases tySubset (typeVarsInTerm r) (tyvars ty)
        · simp only [newDefK3?]
          cases newConstant thy n ty <;> rfl
        · rfl
      · rfl

def tydef6? (thy : Thy) (p absTm repTm : HTerm) (aty' rty : HTy) : Option TydefR :=
  let va : HTerm := .Var nmSmallA aty'
  let vr : HTerm := .Var nmSmallR rty
  match safeMkEq? (.Comb absTm (.Comb repTm va)) va,
        safeMkEq? (.Comb repTm (.Comb absTm vr)) vr with
  | some e1, some inner =>
    match safeMkEq? (.Comb p vr) inner with
    | some e2 => some (.ok thy ⟨.tmnil, e1⟩ ⟨.tmnil, e2⟩)
    | none => none
  | _, _ => none

def tydef5b? : ThyR → Thy → Str → HTy → Str → HTy → HTerm → HTy → HTy → Option TydefR
  | .fail rs, thy1, _, _, _, _, _, _, _ => some (.failPartial thy1 rs)
  | .ok thy2, _, an, absty, rn, repty, p, aty', rty =>
      tydef6? thy2 p (.Const an absty) (.Const rn repty) aty' rty

def tydef5? : ThyR → Thy → Str → HTy → Str → HTerm → HTy → HTy → Option TydefR
  | .fail rs, thy, _, _, _, _, _, _ => some (.failPartial thy rs)
  | .ok thy1, _, an, absty, rn, p, aty', rty =>
      let repty := mkFunTy aty' rty
      tydef5b? (newConstant thy1 rn repty) thy1 an absty rn repty p aty' rty

def tydef4? : ThyR → Str → Str → Str → HTerm → HTerm → Tys → Option TydefR
  | .fail _, _, _, _, _, _, _ => some (.fail .tydefTypeExists)
  | .ok thy1, tn, an, rn, p, x, tvs =>
    match typeOf? x with
    | none => none
    | some rty =>
      let aty' : HTy := .Tyapp tn tvs
      let absty := mkFunTy rty aty'
      tydef5? (newConstant thy1 an absty) thy1 an absty rn p aty' rty

def tydef3? : Flag → Thy → Str → Str → Str → HTerm → HTerm → Option TydefR
  | .no, _, _, _, _, _, _ => some (.fail .tydefNotClosed)
  | .yes, thy, tn, an, rn, p, x =>
      let stvs := tySort (typeVarsInTerm p)
      let k := tyLength stvs
      tydef4? (newType thy tn k) tn an rn p x stvs

def tydef2? (thy : Thy) (tn an rn : Str) : HTerm → Option TydefR
  | .Comb p x => tydef3? (freesin .tmnil p) thy tn an rn p x
  | _ => some (.fail .tydefNotComb)

def tydef1? : Flag → Thy → Str → Str → Str → Tms → HTerm → Option TydefR
  | .yes, _, _, _, _, _, _ => some (.fail .tydefConsts)
  | .no, _, _, _, _, .tmcons _ _, _ => some (.fail .tydefHyps)
  | .no, thy, tn, an, rn, .tmnil, c => tydef2? thy tn an rn c

theorem newBasicTypeDefinition?_eq_k (tcs : TyCons) (ccs : Cons) (ax df : Thms)
    (tn an rn : Str) (asl : Tms) (c : HTerm) :
    newBasicTypeDefinition? ⟨tcs, ccs, ax, df⟩ tn an rn ⟨asl, c⟩ =
      tydef1? (flOr (canGetConst ccs an) (canGetConst ccs rn)) ⟨tcs, ccs, ax, df⟩ tn an rn asl c := by
  simp only [newBasicTypeDefinition?]
  cases flOr (canGetConst ccs an) (canGetConst ccs rn)
  · rfl
  · cases asl
    · simp only [tydef1?]
      cases c with
      | Var _ _ | Const _ _ | Abs _ _ => rfl
      | Comb p x =>
        simp only [tydef2?]
        cases freesin .tmnil p
        · simp only [tydef3?]
          cases newType ⟨tcs, ccs, ax, df⟩ tn (tyLength (tySort (typeVarsInTerm p))) with
          | fail _ => rfl
          | ok thy1 =>
            simp only [tydef4?]
            cases typeOf? x with
            | none => rfl
            | some rty =>
              simp only []
              cases newConstant thy1 an (mkFunTy rty (.Tyapp tn (tySort (typeVarsInTerm p)))) with
              | fail _ => rfl
              | ok thy2 =>
                simp only [tydef5?]
                cases newConstant thy2 rn (mkFunTy (.Tyapp tn (tySort (typeVarsInTerm p))) rty) <;> rfl
        · rfl
    · rfl

/-- Named standard-theory definitions and axioms matching `stdDefs` and `stdAxioms` by `rfl`. -/
def mkEqDirect' (ty : HTy) (l r : HTerm) : HTerm :=
  .Comb (.Comb (.Const nmEq (mkFunTy ty (mkFunTy ty boolTy))) l) r

def stdDefT : StdDef :=
  ⟨nmT, boolTy,
    mkEqDirect' (mkFunTy boolTy boolTy)
      (.Abs (.Var nmP boolTy) (.Var nmP boolTy))
      (.Abs (.Var nmP boolTy) (.Var nmP boolTy))⟩

def stdDefAnd : StdDef :=
  let b := boolTy; let bb := mkFunTy b b; let bbb := mkFunTy b bb
  ⟨nmAnd, bbb,
    .Abs (.Var nmP b) (.Abs (.Var nmQ b)
      (mkEqDirect' (mkFunTy bbb b)
        (.Abs (.Var nmFSmall bbb) (.Comb (.Comb (.Var nmFSmall bbb) (.Var nmP b)) (.Var nmQ b)))
        (.Abs (.Var nmFSmall bbb) (.Comb (.Comb (.Var nmFSmall bbb) (.Const nmT b)) (.Const nmT b)))))⟩

def stdDefImp : StdDef :=
  let b := boolTy; let bb := mkFunTy b b; let bbb := mkFunTy b bb
  ⟨nmImp, bbb,
    .Abs (.Var nmP b) (.Abs (.Var nmQ b)
      (mkEqDirect' b (.Comb (.Comb (.Const nmAnd bbb) (.Var nmP b)) (.Var nmQ b)) (.Var nmP b)))⟩

def stdDefAll : StdDef :=
  let b := boolTy; let a := aty; let ab := mkFunTy a b; let tyAll := mkFunTy ab b
  ⟨nmAll, tyAll,
    .Abs (.Var nmBigP ab)
      (mkEqDirect' ab (.Var nmBigP ab) (.Abs (.Var nmX a) (.Const nmT b)))⟩

def stdDefEx : StdDef :=
  let b := boolTy; let bb := mkFunTy b b; let bbb := mkFunTy b bb
  let a := aty; let ab := mkFunTy a b; let tyAll := mkFunTy ab b; let allb := mkFunTy bb b
  ⟨nmEx, tyAll,
    .Abs (.Var nmBigP ab) (.Comb (.Const nmAll allb) (.Abs (.Var nmQ b)
      (.Comb (.Comb (.Const nmImp bbb)
        (.Comb (.Const nmAll tyAll) (.Abs (.Var nmX a)
          (.Comb (.Comb (.Const nmImp bbb) (.Comb (.Var nmBigP ab) (.Var nmX a))) (.Var nmQ b)))))
        (.Var nmQ b))))⟩

def stdDefF : StdDef :=
  let b := boolTy; let bb := mkFunTy b b; let allb := mkFunTy bb b
  ⟨nmF, b, .Comb (.Const nmAll allb) (.Abs (.Var nmP b) (.Var nmP b))⟩

def stdDefNeg : StdDef :=
  let b := boolTy; let bb := mkFunTy b b; let bbb := mkFunTy b bb
  ⟨nmNeg, bb, .Abs (.Var nmP b) (.Comb (.Comb (.Const nmImp bbb) (.Var nmP b)) (.Const nmF b))⟩

def stdDefOneOne : StdDef :=
  let b := boolTy; let bb := mkFunTy b b; let bbb := mkFunTy b bb
  let a := aty; let ab := mkFunTy a b; let tyAll := mkFunTy ab b
  let tyB : HTy := .Tyvar nmB; let fab := mkFunTy a tyB; let tyPredFab := mkFunTy fab b
  ⟨nmOneOne, tyPredFab,
    .Abs (.Var nmG2064 fab) (.Comb (.Const nmAll tyAll) (.Abs (.Var nmX1 a)
      (.Comb (.Const nmAll tyAll) (.Abs (.Var nmX2 a)
        (.Comb (.Comb (.Const nmImp bbb)
          (mkEqDirect' tyB (.Comb (.Var nmG2064 fab) (.Var nmX1 a)) (.Comb (.Var nmG2064 fab) (.Var nmX2 a))))
          (mkEqDirect' a (.Var nmX1 a) (.Var nmX2 a)))))))⟩

def stdDefOnto : StdDef :=
  let b := boolTy; let a := aty; let ab := mkFunTy a b; let tyAll := mkFunTy ab b
  let tyB : HTy := .Tyvar nmB; let fab := mkFunTy a tyB; let tyPredFab := mkFunTy fab b
  let bb2 := mkFunTy tyB b; let allb2 := mkFunTy bb2 b
  ⟨nmOnto, tyPredFab,
    .Abs (.Var nmG2069 fab) (.Comb (.Const nmAll allb2) (.Abs (.Var nmY tyB)
      (.Comb (.Const nmEx tyAll) (.Abs (.Var nmX a)
        (mkEqDirect' tyB (.Var nmY tyB) (.Comb (.Var nmG2069 fab) (.Var nmX a)))))))⟩

theorem stdDefs_eq_list :
    stdDefs = [stdDefT, stdDefAnd, stdDefImp, stdDefAll, stdDefEx, stdDefF, stdDefNeg, stdDefOneOne, stdDefOnto] :=
  rfl

def stdEta : HTerm :=
  let b := boolTy; let a := aty; let tyB : HTy := .Tyvar nmB
  let fab := mkFunTy a tyB; let p := mkFunTy fab b; let tyEta := mkFunTy p b
  .Comb (.Const nmAll tyEta) (.Abs (.Var nmTSmall fab)
    (mkEqDirect' fab (.Abs (.Var nmX a) (.Comb (.Var nmTSmall fab) (.Var nmX a))) (.Var nmTSmall fab)))

def stdSelect : HTerm :=
  let b := boolTy; let bb := mkFunTy b b; let bbb := mkFunTy b bb
  let a := aty; let ab := mkFunTy a b; let alla := mkFunTy ab b
  let tySel := mkFunTy alla b; let ct := mkFunTy ab a
  .Comb (.Const nmAll tySel) (.Abs (.Var nmBigP ab)
    (.Comb (.Const nmAll alla) (.Abs (.Var nmX a)
      (.Comb (.Comb (.Const nmImp bbb) (.Comb (.Var nmBigP ab) (.Var nmX a)))
        (.Comb (.Var nmBigP ab) (.Comb (.Const nmAt ct) (.Var nmBigP ab)))))))

def stdInfinity : HTerm :=
  let b := boolTy; let bb := mkFunTy b b; let bbb := mkFunTy b bb
  let ind : HTy := .Tyapp nmInd .tynil; let ii := mkFunTy ind ind
  let iib := mkFunTy ii b; let tyInf := mkFunTy iib b
  .Comb (.Const nmEx tyInf) (.Abs (.Var nmFSmall ii)
    (.Comb (.Comb (.Const nmAnd bbb) (.Comb (.Const nmOneOne iib) (.Var nmFSmall ii)))
      (.Comb (.Const nmNeg bb) (.Comb (.Const nmOnto iib) (.Var nmFSmall ii)))))

theorem stdAxioms_eq_tms :
    stdAxioms = .tmcons stdEta (.tmcons stdSelect (.tmcons stdInfinity .tmnil)) :=
  rfl

/-- Concrete `safeMkEq?` evaluations for the 7 standard-theory definitions/axioms using `hl:safe-mk-eq`. -/
theorem safeMkEq?_stdT :
    safeMkEq? (.Abs (.Var nmP boolTy) (.Var nmP boolTy))
              (.Abs (.Var nmP boolTy) (.Var nmP boolTy)) =
      some (mkEqDirect' (mkFunTy boolTy boolTy)
        (.Abs (.Var nmP boolTy) (.Var nmP boolTy))
        (.Abs (.Var nmP boolTy) (.Var nmP boolTy))) := rfl

theorem safeMkEq?_stdAnd :
    let b := boolTy; let bb := mkFunTy b b; let bbb := mkFunTy b bb
    safeMkEq?
      (.Abs (.Var nmFSmall bbb) (.Comb (.Comb (.Var nmFSmall bbb) (.Var nmP b)) (.Var nmQ b)))
      (.Abs (.Var nmFSmall bbb) (.Comb (.Comb (.Var nmFSmall bbb) (.Const nmT b)) (.Const nmT b))) =
      some (mkEqDirect' (mkFunTy bbb b)
        (.Abs (.Var nmFSmall bbb) (.Comb (.Comb (.Var nmFSmall bbb) (.Var nmP b)) (.Var nmQ b)))
        (.Abs (.Var nmFSmall bbb) (.Comb (.Comb (.Var nmFSmall bbb) (.Const nmT b)) (.Const nmT b)))) := rfl

theorem safeMkEq?_stdImp :
    let b := boolTy; let bb := mkFunTy b b; let bbb := mkFunTy b bb
    safeMkEq? (.Comb (.Comb (.Const nmAnd bbb) (.Var nmP b)) (.Var nmQ b)) (.Var nmP b) =
      some (mkEqDirect' b (.Comb (.Comb (.Const nmAnd bbb) (.Var nmP b)) (.Var nmQ b)) (.Var nmP b)) := rfl

theorem safeMkEq?_stdAll :
    let b := boolTy; let a := aty; let ab := mkFunTy a b
    safeMkEq? (.Var nmBigP ab) (.Abs (.Var nmX a) (.Const nmT b)) =
      some (mkEqDirect' ab (.Var nmBigP ab) (.Abs (.Var nmX a) (.Const nmT b))) := rfl

theorem safeMkEq?_stdOneOne1 :
    let a := aty; let tyB : HTy := .Tyvar nmB; let fab := mkFunTy a tyB
    safeMkEq? (.Comb (.Var nmG2064 fab) (.Var nmX1 a)) (.Comb (.Var nmG2064 fab) (.Var nmX2 a)) =
      some (mkEqDirect' tyB (.Comb (.Var nmG2064 fab) (.Var nmX1 a)) (.Comb (.Var nmG2064 fab) (.Var nmX2 a))) := rfl

theorem safeMkEq?_stdOneOne2 :
    let a := aty
    safeMkEq? (.Var nmX1 a) (.Var nmX2 a) =
      some (mkEqDirect' a (.Var nmX1 a) (.Var nmX2 a)) := rfl

theorem safeMkEq?_stdOnto :
    let a := aty; let tyB : HTy := .Tyvar nmB; let fab := mkFunTy a tyB
    safeMkEq? (.Var nmY tyB) (.Comb (.Var nmG2069 fab) (.Var nmX a)) =
      some (mkEqDirect' tyB (.Var nmY tyB) (.Comb (.Var nmG2069 fab) (.Var nmX a))) := rfl

theorem safeMkEq?_stdEta :
    let a := aty; let tyB : HTy := .Tyvar nmB; let fab := mkFunTy a tyB
    safeMkEq? (.Abs (.Var nmX a) (.Comb (.Var nmTSmall fab) (.Var nmX a))) (.Var nmTSmall fab) =
      some (mkEqDirect' fab (.Abs (.Var nmX a) (.Comb (.Var nmTSmall fab) (.Var nmX a))) (.Var nmTSmall fab)) := rfl

/-- Standard-theory certification continuation helpers. -/
def typeStdK : Flag → Std → Tys → Flag
  | .no, _, _ => .no
  | .yes, s, a => typesStd s a

theorem typeStd_Tyapp (tys cons : Strs) (n : Str) (args : Tys) :
    typeStd ⟨tys, cons⟩ (.Tyapp n args) = typeStdK (ssMem n tys) ⟨tys, cons⟩ args := by
  simp only [typeStd]; cases ssMem n tys <;> rfl

def typesStdK : Flag → Std → Tys → Flag
  | .no, _, _ => .no
  | .yes, s, a => typesStd s a

theorem typesStd_tycons (s : Std) (x : HTy) (xs : Tys) :
    typesStd s (.tycons x xs) = typesStdK (typeStd s x) s xs := by
  simp only [typesStd]; cases typeStd s x <;> rfl

def termStdK : Flag → Std → HTerm → Flag
  | .no, _, _ => .no
  | .yes, s, tm => termStd s tm

theorem termStd_Const (tys cons : Strs) (n : Str) (ty : HTy) :
    termStd ⟨tys, cons⟩ (.Const n ty) = typeStdK (ssMem n cons) ⟨tys, cons⟩ (.tycons ty .tynil) := by
  simp only [termStd]
  cases ssMem n cons
  · simp only [typeStdK, typesStd]
    cases typeStd ⟨tys, cons⟩ ty <;> rfl
  · rfl

theorem termStd_Comb (s : Std) (f x : HTerm) :
    termStd s (.Comb f x) = termStdK (termStd s f) s x := by
  simp only [termStd]; cases termStd s f <;> rfl

theorem termStd_Abs (s : Std) (v b : HTerm) :
    termStd s (.Abs v b) = termStdK (termStd s v) s b := by
  simp only [termStd]; cases termStd s v <;> rfl

def stdAddTypeK : Flag → Std → Str → Std
  | .yes, s, n => ⟨.cons n s.tys, s.cons⟩
  | .no, s, _ => s

theorem stdAfterNewType_eq_k (s : Std) (n : Str) (k : BNat) :
    stdAfterNewType s n k =
      stdAddTypeK (flAnd (strEq n nmInd) (RuleModulePrimitives.ordIsEq (cmpNat k .nz))) s n := by
  simp only [stdAfterNewType, ksOrdIsEq_eq]
  cases flAnd (strEq n nmInd) (RuleModulePrimitives.ordIsEq (cmpNat k .nz)) <;> rfl

def stdAddConstK : Flag → Std → Str → Std
  | .yes, s, n => ⟨s.tys, .cons n s.cons⟩
  | .no, s, _ => s

theorem stdAfterNewConstant_eq_k (s : Std) (n : Str) (ty : HTy) :
    stdAfterNewConstant s n ty =
      stdAddConstK (flAnd (strEq n nmAt) (tyEq ty stdChoiceType)) s n := by
  simp only [stdAfterNewConstant]
  cases flAnd (strEq n nmAt) (tyEq ty stdChoiceType) <;> rfl

def stdDefCheck : SplitEq → Std → Std
  | .eqn _ (.Var n ty) body, s => stdDefLookup stdDefs n ty body s
  | _, s => s

theorem stdAfterNewDefinition_eq_k (s : Std) (tm : HTerm) :
    stdAfterNewDefinition s tm = stdDefCheck (splitEq tm) s := by
  simp only [stdAfterNewDefinition]
  cases splitEq tm with
  | noEqn => rfl
  | eqn op l body => cases l <;> rfl

def stdDefMatchK : Flag → Ord → Str → HTerm → Std → Std
  | .yes, .eq, n, body, s => stdAddConstK (termStd s body) s n
  | .yes, .lt, _, _, s => s
  | .yes, .gt, _, _, s => s
  | .no, _, _, _, s => s

def stdDefLookupK : Flag → HTy → HTerm → List StdDef → Str → HTy → HTerm → Std → Std
  | .no, _, _, ds, n, ty, body, s => stdDefLookup ds n ty body s
  | .yes, ety, ebody, _, n, ty, body, s =>
    match tyEq ty ety, namedOrder [] ebody body with
    | .yes, some .eq =>
      match termStd s body with
      | .yes => ⟨s.tys, .cons n s.cons⟩
      | .no => s
    | _, _ => s

theorem stdDefLookup_cons (m : Str) (ety : HTy) (ebody : HTerm) (ds : List StdDef)
    (n : Str) (ty : HTy) (body : HTerm) (s : Std) :
    stdDefLookup (⟨m, ety, ebody⟩ :: ds) n ty body s =
      stdDefLookupK (strEq m n) ety ebody ds n ty body s := by
  simp only [stdDefLookup]; cases strEq m n <;> rfl

theorem stdDefLookupK_yes_of_namedOrder {ety : HTy} {ebody body : HTerm} {ds : List StdDef}
    {n : Str} {ty : HTy} {s : Std} {o : Ord}
    (h : namedOrder [] ebody body = some o) :
    stdDefLookupK .yes ety ebody ds n ty body s =
      stdDefMatchK (tyEq ty ety) o n body s := by
  simp only [stdDefLookupK, h]
  cases tyEq ty ety <;> cases o <;> try rfl
  cases hts : termStd s body <;> simp [stdDefMatchK, stdAddConstK, hts]

def stdAxiomK2 : Ord → Tms → Std → HTerm → Flag
  | .eq, _, s, tm => termStd s tm
  | .lt, rest, s, tm => stdAxiomAux rest s tm
  | .gt, rest, s, tm => stdAxiomAux rest s tm

theorem stdAxiomAux_tmcons_of_namedOrder {a tm : HTerm} {rest : Tms} {s : Std} {o : Ord}
    (h : namedOrder [] a tm = some o) :
    stdAxiomAux (.tmcons a rest) s tm = stdAxiomK2 o rest s tm := by
  simp only [stdAxiomAux, h]; cases o <;> rfl

/-- Validation, operand reading, and replay continuation helpers. -/
def vNameK : Cell → Validity
  | .none => .invalid .futureRef
  | .ok _ | .failed | .dropped => .valid

theorem vName_eq_k (tb : Table) (n : BNat) : vName tb n = vNameK (tableGet tb n) := by
  simp only [vName]; cases tableGet tb n <;> rfl

def vUseK : Cell → Validity
  | .none => .invalid .futureRef
  | .dropped => .invalid .droppedRef
  | .failed => .depfail
  | .ok _ => .valid

theorem vUse_eq_k (tb : Table) (n : BNat) : vUse tb n = vUseK (tableGet tb n) := by
  simp only [vUse]; cases tableGet tb n <;> rfl

def vDropK : Cell → Validity
  | .none => .invalid .futureRef
  | .dropped => .invalid .droppedRef
  | .failed | .ok _ => .valid

theorem vDrop_eq_k (tb : Table) (n : BNat) : vDrop tb n = vDropK (tableGet tb n) := by
  simp only [vDrop]; cases tableGet tb n <;> rfl

/-- `hl:get-thm` returns an `Obj` (`"hl:o-thm"(th, d)`), directly equivalent to `getThm?`. -/
def getThmObj? (tb : Tables) (n : BNat) : Option Obj :=
  (getThm? tb n).map fun p => .thm p.1 p.2

theorem getThmObj?_eq_some_thm {tb : Tables} {n : BNat} {th : HThm} {d : Ids} :
    getThmObj? tb n = some (.thm th d) ↔ getThm? tb n = some (th, d) := by
  unfold getThmObj?
  cases h : getThm? tb n with
  | none => simp
  | some p => cases p; simp

/-- `hl:exec-new-axiom-3`. -/
def execNewAxiom3 (rp : Replay) (thy2 : Thy) (th : HThm) : Exec :=
  .ok (putThm ⟨⟨thy2, rp.kern.pol, rp.kern.std⟩, rp.tables, rp.book⟩ th (.cons rp.tables.thms.next .nil))

/-- `hl:expect-alpha-k`, `hl:expect-axioms-k`, `hl:finish-k`. -/
def expectAlphaK : Ord → Tms → Tms → Flag
  | .eq, asl, hyps => flAnd (forallExistsAconv asl hyps) (forallExistsAconv hyps asl)
  | .lt, _, _ => .no
  | .gt, _, _ => .no

theorem expectAlpha_of_namedOrder {asl hyps : Tms} {c c2 : HTerm} {o : Ord}
    (h : namedOrder [] c c2 = some o) :
    expectAlpha ⟨asl, c⟩ hyps c2 = expectAlphaK o asl hyps := by
  simp only [expectAlpha, h]; cases o <;> rfl

def expectAxiomsK : Ord → Ids → Ids → Flag
  | .eq, d, hs => idsEq (idsSet hs) d
  | .lt, _, _ => .no
  | .gt, _, _ => .no

theorem expectAxioms_eq_k (d hs : Ids) :
    expectAxioms d hs = expectAxiomsK (cmpNat (idsCount d) (idsCount hs)) d hs := by
  simp only [expectAxioms]; cases cmpNat (idsCount d) (idsCount hs) <;> rfl

def finishK : Flag → BNat → BNat → Thms → Verdict
  | .yes, nr, _, em => .accepted nr (thmsRev em .nil)
  | .no, _, nf, _ => .probeRefused nf

theorem finish_eq_k (k : Kern) (tb : Tables) (m : Mode) (lr : Flag) (em : Thms)
    (lb : Labels) (nr nf : BNat) :
    finish ⟨k, tb, ⟨m, lr, em, lb, nr, nf⟩⟩ =
      finishK (RuleModulePrimitives.ordIsEq (cmpNat nf .nz)) nr nf em := by
  simp only [finish, ksOrdIsEq_eq]
  cases RuleModulePrimitives.ordIsEq (cmpNat nf .nz) <;> rfl

/-! ## Section 3: Complete 60-Category Value Universe (`HLVal`) and O(1) Projections -/

/-- Decoded Lean value universe covering all 60 sorts of `HOLLightKernel.module`. -/
inductive HLVal where
  | flag (x : Flag)
  | ord (x : Ord)
  | nib (x : Nib)
  | bits4 (x : Bits4)
  | byte (x : Byte)
  | str (x : Str)
  | strs (x : Strs)
  | bnat (x : BNat)
  | ids (x : Ids)
  | idPairs (x : IdPairs)
  | ty (x : HTy)
  | tys (x : Tys)
  | tm (x : HTerm)
  | tms (x : Tms)
  | thm (x : HThm)
  | thms (x : Thms)
  | tyPairs (x : TyPairs)
  | tmPairs (x : TmPairs)
  | funTy (x : FunTy)
  | splitEq (x : SplitEq)
  | instR (x : InstR)
  | vsR (x : VsR)
  | kr (x : KR)
  | tr (x : TR)
  | yr (x : YR)
  | matchR (x : MatchR)
  | optTy (x : Option HTy)
  | optNat (x : Option BNat)
  | tyCons (x : TyCons)
  | cons (x : Cons)
  | thy (x : Thy)
  | thyR (x : ThyR)
  | thyThmR (x : ThyThmR)
  | tydefR (x : TydefR)
  | reason (x : Reason)
  | status (x : Status)
  | policy (x : Policy)
  | mode (x : Mode)
  | std (x : Std)
  | stdDef (x : StdDef)
  | stdDefs (x : List StdDef)
  | obj (x : Obj)
  | cell (x : Cell)
  | trie (x : Trie)
  | table (x : Table)
  | tables (x : Tables)
  | labels (x : Labels)
  | book (x : Book)
  | kern (x : Kern)
  | replay (x : Replay)
  | record (x : Record)
  | records (x : Records)
  | header (x : Header)
  | terminal (x : Terminal)
  | decoded (x : Decoded)
  | verdict (x : Verdict)
  | step (x : Step)
  | validity (x : Validity)
  | exec (x : Exec)
  | out (x : Out)

namespace HLVal

def asFlag? : HLVal → Option Flag | .flag x => some x | _ => none
def asOrd? : HLVal → Option Ord | .ord x => some x | _ => none
def asNib? : HLVal → Option Nib | .nib x => some x | _ => none
def asBits4? : HLVal → Option Bits4 | .bits4 x => some x | _ => none
def asByte? : HLVal → Option Byte | .byte x => some x | _ => none
def asStr? : HLVal → Option Str | .str x => some x | _ => none
def asStrs? : HLVal → Option Strs | .strs x => some x | _ => none
def asBNat? : HLVal → Option BNat | .bnat x => some x | _ => none
def asIds? : HLVal → Option Ids | .ids x => some x | _ => none
def asIdPairs? : HLVal → Option IdPairs | .idPairs x => some x | _ => none
def asTy? : HLVal → Option HTy | .ty x => some x | _ => none
def asTys? : HLVal → Option Tys | .tys x => some x | _ => none
def asTm? : HLVal → Option HTerm | .tm x => some x | _ => none
def asTms? : HLVal → Option Tms | .tms x => some x | _ => none
def asThm? : HLVal → Option HThm | .thm x => some x | _ => none
def asThms? : HLVal → Option Thms | .thms x => some x | _ => none
def asTyPairs? : HLVal → Option TyPairs | .tyPairs x => some x | _ => none
def asTmPairs? : HLVal → Option TmPairs | .tmPairs x => some x | _ => none
def asFunTy? : HLVal → Option FunTy | .funTy x => some x | _ => none
def asSplitEq? : HLVal → Option SplitEq | .splitEq x => some x | _ => none
def asInstR? : HLVal → Option InstR | .instR x => some x | _ => none
def asVsR? : HLVal → Option VsR | .vsR x => some x | _ => none
def asKR? : HLVal → Option KR | .kr x => some x | _ => none
def asTR? : HLVal → Option TR | .tr x => some x | _ => none
def asYR? : HLVal → Option YR | .yr x => some x | _ => none
def asMatchR? : HLVal → Option MatchR | .matchR x => some x | _ => none
def asOptTy? : HLVal → Option (Option HTy) | .optTy x => some x | _ => none
def asOptNat? : HLVal → Option (Option BNat) | .optNat x => some x | _ => none
def asTyCons? : HLVal → Option TyCons | .tyCons x => some x | _ => none
def asCons? : HLVal → Option Cons | .cons x => some x | _ => none
def asThy? : HLVal → Option Thy | .thy x => some x | _ => none
def asThyR? : HLVal → Option ThyR | .thyR x => some x | _ => none
def asThyThmR? : HLVal → Option ThyThmR | .thyThmR x => some x | _ => none
def asTydefR? : HLVal → Option TydefR | .tydefR x => some x | _ => none
def asReason? : HLVal → Option Reason | .reason x => some x | _ => none
def asStatus? : HLVal → Option Status | .status x => some x | _ => none
def asPolicy? : HLVal → Option Policy | .policy x => some x | _ => none
def asMode? : HLVal → Option Mode | .mode x => some x | _ => none
def asStd? : HLVal → Option Std | .std x => some x | _ => none
def asStdDef? : HLVal → Option StdDef | .stdDef x => some x | _ => none
def asStdDefs? : HLVal → Option (List StdDef) | .stdDefs x => some x | _ => none
def asObj? : HLVal → Option Obj | .obj x => some x | _ => none
def asCell? : HLVal → Option Cell | .cell x => some x | _ => none
def asTrie? : HLVal → Option Trie | .trie x => some x | _ => none
def asTable? : HLVal → Option Table | .table x => some x | _ => none
def asTables? : HLVal → Option Tables | .tables x => some x | _ => none
def asLabels? : HLVal → Option Labels | .labels x => some x | _ => none
def asBook? : HLVal → Option Book | .book x => some x | _ => none
def asKern? : HLVal → Option Kern | .kern x => some x | _ => none
def asReplay? : HLVal → Option Replay | .replay x => some x | _ => none
def asRecord? : HLVal → Option Record | .record x => some x | _ => none
def asRecords? : HLVal → Option Records | .records x => some x | _ => none
def asHeader? : HLVal → Option Header | .header x => some x | _ => none
def asTerminal? : HLVal → Option Terminal | .terminal x => some x | _ => none
def asDecoded? : HLVal → Option Decoded | .decoded x => some x | _ => none
def asVerdict? : HLVal → Option Verdict | .verdict x => some x | _ => none
def asStep? : HLVal → Option Step | .step x => some x | _ => none
def asValidity? : HLVal → Option Validity | .validity x => some x | _ => none
def asExec? : HLVal → Option Exec | .exec x => some x | _ => none
def asOut? : HLVal → Option Out | .out x => some x | _ => none

theorem asFlag?_eq_some {v : HLVal} {x : Flag} : v.asFlag? = some x ↔ v = .flag x := by cases v with | flag _ => simp [asFlag?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asOrd?_eq_some {v : HLVal} {x : Ord} : v.asOrd? = some x ↔ v = .ord x := by cases v with | ord _ => simp [asOrd?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asNib?_eq_some {v : HLVal} {x : Nib} : v.asNib? = some x ↔ v = .nib x := by cases v with | nib _ => simp [asNib?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asBits4?_eq_some {v : HLVal} {x : Bits4} : v.asBits4? = some x ↔ v = .bits4 x := by cases v with | bits4 _ => simp [asBits4?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asByte?_eq_some {v : HLVal} {x : Byte} : v.asByte? = some x ↔ v = .byte x := by cases v with | byte _ => simp [asByte?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asStr?_eq_some {v : HLVal} {x : Str} : v.asStr? = some x ↔ v = .str x := by cases v with | str _ => simp [asStr?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asStrs?_eq_some {v : HLVal} {x : Strs} : v.asStrs? = some x ↔ v = .strs x := by cases v with | strs _ => simp [asStrs?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asBNat?_eq_some {v : HLVal} {x : BNat} : v.asBNat? = some x ↔ v = .bnat x := by cases v with | bnat _ => simp [asBNat?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asIds?_eq_some {v : HLVal} {x : Ids} : v.asIds? = some x ↔ v = .ids x := by cases v with | ids _ => simp [asIds?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asIdPairs?_eq_some {v : HLVal} {x : IdPairs} : v.asIdPairs? = some x ↔ v = .idPairs x := by cases v with | idPairs _ => simp [asIdPairs?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asTy?_eq_some {v : HLVal} {x : HTy} : v.asTy? = some x ↔ v = .ty x := by cases v with | ty _ => simp [asTy?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asTys?_eq_some {v : HLVal} {x : Tys} : v.asTys? = some x ↔ v = .tys x := by cases v with | tys _ => simp [asTys?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asTm?_eq_some {v : HLVal} {x : HTerm} : v.asTm? = some x ↔ v = .tm x := by cases v with | tm _ => simp [asTm?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asTms?_eq_some {v : HLVal} {x : Tms} : v.asTms? = some x ↔ v = .tms x := by cases v with | tms _ => simp [asTms?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asThm?_eq_some {v : HLVal} {x : HThm} : v.asThm? = some x ↔ v = .thm x := by cases v with | thm _ => simp [asThm?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asThms?_eq_some {v : HLVal} {x : Thms} : v.asThms? = some x ↔ v = .thms x := by cases v with | thms _ => simp [asThms?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asTyPairs?_eq_some {v : HLVal} {x : TyPairs} : v.asTyPairs? = some x ↔ v = .tyPairs x := by cases v with | tyPairs _ => simp [asTyPairs?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asTmPairs?_eq_some {v : HLVal} {x : TmPairs} : v.asTmPairs? = some x ↔ v = .tmPairs x := by cases v with | tmPairs _ => simp [asTmPairs?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asFunTy?_eq_some {v : HLVal} {x : FunTy} : v.asFunTy? = some x ↔ v = .funTy x := by cases v with | funTy _ => simp [asFunTy?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asSplitEq?_eq_some {v : HLVal} {x : SplitEq} : v.asSplitEq? = some x ↔ v = .splitEq x := by cases v with | splitEq _ => simp [asSplitEq?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asInstR?_eq_some {v : HLVal} {x : InstR} : v.asInstR? = some x ↔ v = .instR x := by cases v with | instR _ => simp [asInstR?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asVsR?_eq_some {v : HLVal} {x : VsR} : v.asVsR? = some x ↔ v = .vsR x := by cases v with | vsR _ => simp [asVsR?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asKR?_eq_some {v : HLVal} {x : KR} : v.asKR? = some x ↔ v = .kr x := by cases v with | kr _ => simp [asKR?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asTR?_eq_some {v : HLVal} {x : TR} : v.asTR? = some x ↔ v = .tr x := by cases v with | tr _ => simp [asTR?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asYR?_eq_some {v : HLVal} {x : YR} : v.asYR? = some x ↔ v = .yr x := by cases v with | yr _ => simp [asYR?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asMatchR?_eq_some {v : HLVal} {x : MatchR} : v.asMatchR? = some x ↔ v = .matchR x := by cases v with | matchR _ => simp [asMatchR?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asOptTy?_eq_some {v : HLVal} {x : Option HTy} : v.asOptTy? = some x ↔ v = .optTy x := by cases v with | optTy _ => simp [asOptTy?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asOptNat?_eq_some {v : HLVal} {x : Option BNat} : v.asOptNat? = some x ↔ v = .optNat x := by cases v with | optNat _ => simp [asOptNat?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asTyCons?_eq_some {v : HLVal} {x : TyCons} : v.asTyCons? = some x ↔ v = .tyCons x := by cases v with | tyCons _ => simp [asTyCons?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asCons?_eq_some {v : HLVal} {x : Cons} : v.asCons? = some x ↔ v = .cons x := by cases v with | cons _ => simp [asCons?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asThy?_eq_some {v : HLVal} {x : Thy} : v.asThy? = some x ↔ v = .thy x := by cases v with | thy _ => simp [asThy?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asThyR?_eq_some {v : HLVal} {x : ThyR} : v.asThyR? = some x ↔ v = .thyR x := by cases v with | thyR _ => simp [asThyR?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asThyThmR?_eq_some {v : HLVal} {x : ThyThmR} : v.asThyThmR? = some x ↔ v = .thyThmR x := by cases v with | thyThmR _ => simp [asThyThmR?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asTydefR?_eq_some {v : HLVal} {x : TydefR} : v.asTydefR? = some x ↔ v = .tydefR x := by cases v with | tydefR _ => simp [asTydefR?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asReason?_eq_some {v : HLVal} {x : Reason} : v.asReason? = some x ↔ v = .reason x := by cases v with | reason _ => simp [asReason?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asStatus?_eq_some {v : HLVal} {x : Status} : v.asStatus? = some x ↔ v = .status x := by cases v with | status _ => simp [asStatus?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asPolicy?_eq_some {v : HLVal} {x : Policy} : v.asPolicy? = some x ↔ v = .policy x := by cases v with | policy _ => simp [asPolicy?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asMode?_eq_some {v : HLVal} {x : Mode} : v.asMode? = some x ↔ v = .mode x := by cases v with | mode _ => simp [asMode?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asStd?_eq_some {v : HLVal} {x : Std} : v.asStd? = some x ↔ v = .std x := by cases v with | std _ => simp [asStd?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asStdDef?_eq_some {v : HLVal} {x : StdDef} : v.asStdDef? = some x ↔ v = .stdDef x := by cases v with | stdDef _ => simp [asStdDef?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asStdDefs?_eq_some {v : HLVal} {x : List StdDef} : v.asStdDefs? = some x ↔ v = .stdDefs x := by cases v with | stdDefs _ => simp [asStdDefs?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asObj?_eq_some {v : HLVal} {x : Obj} : v.asObj? = some x ↔ v = .obj x := by cases v with | obj _ => simp [asObj?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asCell?_eq_some {v : HLVal} {x : Cell} : v.asCell? = some x ↔ v = .cell x := by cases v with | cell _ => simp [asCell?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asTrie?_eq_some {v : HLVal} {x : Trie} : v.asTrie? = some x ↔ v = .trie x := by cases v with | trie _ => simp [asTrie?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asTable?_eq_some {v : HLVal} {x : Table} : v.asTable? = some x ↔ v = .table x := by cases v with | table _ => simp [asTable?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asTables?_eq_some {v : HLVal} {x : Tables} : v.asTables? = some x ↔ v = .tables x := by cases v with | tables _ => simp [asTables?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asLabels?_eq_some {v : HLVal} {x : Labels} : v.asLabels? = some x ↔ v = .labels x := by cases v with | labels _ => simp [asLabels?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asBook?_eq_some {v : HLVal} {x : Book} : v.asBook? = some x ↔ v = .book x := by cases v with | book _ => simp [asBook?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asKern?_eq_some {v : HLVal} {x : Kern} : v.asKern? = some x ↔ v = .kern x := by cases v with | kern _ => simp [asKern?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asReplay?_eq_some {v : HLVal} {x : Replay} : v.asReplay? = some x ↔ v = .replay x := by cases v with | replay _ => simp [asReplay?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asRecord?_eq_some {v : HLVal} {x : Record} : v.asRecord? = some x ↔ v = .record x := by cases v with | record _ => simp [asRecord?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asRecords?_eq_some {v : HLVal} {x : Records} : v.asRecords? = some x ↔ v = .records x := by cases v with | records _ => simp [asRecords?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asHeader?_eq_some {v : HLVal} {x : Header} : v.asHeader? = some x ↔ v = .header x := by cases v with | header _ => simp [asHeader?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asTerminal?_eq_some {v : HLVal} {x : Terminal} : v.asTerminal? = some x ↔ v = .terminal x := by cases v with | terminal _ => simp [asTerminal?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asDecoded?_eq_some {v : HLVal} {x : Decoded} : v.asDecoded? = some x ↔ v = .decoded x := by cases v with | decoded _ => simp [asDecoded?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asVerdict?_eq_some {v : HLVal} {x : Verdict} : v.asVerdict? = some x ↔ v = .verdict x := by cases v with | verdict _ => simp [asVerdict?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asStep?_eq_some {v : HLVal} {x : Step} : v.asStep? = some x ↔ v = .step x := by cases v with | step _ => simp [asStep?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asValidity?_eq_some {v : HLVal} {x : Validity} : v.asValidity? = some x ↔ v = .validity x := by cases v with | validity _ => simp [asValidity?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asExec?_eq_some {v : HLVal} {x : Exec} : v.asExec? = some x ↔ v = .exec x := by cases v with | exec _ => simp [asExec?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
theorem asOut?_eq_some {v : HLVal} {x : Out} : v.asOut? = some x ↔ v = .out x := by cases v with | out _ => simp [asOut?] | _ => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)

theorem asFlag?_flag (x : Flag) : (HLVal.flag x).asFlag? = some x := rfl
theorem asOrd?_ord (x : Ord) : (HLVal.ord x).asOrd? = some x := rfl
theorem asNib?_nib (x : Nib) : (HLVal.nib x).asNib? = some x := rfl
theorem asBits4?_bits4 (x : Bits4) : (HLVal.bits4 x).asBits4? = some x := rfl
theorem asByte?_byte (x : Byte) : (HLVal.byte x).asByte? = some x := rfl
theorem asStr?_str (x : Str) : (HLVal.str x).asStr? = some x := rfl
theorem asStrs?_strs (x : Strs) : (HLVal.strs x).asStrs? = some x := rfl
theorem asBNat?_bnat (x : BNat) : (HLVal.bnat x).asBNat? = some x := rfl
theorem asIds?_ids (x : Ids) : (HLVal.ids x).asIds? = some x := rfl
theorem asIdPairs?_idPairs (x : IdPairs) : (HLVal.idPairs x).asIdPairs? = some x := rfl
theorem asTy?_ty (x : HTy) : (HLVal.ty x).asTy? = some x := rfl
theorem asTys?_tys (x : Tys) : (HLVal.tys x).asTys? = some x := rfl
theorem asTm?_tm (x : HTerm) : (HLVal.tm x).asTm? = some x := rfl
theorem asTms?_tms (x : Tms) : (HLVal.tms x).asTms? = some x := rfl
theorem asThm?_thm (x : HThm) : (HLVal.thm x).asThm? = some x := rfl
theorem asThms?_thms (x : Thms) : (HLVal.thms x).asThms? = some x := rfl
theorem asTyPairs?_tyPairs (x : TyPairs) : (HLVal.tyPairs x).asTyPairs? = some x := rfl
theorem asTmPairs?_tmPairs (x : TmPairs) : (HLVal.tmPairs x).asTmPairs? = some x := rfl
theorem asFunTy?_funTy (x : FunTy) : (HLVal.funTy x).asFunTy? = some x := rfl
theorem asSplitEq?_splitEq (x : SplitEq) : (HLVal.splitEq x).asSplitEq? = some x := rfl
theorem asInstR?_instR (x : InstR) : (HLVal.instR x).asInstR? = some x := rfl
theorem asVsR?_vsR (x : VsR) : (HLVal.vsR x).asVsR? = some x := rfl
theorem asKR?_kr (x : KR) : (HLVal.kr x).asKR? = some x := rfl
theorem asTR?_tr (x : TR) : (HLVal.tr x).asTR? = some x := rfl
theorem asYR?_yr (x : YR) : (HLVal.yr x).asYR? = some x := rfl
theorem asMatchR?_matchR (x : MatchR) : (HLVal.matchR x).asMatchR? = some x := rfl
theorem asOptTy?_optTy (x : Option HTy) : (HLVal.optTy x).asOptTy? = some x := rfl
theorem asOptNat?_optNat (x : Option BNat) : (HLVal.optNat x).asOptNat? = some x := rfl
theorem asTyCons?_tyCons (x : TyCons) : (HLVal.tyCons x).asTyCons? = some x := rfl
theorem asCons?_cons (x : Cons) : (HLVal.cons x).asCons? = some x := rfl
theorem asThy?_thy (x : Thy) : (HLVal.thy x).asThy? = some x := rfl
theorem asThyR?_thyR (x : ThyR) : (HLVal.thyR x).asThyR? = some x := rfl
theorem asThyThmR?_thyThmR (x : ThyThmR) : (HLVal.thyThmR x).asThyThmR? = some x := rfl
theorem asTydefR?_tydefR (x : TydefR) : (HLVal.tydefR x).asTydefR? = some x := rfl
theorem asReason?_reason (x : Reason) : (HLVal.reason x).asReason? = some x := rfl
theorem asStatus?_status (x : Status) : (HLVal.status x).asStatus? = some x := rfl
theorem asPolicy?_policy (x : Policy) : (HLVal.policy x).asPolicy? = some x := rfl
theorem asMode?_mode (x : Mode) : (HLVal.mode x).asMode? = some x := rfl
theorem asStd?_std (x : Std) : (HLVal.std x).asStd? = some x := rfl
theorem asStdDef?_stdDef (x : StdDef) : (HLVal.stdDef x).asStdDef? = some x := rfl
theorem asStdDefs?_stdDefs (x : List StdDef) : (HLVal.stdDefs x).asStdDefs? = some x := rfl
theorem asObj?_obj (x : Obj) : (HLVal.obj x).asObj? = some x := rfl
theorem asCell?_cell (x : Cell) : (HLVal.cell x).asCell? = some x := rfl
theorem asTrie?_trie (x : Trie) : (HLVal.trie x).asTrie? = some x := rfl
theorem asTable?_table (x : Table) : (HLVal.table x).asTable? = some x := rfl
theorem asTables?_tables (x : Tables) : (HLVal.tables x).asTables? = some x := rfl
theorem asLabels?_labels (x : Labels) : (HLVal.labels x).asLabels? = some x := rfl
theorem asBook?_book (x : Book) : (HLVal.book x).asBook? = some x := rfl
theorem asKern?_kern (x : Kern) : (HLVal.kern x).asKern? = some x := rfl
theorem asReplay?_replay (x : Replay) : (HLVal.replay x).asReplay? = some x := rfl
theorem asRecord?_record (x : Record) : (HLVal.record x).asRecord? = some x := rfl
theorem asRecords?_records (x : Records) : (HLVal.records x).asRecords? = some x := rfl
theorem asHeader?_header (x : Header) : (HLVal.header x).asHeader? = some x := rfl
theorem asTerminal?_terminal (x : Terminal) : (HLVal.terminal x).asTerminal? = some x := rfl
theorem asDecoded?_decoded (x : Decoded) : (HLVal.decoded x).asDecoded? = some x := rfl
theorem asVerdict?_verdict (x : Verdict) : (HLVal.verdict x).asVerdict? = some x := rfl
theorem asStep?_step (x : Step) : (HLVal.step x).asStep? = some x := rfl
theorem asValidity?_validity (x : Validity) : (HLVal.validity x).asValidity? = some x := rfl
theorem asExec?_exec (x : Exec) : (HLVal.exec x).asExec? = some x := rfl
theorem asOut?_out (x : Out) : (HLVal.out x).asOut? = some x := rfl

end HLVal

/-! ## Section 4: Complete Flat Constructor Decoder (`hlEvalCon`, All 212 Constructors) -/

/-- Flat non-recursive constructor decoder covering all 212 data constructors of
`HOLLightKernel.module` using O(1) `asX?` projections (hot constructors ordered first; rare
failure-reason constructors last). -/
def hlEvalCon : String → List HLVal → Option HLVal
  -- Data (33 constructors)
  | "hl:yes", [] => some (.flag .yes)
  | "hl:no", [] => some (.flag .no)
  | "hl:lt", [] => some (.ord .lt)
  | "hl:eq", [] => some (.ord .eq)
  | "hl:gt", [] => some (.ord .gt)
  | "hl:x0", [] => some (.nib .x0)
  | "hl:x1", [] => some (.nib .x1)
  | "hl:x2", [] => some (.nib .x2)
  | "hl:x3", [] => some (.nib .x3)
  | "hl:x4", [] => some (.nib .x4)
  | "hl:x5", [] => some (.nib .x5)
  | "hl:x6", [] => some (.nib .x6)
  | "hl:x7", [] => some (.nib .x7)
  | "hl:x8", [] => some (.nib .x8)
  | "hl:x9", [] => some (.nib .x9)
  | "hl:xa", [] => some (.nib .xa)
  | "hl:xb", [] => some (.nib .xb)
  | "hl:xc", [] => some (.nib .xc)
  | "hl:xd", [] => some (.nib .xd)
  | "hl:xe", [] => some (.nib .xe)
  | "hl:xf", [] => some (.nib .xf)
  | "hl:bits4", [a, b, c, d] => do
      let b3 ← a.asFlag?; let b2 ← b.asFlag?; let b1 ← c.asFlag?; let b0 ← d.asFlag?
      pure (.bits4 (.bits4 b3 b2 b1 b0))
  | "hl:byte", [a, b] => do
      let hi ← a.asNib?; let lo ← b.asNib?; pure (.byte (.byte hi lo))
  | "hl:nnil", [] => some (.str .nnil)
  | "hl:ncons", [a, b] => do
      let x ← a.asByte?; let xs ← b.asStr?; pure (.str (.ncons x xs))
  | "hl:ss-nil", [] => some (.strs .nil)
  | "hl:ss-cons", [a, b] => do
      let x ← a.asStr?; let xs ← b.asStrs?; pure (.strs (.cons x xs))
  | "hl:nz", [] => some (.bnat .nz)
  | "hl:nb0", [a] => do
      let n ← a.asBNat?; pure (.bnat (.nb0 n))
  | "hl:nb1", [a] => do
      let n ← a.asBNat?; pure (.bnat (.nb1 n))
  | "hl:ids-nil", [] => some (.ids .nil)
  | "hl:ids-cons", [a, b] => do
      let x ← a.asBNat?; let xs ← b.asIds?; pure (.ids (.cons x xs))
  | "hl:idp-nil", [] => some (.idPairs .nil)
  | "hl:idp-cons", [a, b, c] => do
      let x ← a.asBNat?; let y ← b.asBNat?; let xs ← c.asIdPairs?
      pure (.idPairs (.cons x y xs))
  -- Syntax & Kernel results (37 constructors)
  | "hl:Tyvar", [a] => do
      let n ← a.asStr?; pure (.ty (.Tyvar n))
  | "hl:Tyapp", [a, b] => do
      let n ← a.asStr?; let args ← b.asTys?; pure (.ty (.Tyapp n args))
  | "hl:tynil", [] => some (.tys .tynil)
  | "hl:tycons", [a, b] => do
      let x ← a.asTy?; let xs ← b.asTys?; pure (.tys (.tycons x xs))
  | "hl:Var", [a, b] => do
      let n ← a.asStr?; let ty ← b.asTy?; pure (.tm (.Var n ty))
  | "hl:Const", [a, b] => do
      let n ← a.asStr?; let ty ← b.asTy?; pure (.tm (.Const n ty))
  | "hl:Comb", [a, b] => do
      let f ← a.asTm?; let x ← b.asTm?; pure (.tm (.Comb f x))
  | "hl:Abs", [a, b] => do
      let v ← a.asTm?; let b' ← b.asTm?; pure (.tm (.Abs v b'))
  | "hl:tmnil", [] => some (.tms .tmnil)
  | "hl:tmcons", [a, b] => do
      let x ← a.asTm?; let xs ← b.asTms?; pure (.tms (.tmcons x xs))
  | "hl:Sequent", [a, b] => do
      let asl ← a.asTms?; let c ← b.asTm?; pure (.thm ⟨asl, c⟩)
  | "hl:thnil", [] => some (.thms .nil)
  | "hl:thcons", [a, b] => do
      let x ← a.asThm?; let xs ← b.asThms?; pure (.thms (.cons x xs))
  | "hl:typ-nil", [] => some (.tyPairs .nil)
  | "hl:typ-cons", [a, b, c] => do
      let val ← a.asTy?; let key ← b.asTy?; let xs ← c.asTyPairs?
      pure (.tyPairs (.cons val key xs))
  | "hl:tmp-nil", [] => some (.tmPairs .nil)
  | "hl:tmp-cons", [a, b, c] => do
      let val ← a.asTm?; let key ← b.asTm?; let xs ← c.asTmPairs?
      pure (.tmPairs (.cons val key xs))
  | "hl:fun-parts", [a, b] => do
      let d ← a.asTy?; let r ← b.asTy?; pure (.funTy (.funParts d r))
  | "hl:not-fun", [] => some (.funTy .notFun)
  | "hl:eqn", [a, b, c] => do
      let op ← a.asTm?; let l ← b.asTm?; let r ← c.asTm?; pure (.splitEq (.eqn op l r))
  | "hl:no-eqn", [] => some (.splitEq .noEqn)
  | "hl:some-ty", [a] => do
      let ty ← a.asTy?; pure (.optTy (some ty))
  | "hl:none-ty", [] => some (.optTy none)
  | "hl:some-nat", [a] => do
      let n ← a.asBNat?; pure (.optNat (some n))
  | "hl:none-nat", [] => some (.optNat none)
  | "hl:vs-ok", [a] => do
      let tm ← a.asTm?; pure (.vsR (.ok tm))
  | "hl:vs-bad", [] => some (.vsR .bad)
  | "hl:inst-ok", [a] => do
      let tm ← a.asTm?; pure (.instR (.ok tm))
  | "hl:inst-clash", [a] => do
      let tm ← a.asTm?; pure (.instR (.clash tm))
  | "hl:ok", [a] => do
      let th ← a.asThm?; pure (.kr (.ok th))
  | "hl:fail", [a] => do
      let r ← a.asReason?; pure (.kr (.fail r))
  | "hl:tm-ok", [a] => do
      let tm ← a.asTm?; pure (.tr (.ok tm))
  | "hl:tm-fail", [a] => do
      let r ← a.asReason?; pure (.tr (.fail r))
  | "hl:ty-ok", [a] => do
      let ty ← a.asTy?; pure (.yr (.ok ty))
  | "hl:ty-fail", [a] => do
      let r ← a.asReason?; pure (.yr (.fail r))
  | "hl:match-ok", [a] => do
      let b ← a.asTyPairs?; pure (.matchR (.ok b))
  | "hl:match-fail", [] => some (.matchR .fail)
  -- Theory structures (12 constructors)
  | "hl:tc-nil", [] => some (.tyCons .nil)
  | "hl:tc-cons", [a, b, c] => do
      let n ← a.asStr?; let k ← b.asBNat?; let xs ← c.asTyCons?
      pure (.tyCons (.cons n k xs))
  | "hl:cc-nil", [] => some (.cons .nil)
  | "hl:cc-cons", [a, b, c] => do
      let n ← a.asStr?; let ty ← b.asTy?; let xs ← c.asCons?
      pure (.cons (.cons n ty xs))
  | "hl:Theory", [a, b, c, d] => do
      let tcs ← a.asTyCons?; let ccs ← b.asCons?; let ax ← c.asThms?; let df ← d.asThms?
      pure (.thy ⟨tcs, ccs, ax, df⟩)
  | "hl:thy-ok", [a] => do
      let thy ← a.asThy?; pure (.thyR (.ok thy))
  | "hl:thy-fail", [a] => do
      let r ← a.asReason?; pure (.thyR (.fail r))
  | "hl:thy-thm", [a, b] => do
      let thy ← a.asThy?; let th ← b.asThm?; pure (.thyThmR (.ok thy th))
  | "hl:thy-thm-fail", [a] => do
      let r ← a.asReason?; pure (.thyThmR (.fail r))
  | "hl:tydef-ok", [a, b, c] => do
      let thy ← a.asThy?; let th1 ← b.asThm?; let th2 ← c.asThm?
      pure (.tydefR (.ok thy th1 th2))
  | "hl:tydef-fail", [a] => do
      let r ← a.asReason?; pure (.tydefR (.fail r))
  | "hl:tydef-fail-partial", [a, b] => do
      let thy ← a.asThy?; let r ← b.asReason?; pure (.tydefR (.failPartial thy r))
  -- Replay, Policy, Std, Tables, Verdicts (54 constructors)
  | "hl:st-refused", [] => some (.status .refused)
  | "hl:st-policy", [] => some (.status .policy)
  | "hl:open", [] => some (.policy .openPol)
  | "hl:standard", [] => some (.policy .standard)
  | "hl:sealed", [] => some (.policy .sealed)
  | "hl:strict", [] => some (.mode .strict)
  | "hl:probe", [] => some (.mode .probe)
  | "hl:std", [a, b] => do
      let tys ← a.asStrs?; let cons ← b.asStrs?; pure (.std ⟨tys, cons⟩)
  | "hl:sd", [a, b, c] => do
      let n ← a.asStr?; let ty ← b.asTy?; let body ← c.asTm?; pure (.stdDef ⟨n, ty, body⟩)
  | "hl:sd-nil", [] => some (.stdDefs [])
  | "hl:sd-cons", [a, b] => do
      let d ← a.asStdDef?; let ds ← b.asStdDefs?; pure (.stdDefs (d :: ds))
  | "hl:o-name", [a] => do
      let s ← a.asStr?; pure (.obj (.name s))
  | "hl:o-type", [a] => do
      let ty ← a.asTy?; pure (.obj (.type ty))
  | "hl:o-term", [a] => do
      let tm ← a.asTm?; pure (.obj (.term tm))
  | "hl:o-thm", [a, b] => do
      let th ← a.asThm?; let deps ← b.asIds?; pure (.obj (.thm th deps))
  | "hl:c-none", [] => some (.cell .none)
  | "hl:c-ok", [a] => do
      let o ← a.asObj?; pure (.cell (.ok o))
  | "hl:c-failed", [] => some (.cell .failed)
  | "hl:c-dropped", [] => some (.cell .dropped)
  | "hl:tleaf", [] => some (.trie .leaf)
  | "hl:tnode", [a, b, c] => do
      let cell ← a.asCell?; let t0 ← b.asTrie?; let t1 ← c.asTrie?
      pure (.trie (.node cell t0 t1))
  | "hl:table", [a, b] => do
      let next ← a.asBNat?; let t ← b.asTrie?; pure (.table ⟨next, t⟩)
  | "hl:tables", [a, b, c, d] => do
      let nm ← a.asTable?; let ty ← b.asTable?; let tm ← c.asTable?; let th ← d.asTable?
      pure (.tables ⟨nm, ty, tm, th⟩)
  | "hl:lb-nil", [] => some (.labels .nil)
  | "hl:lb-cons", [a, b, c] => do
      let h ← a.asBNat?; let n ← b.asStr?; let xs ← c.asLabels?
      pure (.labels (.cons h n xs))
  | "hl:book", [a, b, c, d, e, f] => do
      let mode ← a.asMode?; let lr ← b.asFlag?; let em ← c.asThms?
      let lb ← d.asLabels?; let nr ← e.asBNat?; let nf ← f.asBNat?
      pure (.book ⟨mode, lr, em, lb, nr, nf⟩)
  | "hl:kern", [a, b, c] => do
      let thy ← a.asThy?; let pol ← b.asPolicy?; let s ← c.asStd?
      pure (.kern ⟨thy, pol, s⟩)
  | "hl:replay", [a, b, c] => do
      let k ← a.asKern?; let tb ← b.asTables?; let bk ← c.asBook?
      pure (.replay ⟨k, tb, bk⟩)
  | "hl:rnil", [] => some (.records .nil)
  | "hl:rcons", [a, b] => do
      let r ← a.asRecord?; let rs ← b.asRecords?; pure (.records (.cons r rs))
  | "hl:header", [a, b] => do
      let pol ← a.asPolicy?; let mode ← b.asMode?; pure (.header (.ok pol mode))
  | "hl:header-malformed", [] => some (.header .malformed)
  | "hl:end-ok", [] => some (.terminal .ok)
  | "hl:end-malformed", [a] => do
      let r ← a.asReason?; pure (.terminal (.malformed r))
  | "hl:decoded", [a, b, c] => do
      let rs ← a.asRecords?; let h ← b.asHeader?; let t ← c.asTerminal?
      pure (.decoded ⟨rs, h, t⟩)
  | "hl:accepted", [a, b] => do
      let nr ← a.asBNat?; let em ← b.asThms?; pure (.verdict (.accepted nr em))
  | "hl:refused", [a, b, c] => do
      let st ← a.asStatus?; let r ← b.asReason?; let nr ← c.asBNat?
      pure (.verdict (.refused st r nr))
  | "hl:malformed", [a, b] => do
      let r ← a.asReason?; let nr ← b.asBNat?; pure (.verdict (.malformed r nr))
  | "hl:probe-refused", [a] => do
      let nf ← a.asBNat?; pure (.verdict (.probeRefused nf))
  | "hl:continue", [a] => do
      let rp ← a.asReplay?; pure (.step (.continue rp))
  | "hl:stop", [a] => do
      let v ← a.asVerdict?; pure (.step (.stop v))
  | "hl:valid", [] => some (.validity .valid)
  | "hl:depfail", [] => some (.validity .depfail)
  | "hl:invalid", [a] => do
      let r ← a.asReason?; pure (.validity (.invalid r))
  | "hl:x-ok", [a] => do
      let rp ← a.asReplay?; pure (.exec (.ok rp))
  | "hl:x-refused", [a, b] => do
      let st ← a.asStatus?; let r ← b.asReason?; pure (.exec (.refused st r))
  | "hl:x-check-failed", [] => some (.exec .checkFailed)
  | "hl:x-malformed", [a] => do
      let r ← a.asReason?; pure (.exec (.malformed r))
  | "hl:out-none", [] => some (.out .none)
  | "hl:out-type", [] => some (.out .type)
  | "hl:out-term", [] => some (.out .term)
  | "hl:out-thm", [] => some (.out .thm)
  | "hl:out-thm2", [] => some (.out .thm2)
  -- HOLR v1 Records (32 constructors)
  | "holr:NAME", [a] => do
      let s ← a.asStr?; pure (.record (.name s))
  | "holr:TYVAR", [a] => do
      let n ← a.asBNat?; pure (.record (.tyvar n))
  | "holr:TYAPP", [a, b] => do
      let n ← a.asBNat?; let args ← b.asIds?; pure (.record (.tyapp n args))
  | "holr:VAR", [a, b] => do
      let n ← a.asBNat?; let y ← b.asBNat?; pure (.record (.var n y))
  | "holr:CONST", [a, b] => do
      let n ← a.asBNat?; let y ← b.asBNat?; pure (.record (.const n y))
  | "holr:COMB", [a, b] => do
      let x ← a.asBNat?; let y ← b.asBNat?; pure (.record (.comb x y))
  | "holr:ABS", [a, b] => do
      let x ← a.asBNat?; let y ← b.asBNat?; pure (.record (.abs x y))
  | "holr:REFL", [a] => do
      let t ← a.asBNat?; pure (.record (.refl t))
  | "holr:TRANS", [a, b] => do
      let x ← a.asBNat?; let y ← b.asBNat?; pure (.record (.trans x y))
  | "holr:MK_COMB", [a, b] => do
      let x ← a.asBNat?; let y ← b.asBNat?; pure (.record (.mkComb x y))
  | "holr:ABS_RULE", [a, b] => do
      let t ← a.asBNat?; let h ← b.asBNat?; pure (.record (.absRule t h))
  | "holr:BETA", [a] => do
      let t ← a.asBNat?; pure (.record (.beta t))
  | "holr:ASSUME", [a] => do
      let t ← a.asBNat?; pure (.record (.assume t))
  | "holr:EQ_MP", [a, b] => do
      let x ← a.asBNat?; let y ← b.asBNat?; pure (.record (.eqMp x y))
  | "holr:DEDUCT_ANTISYM_RULE", [a, b] => do
      let x ← a.asBNat?; let y ← b.asBNat?; pure (.record (.deductAntisym x y))
  | "holr:INST_TYPE", [a, b] => do
      let ps ← a.asIdPairs?; let h ← b.asBNat?; pure (.record (.instType ps h))
  | "holr:INST", [a, b] => do
      let ps ← a.asIdPairs?; let h ← b.asBNat?; pure (.record (.inst ps h))
  | "holr:NEW_TYPE", [a, b] => do
      let n ← a.asBNat?; let k ← b.asBNat?; pure (.record (.newType n k))
  | "holr:NEW_CONSTANT", [a, b] => do
      let n ← a.asBNat?; let y ← b.asBNat?; pure (.record (.newConstant n y))
  | "holr:NEW_AXIOM", [a] => do
      let t ← a.asBNat?; pure (.record (.newAxiom t))
  | "holr:NEW_DEFINITION", [a] => do
      let t ← a.asBNat?; pure (.record (.newDefinition t))
  | "holr:NEW_TYPEDEF", [a, b, c, d] => do
      let nt ← a.asBNat?; let na ← b.asBNat?; let nr ← c.asBNat?; let h ← d.asBNat?
      pure (.record (.newTypedef nt na nr h))
  | "holr:POLICY", [a] => do
      let u ← a.asBNat?; pure (.record (.policy u))
  | "holr:EXPECT", [a, b, c] => do
      let h ← a.asBNat?; let ts ← b.asIds?; let t ← c.asBNat?
      pure (.record (.expect h ts t))
  | "holr:EXPECT_ALPHA", [a, b, c] => do
      let h ← a.asBNat?; let ts ← b.asIds?; let t ← c.asBNat?
      pure (.record (.expectAlpha h ts t))
  | "holr:EXPECT_AXIOMS", [a, b] => do
      let h ← a.asBNat?; let hs ← b.asIds?; pure (.record (.expectAxioms h hs))
  | "holr:EXPECT_REFUSED", [] => some (.record .expectRefused)
  | "holr:LABEL", [a, b] => do
      let h ← a.asBNat?; let n ← b.asBNat?; pure (.record (.label h n))
  | "holr:EMIT", [a] => do
      let h ← a.asBNat?; pure (.record (.emit h))
  | "holr:DROP_TYPE", [a] => do
      let i ← a.asBNat?; pure (.record (.dropType i))
  | "holr:DROP_TERM", [a] => do
      let i ← a.asBNat?; pure (.record (.dropTerm i))
  | "holr:DROP_THM", [a] => do
      let i ← a.asBNat?; pure (.record (.dropThm i))
  -- Failure Reasons (44 constructors)
  | "hl:r-mk-type-undeclared", [] => some (.reason .mkTypeUndeclared)
  | "hl:r-mk-type-arity", [] => some (.reason .mkTypeArity)
  | "hl:r-mk-const-undeclared", [] => some (.reason .mkConstUndeclared)
  | "hl:r-const-not-instance", [] => some (.reason .constNotInstance)
  | "hl:r-mk-abs-not-var", [] => some (.reason .mkAbsNotVar)
  | "hl:r-mk-comb-types", [] => some (.reason .mkCombTypes)
  | "hl:r-vsubst-bad", [] => some (.reason .vsubstBad)
  | "hl:r-trans", [] => some (.reason .trans)
  | "hl:r-mk-comb-not-eqs", [] => some (.reason .mkCombNotEqs)
  | "hl:r-mk-comb-rule-types", [] => some (.reason .mkCombRuleTypes)
  | "hl:r-abs", [] => some (.reason .abs)
  | "hl:r-beta", [] => some (.reason .beta)
  | "hl:r-assume", [] => some (.reason .assume)
  | "hl:r-eq-mp", [] => some (.reason .eqMp)
  | "hl:r-type-exists", [] => some (.reason .typeExists)
  | "hl:r-const-exists", [] => some (.reason .constExists)
  | "hl:r-axiom-not-bool", [] => some (.reason .axiomNotBool)
  | "hl:r-def-shape", [] => some (.reason .defShape)
  | "hl:r-def-already-const", [] => some (.reason .defAlreadyConst)
  | "hl:r-def-not-closed", [] => some (.reason .defNotClosed)
  | "hl:r-def-tyvars", [] => some (.reason .defTyvars)
  | "hl:r-tydef-consts", [] => some (.reason .tydefConsts)
  | "hl:r-tydef-hyps", [] => some (.reason .tydefHyps)
  | "hl:r-tydef-not-comb", [] => some (.reason .tydefNotComb)
  | "hl:r-tydef-not-closed", [] => some (.reason .tydefNotClosed)
  | "hl:r-tydef-type-exists", [] => some (.reason .tydefTypeExists)
  | "hl:r-axiom-policy", [] => some (.reason .axiomPolicy)
  | "hl:r-future-ref", [] => some (.reason .futureRef)
  | "hl:r-dropped-ref", [] => some (.reason .droppedRef)
  | "hl:r-expect", [] => some (.reason .expect)
  | "hl:r-bad-value", [] => some (.reason .badValue)
  | "hl:bad-magic", [] => some (.reason .badMagic)
  | "hl:bad-version", [] => some (.reason .badVersion)
  | "hl:bad-header", [] => some (.reason .badHeader)
  | "hl:truncated", [] => some (.reason .truncated)
  | "hl:bad-integer", [] => some (.reason .badInteger)
  | "hl:bad-opcode", [] => some (.reason .badOpcode)
  | "hl:trailing-bytes", [] => some (.reason .trailingBytes)
  | "hl:checksum-mismatch", [] => some (.reason .checksumMismatch)
  | "hl:count-mismatch", [] => some (.reason .countMismatch)
  | "hl:limit-exceeded", [] => some (.reason .limitExceeded)
  | "hl:missing-end", [] => some (.reason .missingEnd)
  | "hl:decoder-out-of-memory", [] => some (.reason .decoderOutOfMemory)
  | "hl:decoder-other", [] => some (.reason .decoderOther)
  | _, _ => none

/-! ## Section 5: Complete Head Soundness Specification (`HLHeadSound`, All 318 Heads, `False` Catch-All) -/

/-- Head-indexed soundness specification covering **all 318 judgment heads** of
`HOLLightKernel.module` with exact mathematical statements (and **`| _, _, _ => False`** catch-all,
so zero heads can ever fall through to `True`). -/
def HLHeadSound : String → List HLVal → Option HLVal → Prop
  -- Slice 01: Data primitives, strings, numerals, id lists
  | "hl:not", vs, ow => ∀ a, vs = [.flag a] → ow = some (.flag (flNot a))
  | "hl:then", vs, ow => ∀ o1 o2, vs = [.ord o1, .ord o2] → ow = some (.ord (o1.then o2))
  | "hl:ord-is-eq", vs, ow => ∀ o, vs = [.ord o] → ow = some (.flag (RuleModulePrimitives.ordIsEq o))
  | "hl:cmp-flag", vs, ow => ∀ a b, vs = [.flag a, .flag b] → ow = some (.ord (cmpFlag a b))
  | "hl:nib-bits", vs, ow => ∀ n, vs = [.nib n] → ow = some (.bits4 (nibBits n))
  | "hl:cmp-nib", vs, ow => ∀ a b, vs = [.nib a, .nib b] → ow = some (.ord (cmpNib a b))
  | "hl:cmp-byte", vs, ow => ∀ a b, vs = [.byte a, .byte b] → ow = some (.ord (cmpByte a b))
  | "hl:cmp-str", vs, ow => ∀ a b, vs = [.str a, .str b] → ow = some (.ord (cmpStr a b))
  | "hl:cmp-str-k", vs, ow => ∀ o xs ys, vs = [.ord o, .str xs, .str ys] → ow = some (.ord (cmpStrK o xs ys))
  | "hl:str-eq", vs, ow => ∀ a b, vs = [.str a, .str b] → ow = some (.flag (strEq a b))
  | "hl:str-prime", vs, ow => ∀ s, vs = [.str s] → ow = some (.str (strPrime s))
  | "hl:ss-mem", vs, ow => ∀ x xs, vs = [.str x, .strs xs] → ow = some (.flag (ssMem x xs))
  | "hl:ss-mem-k", vs, ow => ∀ e x xs, vs = [.flag e, .str x, .strs xs] → ow = some (.flag (ssMemK e x xs))
  | "hl:nat-inc", vs, ow => ∀ n, vs = [.bnat n] → ow = some (.bnat (natInc n))
  | "hl:cmp-nat", vs, ow => ∀ a b, vs = [.bnat a, .bnat b] → ow = some (.ord (cmpNat a b))
  | "hl:ids-merge", vs, ow => ∀ a b, vs = [.ids a, .ids b] → ow = some (.ids (idsMerge a b))
  | "hl:ids-merge-k", vs, ow => ∀ o x xs y ys, vs = [.ord o, .bnat x, .ids xs, .bnat y, .ids ys] → ow = some (.ids (idsMergeK o x xs y ys))
  | "hl:ids-set", vs, ow => ∀ a, vs = [.ids a] → ow = some (.ids (idsSet a))
  | "hl:ids-count", vs, ow => ∀ a, vs = [.ids a] → ow = some (.bnat (idsCount a))
  | "hl:ids-eq", vs, ow => ∀ a b, vs = [.ids a, .ids b] → ow = some (.flag (idsEq a b))
  | "hl:ids-eq-k", vs, ow => ∀ o xs ys, vs = [.ord o, .ids xs, .ids ys] → ow = some (.flag (idsEqK o xs ys))
  -- Slice 02: Builtin names, type & term construction/comparison/equality
  | "hl:nm-bool", vs, ow => vs = [] → ow = some (.str nmBool)
  | "hl:nm-fun", vs, ow => vs = [] → ow = some (.str nmFun)
  | "hl:nm-eq", vs, ow => vs = [] → ow = some (.str nmEq)
  | "hl:nm-A", vs, ow => vs = [] → ow = some (.str nmA)
  | "hl:nm-B", vs, ow => vs = [] → ow = some (.str nmB)
  | "hl:nm-a", vs, ow => vs = [] → ow = some (.str nmSmallA)
  | "hl:nm-r", vs, ow => vs = [] → ow = some (.str nmSmallR)
  | "hl:nm-ind", vs, ow => vs = [] → ow = some (.str nmInd)
  | "hl:nm-at", vs, ow => vs = [] → ow = some (.str nmAt)
  | "hl:nm-T", vs, ow => vs = [] → ow = some (.str nmT)
  | "hl:nm-and", vs, ow => vs = [] → ow = some (.str nmAnd)
  | "hl:nm-imp", vs, ow => vs = [] → ow = some (.str nmImp)
  | "hl:nm-all", vs, ow => vs = [] → ow = some (.str nmAll)
  | "hl:nm-ex", vs, ow => vs = [] → ow = some (.str nmEx)
  | "hl:nm-F", vs, ow => vs = [] → ow = some (.str nmF)
  | "hl:nm-neg", vs, ow => vs = [] → ow = some (.str nmNeg)
  | "hl:nm-one-one", vs, ow => vs = [] → ow = some (.str nmOneOne)
  | "hl:nm-onto", vs, ow => vs = [] → ow = some (.str nmOnto)
  | "hl:nm-p", vs, ow => vs = [] → ow = some (.str nmP)
  | "hl:nm-q", vs, ow => vs = [] → ow = some (.str nmQ)
  | "hl:nm-f", vs, ow => vs = [] → ow = some (.str nmFSmall)
  | "hl:nm-P", vs, ow => vs = [] → ow = some (.str nmBigP)
  | "hl:nm-x", vs, ow => vs = [] → ow = some (.str nmX)
  | "hl:nm-t", vs, ow => vs = [] → ow = some (.str nmTSmall)
  | "hl:nm-x1", vs, ow => vs = [] → ow = some (.str nmX1)
  | "hl:nm-x2", vs, ow => vs = [] → ow = some (.str nmX2)
  | "hl:nm-y", vs, ow => vs = [] → ow = some (.str nmY)
  | "hl:nm-g2064", vs, ow => vs = [] → ow = some (.str nmG2064)
  | "hl:nm-g2069", vs, ow => vs = [] → ow = some (.str nmG2069)
  | "hl:bool-ty", vs, ow => vs = [] → ow = some (.ty boolTy)
  | "hl:aty", vs, ow => vs = [] → ow = some (.ty aty)
  | "hl:mk-fun-ty", vs, ow => ∀ d r, vs = [.ty d, .ty r] → ow = some (.ty (mkFunTy d r))
  | "hl:dest-fun-ty", vs, ow => ∀ t, vs = [.ty t] → ow = some (.funTy (destFunTy t))
  | "hl:dest-fun-k", vs, ow => ∀ e d r, vs = [.flag e, .ty d, .ty r] → ow = some (.funTy (destFunK e d r))
  | "hl:cmp-type", vs, ow => ∀ a b, vs = [.ty a, .ty b] → ow = some (.ord (cmpType a b))
  | "hl:cmp-type-k", vs, ow => ∀ o a1 a2, vs = [.ord o, .tys a1, .tys a2] → ow = some (.ord (cmpTypeK o a1 a2))
  | "hl:cmp-types", vs, ow => ∀ a b, vs = [.tys a, .tys b] → ow = some (.ord (cmpTypes a b))
  | "hl:cmp-types-k", vs, ow => ∀ o xs ys, vs = [.ord o, .tys xs, .tys ys] → ow = some (.ord (cmpTypesK o xs ys))
  | "hl:ty-eq", vs, ow => ∀ a b, vs = [.ty a, .ty b] → ow = some (.flag (tyEq a b))
  | "hl:cmp-leaf", vs, ow => ∀ n1 t1 n2 t2, vs = [.str n1, .ty t1, .str n2, .ty t2] → ow = some (.ord (cmpLeaf n1 t1 n2 t2))
  | "hl:cmp-leaf-k", vs, ow => ∀ o t1 t2, vs = [.ord o, .ty t1, .ty t2] → ow = some (.ord (cmpLeafK o t1 t2))
  | "hl:cmp-term", vs, ow => ∀ a b, vs = [.tm a, .tm b] → ow = some (.ord (cmpTerm a b))
  | "hl:cmp-term-k", vs, ow => ∀ o a b, vs = [.ord o, .tm a, .tm b] → ow = some (.ord (cmpTermK o a b))
  | "hl:tm-eq", vs, ow => ∀ a b, vs = [.tm a, .tm b] → ow = some (.flag (tmEq a b))
  | "hl:tms-eq", vs, ow => ∀ a b, vs = [.tms a, .tms b] → ow = some (.flag (tmsEq a b))
  | "hl:tms-eq-k", vs, ow => ∀ e xs ys, vs = [.flag e, .tms xs, .tms ys] → ow = some (.flag (tmsEqK e xs ys))
  -- Slice 03: Type/term lists, type_subst, type_of, frees, vfree_in, variant
  | "hl:ty-mem", vs, ow => ∀ x l, vs = [.ty x, .tys l] → ow = some (.flag (tyMem x l))
  | "hl:ty-mem-k", vs, ow => ∀ e x ys, vs = [.flag e, .ty x, .tys ys] → ow = some (.flag (tyMemK e x ys))
  | "hl:ty-insert", vs, ow => ∀ x l, vs = [.ty x, .tys l] → ow = some (.tys (tyInsert x l))
  | "hl:ty-insert-k", vs, ow => ∀ e x l, vs = [.flag e, .ty x, .tys l] → ow = some (.tys (tyInsertK e x l))
  | "hl:ty-union", vs, ow => ∀ a b, vs = [.tys a, .tys b] → ow = some (.tys (tyUnion a b))
  | "hl:ty-subset", vs, ow => ∀ a b, vs = [.tys a, .tys b] → ow = some (.flag (tySubset a b))
  | "hl:ty-subset-k", vs, ow => ∀ e t l2, vs = [.flag e, .tys t, .tys l2] → ow = some (.flag (tySubsetK e t l2))
  | "hl:ty-sort", vs, ow => ∀ l, vs = [.tys l] → ow = some (.tys (tySort l))
  | "hl:ty-sort-insert", vs, ow => ∀ x l, vs = [.ty x, .tys l] → ow = some (.tys (tySortInsert x l))
  | "hl:ty-sort-insert-k", vs, ow => ∀ o x y ys, vs = [.ord o, .ty x, .ty y, .tys ys] → ow = some (.tys (tySortInsertK o x y ys))
  | "hl:ty-length", vs, ow => ∀ l, vs = [.tys l] → ow = some (.bnat (tyLength l))
  | "hl:tyvars", vs, ow => ∀ t, vs = [.ty t] → ow = some (.tys (tyvars t))
  | "hl:tyvars-list", vs, ow => ∀ l, vs = [.tys l] → ow = some (.tys (tyvarsList l))
  | "hl:typ-rev-assocd", vs, ow => ∀ key xs d, vs = [.ty key, .tyPairs xs, .ty d] → ow = some (.ty (typRevAssocD key xs d))
  | "hl:typ-rev-assocd-k", vs, ow => ∀ e key val xs d, vs = [.flag e, .ty key, .ty val, .tyPairs xs, .ty d] → ow = some (.ty (typRevAssocDK e key val xs d))
  | "hl:type-subst", vs, ow => ∀ i ty, vs = [.tyPairs i, .ty ty] → ow = some (.ty (typeSubst i ty))
  | "hl:type-subst-list", vs, ow => ∀ i a, vs = [.tyPairs i, .tys a] → ow = some (.tys (typeSubstList i a))
  | "hl:tm-mem", vs, ow => ∀ x l, vs = [.tm x, .tms l] → ow = some (.flag (tmMem x l))
  | "hl:tm-mem-k", vs, ow => ∀ e x ys, vs = [.flag e, .tm x, .tms ys] → ow = some (.flag (tmMemK e x ys))
  | "hl:tm-insert", vs, ow => ∀ x l, vs = [.tm x, .tms l] → ow = some (.tms (tmInsert x l))
  | "hl:tm-insert-k", vs, ow => ∀ e x l, vs = [.flag e, .tm x, .tms l] → ow = some (.tms (tmInsertK e x l))
  | "hl:tm-union", vs, ow => ∀ a b, vs = [.tms a, .tms b] → ow = some (.tms (tmUnion a b))
  | "hl:tm-subtract", vs, ow => ∀ a b, vs = [.tms a, .tms b] → ow = some (.tms (tmSubtract a b))
  | "hl:tm-subtract-k", vs, ow => ∀ e x rest, vs = [.flag e, .tm x, .tms rest] → ow = some (.tms (tmSubtractK e x rest))
  | "hl:tmp-rev-assocd", vs, ow => ∀ key xs d, vs = [.tm key, .tmPairs xs, .tm d] → ow = some (.tm (tmpRevAssocD key xs d))
  | "hl:tmp-rev-assocd-k", vs, ow => ∀ e key val xs d, vs = [.flag e, .tm key, .tm val, .tmPairs xs, .tm d] → ow = some (.tm (tmpRevAssocDK e key val xs d))
  | "hl:type-of", vs, ow => ∀ tm, vs = [.tm tm] → ∃ ty, ow = some (.ty ty) ∧ typeOf? tm = some ty
  | "hl:frees", vs, ow => ∀ tm, vs = [.tm tm] → ow = some (.tms (frees tm))
  | "hl:freesl", vs, ow => ∀ a, vs = [.tms a] → ow = some (.tms (freesl a))
  | "hl:freesin", vs, ow => ∀ acc tm, vs = [.tms acc, .tm tm] → ow = some (.flag (freesin acc tm))
  | "hl:freesin-k", vs, ow => ∀ e acc tm, vs = [.flag e, .tms acc, .tm tm] → ow = some (.flag (freesinK e acc tm))
  | "hl:vfree-in", vs, ow => ∀ v tm, vs = [.tm v, .tm tm] → ow = some (.flag (vfreeIn v tm))
  | "hl:vfree-in-abs-k", vs, ow => ∀ e v bod, vs = [.flag e, .tm v, .tm bod] → ow = some (.flag (vfreeInAbsK e v bod))
  | "hl:vfree-in-comb-k", vs, ow => ∀ e v t, vs = [.flag e, .tm v, .tm t] → ow = some (.flag (vfreeInCombK e v t))
  | "hl:exists-vfree-in", vs, ow => ∀ v xs, vs = [.tm v, .tms xs] → ow = some (.flag (existsVfreeIn v xs))
  | "hl:exists-vfree-in-k", vs, ow => ∀ e v xs, vs = [.flag e, .tm v, .tms xs] → ow = some (.flag (existsVfreeInK e v xs))
  | "hl:type-vars-in-term", vs, ow => ∀ tm, vs = [.tm tm] → ow = some (.tys (typeVarsInTerm tm))
  | "hl:variant", vs, ow => ∀ avoid v, vs = [.tms avoid, .tm v] → ∃ r, ow = some (.tm r) ∧ Variant avoid v r
  | "hl:variant-k", vs, ow => ∀ e avoid n ty, vs = [.flag e, .tms avoid, .str n, .ty ty] →
      ∃ r, ow = some (.tm r) ∧ (existsVfreeIn (.Var n ty) avoid = e → Variant avoid (.Var n ty) r)
  -- Slice 04: vsubst, inst, safe-mk-eq, split-eq, alphaorder/orda/ordav
  | "hl:vsubst", vs, ow => ∀ theta tm, vs = [.tmPairs theta, .tm tm] →
      ∃ r, ow = some (.vsR r) ∧ VsubstSpec theta tm r
  | "hl:vsubst-k", vs, ow => ∀ e theta tm, vs = [.flag e, .tmPairs theta, .tm tm] →
      ∃ r, ow = some (.vsR r) ∧
        (∀ t x rest, theta = .cons t x rest → vsubstGood theta = e → VsubstSpec theta tm r)
  | "hl:vsubst-good", vs, ow => ∀ theta, vs = [.tmPairs theta] → ow = some (.flag (vsubstGood theta))
  | "hl:vsubst-good-k", vs, ow => ∀ e rest, vs = [.flag e, .tmPairs rest] → ow = some (.flag (vsubstGoodK e rest))
  | "hl:vsubst-pair-good", vs, ow => ∀ t x, vs = [.tm t, .tm x] → ow = some (.flag (vsubstPairGood t x))
  | "hl:vsubst-rec", vs, ow => ∀ il tm, vs = [.tmPairs il, .tm tm] →
      ∃ r, ow = some (.tm r) ∧ VsubstRec il tm r
  | "hl:vs-filter", vs, ow => ∀ il v, vs = [.tmPairs il, .tm v] → ow = some (.tmPairs (vsFilter il v))
  | "hl:vs-filter-k", vs, ow => ∀ e t x rest v, vs = [.flag e, .tm t, .tm x, .tmPairs rest, .tm v] →
      ow = some (.tmPairs (vsFilterK e t x rest v))
  | "hl:vs-abs-1", vs, ow => ∀ il2 v s, vs = [.tmPairs il2, .tm v, .tm s] →
      ∃ r, ow = some (.tm r) ∧ (∀ il, vsFilter il v = il2 → VsubstRec il (.Abs v s) r)
  | "hl:vs-abs-2", vs, ow => ∀ e il2 v s s1, vs = [.flag e, .tmPairs il2, .tm v, .tm s, .tm s1] →
      ∃ r, ow = some (.tm r) ∧
        (∀ il t0 x0 rest0, il2 = .cons t0 x0 rest0 → vsFilter il v = il2 →
          VsubstRec il2 s s1 → tmEq s1 s = e → VsubstRec il (.Abs v s) r)
  | "hl:vs-abs-3", vs, ow => ∀ c il2 v s s1, vs = [.flag c, .tmPairs il2, .tm v, .tm s, .tm s1] →
      ∃ r, ow = some (.tm r) ∧
        (∀ il t0 x0 rest0, il2 = .cons t0 x0 rest0 → vsFilter il v = il2 →
          VsubstRec il2 s s1 → tmEq s1 s = .no → vsCapture il2 v s = c → VsubstRec il (.Abs v s) r)
  | "hl:vs-capture", vs, ow => ∀ il v s, vs = [.tmPairs il, .tm v, .tm s] → ow = some (.flag (vsCapture il v s))
  | "hl:vs-capture-k", vs, ow => ∀ e x rest v s, vs = [.flag e, .tm x, .tmPairs rest, .tm v, .tm s] →
      ow = some (.flag (vsCaptureK e x rest v s))
  | "hl:vs-capture-k2", vs, ow => ∀ e rest v s, vs = [.flag e, .tmPairs rest, .tm v, .tm s] →
      ow = some (.flag (vsCaptureK2 e rest v s))
  | "hl:inst", vs, ow => ∀ tyin tm, vs = [.tyPairs tyin, .tm tm] →
      ∃ r, ow = some (.tm r) ∧ Inst tyin tm r
  | "hl:inst-rec", vs, ow => ∀ env tyin tm, vs = [.tmPairs env, .tyPairs tyin, .tm tm] →
      ∃ r, ow = some (.instR r) ∧ InstRec env tyin tm r
  | "hl:inst-var-k", vs, ow => ∀ e tm1, vs = [.flag e, .tm tm1] →
      ∃ r, ow = some (.instR r) ∧
        (∀ env tyin n ty, tm1 = .Var n (typeSubst tyin ty) →
          tmEq (tmpRevAssocD tm1 env (.Var n ty)) (.Var n ty) = e → InstRec env tyin (.Var n ty) r)
  | "hl:inst-comb-1", vs, ow => ∀ rf env tyin x, vs = [.instR rf, .tmPairs env, .tyPairs tyin, .tm x] →
      ∃ r, ow = some (.instR r) ∧ (∀ f, InstRec env tyin f rf → InstRec env tyin (.Comb f x) r)
  | "hl:inst-comb-2", vs, ow => ∀ f1 rx, vs = [.tm f1, .instR rx] →
      ∃ r, ow = some (.instR r) ∧
        (∀ env tyin f x, InstRec env tyin f (.ok f1) → InstRec env tyin x rx → InstRec env tyin (.Comb f x) r)
  | "hl:inst-abs-1", vs, ow => ∀ rt env tyin y y1 t, vs = [.instR rt, .tmPairs env, .tyPairs tyin, .tm y, .tm y1, .tm t] →
      ∃ r, ow = some (.instR r) ∧
        (∀ n ty, y = .Var n ty → y1 = .Var n (typeSubst tyin ty) →
          InstRec (.cons y y1 env) tyin t rt → InstRec env tyin (.Abs y t) r)
  | "hl:inst-abs-2", vs, ow => ∀ e w env tyin y y1 t, vs = [.flag e, .tm w, .tmPairs env, .tyPairs tyin, .tm y, .tm y1, .tm t] →
      ∃ r, ow = some (.instR r) ∧
        (∀ n ty, y = .Var n ty → y1 = .Var n (typeSubst tyin ty) →
          InstRec (.cons y y1 env) tyin t (.clash w) → tmEq w y1 = e → InstRec env tyin (.Abs y t) r)
  | "hl:inst-frees", vs, ow => ∀ tyin a, vs = [.tyPairs tyin, .tms a] →
      ∃ r, ow = some (.tms r) ∧ instFrees tyin a = some r
  | "hl:safe-mk-eq", vs, ow => ∀ l r, vs = [.tm l, .tm r] →
      ∃ e, ow = some (.tm e) ∧ safeMkEq? l r = some e
  | "hl:split-eq", vs, ow => ∀ tm, vs = [.tm tm] → ow = some (.splitEq (splitEq tm))
  | "hl:split-eq-k", vs, ow => ∀ e n ty l r, vs = [.flag e, .str n, .ty ty, .tm l, .tm r] →
      ow = some (.splitEq (splitEqK e n ty l r))
  | "hl:alphaorder", vs, ow => ∀ a b, vs = [.tm a, .tm b] →
      ∃ o, ow = some (.ord o) ∧ namedOrder [] a b = some o
  | "hl:orda", vs, ow => ∀ env a b, vs = [.tmPairs env, .tm a, .tm b] →
      ∃ o, ow = some (.ord o) ∧ ordaSpec env a b = some o
  | "hl:orda-comb-k", vs, ow => ∀ o env a b, vs = [.ord o, .tmPairs env, .tm a, .tm b] →
      ∃ r, ow = some (.ord r) ∧ ordaContK? o env a b = some r
  | "hl:orda-abs-k", vs, ow => ∀ o env a b, vs = [.ord o, .tmPairs env, .tm a, .tm b] →
      ∃ r, ow = some (.ord r) ∧ ordaContK? o env a b = some r
  | "hl:ordav", vs, ow => ∀ env a b, vs = [.tmPairs env, .tm a, .tm b] → ow = some (.ord (ordavSpec env a b))
  | "hl:ordav-k", vs, ow => ∀ e1 e2 env a b, vs = [.flag e1, .flag e2, .tmPairs env, .tm a, .tm b] →
      ow = some (.ord (ordavK e1 e2 env a b))
  -- Slice 05: Hypothesis sets, aconv, mk_type/const/comb/abs, REFL/TRANS/MK_COMB
  | "hl:term-union", vs, ow => ∀ a b, vs = [.tms a, .tms b] →
      ∃ r, ow = some (.tms r) ∧ TermUnion a b r
  | "hl:term-union-k", vs, ow => ∀ o h1 t1 h2 t2, vs = [.ord o, .tm h1, .tms t1, .tm h2, .tms t2] →
      ∃ r, ow = some (.tms r) ∧ (namedOrder [] h1 h2 = some o → TermUnion (.tmcons h1 t1) (.tmcons h2 t2) r)
  | "hl:term-remove", vs, ow => ∀ t l, vs = [.tm t, .tms l] →
      ∃ r, ow = some (.tms r) ∧ TermRemove t l r
  | "hl:term-remove-k", vs, ow => ∀ o t s ss, vs = [.ord o, .tm t, .tm s, .tms ss] →
      ∃ r, ow = some (.tms r) ∧ (namedOrder [] t s = some o → TermRemove t (.tmcons s ss) r)
  | "hl:term-image-inst", vs, ow => ∀ tyin l, vs = [.tyPairs tyin, .tms l] →
      ∃ r, ow = some (.tms r) ∧ TermImageInst tyin l r
  | "hl:term-image-vsubst", vs, ow => ∀ theta l, vs = [.tmPairs theta, .tms l] →
      ∃ r, ow = some (.tms r) ∧ TermImageVsubst theta l r
  | "hl:term-image-k", vs, ow => ∀ e l h1 t1, vs = [.flag e, .tms l, .tm h1, .tms t1] →
      ∃ r, ow = some (.tms r) ∧
        (∀ tyin h t, l = .tmcons h t → Inst tyin h h1 → TermImageInst tyin t t1 →
          tmsEq (.tmcons h1 t1) l = e → TermImageInst tyin l r) ∧
        (∀ theta h t, l = .tmcons h t → VsubstRec theta h h1 → TermImageVsubst theta t t1 →
          tmsEq (.tmcons h1 t1) l = e → TermImageVsubst theta l r)
  | "hl:exists-aconv", vs, ow => ∀ x xs, vs = [.tm x, .tms xs] → ow = some (.flag (existsAconv x xs))
  | "hl:exists-aconv-k", vs, ow => ∀ o x xs, vs = [.ord o, .tm x, .tms xs] → ow = some (.flag (existsAconvK o x xs))
  | "hl:forall-exists-aconv", vs, ow => ∀ a b, vs = [.tms a, .tms b] → ow = some (.flag (forallExistsAconv a b))
  | "hl:forall-exists-aconv-k", vs, ow => ∀ e a b, vs = [.flag e, .tms a, .tms b] → ow = some (.flag (forallExistsAconvK e a b))
  | "hl:mk-type", vs, ow => ∀ thy n args, vs = [.thy thy, .str n, .tys args] → ow = some (.yr (mkType thy n args))
  | "hl:mk-type-k", vs, ow => ∀ o n args, vs = [.optNat o, .str n, .tys args] → ow = some (.yr (mkTypeK o n args))
  | "hl:mk-type-k2", vs, ow => ∀ o n args, vs = [.ord o, .str n, .tys args] → ow = some (.yr (mkTypeK2 o n args))
  | "hl:mk-const-at", vs, ow => ∀ thy n ty, vs = [.thy thy, .str n, .ty ty] → ow = some (.tr (mkConstAt thy n ty))
  | "hl:mk-const-k", vs, ow => ∀ o n ty, vs = [.optTy o, .str n, .ty ty] → ow = some (.tr (mkConstK o n ty))
  | "hl:mk-const-k2", vs, ow => ∀ m n ty, vs = [.matchR m, .str n, .ty ty] → ow = some (.tr (mkConstK2 m n ty))
  | "hl:ty-match", vs, ow => ∀ pat ty b, vs = [.ty pat, .ty ty, .tyPairs b] → ow = some (.matchR (tyMatch pat ty b))
  | "hl:ty-match-var", vs, ow => ∀ o pat ty b, vs = [.optTy o, .ty pat, .ty ty, .tyPairs b] → ow = some (.matchR (tyMatchVar o pat ty b))
  | "hl:ty-match-var-k", vs, ow => ∀ e b, vs = [.flag e, .tyPairs b] → ow = some (.matchR (tyMatchVarK e b))
  | "hl:ty-match-app", vs, ow => ∀ e pa ta b, vs = [.flag e, .tys pa, .tys ta, .tyPairs b] → ow = some (.matchR (tyMatchApp e pa ta b))
  | "hl:ty-match-list", vs, ow => ∀ pa ta b, vs = [.tys pa, .tys ta, .tyPairs b] → ow = some (.matchR (tyMatchList pa ta b))
  | "hl:ty-match-list-k", vs, ow => ∀ m pa ta, vs = [.matchR m, .tys pa, .tys ta] → ow = some (.matchR (tyMatchListK m pa ta))
  | "hl:typ-lookup", vs, ow => ∀ key xs, vs = [.ty key, .tyPairs xs] → ow = some (.optTy (typLookup key xs))
  | "hl:typ-lookup-k", vs, ow => ∀ e val key xs, vs = [.flag e, .ty val, .ty key, .tyPairs xs] → ow = some (.optTy (typLookupK e val key xs))
  | "hl:mk-comb", vs, ow => ∀ f a, vs = [.tm f, .tm a] → ∃ r, ow = some (.tr r) ∧ mkComb? f a = some r
  | "hl:mk-comb-k", vs, ow => ∀ ft f a, vs = [.funTy ft, .tm f, .tm a] → ∃ r, ow = some (.tr r) ∧ mkCombK? ft f a = some r
  | "hl:mk-comb-k2", vs, ow => ∀ e f a, vs = [.flag e, .tm f, .tm a] → ow = some (.tr (mkCombK2 e f a))
  | "hl:mk-abs", vs, ow => ∀ v b, vs = [.tm v, .tm b] → ow = some (.tr (mkAbs v b))
  | "hl:REFL", vs, ow => ∀ tm, vs = [.tm tm] → ∃ th, ow = some (.thm th) ∧ ReflRule tm th
  | "hl:TRANS", vs, ow => ∀ a b, vs = [.thm a, .thm b] → ∃ kr, ow = some (.kr kr) ∧ TransRule a b kr
  | "hl:trans-k", vs, ow => ∀ a1 s1 a2 s2, vs = [.tms a1, .splitEq s1, .tms a2, .splitEq s2] →
      ∃ kr, ow = some (.kr kr) ∧ (∀ c1 c2, splitEq c1 = s1 → splitEq c2 = s2 → TransRule ⟨a1, c1⟩ ⟨a2, c2⟩ kr)
  | "hl:trans-k2", vs, ow => ∀ o a1 a2 op1 l r, vs = [.ord o, .tms a1, .tms a2, .tm op1, .tm l, .tm r] →
      ∃ kr, ow = some (.kr kr) ∧
        (∀ c1 c2 m1 op2 m2, splitEq c1 = .eqn op1 l m1 → splitEq c2 = .eqn op2 m2 r →
          namedOrder [] m1 m2 = some o → TransRule ⟨a1, c1⟩ ⟨a2, c2⟩ kr)
  | "hl:MK_COMB", vs, ow => ∀ a b, vs = [.thm a, .thm b] → ∃ kr, ow = some (.kr kr) ∧ MkCombRule a b kr
  | "hl:mk-comb-rule-k", vs, ow => ∀ a1 s1 a2 s2, vs = [.tms a1, .splitEq s1, .tms a2, .splitEq s2] →
      ∃ kr, ow = some (.kr kr) ∧ (∀ c1 c2, splitEq c1 = s1 → splitEq c2 = s2 → MkCombRule ⟨a1, c1⟩ ⟨a2, c2⟩ kr)
  | "hl:mk-comb-rule-k2", vs, ow => ∀ ft a1 a2 l1 r1 l2 r2, vs = [.funTy ft, .tms a1, .tms a2, .tm l1, .tm r1, .tm l2, .tm r2] →
      ∃ kr, ow = some (.kr kr) ∧
        (∀ c1 c2 op1 op2 t1, splitEq c1 = .eqn op1 l1 r1 → splitEq c2 = .eqn op2 l2 r2 →
          typeOf? r1 = some t1 → destFunTy t1 = ft → MkCombRule ⟨a1, c1⟩ ⟨a2, c2⟩ kr)
  | "hl:mk-comb-rule-k3", vs, ow => ∀ e a1 a2 l1 r1 l2 r2, vs = [.flag e, .tms a1, .tms a2, .tm l1, .tm r1, .tm l2, .tm r2] →
      ∃ kr, ow = some (.kr kr) ∧
        (∀ c1 c2 op1 op2 t1 ty rr t2, splitEq c1 = .eqn op1 l1 r1 → splitEq c2 = .eqn op2 l2 r2 →
          typeOf? r1 = some t1 → destFunTy t1 = .funParts ty rr → typeOf? r2 = some t2 →
          tyEq ty t2 = e → MkCombRule ⟨a1, c1⟩ ⟨a2, c2⟩ kr)
  -- Slice 06: Remaining primitive rules & theory operations
  | "hl:ABS", vs, ow => ∀ v th, vs = [.tm v, .thm th] → ∃ kr, ow = some (.kr kr) ∧ AbsRule v th kr
  | "hl:abs-k", vs, ow => ∀ s v asl, vs = [.splitEq s, .tm v, .tms asl] →
      ∃ kr, ow = some (.kr kr) ∧ (∀ n ty c, v = .Var n ty → splitEq c = s → AbsRule v ⟨asl, c⟩ kr)
  | "hl:abs-k2", vs, ow => ∀ e v asl l r, vs = [.flag e, .tm v, .tms asl, .tm l, .tm r] →
      ∃ kr, ow = some (.kr kr) ∧
        (∀ n ty c op, v = .Var n ty → splitEq c = .eqn op l r → existsVfreeIn v asl = e → AbsRule v ⟨asl, c⟩ kr)
  | "hl:BETA", vs, ow => ∀ tm, vs = [.tm tm] → ∃ kr, ow = some (.kr kr) ∧ BetaRule tm kr
  | "hl:beta-k", vs, ow => ∀ e tm bod, vs = [.flag e, .tm tm, .tm bod] →
      ∃ kr, ow = some (.kr kr) ∧ (∀ v arg, tm = .Comb (.Abs v bod) arg → tmEq arg v = e → BetaRule tm kr)
  | "hl:ASSUME", vs, ow => ∀ tm, vs = [.tm tm] → ∃ kr, ow = some (.kr kr) ∧ AssumeRule tm kr
  | "hl:assume-k", vs, ow => ∀ e tm, vs = [.flag e, .tm tm] →
      ∃ kr, ow = some (.kr kr) ∧ (∀ ty, typeOf? tm = some ty → tyEq ty boolTy = e → AssumeRule tm kr)
  | "hl:EQ_MP", vs, ow => ∀ a b, vs = [.thm a, .thm b] → ∃ kr, ow = some (.kr kr) ∧ EqMpRule a b kr
  | "hl:eq-mp-k", vs, ow => ∀ s a1 a2 c, vs = [.splitEq s, .tms a1, .tms a2, .tm c] →
      ∃ kr, ow = some (.kr kr) ∧ (∀ eq, splitEq eq = s → EqMpRule ⟨a1, eq⟩ ⟨a2, c⟩ kr)
  | "hl:eq-mp-k2", vs, ow => ∀ o a1 a2 r, vs = [.ord o, .tms a1, .tms a2, .tm r] →
      ∃ kr, ow = some (.kr kr) ∧
        (∀ eq op l c, splitEq eq = .eqn op l r → namedOrder [] l c = some o → EqMpRule ⟨a1, eq⟩ ⟨a2, c⟩ kr)
  | "hl:DEDUCT_ANTISYM_RULE", vs, ow => ∀ a b, vs = [.thm a, .thm b] →
      ∃ th, ow = some (.thm th) ∧ DeductAntisymRule a b th
  | "hl:INST_TYPE", vs, ow => ∀ theta th, vs = [.tyPairs theta, .thm th] →
      ∃ th2, ow = some (.thm th2) ∧ InstTypeRule theta th th2
  | "hl:INST", vs, ow => ∀ theta th, vs = [.tmPairs theta, .thm th] →
      ∃ kr, ow = some (.kr kr) ∧ InstRule theta th kr
  | "hl:inst-rule-k", vs, ow => ∀ e theta asl c, vs = [.flag e, .tmPairs theta, .tms asl, .tm c] →
      ∃ kr, ow = some (.kr kr) ∧
        (∀ t x rest, theta = .cons t x rest → vsubstGood theta = e → InstRule theta ⟨asl, c⟩ kr)
  | "hl:initial-theory", vs, ow => vs = [] → ow = some (.thy initialTheory)
  | "hl:get-type-arity", vs, ow => ∀ xs n, vs = [.tyCons xs, .str n] → ow = some (.optNat (getTypeArity xs n))
  | "hl:get-type-arity-k", vs, ow => ∀ e k xs n, vs = [.flag e, .bnat k, .tyCons xs, .str n] → ow = some (.optNat (getTypeArityK e k xs n))
  | "hl:get-const-type", vs, ow => ∀ xs n, vs = [.cons xs, .str n] → ow = some (.optTy (getConstType xs n))
  | "hl:get-const-type-k", vs, ow => ∀ e ty xs n, vs = [.flag e, .ty ty, .cons xs, .str n] → ow = some (.optTy (getConstTypeK e ty xs n))
  | "hl:can-get-const", vs, ow => ∀ xs n, vs = [.cons xs, .str n] → ow = some (.flag (canGetConst xs n))
  | "hl:can-get-const-k", vs, ow => ∀ o, vs = [.optTy o] → ow = some (.flag (canGetConstK o))
  | "hl:new-type", vs, ow => ∀ thy n k, vs = [.thy thy, .str n, .bnat k] → ow = some (.thyR (newType thy n k))
  | "hl:new-type-k", vs, ow => ∀ o thy n k, vs = [.optNat o, .thy thy, .str n, .bnat k] → ow = some (.thyR (newTypeK o thy n k))
  | "hl:new-constant", vs, ow => ∀ thy n ty, vs = [.thy thy, .str n, .ty ty] → ow = some (.thyR (newConstant thy n ty))
  | "hl:new-constant-k", vs, ow => ∀ o thy n ty, vs = [.optTy o, .thy thy, .str n, .ty ty] → ow = some (.thyR (newConstantK o thy n ty))
  | "hl:new-axiom", vs, ow => ∀ thy tm, vs = [.thy thy, .tm tm] → ∃ r, ow = some (.thyThmR r) ∧ newAxiom? thy tm = some r
  | "hl:new-axiom-k", vs, ow => ∀ e thy tm, vs = [.flag e, .thy thy, .tm tm] → ow = some (.thyThmR (newAxiomK e thy tm))
  | "hl:new-basic-definition", vs, ow => ∀ thy tm, vs = [.thy thy, .tm tm] →
      ∃ r, ow = some (.thyThmR r) ∧ newBasicDefinition? thy tm = some r
  | "hl:new-def-k", vs, ow => ∀ s thy, vs = [.splitEq s, .thy thy] → ∃ r, ow = some (.thyThmR r) ∧ newDefK? s thy = some r
  | "hl:new-def-k2", vs, ow => ∀ e thy n ty r', vs = [.flag e, .thy thy, .str n, .ty ty, .tm r'] →
      ∃ r, ow = some (.thyThmR r) ∧ newDefK2? e thy n ty r' = some r
  | "hl:new-def-k3", vs, ow => ∀ e thy n ty r', vs = [.flag e, .thy thy, .str n, .ty ty, .tm r'] →
      ∃ r, ow = some (.thyThmR r) ∧ newDefK3? e thy n ty r' = some r
  | "hl:new-def-k4", vs, ow => ∀ o n ty r', vs = [.thyR o, .str n, .ty ty, .tm r'] →
      ∃ r, ow = some (.thyThmR r) ∧ newDefK4? o n ty r' = some r
  | "hl:new-basic-type-definition", vs, ow => ∀ thy tn an rn th, vs = [.thy thy, .str tn, .str an, .str rn, .thm th] →
      ∃ r, ow = some (.tydefR r) ∧ newBasicTypeDefinition? thy tn an rn th = some r
  | "hl:tydef-1", vs, ow => ∀ e thy tn an rn asl c, vs = [.flag e, .thy thy, .str tn, .str an, .str rn, .tms asl, .tm c] →
      ∃ r, ow = some (.tydefR r) ∧ tydef1? e thy tn an rn asl c = some r
  | "hl:tydef-2", vs, ow => ∀ thy tn an rn c, vs = [.thy thy, .str tn, .str an, .str rn, .tm c] →
      ∃ r, ow = some (.tydefR r) ∧ tydef2? thy tn an rn c = some r
  | "hl:tydef-3", vs, ow => ∀ e thy tn an rn p x, vs = [.flag e, .thy thy, .str tn, .str an, .str rn, .tm p, .tm x] →
      ∃ r, ow = some (.tydefR r) ∧ tydef3? e thy tn an rn p x = some r
  | "hl:tydef-4", vs, ow => ∀ o tn an rn p x tvs, vs = [.thyR o, .str tn, .str an, .str rn, .tm p, .tm x, .tys tvs] →
      ∃ r, ow = some (.tydefR r) ∧ tydef4? o tn an rn p x tvs = some r
  | "hl:tydef-5", vs, ow => ∀ o thy an absty rn p aty' rty, vs = [.thyR o, .thy thy, .str an, .ty absty, .str rn, .tm p, .ty aty', .ty rty] →
      ∃ r, ow = some (.tydefR r) ∧ tydef5? o thy an absty rn p aty' rty = some r
  | "hl:tydef-5b", vs, ow => ∀ o thy1 an absty rn repty p aty' rty, vs = [.thyR o, .thy thy1, .str an, .ty absty, .str rn, .ty repty, .tm p, .ty aty', .ty rty] →
      ∃ r, ow = some (.tydefR r) ∧ tydef5b? o thy1 an absty rn repty p aty' rty = some r
  | "hl:tydef-6", vs, ow => ∀ thy p absTm repTm aty' rty, vs = [.thy thy, .tm p, .tm absTm, .tm repTm, .ty aty', .ty rty] →
      ∃ r, ow = some (.tydefR r) ∧ tydef6? thy p absTm repTm aty' rty = some r
  -- Slice 07: Boolean ops, Policy, Standard-theory certification
  | "hl:or", vs, ow => ∀ a b, vs = [.flag a, .flag b] → ow = some (.flag (flOr a b))
  | "hl:and", vs, ow => ∀ a b, vs = [.flag a, .flag b] → ow = some (.flag (flAnd a b))
  | "hl:policy-max", vs, ow => ∀ a b, vs = [.policy a, .policy b] → ow = some (.policy (policyMax a b))
  | "hl:policy-rank", vs, ow => ∀ p, vs = [.policy p] → ow = some (.bnat (policyRank p))
  | "hl:policy-of-nat", vs, ow => ∀ n, vs = [.bnat n] → ∃ p, ow = some (.policy p) ∧ policyOfNat? n = some p
  | "hl:initial-std", vs, ow => vs = [] → ow = some (.std initialStd)
  | "hl:std-defs", vs, ow => vs = [] → ow = some (.stdDefs stdDefs)
  | "hl:std-def-T", vs, ow => vs = [] → ow = some (.stdDef stdDefT)
  | "hl:std-def-and", vs, ow => vs = [] → ow = some (.stdDef stdDefAnd)
  | "hl:std-def-imp", vs, ow => vs = [] → ow = some (.stdDef stdDefImp)
  | "hl:std-def-all", vs, ow => vs = [] → ow = some (.stdDef stdDefAll)
  | "hl:std-def-ex", vs, ow => vs = [] → ow = some (.stdDef stdDefEx)
  | "hl:std-def-F", vs, ow => vs = [] → ow = some (.stdDef stdDefF)
  | "hl:std-def-neg", vs, ow => vs = [] → ow = some (.stdDef stdDefNeg)
  | "hl:std-def-one-one", vs, ow => vs = [] → ow = some (.stdDef stdDefOneOne)
  | "hl:std-def-onto", vs, ow => vs = [] → ow = some (.stdDef stdDefOnto)
  | "hl:std-axioms", vs, ow => vs = [] → ow = some (.tms stdAxioms)
  | "hl:std-eta", vs, ow => vs = [] → ow = some (.tm stdEta)
  | "hl:std-select", vs, ow => vs = [] → ow = some (.tm stdSelect)
  | "hl:std-infinity", vs, ow => vs = [] → ow = some (.tm stdInfinity)
  | "hl:std-choice-type", vs, ow => vs = [] → ow = some (.ty stdChoiceType)
  | "hl:type-std", vs, ow => ∀ s ty, vs = [.std s, .ty ty] → ow = some (.flag (typeStd s ty))
  | "hl:type-std-k", vs, ow => ∀ e s a, vs = [.flag e, .std s, .tys a] → ow = some (.flag (typeStdK e s a))
  | "hl:types-std", vs, ow => ∀ s a, vs = [.std s, .tys a] → ow = some (.flag (typesStd s a))
  | "hl:types-std-k", vs, ow => ∀ e s a, vs = [.flag e, .std s, .tys a] → ow = some (.flag (typesStdK e s a))
  | "hl:term-std", vs, ow => ∀ s tm, vs = [.std s, .tm tm] → ow = some (.flag (termStd s tm))
  | "hl:term-std-k", vs, ow => ∀ e s tm, vs = [.flag e, .std s, .tm tm] → ow = some (.flag (termStdK e s tm))
  | "hl:std-after-new-type", vs, ow => ∀ s n k, vs = [.std s, .str n, .bnat k] → ow = some (.std (stdAfterNewType s n k))
  | "hl:std-add-type-k", vs, ow => ∀ e s n, vs = [.flag e, .std s, .str n] → ow = some (.std (stdAddTypeK e s n))
  | "hl:std-after-new-constant", vs, ow => ∀ s n ty, vs = [.std s, .str n, .ty ty] → ow = some (.std (stdAfterNewConstant s n ty))
  | "hl:std-add-const-k", vs, ow => ∀ e s n, vs = [.flag e, .std s, .str n] → ow = some (.std (stdAddConstK e s n))
  | "hl:std-after-new-definition", vs, ow => ∀ s tm, vs = [.std s, .tm tm] → ow = some (.std (stdAfterNewDefinition s tm))
  | "hl:std-def-check", vs, ow => ∀ sp s, vs = [.splitEq sp, .std s] → ow = some (.std (stdDefCheck sp s))
  | "hl:std-def-lookup", vs, ow => ∀ ds n ty body s, vs = [.stdDefs ds, .str n, .ty ty, .tm body, .std s] →
      ow = some (.std (stdDefLookup ds n ty body s))
  | "hl:std-def-lookup-k", vs, ow => ∀ e ety ebody ds n ty body s, vs = [.flag e, .ty ety, .tm ebody, .stdDefs ds, .str n, .ty ty, .tm body, .std s] →
      ow = some (.std (stdDefLookupK e ety ebody ds n ty body s))
  | "hl:std-def-match-k", vs, ow => ∀ e o n body s, vs = [.flag e, .ord o, .str n, .tm body, .std s] →
      ow = some (.std (stdDefMatchK e o n body s))
  | "hl:std-axiom", vs, ow => ∀ s tm, vs = [.std s, .tm tm] → ow = some (.flag (stdAxiom s tm))
  | "hl:std-axiom-k", vs, ow => ∀ axs s tm, vs = [.tms axs, .std s, .tm tm] → ow = some (.flag (stdAxiomAux axs s tm))
  | "hl:std-axiom-k2", vs, ow => ∀ o rest s tm, vs = [.ord o, .tms rest, .std s, .tm tm] → ow = some (.flag (stdAxiomK2 o rest s tm))
  -- Slice 08: Tries, tables, validation, operand getters/putters
  | "hl:trie-get", vs, ow => ∀ t n, vs = [.trie t, .bnat n] → ow = some (.cell (trieGet t n))
  | "hl:trie-set", vs, ow => ∀ t n c, vs = [.trie t, .bnat n, .cell c] → ow = some (.trie (trieSet t n c))
  | "hl:table-get", vs, ow => ∀ tb n, vs = [.table tb, .bnat n] → ow = some (.cell (tableGet tb n))
  | "hl:table-put", vs, ow => ∀ tb c, vs = [.table tb, .cell c] → ow = some (.table (tablePut tb c))
  | "hl:table-set", vs, ow => ∀ tb n c, vs = [.table tb, .bnat n, .cell c] → ow = some (.table (tableSet tb n c))
  | "hl:table-next", vs, ow => ∀ tb, vs = [.table tb] → ow = some (.bnat tb.next)
  | "hl:empty-table", vs, ow => vs = [] → ow = some (.table emptyTable)
  | "hl:initial-replay", vs, ow => ∀ pol mode, vs = [.policy pol, .mode mode] → ow = some (.replay (initialReplay pol mode))
  | "hl:v-seq", vs, ow => ∀ a b, vs = [.validity a, .validity b] → ow = some (.validity (vSeq a b))
  | "hl:v-name", vs, ow => ∀ tb n, vs = [.table tb, .bnat n] → ow = some (.validity (vName tb n))
  | "hl:v-name-k", vs, ow => ∀ c, vs = [.cell c] → ow = some (.validity (vNameK c))
  | "hl:v-use", vs, ow => ∀ tb n, vs = [.table tb, .bnat n] → ow = some (.validity (vUse tb n))
  | "hl:v-use-k", vs, ow => ∀ c, vs = [.cell c] → ow = some (.validity (vUseK c))
  | "hl:v-drop", vs, ow => ∀ tb n, vs = [.table tb, .bnat n] → ow = some (.validity (vDrop tb n))
  | "hl:v-drop-k", vs, ow => ∀ c, vs = [.cell c] → ow = some (.validity (vDropK c))
  | "hl:v-uses", vs, ow => ∀ tb ns, vs = [.table tb, .ids ns] → ow = some (.validity (vUses tb ns))
  | "hl:v-pairs", vs, ow => ∀ tb ps, vs = [.table tb, .idPairs ps] → ow = some (.validity (vPairs tb ps))
  | "hl:validate", vs, ow => ∀ tb r, vs = [.tables tb, .record r] → ow = some (.validity (validate tb r))
  | "hl:get-name", vs, ow => ∀ tb n, vs = [.tables tb, .bnat n] → ∃ s, ow = some (.str s) ∧ getName? tb n = some s
  | "hl:get-type", vs, ow => ∀ tb n, vs = [.tables tb, .bnat n] → ∃ ty, ow = some (.ty ty) ∧ getType? tb n = some ty
  | "hl:get-term", vs, ow => ∀ tb n, vs = [.tables tb, .bnat n] → ∃ tm, ow = some (.tm tm) ∧ getTerm? tb n = some tm
  | "hl:get-thm", vs, ow => ∀ tb n, vs = [.tables tb, .bnat n] → ∃ o, ow = some (.obj o) ∧ getThmObj? tb n = some o
  | "hl:get-types", vs, ow => ∀ tb ns, vs = [.tables tb, .ids ns] → ∃ xs, ow = some (.tys xs) ∧ getTypes? tb ns = some xs
  | "hl:get-terms", vs, ow => ∀ tb ns, vs = [.tables tb, .ids ns] → ∃ xs, ow = some (.tms xs) ∧ getTerms? tb ns = some xs
  | "hl:get-ty-pairs", vs, ow => ∀ tb ps, vs = [.tables tb, .idPairs ps] → ∃ xs, ow = some (.tyPairs xs) ∧ getTyPairs? tb ps = some xs
  | "hl:get-tm-pairs", vs, ow => ∀ tb ps, vs = [.tables tb, .idPairs ps] → ∃ xs, ow = some (.tmPairs xs) ∧ getTmPairs? tb ps = some xs
  | "hl:put-type", vs, ow => ∀ rp x, vs = [.replay rp, .ty x] → ow = some (.replay (putType rp x))
  | "hl:put-term", vs, ow => ∀ rp x, vs = [.replay rp, .tm x] → ow = some (.replay (putTerm rp x))
  | "hl:put-thm", vs, ow => ∀ rp x d, vs = [.replay rp, .thm x, .ids d] → ow = some (.replay (putThm rp x d))
  -- Slice 09: Record execution, expectations, commit, put-failed
  | "hl:exec", vs, ow => ∀ rp r, vs = [.replay rp, .record r] → ∃ x, ow = some (.exec x) ∧ ExecRel rp r x
  | "hl:exec-ty", vs, ow => ∀ y rp, vs = [.yr y, .replay rp] → ow = some (.exec (execTy y rp))
  | "hl:exec-tm", vs, ow => ∀ t rp, vs = [.tr t, .replay rp] → ow = some (.exec (execTm t rp))
  | "hl:exec-kr", vs, ow => ∀ k d rp, vs = [.kr k, .ids d, .replay rp] → ow = some (.exec (execKr k d rp))
  | "hl:exec-new-type", vs, ow => ∀ o rp s k, vs = [.thyR o, .replay rp, .str s, .bnat k] →
      ∃ x, ow = some (.exec x) ∧
        (∀ n, getName? rp.tables n = some s → newType rp.kern.thy s k = o → ExecRel rp (.newType n k) x)
  | "hl:exec-new-constant", vs, ow => ∀ o rp s ty, vs = [.thyR o, .replay rp, .str s, .ty ty] →
      ∃ x, ow = some (.exec x) ∧
        (∀ n y, getName? rp.tables n = some s → getType? rp.tables y = some ty →
          newConstant rp.kern.thy s ty = o → ExecRel rp (.newConstant n y) x)
  | "hl:exec-new-axiom", vs, ow => ∀ o rp tm, vs = [.thyThmR o, .replay rp, .tm tm] →
      ∃ x, ow = some (.exec x) ∧
        (∀ t, getTerm? rp.tables t = some tm → newAxiom? rp.kern.thy tm = some o → ExecRel rp (.newAxiom t) x)
  | "hl:exec-new-axiom-2", vs, ow => ∀ pol rp thy2 th tm, vs = [.policy pol, .replay rp, .thy thy2, .thm th, .tm tm] →
      ∃ x, ow = some (.exec x) ∧
        (∀ t, rp.kern.pol = pol → getTerm? rp.tables t = some tm →
          newAxiom? rp.kern.thy tm = some (.ok thy2 th) → ExecRel rp (.newAxiom t) x)
  | "hl:exec-new-axiom-std", vs, ow => ∀ e rp thy2 th, vs = [.flag e, .replay rp, .thy thy2, .thm th] →
      ∃ x, ow = some (.exec x) ∧
        (∀ t tm, rp.kern.pol = .standard → getTerm? rp.tables t = some tm →
          newAxiom? rp.kern.thy tm = some (.ok thy2 th) → stdAxiom rp.kern.std tm = e → ExecRel rp (.newAxiom t) x)
  | "hl:exec-new-axiom-3", vs, ow => ∀ rp thy2 th, vs = [.replay rp, .thy thy2, .thm th] →
      ow = some (.exec (execNewAxiom3 rp thy2 th))
  | "hl:exec-new-definition", vs, ow => ∀ o rp tm, vs = [.thyThmR o, .replay rp, .tm tm] →
      ∃ x, ow = some (.exec x) ∧
        (∀ t, getTerm? rp.tables t = some tm → newBasicDefinition? rp.kern.thy tm = some o → ExecRel rp (.newDefinition t) x)
  | "hl:exec-new-typedef", vs, ow => ∀ o rp d, vs = [.tydefR o, .replay rp, .ids d] →
      ∃ x, ow = some (.exec x) ∧
        (∀ a b c h sa sb sc th, getName? rp.tables a = some sa → getName? rp.tables b = some sb →
          getName? rp.tables c = some sc → getThm? rp.tables h = some (th, d) →
          newBasicTypeDefinition? rp.kern.thy sa sb sc th = some o → ExecRel rp (.newTypedef a b c h) x)
  | "hl:exec-policy", vs, ow => ∀ o rp u, vs = [.ord o, .replay rp, .bnat u] →
      ∃ x, ow = some (.exec x) ∧ (cmpNat u (.nb0 (.nb1 .nz)) = o → ExecRel rp (.policy u) x)
  | "hl:exec-policy-k", vs, ow => ∀ p rp, vs = [.policy p, .replay rp] →
      ∃ x, ow = some (.exec x) ∧
        (∀ u, cmpNat u (.nb0 (.nb1 .nz)) ≠ .gt → policyOfNat? u = some p → ExecRel rp (.policy u) x)
  | "hl:exec-policy-k2", vs, ow => ∀ o p rp, vs = [.ord o, .policy p, .replay rp] →
      ∃ x, ow = some (.exec x) ∧
        (∀ u, cmpNat u (.nb0 (.nb1 .nz)) ≠ .gt → policyOfNat? u = some p →
          cmpNat (policyRank p) (policyRank rp.kern.pol) = o → ExecRel rp (.policy u) x)
  | "hl:exec-check", vs, ow => ∀ e rp, vs = [.flag e, .replay rp] → ow = some (.exec (execCheck e rp))
  | "hl:expect-alpha", vs, ow => ∀ th hyps c, vs = [.thm th, .tms hyps, .tm c] → ow = some (.flag (expectAlpha th hyps c))
  | "hl:expect-alpha-k", vs, ow => ∀ o asl hyps, vs = [.ord o, .tms asl, .tms hyps] → ow = some (.flag (expectAlphaK o asl hyps))
  | "hl:expect-axioms", vs, ow => ∀ d hs, vs = [.ids d, .ids hs] → ow = some (.flag (expectAxioms d hs))
  | "hl:expect-axioms-k", vs, ow => ∀ o d hs, vs = [.ord o, .ids d, .ids hs] → ow = some (.flag (expectAxiomsK o d hs))
  | "hl:commit-ok", vs, ow => ∀ rp, vs = [.replay rp] → ow = some (.replay (commitOk rp))
  | "hl:commit-failed", vs, ow => ∀ rp o lr2, vs = [.replay rp, .out o, .flag lr2] → ow = some (.replay (commitFailed rp o lr2))
  | "hl:put-failed", vs, ow => ∀ tb o, vs = [.tables tb, .out o] → ow = some (.tables (putFailed tb o))
  -- Slice 10: rec-out, step, run, finish, thms-rev, check
  | "hl:rec-out", vs, ow => ∀ r, vs = [.record r] → ow = some (.out (recOut r))
  | "hl:nrec-of", vs, ow => ∀ rp, vs = [.replay rp] → ow = some (.bnat rp.book.nrec)
  | "hl:step", vs, ow => ∀ rp r, vs = [.replay rp, .record r] → ∃ s, ow = some (.step s) ∧ StepRel rp r s
  | "hl:step-v", vs, ow => ∀ v rp r, vs = [.validity v, .replay rp, .record r] →
      ∃ s, ow = some (.step s) ∧ (validate rp.tables r = v → StepRel rp r s)
  | "hl:step-x", vs, ow => ∀ x rp r, vs = [.exec x, .replay rp, .record r] →
      ∃ s, ow = some (.step s) ∧ (validate rp.tables r = .valid → ExecRel rp r x → StepRel rp r s)
  | "hl:step-refused", vs, ow => ∀ m st why rp r, vs = [.mode m, .status st, .reason why, .replay rp, .record r] →
      ∃ s, ow = some (.step s) ∧
        (validate rp.tables r = .valid → ExecRel rp r (.refused st why) → rp.book.mode = m → StepRel rp r s)
  | "hl:step-check-failed", vs, ow => ∀ m rp, vs = [.mode m, .replay rp] →
      ∃ s, ow = some (.step s) ∧
        (∀ r, validate rp.tables r = .valid → ExecRel rp r .checkFailed → rp.book.mode = m → StepRel rp r s)
  | "hl:run", vs, ow => ∀ rp rs t, vs = [.replay rp, .records rs, .terminal t] →
      ∃ v, ow = some (.verdict v) ∧ RunRel rp rs t v
  | "hl:run-k", vs, ow => ∀ s rs t, vs = [.step s, .records rs, .terminal t] →
      ∃ v, ow = some (.verdict v) ∧ (∀ rp r, StepRel rp r s → RunRel rp (.cons r rs) t v)
  | "hl:finish", vs, ow => ∀ rp, vs = [.replay rp] → ow = some (.verdict (finish rp))
  | "hl:finish-k", vs, ow => ∀ e nr nf em, vs = [.flag e, .bnat nr, .bnat nf, .thms em] →
      ow = some (.verdict (finishK e nr nf em))
  | "hl:thms-rev", vs, ow => ∀ a acc, vs = [.thms a, .thms acc] → ow = some (.thms (thmsRev a acc))
  | "hl:check", vs, ow => ∀ host d, vs = [.policy host, .decoded d] →
      ∃ v, ow = some (.verdict v) ∧ CheckRel host d v
  -- Non-permissive catch-all: NO head can rest on `True`!
  | _, _, _ => False

#print axioms hl_allWellFormed
#print axioms ordaSpec_nil

end Mettapedia.Languages.HOLLight.RuleModuleSourceDefs
