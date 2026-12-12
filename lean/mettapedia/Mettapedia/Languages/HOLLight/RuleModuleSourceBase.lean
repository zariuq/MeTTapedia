module

public import Mettapedia.Languages.HOLLight.HOLLightKernelSource
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
public import Mettapedia.Languages.HOLLight.RuleModuleKernelSyntax

/-!
# Source-Bound Base for `HOLLightKernel.module`

Imports the `#module_file`-loaded `HOLLightKernel.module` from `HOLLightKernelSource` (zero
hand-copied rules), certifies all 792 rewrite rules against `ModuleReading.SourceBridge`
(`allRulesValid`, `allAppLhs`, `RangeRestricted`, `QueriesBound`), and defines the value decoder
(`PilotVal`, `pilotEvalCon`) and head specifications (`PilotHeadSound`) for the 123-row
call-closed pilot fragment covering data, string/nat primitives, and HOL Light types & terms.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Mettapedia.Languages.HOLLight.RuleModuleSourceBase

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL.Syntax (GrammarRule RewriteRule)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.HOLLight.RuleModulePrimitives
open Mettapedia.Languages.HOLLight.RuleModuleComparisonLaws
open Mettapedia.Languages.HOLLight.RuleModuleKernelSyntax
open Mettapedia.Languages.HOLLight.HOLLightKernelSource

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

theorem hl_allRulesValid : allRulesValidBool hlRows = true := by decide +kernel

theorem hl_allAppLhs : ∀ i : Fin hlRows.length, termHead? (hlRule i).lhs ≠ none :=
  allAppLhs_of_bool (by decide +kernel)

theorem hl_allRangeRestricted : ∀ i : Fin hlRows.length, RangeRestricted (hlRule i) :=
  allRangeRestricted_of_bool (by decide +kernel)

theorem hl_allQueriesBound : ∀ i : Fin hlRows.length, QueriesBound (hlRule i) :=
  allQueriesBound_of_bool (by decide +kernel)

/-! ## Value Universe and O(1) Constructor Decoder (`PilotVal`, `pilotEvalCon`) -/

/-- Decoded Lean value universe for the HOL Light types-and-terms pilot fragment. -/
inductive PilotVal where
  | flag (x : Flag)
  | ord (x : Ord)
  | nib (x : Nib)
  | bits4 (x : Bits4)
  | byte (x : Byte)
  | str (x : Str)
  | bnat (x : BNat)
  | ty (x : HTy)
  | tys (x : Tys)
  | funTy (x : FunTy)
  | tm (x : HTerm)
  | tms (x : Tms)
  deriving DecidableEq, Repr

namespace PilotVal

def asFlag? : PilotVal → Option Flag | .flag x => some x | _ => none
def asOrd? : PilotVal → Option Ord | .ord x => some x | _ => none
def asNib? : PilotVal → Option Nib | .nib x => some x | _ => none
def asBits4? : PilotVal → Option Bits4 | .bits4 x => some x | _ => none
def asByte? : PilotVal → Option Byte | .byte x => some x | _ => none
def asStr? : PilotVal → Option Str | .str x => some x | _ => none
def asBNat? : PilotVal → Option BNat | .bnat x => some x | _ => none
def asTy? : PilotVal → Option HTy | .ty x => some x | _ => none
def asTys? : PilotVal → Option Tys | .tys x => some x | _ => none
def asFunTy? : PilotVal → Option FunTy | .funTy x => some x | _ => none
def asTm? : PilotVal → Option HTerm | .tm x => some x | _ => none
def asTms? : PilotVal → Option Tms | .tms x => some x | _ => none

theorem asFlag?_eq_some {v : PilotVal} {x : Flag} : v.asFlag? = some x ↔ v = .flag x := by cases v <;> simp [asFlag?]
theorem asOrd?_eq_some {v : PilotVal} {x : Ord} : v.asOrd? = some x ↔ v = .ord x := by cases v <;> simp [asOrd?]
theorem asNib?_eq_some {v : PilotVal} {x : Nib} : v.asNib? = some x ↔ v = .nib x := by cases v <;> simp [asNib?]
theorem asBits4?_eq_some {v : PilotVal} {x : Bits4} : v.asBits4? = some x ↔ v = .bits4 x := by cases v <;> simp [asBits4?]
theorem asByte?_eq_some {v : PilotVal} {x : Byte} : v.asByte? = some x ↔ v = .byte x := by cases v <;> simp [asByte?]
theorem asStr?_eq_some {v : PilotVal} {x : Str} : v.asStr? = some x ↔ v = .str x := by cases v <;> simp [asStr?]
theorem asBNat?_eq_some {v : PilotVal} {x : BNat} : v.asBNat? = some x ↔ v = .bnat x := by cases v <;> simp [asBNat?]
theorem asTy?_eq_some {v : PilotVal} {x : HTy} : v.asTy? = some x ↔ v = .ty x := by cases v <;> simp [asTy?]
theorem asTys?_eq_some {v : PilotVal} {x : Tys} : v.asTys? = some x ↔ v = .tys x := by cases v <;> simp [asTys?]
theorem asFunTy?_eq_some {v : PilotVal} {x : FunTy} : v.asFunTy? = some x ↔ v = .funTy x := by cases v <;> simp [asFunTy?]
theorem asTm?_eq_some {v : PilotVal} {x : HTerm} : v.asTm? = some x ↔ v = .tm x := by cases v <;> simp [asTm?]
theorem asTms?_eq_some {v : PilotVal} {x : Tms} : v.asTms? = some x ↔ v = .tms x := by cases v <;> simp [asTms?]

theorem asFlag?_flag (x : Flag) : (PilotVal.flag x).asFlag? = some x := rfl
theorem asOrd?_ord (x : Ord) : (PilotVal.ord x).asOrd? = some x := rfl
theorem asNib?_nib (x : Nib) : (PilotVal.nib x).asNib? = some x := rfl
theorem asBits4?_bits4 (x : Bits4) : (PilotVal.bits4 x).asBits4? = some x := rfl
theorem asByte?_byte (x : Byte) : (PilotVal.byte x).asByte? = some x := rfl
theorem asStr?_str (x : Str) : (PilotVal.str x).asStr? = some x := rfl
theorem asBNat?_bnat (x : BNat) : (PilotVal.bnat x).asBNat? = some x := rfl
theorem asTy?_ty (x : HTy) : (PilotVal.ty x).asTy? = some x := rfl
theorem asTys?_tys (x : Tys) : (PilotVal.tys x).asTys? = some x := rfl
theorem asFunTy?_funTy (x : FunTy) : (PilotVal.funTy x).asFunTy? = some x := rfl
theorem asTm?_tm (x : HTerm) : (PilotVal.tm x).asTm? = some x := rfl
theorem asTms?_tms (x : Tms) : (PilotVal.tms x).asTms? = some x := rfl

end PilotVal

/-- Flat non-recursive constructor decoder using O(1) `asX?` projections (zero `O(|Val|^arity)` case splits). -/
def pilotEvalCon : String → List PilotVal → Option PilotVal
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
      let hi ← a.asNib?; let lo ← b.asNib?
      pure (.byte (.byte hi lo))
  | "hl:nnil", [] => some (.str .nnil)
  | "hl:ncons", [a, b] => do
      let x ← a.asByte?; let xs ← b.asStr?
      pure (.str (.ncons x xs))
  | "hl:nz", [] => some (.bnat .nz)
  | "hl:nb0", [a] => do
      let n ← a.asBNat?; pure (.bnat (.nb0 n))
  | "hl:nb1", [a] => do
      let n ← a.asBNat?; pure (.bnat (.nb1 n))
  | "hl:Tyvar", [a] => do
      let s ← a.asStr?; pure (.ty (.Tyvar s))
  | "hl:Tyapp", [a, b] => do
      let s ← a.asStr?; let args ← b.asTys?
      pure (.ty (.Tyapp s args))
  | "hl:tynil", [] => some (.tys .tynil)
  | "hl:tycons", [a, b] => do
      let x ← a.asTy?; let xs ← b.asTys?
      pure (.tys (.tycons x xs))
  | "hl:fun-parts", [a, b] => do
      let d ← a.asTy?; let r ← b.asTy?
      pure (.funTy (.funParts d r))
  | "hl:not-fun", [] => some (.funTy .notFun)
  | "hl:Var", [a, b] => do
      let s ← a.asStr?; let t ← b.asTy?
      pure (.tm (.Var s t))
  | "hl:Const", [a, b] => do
      let s ← a.asStr?; let t ← b.asTy?
      pure (.tm (.Const s t))
  | "hl:Comb", [a, b] => do
      let f ← a.asTm?; let x ← b.asTm?
      pure (.tm (.Comb f x))
  | "hl:Abs", [a, b] => do
      let v ← a.asTm?; let body ← b.asTm?
      pure (.tm (.Abs v body))
  | "hl:tmnil", [] => some (.tms .tmnil)
  | "hl:tmcons", [a, b] => do
      let x ← a.asTm?; let xs ← b.asTms?
      pure (.tms (.tmcons x xs))
  | _, _ => none

/-! ## Continuation Helpers Matching Lean Definitions -/

def destFunK : Flag → HTy → HTy → FunTy
  | .yes, d, r => .funParts d r
  | .no, _, _ => .notFun

theorem destFunTy_two (n : Str) (d r : HTy) :
    destFunTy (.Tyapp n (.tycons d (.tycons r .tynil))) = destFunK (strEq n nmFun) d r := by
  simp only [destFunTy]
  cases strEq n nmFun <;> rfl

def tyMemK : Flag → HTy → Tys → Flag
  | .yes, _, _ => .yes
  | .no, x, ys => tyMem x ys

theorem tyMem_tycons (x y : HTy) (ys : Tys) :
    tyMem x (.tycons y ys) = tyMemK (tyEq x y) x ys := by
  simp only [tyMem]
  cases tyEq x y <;> rfl

def tyInsertK : Flag → HTy → Tys → Tys
  | .yes, _, l => l
  | .no, x, l => .tycons x l

theorem tyInsert_eq_k (x : HTy) (l : Tys) :
    tyInsert x l = tyInsertK (tyMem x l) x l := by
  simp only [tyInsert]
  cases tyMem x l <;> rfl

def tySubsetK : Flag → Tys → Tys → Flag
  | .no, _, _ => .no
  | .yes, t, l2 => tySubset t l2

theorem tySubset_tycons (h : HTy) (t l2 : Tys) :
    tySubset (.tycons h t) l2 = tySubsetK (tyMem h l2) t l2 := by
  simp only [tySubset]
  cases tyMem h l2 <;> rfl

def tySortInsertK : Ord → HTy → HTy → Tys → Tys
  | .lt, x, y, ys => .tycons x (.tycons y ys)
  | .eq, x, y, ys => .tycons x (.tycons y ys)
  | .gt, x, y, ys => .tycons y (tySortInsert x ys)

theorem tySortInsert_tycons (x y : HTy) (ys : Tys) :
    tySortInsert x (.tycons y ys) = tySortInsertK (cmpType x y) x y ys := by
  simp only [tySortInsert]
  cases cmpType x y <;> rfl

/-! ## Head Specifications (`PilotHeadSound`) for All 43 Pilot Heads -/

/-- Head-indexed specification mapping each of the 43 judgment heads in the pilot fragment to its
exact Lean function in `RuleModulePrimitives`, `RuleModuleComparisonLaws`, and
`RuleModuleKernelSyntax`. -/
def PilotHeadSound : String → List PilotVal → Option PilotVal → Prop
  | "hl:then", vs, ow => ∀ o1 o2, vs = [.ord o1, .ord o2] → ow = some (.ord (o1.then o2))
  | "hl:ord-is-eq", vs, ow => ∀ o, vs = [.ord o] → ow = some (.flag (ordIsEq o))
  | "hl:cmp-flag", vs, ow => ∀ a b, vs = [.flag a, .flag b] → ow = some (.ord (cmpFlag a b))
  | "hl:nib-bits", vs, ow => ∀ n, vs = [.nib n] → ow = some (.bits4 (nibBits n))
  | "hl:cmp-nib", vs, ow => ∀ a b, vs = [.nib a, .nib b] → ow = some (.ord (cmpNib a b))
  | "hl:cmp-byte", vs, ow => ∀ a b, vs = [.byte a, .byte b] → ow = some (.ord (cmpByte a b))
  | "hl:cmp-str", vs, ow => ∀ a b, vs = [.str a, .str b] → ow = some (.ord (cmpStr a b))
  | "hl:cmp-str-k", vs, ow => ∀ o xs ys, vs = [.ord o, .str xs, .str ys] → ow = some (.ord (cmpStrK o xs ys))
  | "hl:str-eq", vs, ow => ∀ a b, vs = [.str a, .str b] → ow = some (.flag (strEq a b))
  | "hl:nat-inc", vs, ow => ∀ n, vs = [.bnat n] → ow = some (.bnat (natInc n))
  | "hl:nm-bool", vs, ow => vs = [] → ow = some (.str nmBool)
  | "hl:nm-fun", vs, ow => vs = [] → ow = some (.str nmFun)
  | "hl:nm-A", vs, ow => vs = [] → ow = some (.str nmA)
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
  | _, _, _ => True

/-- The 43 call-closed judgment heads of the HOL Light pilot fragment (123 rows total). -/
def pilotHeads : List String := [
  "hl:then", "hl:ord-is-eq", "hl:cmp-flag", "hl:nib-bits", "hl:cmp-nib", "hl:cmp-byte",
  "hl:cmp-str", "hl:cmp-str-k", "hl:str-eq", "hl:nat-inc",
  "hl:nm-bool", "hl:nm-fun", "hl:nm-A",
  "hl:bool-ty", "hl:aty", "hl:mk-fun-ty", "hl:dest-fun-ty", "hl:dest-fun-k",
  "hl:cmp-type", "hl:cmp-type-k", "hl:cmp-types", "hl:cmp-types-k", "hl:ty-eq",
  "hl:cmp-leaf", "hl:cmp-leaf-k", "hl:cmp-term", "hl:cmp-term-k", "hl:tm-eq",
  "hl:tms-eq", "hl:tms-eq-k",
  "hl:ty-mem", "hl:ty-mem-k", "hl:ty-insert", "hl:ty-insert-k", "hl:ty-union",
  "hl:ty-subset", "hl:ty-subset-k", "hl:ty-sort", "hl:ty-sort-insert", "hl:ty-sort-insert-k",
  "hl:ty-length", "hl:tyvars", "hl:tyvars-list"
]

theorem pilot_callClosed : CallClosed hlRule (fun h => h ∈ pilotHeads) :=
  callClosed_of_bool (by decide +kernel)

/-- Helper converting a raw `Nat` index `< 792` into `Fin hlRows.length`. -/
def hlIdx (n : Nat) (h : n < hlRows.length := by rw [hlRows_length]; omega) : Fin hlRows.length :=
  ⟨n, h⟩

/-- Slice 1 (64 rows): Data primitives, strings, `nat-inc`, core names, and type construction,
function destruction, comparison & equality. -/
def pilotSlice1Idxs : List (Fin hlRows.length) :=
  [hlIdx 2, hlIdx 3, hlIdx 4, hlIdx 5, hlIdx 6, hlIdx 7, hlIdx 8, hlIdx 9, hlIdx 10, hlIdx 11,
   hlIdx 12, hlIdx 13, hlIdx 14, hlIdx 15, hlIdx 16, hlIdx 17, hlIdx 18, hlIdx 19, hlIdx 20,
   hlIdx 21, hlIdx 22, hlIdx 23, hlIdx 24, hlIdx 25, hlIdx 26, hlIdx 27, hlIdx 28, hlIdx 29,
   hlIdx 30, hlIdx 31, hlIdx 32, hlIdx 33, hlIdx 34, hlIdx 35, hlIdx 36, hlIdx 37,
   hlIdx 44, hlIdx 45, hlIdx 46, hlIdx 73, hlIdx 74, hlIdx 76,
   hlIdx 102, hlIdx 103, hlIdx 104, hlIdx 105, hlIdx 106, hlIdx 107, hlIdx 108, hlIdx 109,
   hlIdx 110, hlIdx 111, hlIdx 112, hlIdx 113, hlIdx 114, hlIdx 115, hlIdx 116, hlIdx 117,
   hlIdx 118, hlIdx 119, hlIdx 120, hlIdx 121, hlIdx 122, hlIdx 123]

/-- Slice 2 (59 rows): Term comparison & equality (`cmp-leaf*`, `cmp-term*`, `tm-eq`, `tms-eq*`),
and type sets, sorting, length & `tyvars`. -/
def pilotSlice2Idxs : List (Fin hlRows.length) :=
  [hlIdx 124, hlIdx 125, hlIdx 126, hlIdx 127, hlIdx 128, hlIdx 129, hlIdx 130, hlIdx 131,
   hlIdx 132, hlIdx 133, hlIdx 134, hlIdx 135, hlIdx 136, hlIdx 137, hlIdx 138, hlIdx 139,
   hlIdx 140, hlIdx 141, hlIdx 142, hlIdx 143, hlIdx 144, hlIdx 145, hlIdx 146, hlIdx 147,
   hlIdx 148, hlIdx 149, hlIdx 150, hlIdx 151, hlIdx 152, hlIdx 153, hlIdx 154, hlIdx 155,
   hlIdx 156, hlIdx 157, hlIdx 158, hlIdx 159, hlIdx 160, hlIdx 161, hlIdx 162, hlIdx 163,
   hlIdx 164, hlIdx 165, hlIdx 166, hlIdx 167, hlIdx 168, hlIdx 169, hlIdx 170, hlIdx 171,
   hlIdx 172, hlIdx 173, hlIdx 174, hlIdx 175, hlIdx 176, hlIdx 177, hlIdx 178, hlIdx 179,
   hlIdx 180, hlIdx 181, hlIdx 182]

theorem pilot_covers :
    ∀ i h', termHead? (hlRule i).lhs = some h' → h' ∈ pilotHeads →
      i ∈ pilotSlice1Idxs ++ pilotSlice2Idxs :=
  coversHeads_of_bool (by decide +kernel)

/-! ## Ground Encoders (Lean values → `FTerm (Fin hlRows.length)`) -/

abbrev HLTerm := FTerm (Fin hlRows.length)

def encFlag : Flag → HLTerm
  | .yes => mkApp "hl:yes" []
  | .no => mkApp "hl:no" []

def encOrd : Ord → HLTerm
  | .lt => mkApp "hl:lt" []
  | .eq => mkApp "hl:eq" []
  | .gt => mkApp "hl:gt" []

def encNib : Nib → HLTerm
  | .x0 => mkApp "hl:x0" [] | .x1 => mkApp "hl:x1" [] | .x2 => mkApp "hl:x2" [] | .x3 => mkApp "hl:x3" []
  | .x4 => mkApp "hl:x4" [] | .x5 => mkApp "hl:x5" [] | .x6 => mkApp "hl:x6" [] | .x7 => mkApp "hl:x7" []
  | .x8 => mkApp "hl:x8" [] | .x9 => mkApp "hl:x9" [] | .xa => mkApp "hl:xa" [] | .xb => mkApp "hl:xb" []
  | .xc => mkApp "hl:xc" [] | .xd => mkApp "hl:xd" [] | .xe => mkApp "hl:xe" [] | .xf => mkApp "hl:xf" []

def encByte : Byte → HLTerm
  | .byte hi lo => mkApp "hl:byte" [encNib hi, encNib lo]

def encStr : Str → HLTerm
  | .nnil => mkApp "hl:nnil" []
  | .ncons x xs => mkApp "hl:ncons" [encByte x, encStr xs]

def encBNat : BNat → HLTerm
  | .nz => mkApp "hl:nz" []
  | .nb0 n => mkApp "hl:nb0" [encBNat n]
  | .nb1 n => mkApp "hl:nb1" [encBNat n]

mutual
  def encTy : HTy → HLTerm
    | .Tyvar s => mkApp "hl:Tyvar" [encStr s]
    | .Tyapp s args => mkApp "hl:Tyapp" [encStr s, encTys args]

  def encTys : Tys → HLTerm
    | .tynil => mkApp "hl:tynil" []
    | .tycons x xs => mkApp "hl:tycons" [encTy x, encTys xs]
end

def encFunTy : FunTy → HLTerm
  | .funParts d r => mkApp "hl:fun-parts" [encTy d, encTy r]
  | .notFun => mkApp "hl:not-fun" []

def encTm : HTerm → HLTerm
  | .Var s t => mkApp "hl:Var" [encStr s, encTy t]
  | .Const s t => mkApp "hl:Const" [encStr s, encTy t]
  | .Comb f x => mkApp "hl:Comb" [encTm f, encTm x]
  | .Abs v b => mkApp "hl:Abs" [encTm v, encTm b]

def encTms : Tms → HLTerm
  | .tmnil => mkApp "hl:tmnil" []
  | .tmcons x xs => mkApp "hl:tmcons" [encTm x, encTms xs]

theorem evalTerm_encFlag (f : Flag) : evalTerm pilotEvalCon (encFlag f) = some (.flag f) := by
  cases f <;> rfl

theorem evalTerm_encOrd (o : Ord) : evalTerm pilotEvalCon (encOrd o) = some (.ord o) := by
  cases o <;> rfl

theorem evalTerm_encNib (n : Nib) : evalTerm pilotEvalCon (encNib n) = some (.nib n) := by
  cases n <;> rfl

theorem evalTerm_encByte (b : Byte) : evalTerm pilotEvalCon (encByte b) = some (.byte b) := by
  cases b with | byte hi lo => simp [encByte, evalTerm_encNib, pilotEvalCon, PilotVal.asNib?_nib]

theorem evalTerm_encStr (s : Str) : evalTerm pilotEvalCon (encStr s) = some (.str s) := by
  induction s with
  | nnil => rfl
  | ncons x xs ih => simp [encStr, evalTerm_encByte, ih, pilotEvalCon, PilotVal.asByte?_byte, PilotVal.asStr?_str]

theorem evalTerm_encBNat (n : BNat) : evalTerm pilotEvalCon (encBNat n) = some (.bnat n) := by
  induction n with
  | nz => rfl
  | nb0 n ih => simp [encBNat, ih, pilotEvalCon, PilotVal.asBNat?_bnat]
  | nb1 n ih => simp [encBNat, ih, pilotEvalCon, PilotVal.asBNat?_bnat]

mutual
  theorem evalTerm_encTy : ∀ t : HTy, evalTerm pilotEvalCon (encTy t) = some (.ty t)
    | .Tyvar s => by simp [encTy, evalTerm_encStr, pilotEvalCon, PilotVal.asStr?_str]
    | .Tyapp s args => by
        simp [encTy, evalTerm_encStr, evalTerm_encTys args, pilotEvalCon, PilotVal.asStr?_str, PilotVal.asTys?_tys]

  theorem evalTerm_encTys : ∀ l : Tys, evalTerm pilotEvalCon (encTys l) = some (.tys l)
    | .tynil => rfl
    | .tycons x xs => by
        simp [encTys, evalTerm_encTy x, evalTerm_encTys xs, pilotEvalCon, PilotVal.asTy?_ty, PilotVal.asTys?_tys]
end

theorem evalTerm_encFunTy (ft : FunTy) : evalTerm pilotEvalCon (encFunTy ft) = some (.funTy ft) := by
  cases ft with
  | funParts d r => simp [encFunTy, evalTerm_encTy, pilotEvalCon, PilotVal.asTy?_ty]
  | notFun => rfl

theorem evalTerm_encTm (t : HTerm) : evalTerm pilotEvalCon (encTm t) = some (.tm t) := by
  induction t with
  | Var s ty => simp [encTm, evalTerm_encStr, evalTerm_encTy, pilotEvalCon, PilotVal.asStr?_str, PilotVal.asTy?_ty]
  | Const s ty => simp [encTm, evalTerm_encStr, evalTerm_encTy, pilotEvalCon, PilotVal.asStr?_str, PilotVal.asTy?_ty]
  | Comb f x ihf ihx => simp [encTm, ihf, ihx, pilotEvalCon, PilotVal.asTm?_tm]
  | Abs v b ihv ihb => simp [encTm, ihv, ihb, pilotEvalCon, PilotVal.asTm?_tm]

theorem evalTerm_encTms (l : Tms) : evalTerm pilotEvalCon (encTms l) = some (.tms l) := by
  induction l with
  | tmnil => rfl
  | tmcons x xs ih => simp [encTms, evalTerm_encTm, ih, pilotEvalCon, PilotVal.asTm?_tm, PilotVal.asTms?_tms]

theorem encNib_isGround (n : Nib) : (encNib n).isGround := by
  cases n <;> simp [encNib, isGround_mkApp]

theorem encStr_isGround (s : Str) : (encStr s).isGround := by
  induction s with
  | nnil => simp [encStr, isGround_mkApp]
  | ncons x xs ih =>
    cases x with | byte hi lo =>
    simp only [encStr, encByte, isGround_mkApp, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    · simp only [isGround_mkApp, List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl)
      · exact encNib_isGround hi
      · exact encNib_isGround lo
    · exact ih

mutual
  theorem encTy_isGround : ∀ t : HTy, (encTy t).isGround
    | .Tyvar s => by simp [encTy, isGround_mkApp, encStr_isGround]
    | .Tyapp s args => by
        simp only [encTy, isGround_mkApp, List.mem_cons, List.not_mem_nil, or_false]
        rintro _ (rfl | rfl)
        · exact encStr_isGround s
        · exact encTys_isGround args

  theorem encTys_isGround : ∀ l : Tys, (encTys l).isGround
    | .tynil => by simp [encTys, isGround_mkApp]
    | .tycons x xs => by
        simp only [encTys, isGround_mkApp, List.mem_cons, List.not_mem_nil, or_false]
        rintro _ (rfl | rfl)
        · exact encTy_isGround x
        · exact encTys_isGround xs
end

theorem encTm_isGround (t : HTerm) : (encTm t).isGround := by
  induction t with
  | Var s ty =>
    simp only [encTm, isGround_mkApp, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl); exact encStr_isGround s; exact encTy_isGround ty
  | Const s ty =>
    simp only [encTm, isGround_mkApp, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl); exact encStr_isGround s; exact encTy_isGround ty
  | Comb f x ihf ihx =>
    simp only [encTm, isGround_mkApp, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl); exact ihf; exact ihx
  | Abs v b ihv ihb =>
    simp only [encTm, isGround_mkApp, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl); exact ihv; exact ihb

theorem encTms_isGround (l : Tms) : (encTms l).isGround := by
  induction l with
  | tmnil => simp [encTms, isGround_mkApp]
  | tmcons x xs ih =>
    simp only [encTms, isGround_mkApp, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl); exact encTm_isGround x; exact ih

#print axioms hl_allRangeRestricted
#print axioms hl_allQueriesBound
#print axioms pilot_callClosed
#print axioms pilot_covers

end Mettapedia.Languages.HOLLight.RuleModuleSourceBase
