module

public import Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON
public import Mettapedia.Languages.MM0.LeanLogic.ProjApartEncoding
public import Mettapedia.Languages.MM0.LeanLogic.ArenaInductAdmit
public import Mettapedia.Languages.MM0.LeanLogic.ArenaStatement
public import Mettapedia.Languages.MM0.LeanLogic.AlphaSoundness

/-!
# Unified Independent Public Statement Generator & World-Fact Licensing (`proj.mm0`, `natlit.mm0`, `strlit.mm0`)

Parameterizes `ProjStatement` over `ArenaProjNDJSON.LitMode`:
- `.unary` (`proj.mm0`, 11 sorts, 59 terms, 109 axioms): all existing names and signatures
  (`projSymbolNames`, `checkProjDeclWorldFacts`, `PublicProjDeclStatement`,
  `buildProjDeclStatementsWithBlocks`, etc.) preserved verbatim as the `.unary` instance.
- `.compactNat` (`natlit.mm0`, 13 sorts, 84 terms, 172 axioms): encodes `.lit (.natVal n)` as
  `(natLit (encodeBnum n))` and additionally licenses `natInduct` when Prelude `Nat`/`Nat.zero`/`Nat.succ`
  are admitted (NEVER licensing `isNat*` arithmetic certificates).
- `.compact` (`strlit.mm0` importing `conj.mm0`, 14 sorts, 93 terms, 188 axioms): additionally
  encodes `.lit (.strVal s)` as `(strLit (encodeCPList s.toList))` and bundles more than
  `maxDirectWorldHyps` world facts deterministically into a balanced `wconj` tree (NEVER
  licensing `isNat*` or `isStrLit`).

Also proves `ProjHistoryInv` and `buildProjDeclStatementsWith_split`, extracting `Nodup`,
`structSound`, and `SpecEnvWF` directly from `buildProjDeclStatementsWith mode vOf decls = .ok ss`
so the unified end-to-end trust theorem requires no external `SpecEnvWF` or `EnvClosed` premise.

Imports no derivation search, proof compiler, or proof renderer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.ProjStatement

open Lean4Lean Kernel
open Mettapedia.Languages.Lean
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON
open Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON
open Mettapedia.Languages.MM0.Kernel (Preterm)
open Mettapedia.Languages.MM0.LeanLogic
open Mettapedia.Languages.MM0.LeanLogic.AlphaSoundness
open Mettapedia.Languages.MM0.LeanLogic.ProjSpecTables
open Mettapedia.Languages.MM0.LeanLogic.StrLitSpecTables (wconjTermIdx)
open Mettapedia.Languages.MM0.LeanLogic.ProjApartEncoding
open Mettapedia.Languages.MM0.LeanLogic.InductiveAdmission
open Mettapedia.Languages.MM0.LeanLogic.ArenaInductAdmit
open Mettapedia.Languages.MM0.LeanLogic.ArenaStatement

/-! ## Complete symbol/rule/sort tables (`proj.mm0` and `natlit.mm0`) and MM0 text renderer -/

def projSymbolNames : Array String :=
  allSymbolNames ++
    #["proj", "fstep", "enil", "econs", "appList", "nthExpr", "appProjs",
      "structInfo", "structEtaInfo", "walkParams", "walkFields", "walkFieldsG", "neverZero",
      "walkArgs"]

def projRuleNames : Array String :=
  allRuleNames ++
    #["instProj", "substProj", "alphaProj", "fstepFree", "fstepProp",
      "appNil", "appCons", "nthHere", "nthNext", "appProjsNil", "appProjsStep",
      "walkParamsNil", "walkParamsCons", "walkFieldsNil", "walkFieldsStep",
      "walkFieldsGNil", "walkFieldsGStep", "nzSucc", "nzJoinL", "nzJoinR", "nzImp",
      "projEq", "projEqProp", "walkArgsNil", "walkArgsCons", "projBeta", "structEta"]

def projSortNames : Array String :=
  #["claim", "num", "name", "word", "level", "levels", "mask", "world", "scope", "expr", "exprs"]

def natLitSymbolNames : Array String :=
  projSymbolNames ++
    #["p1", "pO", "pI", "b0", "bpos", "natLit",
      "pSucc", "bSucc", "pAdd", "pAddC", "bAdd", "pMul", "bMul", "pPow", "bPow", "bShl",
      "natInduct", "isNatAdd", "isNatPred", "isNatSub", "isNatMul", "isNatPow",
      "isNatShl", "isNatBeq", "isNatBle"]

def natLitRuleNames : Array String :=
  projRuleNames ++
    #["instNatLit", "substNatLit", "alphaNatLit",
      "pSucc1", "pSuccO", "pSuccI", "bSucc0", "bSuccPos",
      "pAdd1L", "pAdd1R", "pAddOO", "pAddOI", "pAddIO", "pAddII",
      "pAddC1L", "pAddC1R", "pAddCOO", "pAddCOI", "pAddCIO", "pAddCII",
      "bAdd0L", "bAdd0R", "bAddPos",
      "pMul1", "pMulO", "pMulI", "bMul0L", "bMul0R", "bMulPos",
      "pPow1", "pPowO", "pPowI", "bPow0R", "bPow0L", "bPow1L", "bPowPos",
      "bShl0L", "bShl0R", "bShlStep",
      "natLitRefl", "natLitZero", "natLitSucc",
      "mkNatAdd", "natAddEq",
      "mkNatPred", "natPred0", "natPredSucc",
      "mkNatSub", "natSubGeEq", "natSubLtEq",
      "mkNatMul", "natMulEq",
      "mkNatPow", "natPowEq",
      "mkNatShl", "natShlEq",
      "mkNatBeq", "natBeqEq", "natBeqLt", "natBeqGt",
      "mkNatBle", "natBleLe", "natBleGt"]

def natLitSortNames : Array String :=
  projSortNames ++ #["pos", "bnum"]

theorem natLitSymbolNames_size : natLitSymbolNames.size = 84 := by decide +kernel
theorem natLitRuleNames_size : natLitRuleNames.size = 172 := by decide +kernel
theorem natLitSortNames_size : natLitSortNames.size = 13 := by decide +kernel

def strLitSymbolNames : Array String :=
  natLitSymbolNames ++
    #["wconj", "cpNil", "cpCons", "strLit", "validCP", "validCPs",
      "charListOf", "isStrNames", "isStrLit"]

def strLitRuleNames : Array String :=
  natLitRuleNames ++
    #["wfst", "wsnd",
      "instStrLit", "substStrLit", "alphaStrLit",
      "validCPLo", "validCPHi", "validCPsNil", "validCPsCons",
      "charListNil", "charListCons",
      "strNamesFixed", "mkStrLit",
      "strLitRefl", "strLitExpand", "strLitExpandDirect"]

def strLitSortNames : Array String :=
  natLitSortNames ++ #["cplist"]

theorem strLitSymbolNames_size : strLitSymbolNames.size = 93 := by decide +kernel
theorem strLitRuleNames_size : strLitRuleNames.size = 188 := by decide +kernel
theorem strLitSortNames_size : strLitSortNames.size = 14 := by decide +kernel

def natOpsSortNames : Array String :=
  strLitSortNames ++ #["bbit"]

def natOpsSymbolNames : Array String :=
  strLitSymbolNames ++
    #["bf", "bt",
      "bDivMod", "bGcd", "bLog2", "bShr",
      "bBitStep", "bSel", "bBitwise",
      "isBoolCond", "isBoolBranch", "isNatEager",
      "isNatDiv", "isNatMod", "isNatGcd", "isNatLog2",
      "isNatBitwise", "isNatLand", "isNatLor", "isNatXor", "isNatShr"]

def natOpsRuleNames : Array String :=
  strLitRuleNames ++
    #["bDivMod0", "bDivModPos",
      "bGcd0L", "bGcd0R", "bGcdBezoutL", "bGcdBezoutR",
      "bLog2_0", "bLog2_1", "bLog2_O", "bLog2_I",
      "bShr0L", "bShr0R", "bShrHuge", "bShrStepO", "bShrStepI",
      "bBitStep0F", "bBitStep0T", "bBitStepPF", "bBitStepPT",
      "bSelF", "bSelT",
      "bBw0L", "bBw0R", "bBw11", "bBw1O", "bBw1I", "bBwO1", "bBwI1",
      "bBwOO", "bBwOI", "bBwIO", "bBwII",
      "mkBoolCond", "mkBoolBranch", "mkNatEagerId", "mkNatEagerBeq",
      "mkNatDiv", "mkNatModCore", "mkNatModWrap", "mkNatGcd",
      "mkNatLog2", "mkNatBitwise", "mkNatLand", "mkNatLor", "mkNatXor", "mkNatShr",
      "natDivEq", "natModEq", "natGcdEq", "natLog2Eq",
      "natLandEq", "natLorEq", "natXorEq", "natShrEq"]

theorem natOpsSortNames_size : natOpsSortNames.size = 15 := by decide +kernel
theorem natOpsSymbolNames_size : natOpsSymbolNames.size = 114 := by decide +kernel
theorem natOpsRuleNames_size : natOpsRuleNames.size = 242 := by decide +kernel

/-- All base-layer sort, term, and axiom identifiers across `core` through `natops`. -/
def allBaseVocabNames : List String :=
  natOpsSortNames.toList ++ natOpsSymbolNames.toList ++ natOpsRuleNames.toList

/-- Base convention: no base sort, term, or axiom identifier in `core..natops` starts with `_`. -/
theorem baseVocab_no_leading_underscore :
    ∀ s ∈ allBaseVocabNames, s.toList.head? ≠ some '_' := by
  decide +kernel

/-- Every encoded declaration label is disjoint from every base sort, term, and axiom identifier
in `core..natops`. -/
theorem encodeNameLabel_disjoint_baseVocab (n : Lean.Name) {s : String}
    (hs : s ∈ allBaseVocabNames) :
    NameLabel.encodeNameLabel n ≠ s :=
  NameLabel.encodeNameLabel_ne_of_head_ne_underscore (baseVocab_no_leading_underscore s hs)

private theorem append_head_eq_underscore {a b : String}
    (ha : a.toList.head? = some '_') : (a ++ b).toList.head? = some '_' := by
  rw [String.toList_append]
  cases h : a.toList with
  | nil => simp [h] at ha
  | cons c cs => simp [h] at ha; simp [ha]

/-- Every `"__prop"` formation label is disjoint from every base identifier in `core..natops`. -/
theorem encodeNameLabel_prop_disjoint_baseVocab (n : Lean.Name) {s : String}
    (hs : s ∈ allBaseVocabNames) :
    NameLabel.encodeNameLabel n ++ "__prop" ≠ s := by
  intro heq
  apply baseVocab_no_leading_underscore s hs
  rw [← heq]
  exact append_head_eq_underscore (NameLabel.encodeNameLabel_head_eq_underscore n)

/-- Every `"__let<i>"` let-obligation label is disjoint from every base identifier in `core..natops`. -/
theorem encodeNameLabel_let_disjoint_baseVocab (n : Lean.Name) (i : Nat) {s : String}
    (hs : s ∈ allBaseVocabNames) :
    NameLabel.encodeNameLabel n ++ "__let" ++ NameLabel.encodeNatDecStr i ≠ s := by
  intro heq
  apply baseVocab_no_leading_underscore s hs
  rw [← heq]
  exact append_head_eq_underscore (append_head_eq_underscore (NameLabel.encodeNameLabel_head_eq_underscore n))

def modeSymbolNames : LitMode → Array String
  | .unary _ => projSymbolNames
  | .compactNat _ => natLitSymbolNames
  | .compact _ _ => strLitSymbolNames

def modeRuleNames : LitMode → Array String
  | .unary _ => projRuleNames
  | .compactNat _ => natLitRuleNames
  | .compact _ _ => strLitRuleNames

def modeSortNames : LitMode → Array String
  | .unary _ => projSortNames
  | .compactNat _ => natLitSortNames
  | .compact _ _ => strLitSortNames

/-- Uniform reversible, injective MM0 declaration label (`mm0Label`). Every encoded name starts
with `_` while no base-layer identifier starts with `_` (`baseVocab_no_leading_underscore`), so
no `"decl_"` prefix hack is needed or permitted. -/
def projMM0LabelWith (_mode : LitMode) (n : Lean.Name) : Except StatementError String :=
  mm0Label n

abbrev projMM0Label := projMM0LabelWith (.unary natLitUnaryBound)

def renderProjTermWith (mode : LitMode) (idents : List String) (t : Preterm)
    (args : List String := []) : Except String String := do
  match t with
  | .var i =>
      let some name := idents[i]? | throw s!"variable index {i} out of range"
      return if args.isEmpty then name else "(" ++ String.intercalate " " (name :: args) ++ ")"
  | .term i =>
      let some name := (modeSymbolNames mode)[i]? | throw s!"unknown MM0 symbol index {i}"
      return if args.isEmpty then name else "(" ++ String.intercalate " " (name :: args) ++ ")"
  | .app f a => renderProjTermWith mode idents f ((← renderProjTermWith mode idents a []) :: args)
termination_by structural t

abbrev renderProjTerm := renderProjTermWith (.unary natLitUnaryBound)

def renderProjMathWith (mode : LitMode) (idents : List String) (t : Preterm) :
    Except String String := do
  return "$ " ++ (← renderProjTermWith mode idents t) ++ " $"

abbrev renderProjMath := renderProjMathWith (.unary natLitUnaryBound)

def renderProjTheoremBlockWith (mode : LitMode) (label : String) (bound : Nat)
    (facts : List Preterm) (conclusion : Preterm) : Except String String := do
  let xs := (List.range bound).map fun i => s!"x{i}"
  let idents := "E" :: xs
  let binders := if xs.isEmpty then "" else " {" ++ String.intercalate " " xs ++ ": expr}"
  let hs ← facts.mapM fun f => do return "  " ++ (← renderProjMathWith mode idents f) ++ " >\n"
  let concl ← renderProjMathWith mode idents conclusion
  return "theorem " ++ label ++ " (E: world)" ++ binders ++ ":\n" ++
    String.join hs ++ "  " ++ concl ++ ";\n"

abbrev renderProjTheoremBlock := renderProjTheoremBlockWith (.unary natLitUnaryBound)

/-! ## Direct world-hypothesis capacity and deterministic balanced `wconj` bundling -/

/-- Maximum number of direct (unbundled) world-fact hypotheses per theorem, derived from
stock `mm0-c`'s `HYP_STACK_SIZE = 256` (`mm0-c/verifier_types.c:65`) minus `56` slots of
headroom for non-world theorem hypotheses (`256 - 56 = 200`).
When a theorem's world-fact count exceeds `maxDirectWorldHyps`, the statement generator and
proof emitter both fold the ordered facts deterministically into a single balanced binary
`wconj` tree (`1` hypothesis). In bases without `conj.mm0` (`supportsWConj = false`),
exceeding `maxDirectWorldHyps` declines cleanly naming this capacity. -/
def maxDirectWorldHyps : Nat := 200

/-- Pack an ordered list of leaf world facts into theorem hypotheses under ONE mode-independent
capacity rule (`facts.length ≤ maxDirectWorldHyps` → direct list; `> maxDirectWorldHyps` → single
balanced `wconj` tree if `mode.supportsWConj`, else `.declined` naming `maxDirectWorldHyps`). -/
def packWorldFacts (mode : LitMode) (facts : List Preterm) : Except StatementError (List Preterm) :=
  if facts.length ≤ maxDirectWorldHyps then
    .ok facts
  else if mode.supportsWConj then
    match foldWConjTree facts with
    | some bundled => .ok [bundled]
    | none => .ok []
  else
    .error (.declined
      s!"theorem requires {facts.length} world hypotheses, exceeding direct hypothesis capacity {maxDirectWorldHyps} (wconj bundling unavailable in this base)")

/-! ## Constant references and structure records -/

def specConstRefsWith (mode : LitMode) : Spec.Expr → List Lean.Name
  | .bvar _ | .sort _ => []
  | .lit (.natVal _) =>
      if mode.allowsCompactNat then [Spec.natName, Spec.natZeroName, Spec.natSuccName] else []
  | .lit (.strVal _) =>
      if mode.allowsCompactStr then
        [Spec.stringName, Spec.stringOfListName, Spec.charName, Spec.charOfNatName,
         Spec.listName, Spec.listNilName, Spec.listConsName,
         Spec.natName, Spec.natZeroName, Spec.natSuccName]
      else []
  | .const c _ => [c]
  | .app f a | .lam f a | .forallE f a => specConstRefsWith mode f ++ specConstRefsWith mode a
  | .letE A v b => specConstRefsWith mode A ++ specConstRefsWith mode v ++ specConstRefsWith mode b
  | .proj tn _ s => tn :: specConstRefsWith mode s

abbrev specConstRefs := specConstRefsWith (.unary natLitUnaryBound)

def projDeclConstRefsWith {mode : LitMode} (d : ArenaProjDeclM mode) : List Lean.Name :=
  match d.value? with
  | some v => specConstRefsWith mode d.type ++ specConstRefsWith mode v
  | none => specConstRefsWith mode d.type

abbrev projDeclConstRefs (d : ArenaProjDecl) : List Lean.Name := projDeclConstRefsWith d

def projDeclBinderBase {mode : LitMode} (d : ArenaProjDeclM mode) : Nat :=
  match d.value? with
  | some v => max (specBinderCount v) (specBinderCount d.type)
  | none => specBinderCount d.type

/-- Single-constructor structure metadata extracted exclusively from an admitted inductive block:
the constructor's declared type `ctorTy` and the level `lT` of the type former's declared sort. -/
structure StructInfoRecord where
  tn : Lean.Name
  ctor : Lean.Name
  nL : Nat
  nP : Nat
  nI : Nat
  nF : Nat
  ctorTy : Spec.Expr
  lT : VLevel
  isRec : Bool

namespace StructInfoRecord

/-- The record is declared in `infos` at literal telescopes: the type former's declared type is
`∀ ΓT, Sort lT` over its `nP + nI` binders, and the constructor's is `∀ ΔC, BC` over its
`nP + nF` binders. -/
def DeclaredIn (infos : List Spec.ConstInfo) (r : StructInfoRecord) : Prop :=
  (∃ ΓT nN allNms isRefl uInd,
    Spec.ConstInfo.inductInfo r.tn r.nL (Spec.Expr.forallTel ΓT (.sort r.lT)) r.nP r.nI nN
      allNms [r.ctor] r.isRec isRefl uInd ∈ infos ∧ ΓT.length = r.nP + r.nI) ∧
  (∃ ΔC BC uCtor, r.ctorTy = Spec.Expr.forallTel ΔC BC ∧ ΔC.length = r.nP + r.nF ∧
    Spec.ConstInfo.ctorInfo r.ctor r.nL r.ctorTy r.tn 0 r.nP r.nF uCtor ∈ infos)

def etaEligible (r : StructInfoRecord) : Bool :=
  r.nI == 0 && !r.isRec

def structInfoFactWith? (mode : LitMode) (r : StructInfoRecord) : Option Preterm :=
  projStructInfoApartWith mode r.tn r.ctor r.nL r.nP r.nI r.nF r.ctorTy r.lT

abbrev structInfoFact? (r : StructInfoRecord) : Option Preterm :=
  r.structInfoFactWith? (.unary natLitUnaryBound)

def structEtaInfoFact? (r : StructInfoRecord) : Option Preterm :=
  if r.etaEligible then some (projStructEtaInfoApart r.tn r.ctor r.nL r.nP r.nF)
  else none

def factsWith (mode : LitMode) (r : StructInfoRecord) : List Preterm :=
  (match r.structInfoFactWith? mode with | some f => [f] | none => []) ++
  (match r.structEtaInfoFact? with | some f => [f] | none => [])

abbrev facts (r : StructInfoRecord) : List Preterm :=
  r.factsWith (.unary natLitUnaryBound)

end StructInfoRecord

/-- Extract single-constructor structure records from a block's `Spec.Block.blockInfos`: only
when the type former's declared type is literally a telescope of `nP + nI` binders ending in a
sort and the constructor's is literally a telescope of `nP + nF` binders. A former or constructor
whose type only unfolds to such a telescope gives no record, hence no `structInfo` and no
`structEtaInfo` fact. For a former this is a gap of this logic: the specification types and reduces
its projections (`TypedDefEq.projDF`). A constructor whose type only unfolds to a telescope is
admitted by no kernel. -/
def extractStructInfos (infos : List Spec.ConstInfo) : List StructInfoRecord :=
  infos.filterMap fun
    | .inductInfo tn indU indTy nP nI _ _ [ctor] isRec _ _ =>
        match Spec.Expr.peelForall (nP + nI) indTy with
        | some (_, .sort lT) =>
            infos.findSome? fun
              | .ctorInfo cNm ctorU ctorTy indNm 0 nP' nF _ =>
                  if Spec.nameEqB cNm ctor && ctorU == indU && Spec.nameEqB indNm tn && nP' == nP &&
                      (Spec.Expr.peelForall (nP + nF) ctorTy).isSome then
                    some { tn, ctor, nL := indU, nP, nI, nF, ctorTy, lT, isRec }
                  else none
              | _ => none
        | _ => none
    | _ => none

/-! ## Prelude `Nat` record checks -/

/-- Decidable check matching the Prelude `Nat` inductive record (`Spec.natInductInfo`). -/
def isNatInductInfoB : Spec.ConstInfo → Bool
  | .inductInfo nm u ty np ni nn all ctors isRec isRefl isU =>
      nm == Spec.natName && u == 0 && ty == .sort (.succ .zero) &&
      np == 0 && ni == 0 && nn == 0 && all == [Spec.natName] &&
      ctors == [Spec.natZeroName, Spec.natSuccName] &&
      isRec && !isRefl && !isU
  | _ => false

/-- Decidable check matching `Spec.natZeroInfo`. -/
def isNatZeroInfoB : Spec.ConstInfo → Bool
  | .ctorInfo nm u ty ind cidx np nf isU =>
      nm == Spec.natZeroName && u == 0 && ty == .const Spec.natName [] &&
      ind == Spec.natName && cidx == 0 && np == 0 && nf == 0 && !isU
  | _ => false

/-- Decidable check matching `Spec.natSuccInfo`. -/
def isNatSuccInfoB : Spec.ConstInfo → Bool
  | .ctorInfo nm u ty ind cidx np nf isU =>
      nm == Spec.natSuccName && u == 0 &&
      ty == .forallE (.const Spec.natName []) (.const Spec.natName []) &&
      ind == Spec.natName && cidx == 1 && np == 0 && nf == 1 && !isU
  | _ => false

theorem isNatInductInfoB_eq {ci : Spec.ConstInfo} (h : isNatInductInfoB ci = true) :
    ci = Spec.natInductInfo := by
  cases ci with
  | inductInfo nm u ty np ni nn all ctors isRec isRefl isU =>
      simp only [isNatInductInfoB, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
      rfl
  | _ => cases h

theorem isNatZeroInfoB_eq {ci : Spec.ConstInfo} (h : isNatZeroInfoB ci = true) :
    ci = Spec.natZeroInfo := by
  cases ci with
  | ctorInfo nm u ty ind cidx np nf isU =>
      simp only [isNatZeroInfoB, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
      rfl
  | _ => cases h

theorem isNatSuccInfoB_eq {ci : Spec.ConstInfo} (h : isNatSuccInfoB ci = true) :
    ci = Spec.natSuccInfo := by
  cases ci with
  | ctorInfo nm u ty ind cidx np nf isU =>
      simp only [isNatSuccInfoB, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
      rfl
  | _ => cases h

/-! ## Admitted history entries and `Spec.Env` / equation reconstruction -/

structure ProjAdmittedEntry where
  constInfos : List Spec.ConstInfo
  equations : List Spec.Equation
  structInfos : List StructInfoRecord

namespace ProjAdmittedEntry

def names (e : ProjAdmittedEntry) : List Lean.Name :=
  e.constInfos.map Spec.ConstInfo.name

def depRefsWith (mode : LitMode) (e : ProjAdmittedEntry) : List Lean.Name :=
  e.constInfos.flatMap (fun ci =>
    specConstRefsWith mode ci.type ++
    match ci.deltaValue? with | some v => specConstRefsWith mode v | none => []) ++
  e.equations.flatMap (fun df =>
    specConstRefsWith mode df.lhs ++ specConstRefsWith mode df.rhs ++ specConstRefsWith mode df.type)

abbrev depRefs (e : ProjAdmittedEntry) : List Lean.Name :=
  e.depRefsWith (.unary natLitUnaryBound)

def binderBound (e : ProjAdmittedEntry) : Nat :=
  let b1 := e.constInfos.foldl (fun acc ci =>
    let bT := max acc (specBinderCount ci.type)
    match ci.deltaValue? with | some v => max bT (specBinderCount v) | none => bT) 0
  let b2 := e.equations.foldl (fun acc df =>
    max acc (max (specBinderCount df.lhs) (max (specBinderCount df.rhs) (specBinderCount df.type)))) b1
  e.structInfos.foldl (fun acc r => max acc (specBinderCount r.ctorTy)) b2

def hasNat (e : ProjAdmittedEntry) : Bool :=
  e.constInfos.any isNatInductInfoB &&
  e.constInfos.any isNatZeroInfoB &&
  e.constInfos.any isNatSuccInfoB

def ofDeclWithBlocks {mode : LitMode} (vOf : BlockMap) : ArenaProjDeclM mode → Option ProjAdmittedEntry
  | .thm t =>
      some {
        constInfos := [.opaqueInfo t.name t.levelParams.length t.type t.value false]
        equations := []
        structInfos := []
      }
  | .defn d =>
      let ci : Spec.ConstInfo :=
        if d.isOpaque then
          .opaqueInfo d.name d.levelParams.length d.type d.value false
        else
          .defnInfo d.name d.levelParams.length d.type d.value .safe
      some {
        constInfos := [ci]
        equations := []
        structInfos := extractStructInfos [ci]
      }
  | .axm a =>
      some {
        constInfos := [.axiomInfo a.name a.levelParams.length a.type false]
        equations := []
        structInfos := []
      }
  | .induct b =>
      match vOf b.primaryName with
      | none => none
      | some v =>
          let infos := Spec.Block.blockInfos (.ofV v) false
          let eqns := Spec.Block.blockEqns (.ofV v) false
          some {
            constInfos := infos
            equations := eqns
            structInfos := extractStructInfos infos
          }
  | .quot _ =>
      some {
        constInfos := Spec.quotInfos
        equations := [Spec.quotEqn]
        structInfos := []
      }

/-- All licensed MM0 world hypotheses generated by an admitted entry under `mode`:
`has`, delta `equation`, extra `equation`, `structInfo`, `structEtaInfo`, plus (in compact
modes only) `natInduct` when the entry installs Prelude `Nat`/`Nat.zero`/`Nat.succ`.
NEVER generates any `isNat*` or `isStrLit` certificate. -/
def factsWith (mode : LitMode) (e : ProjAdmittedEntry) : List Preterm :=
  let hasFacts := e.constInfos.filterMap fun ci =>
    if Spec.constAllowed .safe ci then projHasApartWith mode ci.name ci.uvars ci.type else none
  let deltaFacts := e.constInfos.filterMap fun ci =>
    if Spec.constAllowed .safe ci then
      match ci.deltaValue? with
      | some v => projEquationApartWith mode ci.uvars (.const ci.name (VLevel.params ci.uvars)) v ci.type
      | none => none
    else none
  let extraFacts := e.equations.filterMap fun df =>
    if Spec.eqAllowed .safe df then projEquationApartWith mode df.uvars df.lhs df.rhs df.type else none
  let structFacts := e.structInfos.flatMap (StructInfoRecord.factsWith mode)
  let natFacts := if mode.allowsCompactNat && e.hasNat then [natLitNatInductApart] else []
  hasFacts ++ deltaFacts ++ extraFacts ++ structFacts ++ natFacts

abbrev facts (e : ProjAdmittedEntry) : List Preterm :=
  e.factsWith (.unary natLitUnaryBound)

end ProjAdmittedEntry

/-- True iff `admitted` already installed the Prelude `Nat` inductive and its two constructors. -/
def projHistoryHasNat (admitted : List ProjAdmittedEntry) : Bool :=
  admitted.any (fun e => e.constInfos.any isNatInductInfoB) &&
  admitted.any (fun e => e.constInfos.any isNatZeroInfoB) &&
  admitted.any (fun e => e.constInfos.any isNatSuccInfoB)

/-- Reconstruct the `Spec.Env` corresponding to a prefix of admitted entries. -/
def specEnvOfProjHistory (hist : List ProjAdmittedEntry) : Spec.Env :=
  let allInfos := hist.flatMap ProjAdmittedEntry.constInfos
  { lookup := fun nm => allInfos.find? (fun ci => ci.name == nm), quotInit := false }

/-- Reconstruct the `Spec.Equation` predicate corresponding to a prefix of admitted entries. -/
def specEqsOfProjHistory (hist : List ProjAdmittedEntry) : Spec.Equation → Prop :=
  fun df => df ∈ hist.flatMap ProjAdmittedEntry.equations

private theorem find?_eq_some_of_nodup {α : Type} {f : α → Lean.Name} {xs : List α} {x : α}
    (hnd : (xs.map f).Nodup) (hmem : x ∈ xs) :
    xs.find? (fun y => f y == f x) = some x := by
  induction xs with
  | nil => cases hmem
  | cons a rest ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with rfl | hrest
      · simp
      · have hne : f a ≠ f x := fun heq =>
          hnd.1 (heq ▸ List.mem_map.mpr ⟨x, hrest, rfl⟩)
        have hbeq : (f a == f x) = false := beq_eq_false_iff_ne.mpr hne
        simp only [List.find?_cons, hbeq]
        exact ih hnd.2 hrest

private theorem specEnvOfProjHistory_lookup {hist : List ProjAdmittedEntry}
    (hnd : ((hist.flatMap ProjAdmittedEntry.constInfos).map Spec.ConstInfo.name).Nodup)
    {e : ProjAdmittedEntry} {ci : Spec.ConstInfo}
    (he : e ∈ hist) (hci : ci ∈ e.constInfos) :
    (specEnvOfProjHistory hist).lookup ci.name = some ci :=
  find?_eq_some_of_nodup hnd (List.mem_flatMap.mpr ⟨e, he, hci⟩)

theorem projHistoryHasNat_lookup {hist : List ProjAdmittedEntry}
    (hnd : ((hist.flatMap ProjAdmittedEntry.constInfos).map Spec.ConstInfo.name).Nodup)
    (hnat : projHistoryHasNat hist = true) :
    (specEnvOfProjHistory hist).lookup Spec.natName = some Spec.natInductInfo ∧
    (specEnvOfProjHistory hist).lookup Spec.natZeroName = some Spec.natZeroInfo ∧
    (specEnvOfProjHistory hist).lookup Spec.natSuccName = some Spec.natSuccInfo := by
  simp only [projHistoryHasNat, Bool.and_eq_true, List.any_eq_true] at hnat
  obtain ⟨⟨⟨e1, he1, ci1, hci1, h1⟩, ⟨e2, he2, ci2, hci2, h2⟩⟩, ⟨e3, he3, ci3, hci3, h3⟩⟩ := hnat
  have heq1 := isNatInductInfoB_eq h1; subst heq1
  have heq2 := isNatZeroInfoB_eq h2; subst heq2
  have heq3 := isNatSuccInfoB_eq h3; subst heq3
  exact ⟨specEnvOfProjHistory_lookup hnd he1 hci1,
         specEnvOfProjHistory_lookup hnd he2 hci2,
         specEnvOfProjHistory_lookup hnd he3 hci3⟩

/-- Every `StructInfoRecord` extracted by `extractStructInfos` is declared in `infos` at literal
telescopes: its type former at `∀ ΓT, Sort lT` and its constructor at `ctorTy = ∀ ΔC, BC`. -/
theorem extractStructInfos_sound {infos : List Spec.ConstInfo} {r : StructInfoRecord}
    (hr : r ∈ extractStructInfos infos) : r.DeclaredIn infos := by
  unfold extractStructInfos at hr
  obtain ⟨ci, hci, hres⟩ := List.mem_filterMap.mp hr
  cases ci with
  | inductInfo tn indU indTy nP nI nN allNms ctors isRec isRefl uInd =>
      cases ctors with
      | nil => simp at hres
      | cons ctor rest =>
          cases rest with
          | cons _ _ => simp at hres
          | nil =>
              simp only at hres
              split at hres
              · rename_i ΓT lT hT
                obtain ⟨hΓ, rfl⟩ := Spec.Check.peelForall_eq_forallTel hT
                obtain ⟨l1, cj, l2, hinfos, hcjRes, _⟩ := List.findSome?_eq_some_iff.mp hres
                have hcj : cj ∈ infos := by rw [hinfos]; simp
                cases cj with
                | ctorInfo cNm ctorU ctorTy indNm cidx nP' nF uCtor =>
                    cases cidx with
                    | succ _ => simp at hcjRes
                    | zero =>
                        simp only at hcjRes
                        split at hcjRes
                        · rename_i hcond
                          simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists]
                            at hcond
                          obtain ⟨⟨⟨⟨hc, rfl⟩, ht⟩, rfl⟩, ⟨ΔC, BC⟩, hC⟩ :=
                            hcond
                          obtain rfl := Spec.nameEqB_iff.mp hc
                          obtain rfl := Spec.nameEqB_iff.mp ht
                          obtain ⟨hΔ, hCty⟩ := Spec.Check.peelForall_eq_forallTel hC
                          cases hcjRes
                          exact ⟨⟨ΓT, nN, allNms, isRefl, uInd, hci, hΓ⟩,
                            ⟨ΔC, BC, uCtor, hCty, hΔ, hcj⟩⟩
                        · cases hcjRes
                | _ => simp at hcjRes
              · cases hres
  | _ => simp at hres

theorem projEntry_ofDeclWithBlocks_structInfos {mode : LitMode} {vOf : BlockMap}
    {d : ArenaProjDeclM mode} {e : ProjAdmittedEntry}
    (h : ProjAdmittedEntry.ofDeclWithBlocks vOf d = some e) :
    ∀ r ∈ e.structInfos, r.DeclaredIn e.constInfos := by
  cases d with
  | thm _ | axm _ | quot _ =>
      simp only [ProjAdmittedEntry.ofDeclWithBlocks, Option.some.injEq] at h
      subst h; intro r hr; cases hr
  | defn _ =>
      simp only [ProjAdmittedEntry.ofDeclWithBlocks, Option.some.injEq] at h
      subst h; intro r hr; exact extractStructInfos_sound hr
  | induct b =>
      simp only [ProjAdmittedEntry.ofDeclWithBlocks] at h
      cases hv : vOf b.primaryName with
      | none => simp [hv] at h
      | some v =>
          simp only [hv, Option.some.injEq] at h
          subst h; intro r hr; exact extractStructInfos_sound hr

/-- Every leaf fact generated by an entry `e ∈ hist` under `mode` is licensed in
`(specEnvOfProjHistory hist, specEqsOfProjHistory hist)`. -/
theorem projEntry_factsWith_leaf_licensed {mode : LitMode} {hist : List ProjAdmittedEntry}
    (hnd : ((hist.flatMap ProjAdmittedEntry.constInfos).map Spec.ConstInfo.name).Nodup)
    (hstruct : ∀ e ∈ hist, ∀ r ∈ e.structInfos, r.DeclaredIn e.constInfos)
    {e : ProjAdmittedEntry} (he : e ∈ hist) {h : Preterm} (hh : h ∈ e.factsWith mode) :
    LicensedWorldFactWith mode (specEnvOfProjHistory hist) (specEqsOfProjHistory hist) h := by
  unfold ProjAdmittedEntry.factsWith at hh
  simp only [List.mem_append] at hh
  rcases hh with (((hHas | hDelta) | hExtra) | hStruct) | hNat
  · obtain ⟨ci, hci, hres⟩ := List.mem_filterMap.mp hHas
    split at hres
    · rename_i hallow
      exact Or.inl ⟨ci.name, ci, specEnvOfProjHistory_lookup hnd he hci, hallow, hres⟩
    · cases hres
  · obtain ⟨ci, hci, hres⟩ := List.mem_filterMap.mp hDelta
    split at hres
    · rename_i hallow
      cases hv : ci.deltaValue? with
      | none => simp [hv] at hres
      | some v =>
          simp only [hv] at hres
          exact Or.inr (Or.inl ⟨ci.name, ci, v, specEnvOfProjHistory_lookup hnd he hci, hallow, hv, hres⟩)
    · cases hres
  · obtain ⟨df, hdf, hres⟩ := List.mem_filterMap.mp hExtra
    split at hres
    · rename_i hallow
      exact Or.inr (Or.inr (Or.inl ⟨df, List.mem_flatMap.mpr ⟨e, he, hdf⟩, hallow, hres⟩))
    · cases hres
  · obtain ⟨r, hr, hrf⟩ := List.mem_flatMap.mp hStruct
    obtain ⟨⟨ΓT, nN, allNms, isRefl, uInd, hIndMem, hΓ⟩,
      ⟨ΔC, BC, uCtor, hCty, hΔ, hCtorMem⟩⟩ := hstruct e he r hr
    have hIndLk := specEnvOfProjHistory_lookup hnd he hIndMem
    have hCtorLk := specEnvOfProjHistory_lookup hnd he hCtorMem
    rw [hCty] at hCtorLk
    unfold StructInfoRecord.factsWith at hrf
    simp only [List.mem_append] at hrf
    rcases hrf with hSI | hSEI
    · cases hsf : r.structInfoFactWith? mode with
      | none => simp [hsf] at hSI
      | some f =>
          simp only [hsf, List.mem_singleton] at hSI; subst hSI
          unfold StructInfoRecord.structInfoFactWith? at hsf
          rw [hCty] at hsf
          exact Or.inr (Or.inr (Or.inr (Or.inl
            ⟨r.tn, r.nL, r.nP, r.nI, nN, allNms, r.isRec, isRefl, uInd, r.ctor, r.nF, uCtor,
              ΓT, r.lT, ΔC, BC, hIndLk, hCtorLk, hΓ, hΔ, hsf⟩)))
    · cases hsef : r.structEtaInfoFact? with
      | none => simp [hsef] at hSEI
      | some f =>
          simp only [hsef, List.mem_singleton] at hSEI; subst hSEI
          unfold StructInfoRecord.structEtaInfoFact? StructInfoRecord.etaEligible at hsef
          split at hsef
          · rename_i helig
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at helig
            obtain ⟨hnI, hrec⟩ := helig
            cases hsef
            rw [hnI, hrec] at hIndLk
            rw [hnI, Nat.add_zero] at hΓ
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨r.tn, r.nL, r.nP, nN, allNms, isRefl, uInd, r.ctor, r.nF, uCtor, ΓT, r.lT, ΔC,
                BC, hIndLk, hCtorLk, hΓ, hΔ, rfl⟩))))
          · cases hsef
  · split at hNat
    · rename_i hCond
      have heq := List.mem_singleton.mp hNat; subst heq
      simp only [Bool.and_eq_true, ProjAdmittedEntry.hasNat, List.any_eq_true] at hCond
      obtain ⟨hComp, ⟨⟨ci1, hci1, h1⟩, ⟨ci2, hci2, h2⟩⟩, ⟨ci3, hci3, h3⟩⟩ := hCond
      have heq1 := isNatInductInfoB_eq h1; subst heq1
      have heq2 := isNatZeroInfoB_eq h2; subst heq2
      have heq3 := isNatSuccInfoB_eq h3; subst heq3
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨hComp, specEnvOfProjHistory_lookup hnd he hci1,
         specEnvOfProjHistory_lookup hnd he hci2,
         specEnvOfProjHistory_lookup hnd he hci3, rfl⟩))))
    · cases hNat

theorem projEntry_factsWith_licensed {mode : LitMode} {hist : List ProjAdmittedEntry}
    (hnd : ((hist.flatMap ProjAdmittedEntry.constInfos).map Spec.ConstInfo.name).Nodup)
    (hstruct : ∀ e ∈ hist, ∀ r ∈ e.structInfos, r.DeclaredIn e.constInfos)
    {e : ProjAdmittedEntry} (he : e ∈ hist) {h : Preterm} (hh : h ∈ e.factsWith mode) :
    LicensedProjApartWith mode (specEnvOfProjHistory hist) (specEqsOfProjHistory hist) [h] := by
  intro h' hh'
  rw [List.mem_singleton.mp hh']
  exact .leaf (projEntry_factsWith_leaf_licensed hnd hstruct he hh)

/-- Check one world hypothesis `h` against the flat `allowed` leaf fact list: when
`mode.supportsWConj = true`, recursively checks both children of every `wconj` node so every
leaf is verified against strictly earlier admitted history; otherwise checks direct membership. -/
def checkProjDeclWorldHypWith (mode : LitMode) (allowed : List Preterm) : Preterm → Bool
  | .app (.app (.term tid) l) r =>
      if mode.supportsWConj && tid == wconjTermIdx then
        checkProjDeclWorldHypWith mode allowed l && checkProjDeclWorldHypWith mode allowed r
      else
        allowed.contains (.app (.app (.term tid) l) r)
  | h => allowed.contains h

/-- **Unified independent world-hypothesis license checker:**
returns `true` iff every hypothesis in `hs` (and every leaf inside any `wconj` tree when
`mode.supportsWConj = true`) belongs to the exact licensed fact set generated by strictly earlier
admitted entries in `hist` under `mode`. Refuses every forged `structInfo`, `structEtaInfo`,
`natInduct`, `isNat*`, `isStrLit`, and every `wconj` tree containing a forged leaf! -/
def checkProjDeclWorldFactsWith (mode : LitMode) (hist : List ProjAdmittedEntry)
    (hs : List Preterm) : Bool :=
  let allowed := hist.flatMap (ProjAdmittedEntry.factsWith mode) ++
    (if mode.allowsCompactNat && projHistoryHasNat hist then [natLitNatInductApart] else [])
  hs.all (checkProjDeclWorldHypWith mode allowed)

abbrev checkProjDeclWorldFacts := checkProjDeclWorldFactsWith (.unary natLitUnaryBound)

private theorem checkProjDeclWorldHypWith_licensed {mode : LitMode} {hist : List ProjAdmittedEntry}
    (hnd : ((hist.flatMap ProjAdmittedEntry.constInfos).map Spec.ConstInfo.name).Nodup)
    (hstruct : ∀ e ∈ hist, ∀ r ∈ e.structInfos, r.DeclaredIn e.constInfos)
    (h : Preterm)
    (hok : checkProjDeclWorldHypWith mode
      (hist.flatMap (ProjAdmittedEntry.factsWith mode) ++
        (if mode.allowsCompactNat && projHistoryHasNat hist then [natLitNatInductApart] else []))
      h = true) :
    LicensedWorldHypWith mode (specEnvOfProjHistory hist) (specEqsOfProjHistory hist) h := by
  have hLeaf : ∀ t,
      t ∈ hist.flatMap (ProjAdmittedEntry.factsWith mode) ++
        (if mode.allowsCompactNat && projHistoryHasNat hist then [natLitNatInductApart] else []) →
      LicensedWorldHypWith mode (specEnvOfProjHistory hist) (specEqsOfProjHistory hist) t := by
    intro t ht
    rcases List.mem_append.mp ht with hEnt | hNat
    · obtain ⟨e, he, hhe⟩ := List.mem_flatMap.mp hEnt
      exact .leaf (projEntry_factsWith_leaf_licensed hnd hstruct he hhe)
    · split at hNat
      · rename_i hCond
        have heq := List.mem_singleton.mp hNat; subst heq
        simp only [Bool.and_eq_true] at hCond
        obtain ⟨h1, h2, h3⟩ := projHistoryHasNat_lookup hnd hCond.2
        exact .leaf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hCond.1, h1, h2, h3, rfl⟩)))))
      · cases hNat
  match h with
  | .app (.app (.term tid) l) r =>
      unfold checkProjDeclWorldHypWith at hok
      split at hok
      · rename_i hCond
        simp only [Bool.and_eq_true, beq_iff_eq] at hCond
        obtain ⟨hW, rfl⟩ := hCond
        obtain ⟨hokL, hokR⟩ := Bool.and_eq_true_iff.mp hok
        exact .conj hW
          (checkProjDeclWorldHypWith_licensed hnd hstruct l hokL)
          (checkProjDeclWorldHypWith_licensed hnd hstruct r hokR)
      · exact hLeaf _ (List.contains_iff_mem.mp hok)
  | .var i => exact hLeaf _ (List.contains_iff_mem.mp hok)
  | .term i => exact hLeaf _ (List.contains_iff_mem.mp hok)
  | .app (.var i) r => exact hLeaf _ (List.contains_iff_mem.mp hok)
  | .app (.term i) r => exact hLeaf _ (List.contains_iff_mem.mp hok)
  | .app (.app (.var i) l) r => exact hLeaf _ (List.contains_iff_mem.mp hok)
  | .app (.app (.app f a) l) r => exact hLeaf _ (List.contains_iff_mem.mp hok)

/-- **Soundness of `checkProjDeclWorldFactsWith`:** every passing hypothesis list satisfies
`LicensedProjApartWith mode (specEnvOfProjHistory hist) (specEqsOfProjHistory hist) hs`. -/
theorem checkProjDeclWorldFactsWith_licensed {mode : LitMode} {hist : List ProjAdmittedEntry}
    {hs : List Preterm}
    (hnd : ((hist.flatMap ProjAdmittedEntry.constInfos).map Spec.ConstInfo.name).Nodup)
    (hstruct : ∀ e ∈ hist, ∀ r ∈ e.structInfos, r.DeclaredIn e.constInfos)
    (hok : checkProjDeclWorldFactsWith mode hist hs = true) :
    LicensedProjApartWith mode (specEnvOfProjHistory hist) (specEqsOfProjHistory hist) hs := by
  intro h hh
  unfold checkProjDeclWorldFactsWith at hok
  exact checkProjDeclWorldHypWith_licensed hnd hstruct h ((List.all_eq_true.mp hok) h hh)

theorem checkProjDeclWorldFacts_licensed {hist : List ProjAdmittedEntry} {hs : List Preterm}
    (hnd : ((hist.flatMap ProjAdmittedEntry.constInfos).map Spec.ConstInfo.name).Nodup)
    (hstruct : ∀ e ∈ hist, ∀ r ∈ e.structInfos, r.DeclaredIn e.constInfos)
    (hok : checkProjDeclWorldFacts hist hs = true) :
    LicensedProjApart (specEnvOfProjHistory hist) (specEqsOfProjHistory hist) hs :=
  checkProjDeclWorldFactsWith_licensed (mode := .unary natLitUnaryBound) hnd hstruct hok

/-! ## Exact `SpecInductBlock` export comparison against `Spec.Block.blockInfos d false` -/

def exportSpecTypeMatches (blockLps : List Lean.Name) (t : SpecInductTypeClaim) :
    Spec.ConstInfo → Bool
  | .inductInfo nm uvars ty np ni nn all ctors isRec isRefl isUnsafe =>
    Spec.nameEqB t.name nm &&
      Spec.Check.namesEqB t.levelParams blockLps &&
      t.levelParams.length == uvars &&
      t.type.eqB ty &&
      t.numParams == np &&
      t.numIndices == ni &&
      t.numNested == nn &&
      Spec.Check.namesEqB t.all all &&
      Spec.Check.namesEqB t.ctors ctors &&
      t.isRec == isRec &&
      t.isReflexive == isRefl &&
      t.isUnsafe == false &&
      isUnsafe == false
  | _ => false

def exportSpecCtorMatches (blockLps : List Lean.Name) (c : SpecCtorClaim) :
    Spec.ConstInfo → Bool
  | .ctorInfo nm uvars ty induct cidx np nf isUnsafe =>
    Spec.nameEqB c.name nm &&
      Spec.Check.namesEqB c.levelParams blockLps &&
      c.levelParams.length == uvars &&
      c.type.eqB ty &&
      Spec.nameEqB c.induct induct &&
      c.cidx == cidx &&
      c.numParams == np &&
      c.numFields == nf &&
      c.isUnsafe == false &&
      isUnsafe == false
  | _ => false

def exportSpecRecRuleMatches (r : SpecRecRuleClaim) (s : Spec.RecRule) : Bool :=
  Spec.nameEqB r.ctor s.ctor && r.nfields == s.nfields && r.rhs.eqB s.rhs

def exportSpecRecRulesMatch : List SpecRecRuleClaim → List Spec.RecRule → Bool
  | [], [] => true
  | r :: rs, s :: ss => exportSpecRecRuleMatches r s && exportSpecRecRulesMatch rs ss
  | _, _ => false

def exportSpecRecMatches (blockLps : List Lean.Name) (largeElim : Bool) (r : SpecRecClaim) :
    Spec.ConstInfo → Bool
  | .recInfo nm uvars ty all np ni nmot nmin rules k isUnsafe =>
    let lpsOk :=
      !hasDuplicateNames r.levelParams &&
      r.levelParams.length == uvars &&
      (if largeElim then Spec.Check.namesEqB (r.levelParams.drop 1) blockLps
       else Spec.Check.namesEqB r.levelParams blockLps)
    Spec.nameEqB r.name nm &&
      lpsOk &&
      r.type.eqB ty &&
      Spec.Check.namesEqB r.all all &&
      r.numParams == np &&
      r.numIndices == ni &&
      r.numMotives == nmot &&
      r.numMinors == nmin &&
      exportSpecRecRulesMatch r.rules rules &&
      r.k == k &&
      r.isUnsafe == false &&
      isUnsafe == false
  | _ => false

/-- Every field of the exported type, constructor, and recursor records in export order. -/
def exportedSpecInductInfos (b : SpecInductBlock) : List Spec.ConstInfo :=
  (b.types.map fun t => Spec.ConstInfo.inductInfo t.name t.levelParams.length t.type
    t.numParams t.numIndices t.numNested t.all t.ctors t.isRec t.isReflexive t.isUnsafe) ++
  (b.ctors.map fun c => Spec.ConstInfo.ctorInfo c.name c.levelParams.length c.type
    c.induct c.cidx c.numParams c.numFields c.isUnsafe) ++
  (b.recs.map fun r => Spec.ConstInfo.recInfo r.name r.levelParams.length r.type
    r.all r.numParams r.numIndices r.numMotives r.numMinors
    (r.rules.map fun q => ⟨q.ctor, q.nfields, q.rhs⟩) r.k r.isUnsafe)

theorem exportedSpecInductInfos_names (b : SpecInductBlock) :
    (exportedSpecInductInfos b).map Spec.ConstInfo.name = b.allExportedNames := by
  simp [exportedSpecInductInfos, SpecInductBlock.allExportedNames, List.map_map,
    Function.comp_def, Spec.ConstInfo.name]

local instance : BEq Spec.ConstInfo := ⟨Spec.Check.ConstInfo.eqB⟩

local instance : LawfulBEq Spec.ConstInfo where
  eq_of_beq := Spec.Check.ConstInfo.eqB_iff.mp
  rfl := Spec.Check.ConstInfo.eqB_iff.mpr rfl

/-- Exact field-for-field comparison of an exported `"inductive"` block `b : SpecInductBlock`
against `Spec.Block.blockInfos d false` of `d : Spec.InductDecl`. Permits reordered record arrays
while enforcing exact multiplicity, exact ordered `all`/`ctors`/`rules`, exact universe parameters
(including `d.largeElim`), and exact `numNested`/`k`/`isRec`/`isReflexive` flags. -/
def exportMatchesSpecInduct (b : SpecInductBlock) (d : Spec.InductDecl) : Bool :=
  let lps := b.headType.levelParams
  !hasDuplicateNames lps &&
    lps.length == d.uvars &&
    b.types.all (fun t => (Spec.Block.typeInfos d false).any (exportSpecTypeMatches lps t)) &&
    b.ctors.all (fun c => (specCtorInfos d false).any (exportSpecCtorMatches lps c)) &&
    b.recs.all (fun r => (specRecInfos d false).any (exportSpecRecMatches lps d.largeElim r)) &&
    (exportedSpecInductInfos b).isPerm (Spec.Block.blockInfos d false)

theorem exportMatchesSpecInduct_perm {b : SpecInductBlock} {d : Spec.InductDecl}
    (h : exportMatchesSpecInduct b d = true) :
    (exportedSpecInductInfos b).Perm (Spec.Block.blockInfos d false) := by
  unfold exportMatchesSpecInduct at h
  simp only [Bool.and_eq_true] at h
  exact List.isPerm_iff.mp h.2

/-- Diagnostic message when `exportMatchesSpecInduct b d = false`. -/
def specExportMismatchReason (b : SpecInductBlock) (d : Spec.InductDecl) : String :=
  let lps := b.headType.levelParams
  let tInfos := Spec.Block.typeInfos d false
  let cInfos := specCtorInfos d false
  let rInfos := specRecInfos d false
  if hasDuplicateNames lps then
    s!"duplicate universe parameters in block '{b.primaryName}'"
  else if lps.length != d.uvars then
    s!"block '{b.primaryName}' universe count mismatch (export={lps.length}, expected={d.uvars})"
  else if b.types.length != tInfos.length then
    s!"block '{b.primaryName}' type former count mismatch (export={b.types.length}, expected={tInfos.length})"
  else if b.ctors.length != cInfos.length then
    s!"block '{b.primaryName}' constructor count mismatch (export={b.ctors.length}, expected={cInfos.length})"
  else if b.recs.length != rInfos.length then
    s!"block '{b.primaryName}' recursor count mismatch (export={b.recs.length}, expected={rInfos.length})"
  else if let some t := b.types.find? (fun t => !(tInfos.any (exportSpecTypeMatches lps t))) then
    s!"exported inductive type '{t.name}' disagrees with recomputed Block.typeInfos (expected numNested={d.ntypes - d.norig})"
  else if let some c := b.ctors.find? (fun c => !(cInfos.any (exportSpecCtorMatches lps c))) then
    s!"exported constructor '{c.name}' disagrees with recomputed Block.ctorInfos"
  else if let some r := b.recs.find? (fun r => !(rInfos.any (exportSpecRecMatches lps d.largeElim r))) then
    s!"exported recursor '{r.name}' disagrees with recomputed Block.recInfos (largeElim={d.largeElim})"
  else
    s!"exported inductive block '{b.primaryName}' record multiset disagrees with recomputed Block.blockInfos"

def specExprToV? : Spec.Expr → Option VExpr
  | .bvar i => some (.bvar i)
  | .sort l => some (.sort l)
  | .const c ls => some (.const c ls)
  | .app f a => return .app (← specExprToV? f) (← specExprToV? a)
  | .lam A b => return .lam (← specExprToV? A) (← specExprToV? b)
  | .forallE A b => return .forallE (← specExprToV? A) (← specExprToV? b)
  | .letE _ _ _ | .lit _ | .proj _ _ _ => none

def specInductSourceToArena? (s : SpecInductSource) : Option ArenaInductSource := do
  let types ← s.types.mapM fun (n, e) => return (n, ← specExprToV? e)
  let ctors ← s.ctors.mapM fun (c, i, e) => return (c, i, ← specExprToV? e)
  return { levelParams := s.levelParams, numParams := s.numParams, isUnsafe := s.isUnsafe,
           types, ctors }

/-! ## Inductive admission pass over `ArenaProjDeclM mode` -/

def admitProjInductBlocksAux {mode : LitMode} (fuel : Nat)
    (rcis : List Spec.ConstInfo) (eqL : List Spec.Equation) (quotInit : Bool)
    (blocks : List (Lean.Name × VInductDecl)) :
    List (ArenaProjDeclM mode) → Except InductAdmitError (List (Lean.Name × VInductDecl))
  | [] => .ok blocks
  | .thm t :: rest =>
      let ci : Spec.ConstInfo := .opaqueInfo t.name t.levelParams.length t.type t.value false
      admitProjInductBlocksAux fuel (ci :: rcis) eqL quotInit blocks rest
  | .defn d :: rest =>
      let ci : Spec.ConstInfo :=
        if d.isOpaque then
          .opaqueInfo d.name d.levelParams.length d.type d.value false
        else
          .defnInfo d.name d.levelParams.length d.type d.value .safe
      admitProjInductBlocksAux fuel (ci :: rcis) eqL quotInit blocks rest
  | .axm a :: rest =>
      let ci : Spec.ConstInfo := .axiomInfo a.name a.levelParams.length a.type false
      admitProjInductBlocksAux fuel (ci :: rcis) eqL quotInit blocks rest
  | .induct b :: rest =>
      if blocks.any (fun p => p.1 == b.primaryName) then
        .error (.rejected s!"duplicate inductive block '{b.primaryName}'")
      else
        match specInductSourceToArena? b.source with
        | none => .error (.declined s!"inductive block '{b.primaryName}' requires Spec-level admission (contains proj/lit/let)")
        | some srcV =>
          match elaborateInductBlock5a (Spec.Check.envOf rcis quotInit) eqL fuel srcV with
          | .declined reason => .error (.declined reason)
          | .ok v =>
              if !Spec.Block.parametersB (.ofV v) then
                .error (.rejected s!"the type of '{b.primaryName}' is not written with its parameters")
              else match Spec.Check.verdict true .strictNeverZero arenaAxiomPolicy
                  (Spec.Check.envOf rcis quotInit) eqL [] fuel (.inductDecl false (.ofV v)) with
              | .out => .error (.declined s!"inductive admission fuel exhausted on '{b.primaryName}'")
              | .no =>
                  .error (.declined s!"inductive admission checker refused '{b.primaryName}' (incomplete checker verdict = DECLINE)")
              | .ok () =>
                  if !exportMatchesSpecInduct b (.ofV v) then
                    .error (.rejected (specExportMismatchReason b (.ofV v)))
                  else
                    let rcis' := (Spec.Block.blockInfos (.ofV v) false).reverse ++ rcis
                    let eqL' := eqL ++ Spec.Block.blockEqns (.ofV v) false
                    admitProjInductBlocksAux fuel rcis' eqL' quotInit (blocks ++ [(b.primaryName, v)]) rest
  | .quot q :: rest =>
      let E := Spec.Check.envOf rcis quotInit
      if !exportMatchesQuot q then
        .error (.rejected "exported quotient declaration disagrees with canonical Spec.quotInfos")
      else if quotInit then
        .error (.rejected "duplicate quotient declaration")
      else if Spec.quotInfos.any fun ci => (E.lookup ci.name).isSome then
        .error (.rejected "quotient constant name already declared")
      else if (E.lookup Spec.eqName).isNone then
        .error (.declined "Eq not admitted yet before quotient declaration")
      else if !Spec.Check.eqInstalledB E then
        .error (.rejected "Eq is not the standard inductive type required by quotient declaration")
      else
        match Spec.Check.verdict true .strictNeverZero arenaAxiomPolicy E eqL [] fuel .quotDecl with
        | .out => .error (.declined "quotient admission fuel exhausted")
        | .no => .error (.declined "quotient admission checker refused declaration")
        | .ok () =>
            let rcis' := Spec.quotInfos.reverse ++ rcis
            let eqL' := eqL ++ [Spec.quotEqn]
            admitProjInductBlocksAux fuel rcis' eqL' true blocks rest

def admitProjInductBlocks {mode : LitMode} (decls : List (ArenaProjDeclM mode))
    (fuel : Nat := 256) : Except InductAdmitError (List (Lean.Name × VInductDecl)) :=
  admitProjInductBlocksAux fuel [] [] false [] decls

/-! ## Unified independent public statement builder (`proj.mm0`, `natlit.mm0`, `strlit.mm0`) -/

def collectCitedProjRevWith (mode : LitMode) (needed : List Lean.Name) :
    List ProjAdmittedEntry → List ProjAdmittedEntry
  | [] => []
  | e :: rest =>
      if e.constInfos.any (fun ci => needed.contains ci.name) then
        e :: collectCitedProjRevWith mode (e.depRefsWith mode ++ needed) rest
      else
        collectCitedProjRevWith mode needed rest

abbrev collectCitedProjRev := collectCitedProjRevWith (.unary natLitUnaryBound)

theorem collectCitedProjRevWith_subset (mode : LitMode) (needed : List Lean.Name) :
    ∀ {xs : List ProjAdmittedEntry} {e : ProjAdmittedEntry},
      e ∈ collectCitedProjRevWith mode needed xs → e ∈ xs
  | [], _, he => by cases he
  | a :: rest, e, he => by
      simp only [collectCitedProjRevWith] at he
      split at he
      · rcases List.mem_cons.mp he with rfl | hrest
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (collectCitedProjRevWith_subset mode _ hrest)
      · exact List.mem_cons_of_mem _ (collectCitedProjRevWith_subset mode _ he)

def citedProjTypeAdmittedWith {mode : LitMode} (admitted : List ProjAdmittedEntry)
    (d : ArenaProjDeclM mode) : List ProjAdmittedEntry :=
  (collectCitedProjRevWith mode (specConstRefsWith mode d.type) admitted.reverse).reverse

abbrev citedProjTypeAdmitted (admitted : List ProjAdmittedEntry) (d : ArenaProjDecl) :=
  citedProjTypeAdmittedWith admitted d

def citedProjAdmittedWith {mode : LitMode} (admitted : List ProjAdmittedEntry)
    (d : ArenaProjDeclM mode) : List ProjAdmittedEntry :=
  (collectCitedProjRevWith mode (projDeclConstRefsWith d) admitted.reverse).reverse

abbrev citedProjAdmitted (admitted : List ProjAdmittedEntry) (d : ArenaProjDecl) :=
  citedProjAdmittedWith admitted d

def projLetObConstRefsWith {mode : LitMode} (ob : ProjLetObligationM mode) : List Lean.Name :=
  ob.ctx.flatMap (specConstRefsWith mode) ++ specConstRefsWith mode ob.val ++ specConstRefsWith mode ob.type

abbrev projLetObConstRefs (ob : ProjLetObligation) := projLetObConstRefsWith ob

def citedProjLetAdmittedWith {mode : LitMode} (admitted : List ProjAdmittedEntry)
    (ob : ProjLetObligationM mode) : List ProjAdmittedEntry :=
  (collectCitedProjRevWith mode (projLetObConstRefsWith ob) admitted.reverse).reverse

abbrev citedProjLetAdmitted (admitted : List ProjAdmittedEntry) (ob : ProjLetObligation) :=
  citedProjLetAdmittedWith admitted ob

def projLetFactsBound (cited : List ProjAdmittedEntry) : Nat :=
  cited.foldl (fun acc e => max acc e.binderBound) 0

def projLetClaimConclusionWith {mode : LitMode} (U H : Nat) (ob : ProjLetObligationM mode) :
    Option Preterm :=
  projJudgmentApartInScopeWith mode U H ob.ctx ob.val ob.val ob.type

abbrev projLetClaimConclusion (U H : Nat) (ob : ProjLetObligation) :=
  projLetClaimConclusionWith U H ob

def projLetClaimBound {mode : LitMode} (H : Nat) (ob : ProjLetObligationM mode) : Nat :=
  projScopeJudgmentBound H ob.ctx ob.val ob.val ob.type

structure ProjLetClaimM (mode : LitMode) where
  label : String
  obligation : ProjLetObligationM mode
  cited : List ProjAdmittedEntry
  facts : List Preterm
  factsBound : Nat
  conclusion : Preterm
  bound : Nat

abbrev ProjLetClaim := ProjLetClaimM (.unary natLitUnaryBound)

def mkProjLetClaimWith {mode : LitMode} (admitted : List ProjAdmittedEntry) (U : Nat)
    (declLabel : String) (idx : Nat) (ob : ProjLetObligationM mode) :
    Except StatementError (ProjLetClaimM mode) := do
  let cited := citedProjLetAdmittedWith admitted ob
  let factsBound := projLetFactsBound cited
  let some concl := projLetClaimConclusionWith U factsBound ob
    | throw (.declined s!"unsupported expression constructor in let obligation '{declLabel}__let{idx}'")
  let facts ← packWorldFacts mode (cited.flatMap (ProjAdmittedEntry.factsWith mode))
  pure {
    label := declLabel ++ "__let" ++ NameLabel.encodeNatDecStr idx
    obligation := ob
    cited := cited
    facts := facts
    factsBound := factsBound
    conclusion := concl
    bound := projLetClaimBound factsBound ob
  }

abbrev mkProjLetClaim := mkProjLetClaimWith (mode := .unary natLitUnaryBound)

def matchProjAxiomFormationWith? {mode : LitMode} (a : ArenaProjAxiomM mode) :
    Preterm → Option VLevel
  | .app (.app (.app (.app (.app (.app (.term sEq) w) uTerm) emp) lhs) rhs)
      (.app (.term sUniv) lvlTerm) =>
      match projExprApartWith mode a.type with
      | some tA =>
          if sEq == Symbol.eq.ctorIdx && sUniv == Symbol.univ.ctorIdx &&
             w == world && uTerm == num a.levelParams.length && emp == op .empty [] &&
             lhs == tA && rhs == tA then
            decodeLevel? a.levelParams.length lvlTerm
          else none
      | none => none
  | _ => none

abbrev matchProjAxiomFormation? (a : ArenaProjAxiom) := matchProjAxiomFormationWith? a

def projAxiomFormationWith? {mode : LitMode} (a : ArenaProjAxiomM mode) (ℓ : VLevel) :
    Option Preterm :=
  projJudgmentApartWith mode a.levelParams.length a.type a.type (.sort ℓ)

abbrev projAxiomFormation? (a : ArenaProjAxiom) := projAxiomFormationWith? a

inductive ProjDeclClaimM (mode : LitMode) where
  | value (conclusion : Preterm)
  | axiomSort (ax : ArenaProjAxiomM mode)
  | inductBlock (b : SpecInductBlock) (d : Spec.InductDecl)
  | quotBlock (q : ArenaQuot)

abbrev ProjDeclClaim := ProjDeclClaimM (.unary natLitUnaryBound)

structure ProjFormationClaim where
  label : String
  cited : List ProjAdmittedEntry
  facts : List Preterm
  conclusion : Preterm
  bound : Nat

structure PublicProjDeclStatementM (mode : LitMode) where
  label : String
  decl : ArenaProjDeclM mode
  cited : List ProjAdmittedEntry
  facts : List Preterm
  claim : ProjDeclClaimM mode
  bound : Nat
  formation? : Option ProjFormationClaim
  letClaims : List (ProjLetClaimM mode) := []

abbrev PublicProjDeclStatement := PublicProjDeclStatementM (.unary natLitUnaryBound)

namespace PublicProjDeclStatementM

def allLabels {mode : LitMode} (s : PublicProjDeclStatementM mode) : List String :=
  match s.claim with
  | .inductBlock _ _ | .quotBlock _ => []
  | _ =>
      s.letClaims.map (·.label) ++
      (match s.formation? with | some fc => [fc.label] | none => []) ++ [s.label]

def renderMM0 {mode : LitMode} (s : PublicProjDeclStatementM mode)
    (axLevels : Lean.Name → Option VLevel) : Except String String := do
  match s.claim with
  | .inductBlock _ _ | .quotBlock _ => return ""
  | .value concl =>
      let letBlks ← s.letClaims.mapM fun lc =>
        renderProjTheoremBlockWith mode lc.label lc.bound lc.facts lc.conclusion
      let formBlks ← match s.formation? with
        | some fc => do
            pure [← renderProjTheoremBlockWith mode fc.label fc.bound fc.facts fc.conclusion]
        | none => pure []
      let mainBlk ← renderProjTheoremBlockWith mode s.label s.bound s.facts concl
      return String.intercalate "\n" (letBlks ++ formBlks ++ [mainBlk])
  | .axiomSort a =>
      let letBlks ← s.letClaims.mapM fun lc =>
        renderProjTheoremBlockWith mode lc.label lc.bound lc.facts lc.conclusion
      let some ℓ := axLevels a.name
        | throw s!"missing producer-chosen universe level for axiom '{a.name}'"
      let some concl := projAxiomFormationWith? a ℓ
        | throw s!"failed to encode axiom '{a.name}' conclusion"
      let axBlk ← renderProjTheoremBlockWith mode s.label s.bound s.facts concl
      return String.intercalate "\n" (letBlks ++ [axBlk])

end PublicProjDeclStatementM

def mkPublicProjDeclStatementWith (mode : LitMode) (vOf : BlockMap)
    (admitted : List ProjAdmittedEntry) (d : ArenaProjDeclM mode) :
    Except StatementError (PublicProjDeclStatementM mode) :=
  match d with
  | .induct b =>
      match vOf b.primaryName with
      | none => .error (.declined s!"unadmitted inductive block '{b.primaryName}'")
      | some v =>
          if !exportMatchesSpecInduct b (.ofV v) then
            .error (.rejected (specExportMismatchReason b (.ofV v)))
          else
            .ok {
              label := ""
              decl := .induct b
              cited := []
              facts := []
              claim := .inductBlock b (.ofV v)
              bound := 0
              formation? := none
              letClaims := []
            }
  | .quot q =>
      if !exportMatchesQuot q then
        .error (.rejected "exported quotient declaration disagrees with canonical Spec.quotInfos")
      else
        .ok {
          label := ""
          decl := .quot q
          cited := []
          facts := []
          claim := .quotBlock q
          bound := 0
          formation? := none
          letClaims := []
        }
  | .thm t => do
      let lbl ← projMM0LabelWith mode t.name
      let some concl := projJudgmentApartWith mode t.levelParams.length t.value t.value t.type
        | throw (.declined s!"unsupported expression constructor in theorem '{t.name}'")
      let some formConcl := projJudgmentApartWith mode t.levelParams.length t.type t.type (.sort .zero)
        | throw (.declined s!"unsupported expression constructor in theorem '{t.name}'")
      let letClaims ← (ArenaProjDeclM.thm t).letObligations.zipIdx.mapM fun (ob, i) =>
        mkProjLetClaimWith admitted t.levelParams.length lbl i ob
      let cited := citedProjAdmittedWith admitted (.thm t)
      let facts ← packWorldFacts mode (cited.flatMap (ProjAdmittedEntry.factsWith mode))
      let bound := cited.foldl (fun acc e => max acc e.binderBound) (projDeclBinderBase (.thm t))
      let fCited := citedProjTypeAdmittedWith admitted (.thm t)
      let fFacts ← packWorldFacts mode (fCited.flatMap (ProjAdmittedEntry.factsWith mode))
      let fBound := fCited.foldl (fun acc e => max acc e.binderBound) (specBinderCount t.type)
      pure {
        label := lbl
        decl := .thm t
        cited := cited
        facts := facts
        claim := .value concl
        bound := bound
        formation? := some ⟨lbl ++ "__prop", fCited, fFacts, formConcl, fBound⟩
        letClaims := letClaims
      }
  | .defn dfn => do
      let lbl ← projMM0LabelWith mode dfn.name
      let some concl := projJudgmentApartWith mode dfn.levelParams.length dfn.value dfn.value dfn.type
        | throw (.declined s!"unsupported expression constructor in definition '{dfn.name}'")
      let letClaims ← (ArenaProjDeclM.defn dfn).letObligations.zipIdx.mapM fun (ob, i) =>
        mkProjLetClaimWith admitted dfn.levelParams.length lbl i ob
      let cited := citedProjAdmittedWith admitted (.defn dfn)
      let facts ← packWorldFacts mode (cited.flatMap (ProjAdmittedEntry.factsWith mode))
      let bound := cited.foldl (fun acc e => max acc e.binderBound) (projDeclBinderBase (.defn dfn))
      pure {
        label := lbl
        decl := .defn dfn
        cited := cited
        facts := facts
        claim := .value concl
        bound := bound
        formation? := none
        letClaims := letClaims
      }
  | .axm a => do
      let lbl ← projMM0LabelWith mode a.name
      let letClaims ← (ArenaProjDeclM.axm a).letObligations.zipIdx.mapM fun (ob, i) =>
        mkProjLetClaimWith admitted a.levelParams.length lbl i ob
      let cited := citedProjAdmittedWith admitted (.axm a)
      let facts ← packWorldFacts mode (cited.flatMap (ProjAdmittedEntry.factsWith mode))
      let bound := cited.foldl (fun acc e => max acc e.binderBound) (projDeclBinderBase (.axm a))
      pure {
        label := lbl
        decl := .axm a
        cited := cited
        facts := facts
        claim := .axiomSort a
        bound := bound
        formation? := none
        letClaims := letClaims
      }

abbrev mkPublicProjDeclStatement := mkPublicProjDeclStatementWith (.unary natLitUnaryBound)

/-- Closedness and universe-parameter well-formedness check for a `Spec.Expr`. -/
def specScopedAt (u : Nat) (e : Spec.Expr) : Bool :=
  specClosedN 0 e && specLevelWF u e

/-- Closedness and universe-parameter well-formedness check for all constants and equations
installed by a `ProjAdmittedEntry`. -/
def projEntryScoped (e : ProjAdmittedEntry) : Bool :=
  e.constInfos.all (fun ci =>
    specScopedAt ci.uvars ci.type &&
    match ci.deltaValue? with
    | none => true
    | some v => specScopedAt ci.uvars v) &&
  e.equations.all (fun df =>
    specScopedAt df.uvars df.lhs &&
    specScopedAt df.uvars df.rhs &&
    specScopedAt df.uvars df.type)

def buildProjDeclStatementsAuxWith (mode : LitMode) (vOf : BlockMap)
    (admitted : List ProjAdmittedEntry) (seen : List String) :
    List (ArenaProjDeclM mode) → Except StatementError (List (PublicProjDeclStatementM mode))
  | [] => .ok []
  | d :: ds =>
      if d.usesAsWrittenNatLit && !projHistoryHasNat admitted then
        .error (.declined s!"Nat literal in '{d.name}' requires earlier admitted Nat inductive block")
      else
        match mkPublicProjDeclStatementWith mode vOf admitted d with
        | .error e => .error e
        | .ok stmt =>
            match ProjAdmittedEntry.ofDeclWithBlocks vOf d with
            | none => .error (.declined s!"unadmitted declaration '{d.name}'")
            | some entry =>
                let priorNames := admitted.flatMap ProjAdmittedEntry.names
                if hasDuplicateNames entry.names then
                  .error (.rejected s!"duplicate constant name inside declaration '{d.name}'")
                else if entry.names.any (priorNames.contains ·) then
                  .error (.rejected s!"duplicate constant name in declaration '{d.name}'")
                else if !projEntryScoped entry then
                  .error (.rejected s!"out-of-scope term in declaration '{d.name}'")
                else if stmt.allLabels.any (seen.contains ·) then
                  .error (.declined s!"MM0 theorem label collision '{stmt.label}'")
                else
                  match buildProjDeclStatementsAuxWith mode vOf (admitted ++ [entry]) (stmt.allLabels ++ seen) ds with
                  | .error e => .error e
                  | .ok rest => .ok (stmt :: rest)

abbrev buildProjDeclStatementsAux := buildProjDeclStatementsAuxWith (.unary natLitUnaryBound)

def buildProjDeclStatementsWith (mode : LitMode) (vOf : BlockMap)
    (decls : List (ArenaProjDeclM mode)) :
    Except StatementError (List (PublicProjDeclStatementM mode)) :=
  buildProjDeclStatementsAuxWith mode vOf [] [] decls

abbrev buildProjDeclStatementsWithBlocks (vOf : BlockMap) (decls : List ArenaProjDecl) :
    Except StatementError (List PublicProjDeclStatement) :=
  buildProjDeclStatementsWith (.unary natLitUnaryBound) vOf decls

def renderProjDeclSpecFileWith (mode : LitMode) (importLine : String)
    (stmts : List (PublicProjDeclStatementM mode))
    (axLevels : Lean.Name → Option VLevel) : Except String String := do
  let blocks ← stmts.filterMapM fun s => do
    match s.claim with
    | .inductBlock _ _ | .quotBlock _ => return none
    | _ => return some (← s.renderMM0 axLevels)
  let tag := match mode with
    | .unary _ => "proj.mm0"
    | .compactNat _ => "natlit.mm0"
    | .compact _ _ => "strlit.mm0"
  let header := s!"-- Public statements generated independently from NDJSON export ({tag}).\n" ++
    importLine ++ "\n\n"
  return header ++ String.intercalate "\n" blocks

abbrev renderProjDeclSpecFile := renderProjDeclSpecFileWith (.unary natLitUnaryBound)

/-! ## Extracting `Nodup`, `structSound`, and `SpecEnvWF` directly from `buildProjDeclStatementsWith` -/

theorem nodup_of_hasDuplicateNames_false : ∀ {xs : List Lean.Name},
    hasDuplicateNames xs = false → xs.Nodup
  | [], _ => .nil
  | x :: rest, h => by
      simp only [hasDuplicateNames, Bool.or_eq_false_iff] at h
      have hnot : x ∉ rest := fun hmem => by
        have hc : rest.contains x = true := List.contains_iff_mem.mpr hmem
        rw [h.1] at hc; cases hc
      exact List.nodup_cons.mpr ⟨hnot, nodup_of_hasDuplicateNames_false h.2⟩

private theorem projEntryScoped_spec {e : ProjAdmittedEntry} (h : projEntryScoped e = true) :
    (∀ ci ∈ e.constInfos,
      ci.type.ClosedN 0 ∧ ci.type.LevelWF ci.uvars ∧
      (∀ v, ci.deltaValue? = some v → v.ClosedN 0 ∧ v.LevelWF ci.uvars)) ∧
    (∀ df ∈ e.equations,
      df.lhs.ClosedN 0 ∧ df.rhs.ClosedN 0 ∧ df.type.ClosedN 0 ∧
      df.lhs.LevelWF df.uvars ∧ df.rhs.LevelWF df.uvars ∧ df.type.LevelWF df.uvars) := by
  unfold projEntryScoped at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  constructor
  · intro ci hci
    have h1 := h.1 ci hci
    simp only [Bool.and_eq_true, specScopedAt] at h1
    refine ⟨(specClosedN_iff 0 ci.type).mp h1.1.1, (specLevelWF_iff ci.uvars ci.type).mp h1.1.2, ?_⟩
    intro v hv
    have h2 := h1.2
    rw [hv] at h2
    simp only [Bool.and_eq_true] at h2
    exact ⟨(specClosedN_iff 0 v).mp h2.1, (specLevelWF_iff ci.uvars v).mp h2.2⟩
  · intro df hdf
    have h2 := h.2 df hdf
    simp only [Bool.and_eq_true, specScopedAt] at h2
    exact ⟨(specClosedN_iff 0 df.lhs).mp h2.1.1.1,
           (specClosedN_iff 0 df.rhs).mp h2.1.2.1,
           (specClosedN_iff 0 df.type).mp h2.2.1,
           (specLevelWF_iff df.uvars df.lhs).mp h2.1.1.2,
           (specLevelWF_iff df.uvars df.rhs).mp h2.1.2.2,
           (specLevelWF_iff df.uvars df.type).mp h2.2.2⟩

/-- Invariant carried along `buildProjDeclStatementsAuxWith` so every admitted prefix `hist`
automatically yields `Nodup`, `structSound`, and `SpecEnvWF` (hence `Spec.EnvClosed`). -/
structure ProjHistoryInv (hist : List ProjAdmittedEntry) : Prop where
  nodup : ((hist.flatMap ProjAdmittedEntry.constInfos).map Spec.ConstInfo.name).Nodup
  structSound : ∀ e ∈ hist, ∀ r ∈ e.structInfos, r.DeclaredIn e.constInfos
  entriesScoped : ∀ e ∈ hist, projEntryScoped e = true

theorem ProjHistoryInv.toSpecEnvWF {hist : List ProjAdmittedEntry} (hinv : ProjHistoryInv hist) :
    SpecEnvWF (specEnvOfProjHistory hist) (specEqsOfProjHistory hist) where
  constants c ci hlk := by
    unfold specEnvOfProjHistory at hlk
    have hmem : ci ∈ hist.flatMap ProjAdmittedEntry.constInfos := List.mem_of_find?_eq_some hlk
    obtain ⟨e, he, hci⟩ := List.mem_flatMap.mp hmem
    exact (projEntryScoped_spec (hinv.entriesScoped e he)).1 ci hci
  equations df hdf := by
    obtain ⟨e, he, hEq⟩ := List.mem_flatMap.mp hdf
    exact (projEntryScoped_spec (hinv.entriesScoped e he)).2 df hEq

theorem flatMap_names_eq (hist : List ProjAdmittedEntry) :
    hist.flatMap ProjAdmittedEntry.names =
      (hist.flatMap ProjAdmittedEntry.constInfos).map Spec.ConstInfo.name := by
  induction hist with
  | nil => rfl
  | cons e rest ih =>
      simp only [List.flatMap_cons, List.map_append, ProjAdmittedEntry.names, ih]

private theorem projHistoryInv_step {mode : LitMode} {vOf : BlockMap}
    {hist : List ProjAdmittedEntry} {d : ArenaProjDeclM mode} {e : ProjAdmittedEntry}
    (hinv : ProjHistoryInv hist)
    (he : ProjAdmittedEntry.ofDeclWithBlocks vOf d = some e)
    (hdup : hasDuplicateNames e.names = false)
    (hfresh : e.names.any ((hist.flatMap ProjAdmittedEntry.names).contains ·) = false)
    (hscoped : projEntryScoped e = true) :
    ProjHistoryInv (hist ++ [e]) where
  nodup := by
    rw [List.flatMap_append, List.map_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine List.nodup_append.mpr ⟨hinv.nodup, nodup_of_hasDuplicateNames_false hdup, ?_⟩
    intro x hx y hy hxy
    subst hxy
    rw [← flatMap_names_eq] at hx
    have htrue : e.names.any ((hist.flatMap ProjAdmittedEntry.names).contains ·) = true :=
      List.any_eq_true.mpr ⟨x, hy, List.contains_iff_mem.mpr hx⟩
    rw [hfresh] at htrue; cases htrue
  structSound e' he' := by
    rcases List.mem_append.mp he' with h1 | h2
    · exact hinv.structSound e' h1
    · rw [List.mem_singleton.mp h2]
      exact projEntry_ofDeclWithBlocks_structInfos he
  entriesScoped e' he' := by
    rcases List.mem_append.mp he' with h1 | h2
    · exact hinv.entriesScoped e' h1
    · rw [List.mem_singleton.mp h2]; exact hscoped

/-- **Unified prefix extraction theorem:** from `buildProjDeclStatementsAuxWith mode vOf hist0 seen (earlier ++ d :: later) = .ok ss`,
recover the exact admitted prefix history `hist` immediately preceding `d`, its `ProjHistoryInv hist`
(yielding `Nodup`, `structSound`, and `SpecEnvWF` with NO external premises), and `stmt ∈ ss`. -/
theorem buildProjDeclStatementsAuxWith_split {mode : LitMode} {vOf : BlockMap} :
    ∀ {earlier : List (ArenaProjDeclM mode)} {d : ArenaProjDeclM mode} {later : List (ArenaProjDeclM mode)}
      {hist0 : List ProjAdmittedEntry} {seen : List String} {ss : List (PublicProjDeclStatementM mode)},
      ProjHistoryInv hist0 →
      buildProjDeclStatementsAuxWith mode vOf hist0 seen (earlier ++ d :: later) = .ok ss →
      ∃ (hist : List ProjAdmittedEntry) (stmt : PublicProjDeclStatementM mode),
        hist = hist0 ++ earlier.filterMap (ProjAdmittedEntry.ofDeclWithBlocks vOf) ∧
        ProjHistoryInv hist ∧
        mkPublicProjDeclStatementWith mode vOf hist d = .ok stmt ∧
        stmt ∈ ss ∧
        (d.usesAsWrittenNatLit = true → projHistoryHasNat hist = true)
  | [], d, later, hist0, seen, ss, hinv, hbuild => by
      simp only [List.nil_append, buildProjDeclStatementsAuxWith] at hbuild
      split at hbuild
      · cases hbuild
      · rename_i hnatNot
        cases hmk : mkPublicProjDeclStatementWith mode vOf hist0 d with
        | error _ => simp [hmk] at hbuild
        | ok stmt =>
            simp only [hmk] at hbuild
            cases hent : ProjAdmittedEntry.ofDeclWithBlocks vOf d with
            | none => simp [hent] at hbuild
            | some entry =>
                simp only [hent] at hbuild
                split at hbuild
                · cases hbuild
                · split at hbuild
                  · cases hbuild
                  · split at hbuild
                    · cases hbuild
                    · split at hbuild
                      · cases hbuild
                      · cases hrest : buildProjDeclStatementsAuxWith mode vOf (hist0 ++ [entry]) (stmt.allLabels ++ seen) later with
                        | error _ => simp [hrest] at hbuild
                        | ok rest =>
                            simp only [hrest, Except.ok.injEq] at hbuild
                            subst hbuild
                            refine ⟨hist0, stmt, by simp, hinv, hmk, List.mem_cons_self, ?_⟩
                            intro huses
                            cases hhas : projHistoryHasNat hist0 with
                            | true => rfl
                            | false => exfalso; apply hnatNot; simp [huses, hhas]
  | a :: earlier, d, later, hist0, seen, ss, hinv, hbuild => by
      simp only [List.cons_append, buildProjDeclStatementsAuxWith] at hbuild
      split at hbuild
      · cases hbuild
      · cases hmk : mkPublicProjDeclStatementWith mode vOf hist0 a with
        | error _ => simp [hmk] at hbuild
        | ok stmtA =>
            simp only [hmk] at hbuild
            cases hent : ProjAdmittedEntry.ofDeclWithBlocks vOf a with
            | none => simp [hent] at hbuild
            | some entry =>
                simp only [hent] at hbuild
                split at hbuild
                · cases hbuild
                · rename_i hdup
                  split at hbuild
                  · cases hbuild
                  · rename_i hfresh
                    split at hbuild
                    · cases hbuild
                    · rename_i hsc
                      split at hbuild
                      · cases hbuild
                      · cases hrest : buildProjDeclStatementsAuxWith mode vOf (hist0 ++ [entry]) (stmtA.allLabels ++ seen) (earlier ++ d :: later) with
                        | error _ => simp [hrest] at hbuild
                        | ok rest =>
                            simp only [hrest, Except.ok.injEq] at hbuild
                            subst hbuild
                            have hdupF : hasDuplicateNames entry.names = false := Bool.eq_false_iff.mpr hdup
                            have hfreshF : entry.names.any ((hist0.flatMap ProjAdmittedEntry.names).contains ·) = false :=
                              Bool.eq_false_iff.mpr hfresh
                            have hscT : projEntryScoped entry = true := by
                              cases hb : projEntryScoped entry
                              · exfalso; apply hsc; simp [hb]
                              · rfl
                            have hinv' := projHistoryInv_step hinv hent hdupF hfreshF hscT
                            obtain ⟨hist, stmt, hhistEq, hinvH, hmkD, hmemD, hnatD⟩ :=
                              buildProjDeclStatementsAuxWith_split hinv' hrest
                            refine ⟨hist, stmt, ?_, hinvH, hmkD, List.mem_cons_of_mem _ hmemD, hnatD⟩
                            rw [hhistEq]
                            simp [hent, List.append_assoc]

theorem buildProjDeclStatementsWith_split {mode : LitMode} {vOf : BlockMap}
    {earlier : List (ArenaProjDeclM mode)} {d : ArenaProjDeclM mode} {later : List (ArenaProjDeclM mode)}
    {ss : List (PublicProjDeclStatementM mode)}
    (hbuild : buildProjDeclStatementsWith mode vOf (earlier ++ d :: later) = .ok ss) :
    ∃ (hist : List ProjAdmittedEntry) (stmt : PublicProjDeclStatementM mode),
      hist = earlier.filterMap (ProjAdmittedEntry.ofDeclWithBlocks vOf) ∧
      ProjHistoryInv hist ∧
      mkPublicProjDeclStatementWith mode vOf hist d = .ok stmt ∧
      stmt ∈ ss ∧
      (d.usesAsWrittenNatLit = true → projHistoryHasNat hist = true) := by
  have hinv0 : ProjHistoryInv [] := ⟨.nil, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  simpa using buildProjDeclStatementsAuxWith_split hinv0 hbuild

private theorem checkProjDeclWorldHypWith_of_mem {mode : LitMode} {allowed : List Preterm}
    (hNotWConj : ∀ h ∈ allowed, ∀ l r, h ≠ projOp wconjTermIdx [l, r])
    {h : Preterm} (hmem : h ∈ allowed) :
    checkProjDeclWorldHypWith mode allowed h = true := by
  have hcont : allowed.contains h = true := List.contains_iff_mem.mpr hmem
  match h with
  | .app (.app (.term tid) l) r =>
      unfold checkProjDeclWorldHypWith
      split
      · rename_i hCond
        simp only [Bool.and_eq_true, beq_iff_eq] at hCond
        exact False.elim (hNotWConj _ hmem l r (by simp [projOp, hCond.2]))
      · exact hcont
  | .var _ | .term _ | .app (.var _) _ | .app (.term _) _
  | .app (.app (.var _) _) _ | .app (.app (.app _ _) _) _ => exact hcont

private theorem projEntry_fact_ne_wconj {mode : LitMode} {e : ProjAdmittedEntry} {h : Preterm}
    (hh : h ∈ e.factsWith mode) (l r : Preterm) :
    h ≠ projOp wconjTermIdx [l, r] := by
  intro heq
  unfold ProjAdmittedEntry.factsWith at hh
  simp only [List.mem_append] at hh
  rcases hh with (((hHas | hDelta) | hExtra) | hStruct) | hNat
  · obtain ⟨ci, _, hres⟩ := List.mem_filterMap.mp hHas
    split at hres
    · unfold projHasApartWith at hres
      cases hA : projExprApartWith mode ci.type with
      | none => simp [hA] at hres
      | some _ => simp [hA] at hres; subst hres; cases heq
    · cases hres
  · obtain ⟨ci, _, hres⟩ := List.mem_filterMap.mp hDelta
    split at hres
    · cases hv : ci.deltaValue? with
      | none => simp [hv] at hres
      | some v =>
          simp only [hv, projEquationApartWith, Bind.bind, Option.bind, Pure.pure] at hres
          cases hl : projExprApartWith mode (.const ci.name (VLevel.params ci.uvars)) with
          | none => simp [hl] at hres
          | some _ =>
              cases hr : projExprApartWith mode v with
              | none => simp [hl, hr] at hres
              | some _ =>
                  cases hT : projExprApartWith mode ci.type with
                  | none => simp [hl, hr, hT] at hres
                  | some _ => simp [hl, hr, hT] at hres; subst hres; cases heq
    · cases hres
  · obtain ⟨df, _, hres⟩ := List.mem_filterMap.mp hExtra
    split at hres
    · unfold projEquationApartWith at hres
      cases hl : projExprApartWith mode df.lhs with
      | none => simp [hl] at hres
      | some _ =>
          cases hr : projExprApartWith mode df.rhs with
          | none => simp [hl, hr] at hres
          | some _ =>
              cases hT : projExprApartWith mode df.type with
              | none => simp [hl, hr, hT] at hres
              | some _ => simp [hl, hr, hT] at hres; subst hres; cases heq
    · cases hres
  · obtain ⟨s, _, hsf⟩ := List.mem_flatMap.mp hStruct
    unfold StructInfoRecord.factsWith at hsf
    simp only [List.mem_append] at hsf
    rcases hsf with hSI | hSEI
    · cases h1 : s.structInfoFactWith? mode with
      | none => simp [h1] at hSI
      | some _ =>
          simp only [h1, List.mem_singleton] at hSI; subst hSI
          unfold StructInfoRecord.structInfoFactWith? projStructInfoApartWith at h1
          cases h2 : projExprApartWith mode s.ctorTy with
          | none => simp [h2] at h1
          | some _ => simp [h2] at h1; subst h1; cases heq
    · cases h1 : s.structEtaInfoFact? with
      | none => simp [h1] at hSEI
      | some _ =>
          simp only [h1, List.mem_singleton] at hSEI; subst hSEI
          unfold StructInfoRecord.structEtaInfoFact? at h1
          split at h1
          · cases h1; cases heq
          · cases h1
  · split at hNat
    · have h1 := List.mem_singleton.mp hNat; subst h1; cases heq
    · cases hNat

private theorem allowed_ne_wconj {mode : LitMode} {hist : List ProjAdmittedEntry} {h : Preterm}
    (hh : h ∈ hist.flatMap (ProjAdmittedEntry.factsWith mode) ++
      (if mode.allowsCompactNat && projHistoryHasNat hist then [natLitNatInductApart] else []))
    (l r : Preterm) : h ≠ projOp wconjTermIdx [l, r] := by
  rcases List.mem_append.mp hh with h1 | h2
  · obtain ⟨e, _, hhe⟩ := List.mem_flatMap.mp h1
    exact projEntry_fact_ne_wconj hhe l r
  · split at h2
    · have hEq := List.mem_singleton.mp h2; subst hEq; intro heq; cases heq
    · cases h2

theorem checkProjDeclWorldHypWith_foldWConjTree {mode : LitMode} {allowed : List Preterm}
    (hw : mode.supportsWConj = true) :
    ∀ {ps : List Preterm} {t : Preterm},
      (∀ p ∈ ps, checkProjDeclWorldHypWith mode allowed p = true) →
      foldWConjTree ps = some t →
      checkProjDeclWorldHypWith mode allowed t = true := by
  intro ps
  induction hlen : ps.length using Nat.strong_induction_on generalizing ps with
  | ind n ih =>
      intro t hall hfold
      match ps with
      | [] => simp [foldWConjTree] at hfold
      | [p] =>
          simp only [foldWConjTree, Option.some.injEq] at hfold
          subst hfold
          exact hall p List.mem_cons_self
      | a :: b :: rest =>
          unfold foldWConjTree at hfold
          dsimp only at hfold
          set mid := (a :: b :: rest).length / 2
          cases hl : foldWConjTree ((a :: b :: rest).take mid) with
          | none => simp [hl] at hfold
          | some tl =>
              cases hr : foldWConjTree ((a :: b :: rest).drop mid) with
              | none => simp [hl, hr] at hfold
              | some tr =>
                  simp only [hl, hr, Option.some.injEq] at hfold
                  subst hfold
                  have htl : checkProjDeclWorldHypWith mode allowed tl = true :=
                    ih ((a :: b :: rest).take mid).length (by subst hlen; simp [List.length_take, mid]; omega)
                      rfl (fun p hp => hall p (List.mem_of_mem_take hp)) hl
                  have htr : checkProjDeclWorldHypWith mode allowed tr = true :=
                    ih ((a :: b :: rest).drop mid).length (by subst hlen; simp [List.length_drop, mid]; omega)
                      rfl (fun p hp => hall p (List.mem_of_mem_drop hp)) hr
                  simp [projOp, checkProjDeclWorldHypWith, hw, htl, htr]

theorem checkProjDeclWorldFactsWith_of_subset {mode : LitMode}
    {hist cited : List ProjAdmittedEntry} (hsub : ∀ e ∈ cited, e ∈ hist) :
    checkProjDeclWorldFactsWith mode hist (cited.flatMap (ProjAdmittedEntry.factsWith mode)) = true := by
  unfold checkProjDeclWorldFactsWith
  rw [List.all_eq_true]
  intro h hh
  obtain ⟨e, he, hhe⟩ := List.mem_flatMap.mp hh
  have hmem : h ∈ hist.flatMap (ProjAdmittedEntry.factsWith mode) :=
    List.mem_flatMap.mpr ⟨e, hsub e he, hhe⟩
  exact checkProjDeclWorldHypWith_of_mem (fun _ hmem' => allowed_ne_wconj hmem')
    (List.mem_append_left _ hmem)

theorem checkProjDeclWorldFactsWith_packWorldFacts {mode : LitMode} {hist : List ProjAdmittedEntry}
    {rawFacts packed : List Preterm}
    (hok : checkProjDeclWorldFactsWith mode hist rawFacts = true)
    (hpack : packWorldFacts mode rawFacts = .ok packed) :
    checkProjDeclWorldFactsWith mode hist packed = true := by
  unfold packWorldFacts at hpack
  split at hpack
  · cases hpack; exact hok
  · split at hpack
    · rename_i hw
      cases hfold : foldWConjTree rawFacts with
      | none => simp [hfold] at hpack; cases hpack; rfl
      | some bundled =>
          simp only [hfold, Except.ok.injEq] at hpack
          subst hpack
          unfold checkProjDeclWorldFactsWith at hok ⊢
          simp only [List.all_cons, List.all_nil, Bool.and_true]
          exact checkProjDeclWorldHypWith_foldWConjTree hw (List.all_eq_true.mp hok) hfold
    · cases hpack

theorem packWorldFacts_eq_of_noWConj {mode : LitMode} (hno : mode.supportsWConj = false)
    {rawFacts packed : List Preterm} (h : packWorldFacts mode rawFacts = .ok packed) :
    packed = rawFacts := by
  unfold packWorldFacts at h
  split at h
  · cases h; rfl
  · split at h
    · rename_i hw; rw [hno] at hw; cases hw
    · cases h

theorem citedProjAdmittedWith_subset {mode : LitMode} (admitted : List ProjAdmittedEntry)
    (d : ArenaProjDeclM mode) : ∀ e ∈ citedProjAdmittedWith admitted d, e ∈ admitted := by
  intro e he
  unfold citedProjAdmittedWith at he
  exact List.mem_reverse.mp (collectCitedProjRevWith_subset mode _ (List.mem_reverse.mp he))

theorem citedProjTypeAdmittedWith_subset {mode : LitMode} (admitted : List ProjAdmittedEntry)
    (d : ArenaProjDeclM mode) : ∀ e ∈ citedProjTypeAdmittedWith admitted d, e ∈ admitted := by
  intro e he
  unfold citedProjTypeAdmittedWith at he
  exact List.mem_reverse.mp (collectCitedProjRevWith_subset mode _ (List.mem_reverse.mp he))

theorem citedProjLetAdmittedWith_subset {mode : LitMode} (admitted : List ProjAdmittedEntry)
    (ob : ProjLetObligationM mode) : ∀ e ∈ citedProjLetAdmittedWith admitted ob, e ∈ admitted := by
  intro e he
  unfold citedProjLetAdmittedWith at he
  exact List.mem_reverse.mp (collectCitedProjRevWith_subset mode _ (List.mem_reverse.mp he))

/-! ## Controls: structure facts come from literal telescopes only -/

namespace StructInfoControls

/-- `Pt.mk : Prop → Pt`: a constructor declared at a literal telescope of one binder. -/
def ptCtorTy : Spec.Expr := .forallE (.sort .zero) (.const `Pt [])

/-- The block `Pt : formerTy` with the one constructor `Pt.mk : ctorTy` (no parameters, no
indices, one field), admitted as an entry whose records are extracted from its own infos. -/
def ptEntry (formerTy ctorTy : Spec.Expr) : ProjAdmittedEntry :=
  let infos : List Spec.ConstInfo :=
    [.inductInfo `Pt 0 formerTy 0 0 0 [`Pt] [`Pt.mk] false false false,
     .ctorInfo `Pt.mk 0 ctorTy `Pt 0 0 1 false]
  { constInfos := infos, equations := [], structInfos := extractStructInfos infos }

/-- The license check of the block's `structInfo` fact at the level `lT` (`some true`: licensed,
`some false`: refused; `none` only if the fact failed to encode). -/
def ptStructInfoChecked (formerTy ctorTy : Spec.Expr) (lT : VLevel) : Option Bool :=
  (projStructInfoApart `Pt `Pt.mk 0 0 0 1 ctorTy lT).map fun f =>
    checkProjDeclWorldFacts [ptEntry formerTy ctorTy] [f]

/-- The license check of the block's `structEtaInfo` fact. -/
def ptStructEtaInfoChecked (formerTy ctorTy : Spec.Expr) : Bool :=
  checkProjDeclWorldFacts [ptEntry formerTy ctorTy] [projStructEtaInfoApart `Pt `Pt.mk 0 0 1]

/-- Positive: the former declared at `Sort 1` and the constructor at a literal product give one
record; its `structInfo` fact is licensed at the former's level `1` and refused at `0`. -/
theorem literal_record :
    (ptEntry (.sort (.succ .zero)) ptCtorTy).structInfos.length = 1 := by decide +kernel

theorem literal_structInfo_licensed :
    ptStructInfoChecked (.sort (.succ .zero)) ptCtorTy (.succ .zero) = some true := by
  decide +kernel

theorem literal_structEtaInfo_licensed :
    ptStructEtaInfoChecked (.sort (.succ .zero)) ptCtorTy = true := by decide +kernel

/-- Negative: the literal block's `structInfo` fact at a level other than the former's sort is
refused. -/
theorem literal_structInfo_wrong_level_refused :
    ptStructInfoChecked (.sort (.succ .zero)) ptCtorTy .zero = some false := by decide +kernel

/-- Negative: a former whose declared type is a constant (one that may unfold to `Sort 1`) gives
no record, and neither fact is licensed. -/
theorem defHeaded_former_no_record :
    (ptEntry (.const `PtTy []) ptCtorTy).structInfos.length = 0 := by decide +kernel

theorem defHeaded_former_structInfo_refused :
    ptStructInfoChecked (.const `PtTy []) ptCtorTy (.succ .zero) = some false := by
  decide +kernel

theorem defHeaded_former_structEtaInfo_refused :
    ptStructEtaInfoChecked (.const `PtTy []) ptCtorTy = false := by decide +kernel

/-- Negative: a constructor whose declared type is a constant (one that may unfold to
`Prop → Pt`) gives no record, and neither fact is licensed. -/
theorem defHeaded_ctor_no_record :
    (ptEntry (.sort (.succ .zero)) (.const `PtMkTy [])).structInfos.length = 0 := by
  decide +kernel

theorem defHeaded_ctor_structInfo_refused :
    ptStructInfoChecked (.sort (.succ .zero)) (.const `PtMkTy []) (.succ .zero) = some false := by
  decide +kernel

theorem defHeaded_ctor_structEtaInfo_refused :
    ptStructEtaInfoChecked (.sort (.succ .zero)) (.const `PtMkTy []) = false := by decide +kernel

end StructInfoControls

end Mettapedia.Languages.MM0.LeanLogic.ProjStatement
