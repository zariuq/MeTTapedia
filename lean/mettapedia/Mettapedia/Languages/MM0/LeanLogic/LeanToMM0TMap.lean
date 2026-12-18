module

public import Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps
public import Mettapedia.Logic.TierZero.Adequacy.LeanLogicSource
public import Mettapedia.Languages.MM0.LeanLogic.GSLTExtract
public import Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct
public import Mettapedia.Languages.MM0.LeanLogic.DummyCompaction

/-!
# Telescope Map from Authored `LeanLogic` to MM0-as-GSLT (`LeanToMM0TMap`)

Realizes the 14 inference rules of `LeanLogicSource.theory` (the 11 authored rows of
`LeanLogic.module` plus `EnvOp.const`, `EnvOp.defeq`, and `EnvOp.level`) ONCE as a
single `TelescopeMaps.TMap` into `G_LeanAlpha hypsJ := withHypotheses (mm0Presentation leanAlphaTheory) B_world hypsJ`,
then composes `TMap.transport` with `GSLTExtract.extractEq` to form the verified total
compiler `compileViaTMap`.

## Main definitions and theorems
* `B_world`, `S_world`, `G_LeanAlpha`: ambient world frame and presentation for Lean→MM0.
* `leanContextAlgebra`: `ContextAlgebra S_world` built from `core.mm0`'s `empty` and `push`.
* `LeanCtx`: telescope context representations carrying target object context, injective
  variable map, and `ScopeCtx leanContextAlgebra`.
* `envCited`, `restrictCited`: restriction of `LeanHypothetical.Derives` to world-cited facts.
* `leanToMM0TMap`: the single `TMap` covering all 14 Lean rules.
* `leanToMM0TMap_statementConclusion`: `unfreezeJudgment (leanToMM0TMap.transJ empty (eqJ d.value d.value d.type))`
  is the exact GSLT reading of `ArenaStatement.statementConclusion d`.
* `compileViaTMap := extractEq ∘ leanToMM0TMap.transport` and `compileViaTMapDummies`, with
  `compileViaTMap_checks`, `compileViaTMap_check_eq_true`, `compileViaTMap_derives`, and
  `reconstructTheorem_total_checks`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.LeanToMM0TMap

open Lean4Lean Kernel
open Mettapedia.OSLF.Binding (Signature Ctx Var Args MetaArity Ren rename renameArgs
  bindArgs weaken weakenVar liftRen liftSub argsToSub withMetas MetaOp sameVar sameVar_self)
open Mettapedia.OSLF.Binding.ContextualFamily (signature generator selfArgs instantiate
  instantiateArgs instantiate_generator instantiate_comp instantiateArgs_comp Judgment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Contextual
  (extend copair)
open Mettapedia.GSLT.Compilation.Hosting.Premises (ContextualInference)
open Mettapedia.GSLT.Compilation.Correctness (Presentation)
open Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps hiding emptyFrame weakenJudgment
open Mettapedia.TypeTheory.TelescopeJudgment (Sequent TSignature weakenHyps)
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning
  (Assign Instance readCall readFacts slots names contexts weakening actJ)
open Mettapedia.Logic.TierZero.Adequacy
open Mettapedia.Logic.TierZero.Adequacy.LeanHypothetical
  (LVal model leanDecls leanRows LJ eqJ lookupJ levelJ EnvOp envSignature
   formalE formal1 formalL readExpr readLevel act_eqJ act_lookupJ act_levelJ open_bvar
   varRow symmRow transRow sortEqRow appRow lamRow piRow convRow betaRow etaRow proofIrrelRow
   readCall_eqC)
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.GSLTCompleteness
open Mettapedia.Languages.MM0.GSLTAlphaExtract
open Mettapedia.Languages.MM0.LeanLogic hiding bind Assignment
open Mettapedia.Languages.MM0.LeanLogic.SpecTables
open Mettapedia.Languages.MM0.LeanLogic.GSLTEquivalence
open Mettapedia.Languages.MM0.LeanLogic.ApartEncoding
open Mettapedia.Languages.MM0.LeanLogic.ArenaStatement
open Mettapedia.Languages.MM0.LeanLogic.WorldHypBridge
open Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct
open Mettapedia.Languages.MM0.LeanLogic.GSLTExtract
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON (ArenaTheorem)

/-! ## Section 1: Ambient World Frame, Presentation, Sorts, Constructors, and `ContextAlgebra` -/

def claimSort : MM0Sort leanAlphaTheory := ⟨claimSortIdx, by decide⟩
def numSort : MM0Sort leanAlphaTheory := ⟨numSortIdx, by decide⟩
def nameSort : MM0Sort leanAlphaTheory := ⟨nameSortIdx, by decide⟩
def wordSort : MM0Sort leanAlphaTheory := ⟨wordSortIdx, by decide⟩
def levelSort : MM0Sort leanAlphaTheory := ⟨levelSortIdx, by decide⟩
def levelsSort : MM0Sort leanAlphaTheory := ⟨levelsSortIdx, by decide⟩
def worldSort : MM0Sort leanAlphaTheory := ⟨worldSortIdx, by decide⟩
def scopeSort : MM0Sort leanAlphaTheory := ⟨scopeSortIdx, by decide⟩
def exprSort : MM0Sort leanAlphaTheory := ⟨exprSortIdx, by decide⟩

def claimHead : MM0Head leanAlphaTheory :=
  ⟨claimSort, ⟨{ strict := true, provable := true }, by decide, rfl⟩⟩

theorem exprSort_dummyAllowed : DummyAllowed leanAlphaTheory exprSort :=
  ⟨{ strict := false, provable := false }, by decide, rfl, rfl⟩

/-- Ambient frame carrying the single ground world variable `E : world`. -/
def B_world : Frame (mm0Sig leanAlphaTheory) :=
  ⟨Unit, fun () => ([], worldSort)⟩

/-- Signature of `mm0Sig leanAlphaTheory` extended with the frozen world constant `E : world`. -/
abbrev S_world : Signature :=
  signature (mm0Sig leanAlphaTheory) B_world.arity

/-- Presentation `mm0Presentation leanAlphaTheory` with ambient world `B_world` and
local world hypotheses `hypsJ`. -/
abbrev G_LeanAlpha (hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)) :
    Presentation (S := S_world) (mm0JudgeArity leanAlphaTheory) :=
  withHypotheses (mm0Presentation leanAlphaTheory) B_world hypsJ

/-- Native-binder GSLT term in `S_world` (ambient frame `B_world`). -/
abbrev GTerm (Γ : Ctx (mm0Sig leanAlphaTheory)) (s : MM0Sort leanAlphaTheory) : Type :=
  OSLF.Binding.Term S_world Γ s

/-- Frozen native-binder GSLT term over `emptyFrame S_world`. -/
abbrev FTerm (Γ : Ctx (mm0Sig leanAlphaTheory)) (s : MM0Sort leanAlphaTheory) : Type :=
  OSLF.Binding.Term (signature S_world (emptyFrame S_world).arity) Γ s

/-- Regular-variable map matching `WorldHypBridge.pubCtx`: index `0` is `E : world`. -/
def regMap_world : RegMap leanAlphaTheory B_world
  | 0 => some ⟨(), []⟩
  | _ => none

def regOf_world : B_world.Names → Nat
  | () => 0

/-- Native object context of `k` expression variables (`List.replicate k exprSort`). -/
def exprCtx (k : Nat) : Ctx (mm0Sig leanAlphaTheory) :=
  List.replicate k exprSort

theorem exprCtx_succ (k : Nat) : exprCtx (k + 1) = exprSort :: exprCtx k := rfl

theorem exprCtx_add (a b : Nat) : exprCtx (a + b) = exprCtx a ++ exprCtx b := by
  induction a with
  | zero => simp [exprCtx]
  | succ a ih =>
      simp only [exprCtx, Nat.succ_add]
      exact congrArg (List.cons exprSort) ih

/-- De Bruijn variable at position `i < k` inside `exprCtx k`. -/
def varAt : (k i : Nat) → i < k → Var (exprCtx k) exprSort
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => .zero
  | k + 1, i + 1, h => .succ (varAt k i (Nat.lt_of_succ_lt_succ h))

/-- Position index of a variable in `exprCtx k`. -/
def varIdx : {k : Nat} → {s : MM0Sort leanAlphaTheory} → Var (exprCtx k) s → Nat
  | 0, _, v => nomatch v
  | _ + 1, _, .zero => 0
  | _ + 1, _, .succ v => varIdx v + 1

theorem varIdx_lt : ∀ {k : Nat} {s : MM0Sort leanAlphaTheory} (v : Var (exprCtx k) s),
    varIdx v < k
  | 0, _, v => nomatch v
  | _ + 1, _, .zero => Nat.zero_lt_succ _
  | _ + 1, _, .succ v => Nat.succ_lt_succ (varIdx_lt v)

theorem varIdx_sort : ∀ {k : Nat} {s : MM0Sort leanAlphaTheory} (_ : Var (exprCtx k) s),
    s = exprSort
  | 0, _, v => nomatch v
  | _ + 1, _, .zero => rfl
  | _ + 1, _, .succ v => varIdx_sort v

theorem varIdx_varAt : ∀ {k i : Nat} (h : i < k), varIdx (varAt k i h) = i
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | _ + 1, _ + 1, h => congrArg (· + 1) (varIdx_varAt (Nat.lt_of_succ_lt_succ h))

theorem varAt_varIdx : ∀ {k : Nat} {s : MM0Sort leanAlphaTheory} (v : Var (exprCtx k) s),
    (⟨exprSort, varAt k (varIdx v) (varIdx_lt v)⟩ : Σ s', Var (exprCtx k) s') = ⟨s, v⟩
  | 0, _, v => nomatch v
  | _ + 1, _, .zero => rfl
  | k + 1, s, .succ v => by
      have ih := varAt_varIdx v
      have hs : exprSort = s := congrArg Sigma.fst ih
      subst hs
      have hv := eq_of_heq (Sigma.mk.inj_iff.mp ih).2
      exact congrArg (fun (w : Var (exprCtx k) exprSort) =>
        (⟨exprSort, (Var.succ w : Var (exprCtx (k + 1)) exprSort)⟩ : Σ s', Var (exprCtx (k + 1)) s')) hv

theorem sameVar_varAt_iff : ∀ {k i j : Nat} (hi : i < k) (hj : j < k),
    sameVar (S := mm0Sig leanAlphaTheory) (varAt k i hi) (varAt k j hj) = true ↔ i = j
  | 0, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ + 1, 0, 0, _, _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | _ + 1, 0, _ + 1, _, _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | _ + 1, _ + 1, 0, _, _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | k + 1, i + 1, j + 1, hi, hj => by
      have ih := sameVar_varAt_iff (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
      change sameVar (S := mm0Sig leanAlphaTheory)
          (varAt k i (Nat.lt_of_succ_lt_succ hi)) (varAt k j (Nat.lt_of_succ_lt_succ hj)) = true ↔
        i + 1 = j + 1
      rw [ih]; omega

/-- Variable environment matching `pubCtx k`: `0` is world (`none`), `i + 1` (`i < k`) is `varAt k i`. -/
def envPub (k : Nat) : VarEnv (mm0Sig leanAlphaTheory) (exprCtx k)
  | 0 => none
  | i + 1 => if h : i < k then some ⟨exprSort, varAt k i h⟩ else none

/-- Inverse of `envPub k`: maps each variable in `exprCtx k` to its 1-based `pubCtx k` index. -/
def varOfPub (k : Nat) : ∀ s : MM0Sort leanAlphaTheory, Var (exprCtx k) s → Nat
  | _, v => varIdx v + 1

theorem varOfPub_spec (k : Nat) (s : MM0Sort leanAlphaTheory) (v : Var (exprCtx k) s) :
    envPub k (varOfPub k s v) = some ⟨s, v⟩ := by
  simp only [varOfPub, envPub, varIdx_lt v, ↓reduceDIte]
  exact congrArg some (varAt_varIdx v)

theorem pubCtx_regOf_spec (k : Nat) :
    ∀ u : B_world.Names, regOf_world u < (pubCtx k).length ∧
      (pubCtx k)[regOf_world u]? = some (.regular (B_world.arity u).2.val ∅) ∧
      regMap_world (regOf_world u) = some ⟨u, []⟩
  | () => ⟨by simp [pubCtx, regOf_world], rfl, rfl⟩

theorem pubCtx_wf (k : Nat) : Context.WellFormed leanAlphaTheory.sortSignature (pubCtx k) :=
  extCtx_wellFormed
    ((Context.check_iff leanAlphaTheory.sortSignature [.regular worldSortIdx ∅]).mp (by decide)) k

theorem pubCtxReading (k : Nat) :
    CtxReading leanAlphaTheory (pubCtx k) (exprCtx k) (envPub k) B_world regMap_world where
  bound_some i s hi := by
    cases i with
    | zero => simp [pubCtx] at hi
    | succ j =>
        simp only [pubCtx, List.getElem?_cons_succ, List.getElem?_replicate] at hi
        split at hi
        · rename_i hlt
          cases hi
          exact ⟨exprSort, varAt k j hlt, rfl, by simp [envPub, hlt]⟩
        · cases hi
  env_some_bound i s v he := by
    cases i with
    | zero => simp [envPub] at he
    | succ j =>
        simp only [envPub] at he
        split at he
        · rename_i hlt
          cases he
          exact pubCtx_bound (Nat.succ_le_succ (Nat.zero_le j)) (Nat.succ_le_of_lt hlt)
        · cases he
  reg_none j s deps hj := by
    cases j with
    | zero => rfl
    | succ i =>
        simp only [pubCtx, List.getElem?_cons_succ, List.getElem?_replicate] at hj
        split at hj <;> cases hj
  env_inj i₁ i₂ s₁ s₂ v₁ v₂ h1 h2 hs := by
    cases i₁ with
    | zero => simp [envPub] at h1
    | succ j₁ =>
        cases i₂ with
        | zero => simp [envPub] at h2
        | succ j₂ =>
            simp only [envPub] at h1 h2
            split at h1
            · split at h2
              · rename_i hlt1 hlt2
                cases h1; cases h2
                have := (sameVar_varAt_iff hlt1 hlt2).mp hs
                omega
              · cases h2
            · cases h1
  env_surj s v := ⟨varOfPub k s v, varOfPub_spec k s v⟩
  reg_some j s deps hj := by
    cases j with
    | zero =>
        simp only [pubCtx, List.getElem?_cons_zero, Option.some.injEq] at hj
        cases hj
        exact ⟨(), [], rfl, rfl, (boundDeps_empty _).symm, .nil⟩
    | succ i =>
        simp only [pubCtx, List.getElem?_cons_succ, List.getElem?_replicate] at hj
        split at hj <;> cases hj
  reg_some_ctx j u depIdxs hr := by
    cases j with
    | zero =>
        simp only [regMap_world, Option.some.injEq] at hr
        cases hr
        exact ⟨worldSortIdx, ∅, rfl, rfl, (boundDeps_empty _).symm⟩
    | succ _ => simp [regMap_world] at hr

theorem regBijective_world : RegBijective leanAlphaTheory B_world regMap_world where
  reg_surj u := by cases u; exact ⟨0, [], rfl⟩
  reg_inj j₁ j₂ u d₁ d₂ h1 h2 := by
    cases j₁ <;> cases j₂ <;> simp [regMap_world] at h1 h2 ⊢

/-! ### Native `MM0Op` constructors of `core.mm0` -/

def opZero : MM0Op leanAlphaTheory numSort :=
  ⟨0, ⟨[], numSortIdx, ∅⟩, by decide, rfl, [], by decide⟩

def opNext : MM0Op leanAlphaTheory numSort :=
  ⟨1, ⟨[.regular numSortIdx ∅], numSortIdx, ∅⟩, by decide, rfl, [([], numSort)], by decide⟩

def opEndBits : MM0Op leanAlphaTheory wordSort :=
  ⟨2, ⟨[], wordSortIdx, ∅⟩, by decide, rfl, [], by decide⟩

def opBitZero : MM0Op leanAlphaTheory wordSort :=
  ⟨3, ⟨[.regular wordSortIdx ∅], wordSortIdx, ∅⟩, by decide, rfl, [([], wordSort)], by decide⟩

def opBitOne : MM0Op leanAlphaTheory wordSort :=
  ⟨4, ⟨[.regular wordSortIdx ∅], wordSortIdx, ∅⟩, by decide, rfl, [([], wordSort)], by decide⟩

def opAnon : MM0Op leanAlphaTheory nameSort :=
  ⟨5, ⟨[], nameSortIdx, ∅⟩, by decide, rfl, [], by decide⟩

def opStrName : MM0Op leanAlphaTheory nameSort :=
  ⟨6, ⟨[.regular nameSortIdx ∅, .regular wordSortIdx ∅], nameSortIdx, ∅⟩,
    by decide, rfl, [([], nameSort), ([], wordSort)], by decide⟩

def opNumName : MM0Op leanAlphaTheory nameSort :=
  ⟨7, ⟨[.regular nameSortIdx ∅, .regular wordSortIdx ∅], nameSortIdx, ∅⟩,
    by decide, rfl, [([], nameSort), ([], wordSort)], by decide⟩

def opBase : MM0Op leanAlphaTheory levelSort :=
  ⟨8, ⟨[], levelSortIdx, ∅⟩, by decide, rfl, [], by decide⟩

def opParam : MM0Op leanAlphaTheory levelSort :=
  ⟨9, ⟨[.regular numSortIdx ∅], levelSortIdx, ∅⟩, by decide, rfl, [([], numSort)], by decide⟩

def opSucc : MM0Op leanAlphaTheory levelSort :=
  ⟨10, ⟨[.regular levelSortIdx ∅], levelSortIdx, ∅⟩, by decide, rfl, [([], levelSort)], by decide⟩

def opJoin : MM0Op leanAlphaTheory levelSort :=
  ⟨11, ⟨[.regular levelSortIdx ∅, .regular levelSortIdx ∅], levelSortIdx, ∅⟩,
    by decide, rfl, [([], levelSort), ([], levelSort)], by decide⟩

def opImax : MM0Op leanAlphaTheory levelSort :=
  ⟨12, ⟨[.regular levelSortIdx ∅, .regular levelSortIdx ∅], levelSortIdx, ∅⟩,
    by decide, rfl, [([], levelSort), ([], levelSort)], by decide⟩

def opNil : MM0Op leanAlphaTheory levelsSort :=
  ⟨13, ⟨[], levelsSortIdx, ∅⟩, by decide, rfl, [], by decide⟩

def opCons : MM0Op leanAlphaTheory levelsSort :=
  ⟨14, ⟨[.regular levelSortIdx ∅, .regular levelsSortIdx ∅], levelsSortIdx, ∅⟩,
    by decide, rfl, [([], levelSort), ([], levelsSort)], by decide⟩

def opEmpty : MM0Op leanAlphaTheory scopeSort :=
  ⟨15, ⟨[], scopeSortIdx, ∅⟩, by decide, rfl, [], by decide⟩

def opPush : MM0Op leanAlphaTheory scopeSort :=
  ⟨16, ⟨[.regular scopeSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅], scopeSortIdx, ∅⟩,
    by decide, rfl, [([], scopeSort), ([], exprSort), ([], exprSort)], by decide⟩

def opUniv : MM0Op leanAlphaTheory exprSort :=
  ⟨17, ⟨[.regular levelSortIdx ∅], exprSortIdx, ∅⟩, by decide, rfl, [([], levelSort)], by decide⟩

def opConst : MM0Op leanAlphaTheory exprSort :=
  ⟨18, ⟨[.regular nameSortIdx ∅, .regular levelsSortIdx ∅], exprSortIdx, ∅⟩,
    by decide, rfl, [([], nameSort), ([], levelsSort)], by decide⟩

def opApp : MM0Op leanAlphaTheory exprSort :=
  ⟨19, ⟨[.regular exprSortIdx ∅, .regular exprSortIdx ∅], exprSortIdx, ∅⟩,
    by decide, rfl, [([], exprSort), ([], exprSort)], by decide⟩

def opLam : MM0Op leanAlphaTheory exprSort :=
  ⟨20, ⟨[.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0}], exprSortIdx, ∅⟩,
    by decide, rfl, [([], exprSort), ([exprSort], exprSort)], by decide⟩

def opPi : MM0Op leanAlphaTheory exprSort :=
  ⟨21, ⟨[.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0}], exprSortIdx, ∅⟩,
    by decide, rfl, [([], exprSort), ([exprSort], exprSort)], by decide⟩

def opEquiv : MM0Op leanAlphaTheory claimSort :=
  ⟨32, ⟨[.regular numSortIdx ∅, .regular levelSortIdx ∅, .regular levelSortIdx ∅], claimSortIdx, ∅⟩,
    by decide, rfl, [([], numSort), ([], levelSort), ([], levelSort)], by decide⟩

def opSameLevels : MM0Op leanAlphaTheory claimSort :=
  ⟨34, ⟨[.regular numSortIdx ∅, .regular numSortIdx ∅,
        .regular levelsSortIdx ∅, .regular levelsSortIdx ∅], claimSortIdx, ∅⟩,
    by decide, rfl, [([], numSort), ([], numSort), ([], levelsSort), ([], levelsSort)], by decide⟩

def opInst : MM0Op leanAlphaTheory claimSort :=
  ⟨36, ⟨[.regular levelsSortIdx ∅, .regular levelSortIdx ∅, .regular levelSortIdx ∅], claimSortIdx, ∅⟩,
    by decide, rfl, [([], levelsSort), ([], levelSort), ([], levelSort)], by decide⟩

def opInstList : MM0Op leanAlphaTheory claimSort :=
  ⟨37, ⟨[.regular levelsSortIdx ∅, .regular levelsSortIdx ∅, .regular levelsSortIdx ∅], claimSortIdx, ∅⟩,
    by decide, rfl, [([], levelsSort), ([], levelsSort), ([], levelsSort)], by decide⟩

def opInstExpr : MM0Op leanAlphaTheory claimSort :=
  ⟨38, ⟨[.regular levelsSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅], claimSortIdx, ∅⟩,
    by decide, rfl, [([], levelsSort), ([], exprSort), ([], exprSort)], by decide⟩

def opSubst : MM0Op leanAlphaTheory claimSort :=
  ⟨39, ⟨[.bound exprSortIdx, .regular exprSortIdx ∅,
        .regular exprSortIdx {0}, .regular exprSortIdx ∅], claimSortIdx, ∅⟩,
    by decide, rfl, [([], exprSort), ([exprSort], exprSort), ([], exprSort)], by decide⟩

def opHas : MM0Op leanAlphaTheory claimSort :=
  ⟨40, ⟨[.regular worldSortIdx ∅, .regular nameSortIdx ∅,
        .regular numSortIdx ∅, .regular exprSortIdx ∅], claimSortIdx, ∅⟩,
    by decide, rfl, [([], worldSort), ([], nameSort), ([], numSort), ([], exprSort)], by decide⟩

def opEquation : MM0Op leanAlphaTheory claimSort :=
  ⟨41, ⟨[.regular worldSortIdx ∅, .regular numSortIdx ∅,
        .regular exprSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅], claimSortIdx, ∅⟩,
    by decide, rfl,
    [([], worldSort), ([], numSort), ([], exprSort), ([], exprSort), ([], exprSort)], by decide⟩

def opLookup : MM0Op leanAlphaTheory claimSort :=
  ⟨42, ⟨[.regular scopeSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅], claimSortIdx, ∅⟩,
    by decide, rfl, [([], scopeSort), ([], exprSort), ([], exprSort)], by decide⟩

def opEq : MM0Op leanAlphaTheory claimSort :=
  ⟨43, ⟨[.regular worldSortIdx ∅, .regular numSortIdx ∅, .regular scopeSortIdx ∅,
        .regular exprSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅], claimSortIdx, ∅⟩,
    by decide, rfl,
    [([], worldSort), ([], numSort), ([], scopeSort), ([], exprSort), ([], exprSort), ([], exprSort)],
    by decide⟩

/-! ### Polymorphic native-binder term constructors in `S_world` -/

def tWorld {Γ : Ctx (mm0Sig leanAlphaTheory)} : GTerm Γ worldSort :=
  .op (.inr (.mk ())) .nil

def tNum {Γ : Ctx (mm0Sig leanAlphaTheory)} : Nat → GTerm Γ numSort
  | 0 => .op (.inl opZero) .nil
  | n + 1 => .op (.inl opNext) (.cons (tNum n) .nil)

def tWord {Γ : Ctx (mm0Sig leanAlphaTheory)} : Nat → GTerm Γ wordSort
  | 0 => .op (.inl opEndBits) .nil
  | n + 1 =>
      if (n + 1) % 2 = 0 then
        .op (.inl opBitZero) (.cons (tWord ((n + 1) / 2)) .nil)
      else
        .op (.inl opBitOne) (.cons (tWord ((n + 1) / 2)) .nil)
termination_by n => n
decreasing_by all_goals omega

def tName {Γ : Ctx (mm0Sig leanAlphaTheory)} : Lean.Name → GTerm Γ nameSort
  | .anonymous => .op (.inl opAnon) .nil
  | .str p s => .op (.inl opStrName) (.cons (tName p) (.cons (tWord (textCode s)) .nil))
  | .num p k => .op (.inl opNumName) (.cons (tName p) (.cons (tWord k) .nil))

def tBase {Γ : Ctx (mm0Sig leanAlphaTheory)} : GTerm Γ levelSort :=
  .op (.inl opBase) .nil

def tSucc {Γ : Ctx (mm0Sig leanAlphaTheory)} (l : GTerm Γ levelSort) : GTerm Γ levelSort :=
  .op (.inl opSucc) (.cons l .nil)

def tImax {Γ : Ctx (mm0Sig leanAlphaTheory)} (a b : GTerm Γ levelSort) : GTerm Γ levelSort :=
  .op (.inl opImax) (.cons a (.cons b .nil))

def tLevel {Γ : Ctx (mm0Sig leanAlphaTheory)} : VLevel → GTerm Γ levelSort
  | .zero => tBase
  | .param i => .op (.inl opParam) (.cons (tNum i) .nil)
  | .succ l => .op (.inl opSucc) (.cons (tLevel l) .nil)
  | .max a b => .op (.inl opJoin) (.cons (tLevel a) (.cons (tLevel b) .nil))
  | .imax a b => .op (.inl opImax) (.cons (tLevel a) (.cons (tLevel b) .nil))

def tLevels {Γ : Ctx (mm0Sig leanAlphaTheory)} : List VLevel → GTerm Γ levelsSort
  | [] => .op (.inl opNil) .nil
  | l :: ls => .op (.inl opCons) (.cons (tLevel l) (.cons (tLevels ls) .nil))

def tEmpty {Γ : Ctx (mm0Sig leanAlphaTheory)} : GTerm Γ scopeSort :=
  .op (.inl opEmpty) .nil

def tPush {Γ : Ctx (mm0Sig leanAlphaTheory)}
    (G : GTerm Γ scopeSort) (x A : GTerm Γ exprSort) : GTerm Γ scopeSort :=
  .op (.inl opPush) (.cons G (.cons x (.cons A .nil)))

def tUniv {Γ : Ctx (mm0Sig leanAlphaTheory)} (l : GTerm Γ levelSort) : GTerm Γ exprSort :=
  .op (.inl opUniv) (.cons l .nil)

def tConst {Γ : Ctx (mm0Sig leanAlphaTheory)}
    (c : GTerm Γ nameSort) (ls : GTerm Γ levelsSort) : GTerm Γ exprSort :=
  .op (.inl opConst) (.cons c (.cons ls .nil))

def tApp {Γ : Ctx (mm0Sig leanAlphaTheory)}
    (f a : GTerm Γ exprSort) : GTerm Γ exprSort :=
  .op (.inl opApp) (.cons f (.cons a .nil))

def tLam {Γ : Ctx (mm0Sig leanAlphaTheory)}
    (A : GTerm Γ exprSort) (b : GTerm (exprSort :: Γ) exprSort) : GTerm Γ exprSort :=
  .op (.inl opLam) (.cons A (.cons b .nil))

def tPi {Γ : Ctx (mm0Sig leanAlphaTheory)}
    (A : GTerm Γ exprSort) (b : GTerm (exprSort :: Γ) exprSort) : GTerm Γ exprSort :=
  .op (.inl opPi) (.cons A (.cons b .nil))

def tEquiv {Γ : Ctx (mm0Sig leanAlphaTheory)}
    (n : GTerm Γ numSort) (a b : GTerm Γ levelSort) : GTerm Γ claimSort :=
  .op (.inl opEquiv) (.cons n (.cons a (.cons b .nil)))

def tSameLevels {Γ : Ctx (mm0Sig leanAlphaTheory)}
    (n k : GTerm Γ numSort) (ls ms : GTerm Γ levelsSort) : GTerm Γ claimSort :=
  .op (.inl opSameLevels) (.cons n (.cons k (.cons ls (.cons ms .nil))))

def tInst {Γ : Ctx (mm0Sig leanAlphaTheory)}
    (ls : GTerm Γ levelsSort) (a b : GTerm Γ levelSort) : GTerm Γ claimSort :=
  .op (.inl opInst) (.cons ls (.cons a (.cons b .nil)))

def tInstList {Γ : Ctx (mm0Sig leanAlphaTheory)}
    (ls xs ys : GTerm Γ levelsSort) : GTerm Γ claimSort :=
  .op (.inl opInstList) (.cons ls (.cons xs (.cons ys .nil)))

def tInstExpr {Γ : Ctx (mm0Sig leanAlphaTheory)}
    (ls : GTerm Γ levelsSort) (a b : GTerm Γ exprSort) : GTerm Γ claimSort :=
  .op (.inl opInstExpr) (.cons ls (.cons a (.cons b .nil)))

def tSubst {Γ : Ctx (mm0Sig leanAlphaTheory)}
    (a : GTerm Γ exprSort) (b : GTerm (exprSort :: Γ) exprSort) (r : GTerm Γ exprSort) :
    GTerm Γ claimSort :=
  .op (.inl opSubst) (.cons a (.cons b (.cons r .nil)))

def tHas {Γ : Ctx (mm0Sig leanAlphaTheory)}
    (c : GTerm Γ nameSort) (k : GTerm Γ numSort) (A : GTerm Γ exprSort) : GTerm Γ claimSort :=
  .op (.inl opHas) (.cons tWorld (.cons c (.cons k (.cons A .nil))))

def tEquation {Γ : Ctx (mm0Sig leanAlphaTheory)}
    (k : GTerm Γ numSort) (a b T : GTerm Γ exprSort) : GTerm Γ claimSort :=
  .op (.inl opEquation) (.cons tWorld (.cons k (.cons a (.cons b (.cons T .nil)))))

def tLookup {Γ : Ctx (mm0Sig leanAlphaTheory)}
    (G : GTerm Γ scopeSort) (x A : GTerm Γ exprSort) : GTerm Γ claimSort :=
  .op (.inl opLookup) (.cons G (.cons x (.cons A .nil)))

def tEq {Γ : Ctx (mm0Sig leanAlphaTheory)}
    (n : GTerm Γ numSort) (G : GTerm Γ scopeSort)
    (a b A : GTerm Γ exprSort) : GTerm Γ claimSort :=
  .op (.inl opEq) (.cons tWorld (.cons n (.cons G (.cons a (.cons b (.cons A .nil))))))

/-- Helper building a frozen `Judgment` over `emptyFrame S_world`. -/
abbrev mkClaimJ {Γ : Ctx (mm0Sig leanAlphaTheory)} (t : GTerm Γ claimSort) :
    Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) :=
  freezeJudgment ⟨claimHead, Γ, .cons t .nil⟩

/-! ### Renaming invariance of closed ground constructors -/

theorem rename_tWorld {Γ Δ : Ctx (mm0Sig leanAlphaTheory)} (ρ : Ren (mm0Sig leanAlphaTheory) Γ Δ) :
    rename (S := S_world) ρ tWorld = tWorld := rfl

theorem rename_tNum {Γ Δ : Ctx (mm0Sig leanAlphaTheory)} (ρ : Ren (mm0Sig leanAlphaTheory) Γ Δ) :
    ∀ n : Nat, rename (S := S_world) ρ (tNum n) = tNum n
  | 0 => rfl
  | n + 1 => by simp only [tNum, rename, renameArgs, liftRen, rename_tNum ρ n]

theorem rename_tWord {Γ Δ : Ctx (mm0Sig leanAlphaTheory)} (ρ : Ren (mm0Sig leanAlphaTheory) Γ Δ)
    (n : Nat) : rename (S := S_world) ρ (tWord n) = tWord n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => unfold tWord; rfl
      | succ k =>
          conv_lhs => rw [tWord]
          conv_rhs => rw [tWord]
          split
          · simp only [rename, renameArgs, liftRen, ih ((k + 1) / 2) (by omega)]
          · simp only [rename, renameArgs, liftRen, ih ((k + 1) / 2) (by omega)]

theorem rename_tName {Γ Δ : Ctx (mm0Sig leanAlphaTheory)} (ρ : Ren (mm0Sig leanAlphaTheory) Γ Δ) :
    ∀ c : Lean.Name, rename (S := S_world) ρ (tName c) = tName c
  | .anonymous => rfl
  | .str p s => by simp only [tName, rename, renameArgs, liftRen, rename_tName ρ p, rename_tWord ρ]
  | .num p k => by simp only [tName, rename, renameArgs, liftRen, rename_tName ρ p, rename_tWord ρ]

theorem rename_tLevel {Γ Δ : Ctx (mm0Sig leanAlphaTheory)} (ρ : Ren (mm0Sig leanAlphaTheory) Γ Δ) :
    ∀ l : VLevel, rename (S := S_world) ρ (tLevel l) = tLevel l
  | .zero => rfl
  | .param i => by simp only [tLevel, rename, renameArgs, liftRen, rename_tNum ρ]
  | .succ l => by simp only [tLevel, rename, renameArgs, liftRen, rename_tLevel ρ l]
  | .max a b => by simp only [tLevel, rename, renameArgs, liftRen, rename_tLevel ρ a, rename_tLevel ρ b]
  | .imax a b => by simp only [tLevel, rename, renameArgs, liftRen, rename_tLevel ρ a, rename_tLevel ρ b]

theorem rename_tLevels {Γ Δ : Ctx (mm0Sig leanAlphaTheory)} (ρ : Ren (mm0Sig leanAlphaTheory) Γ Δ) :
    ∀ ls : List VLevel, rename (S := S_world) ρ (tLevels ls) = tLevels ls
  | [] => rfl
  | l :: ls => by simp only [tLevels, rename, renameArgs, liftRen, rename_tLevel ρ l, rename_tLevels ρ ls]

theorem rename_tEmpty {Γ Δ : Ctx (mm0Sig leanAlphaTheory)} (ρ : Ren (mm0Sig leanAlphaTheory) Γ Δ) :
    rename (S := S_world) ρ tEmpty = tEmpty := rfl

theorem rename_tPush {Γ Δ : Ctx (mm0Sig leanAlphaTheory)} (ρ : Ren (mm0Sig leanAlphaTheory) Γ Δ)
    (G : GTerm Γ scopeSort) (x A : GTerm Γ exprSort) :
    rename (S := S_world) ρ (tPush G x A) =
      tPush (rename (S := S_world) ρ G) (rename (S := S_world) ρ x) (rename (S := S_world) ρ A) := rfl

theorem rename_tUniv {Γ Δ : Ctx (mm0Sig leanAlphaTheory)} (ρ : Ren (mm0Sig leanAlphaTheory) Γ Δ)
    (l : GTerm Γ levelSort) :
    rename (S := S_world) ρ (tUniv l) = tUniv (rename (S := S_world) ρ l) := rfl

theorem rename_tConst {Γ Δ : Ctx (mm0Sig leanAlphaTheory)} (ρ : Ren (mm0Sig leanAlphaTheory) Γ Δ)
    (c : GTerm Γ nameSort) (ls : GTerm Γ levelsSort) :
    rename (S := S_world) ρ (tConst c ls) =
      tConst (rename (S := S_world) ρ c) (rename (S := S_world) ρ ls) := rfl

theorem rename_tApp {Γ Δ : Ctx (mm0Sig leanAlphaTheory)} (ρ : Ren (mm0Sig leanAlphaTheory) Γ Δ)
    (f a : GTerm Γ exprSort) :
    rename (S := S_world) ρ (tApp f a) =
      tApp (rename (S := S_world) ρ f) (rename (S := S_world) ρ a) := rfl

theorem rename_tLam {Γ Δ : Ctx (mm0Sig leanAlphaTheory)} (ρ : Ren (mm0Sig leanAlphaTheory) Γ Δ)
    (A : GTerm Γ exprSort) (b : GTerm (exprSort :: Γ) exprSort) :
    rename (S := S_world) ρ (tLam A b) =
      tLam (rename (S := S_world) ρ A) (rename (S := S_world) (liftRen ρ [exprSort]) b) := rfl

theorem rename_tPi {Γ Δ : Ctx (mm0Sig leanAlphaTheory)} (ρ : Ren (mm0Sig leanAlphaTheory) Γ Δ)
    (A : GTerm Γ exprSort) (b : GTerm (exprSort :: Γ) exprSort) :
    rename (S := S_world) ρ (tPi A b) =
      tPi (rename (S := S_world) ρ A) (rename (S := S_world) (liftRen ρ [exprSort]) b) := rfl

theorem rename_tEq {Γ Δ : Ctx (mm0Sig leanAlphaTheory)} (ρ : Ren (mm0Sig leanAlphaTheory) Γ Δ)
    (n : GTerm Γ numSort) (G : GTerm Γ scopeSort) (a b A : GTerm Γ exprSort) :
    rename (S := S_world) ρ (tEq n G a b A) =
      tEq (rename (S := S_world) ρ n) (rename (S := S_world) ρ G)
        (rename (S := S_world) ρ a) (rename (S := S_world) ρ b) (rename (S := S_world) ρ A) := rfl

theorem rename_tLookup {Γ Δ : Ctx (mm0Sig leanAlphaTheory)} (ρ : Ren (mm0Sig leanAlphaTheory) Γ Δ)
    (G : GTerm Γ scopeSort) (x A : GTerm Γ exprSort) :
    rename (S := S_world) ρ (tLookup G x A) =
      tLookup (rename (S := S_world) ρ G) (rename (S := S_world) ρ x) (rename (S := S_world) ρ A) := rfl

theorem rename_tSubst {Γ Δ : Ctx (mm0Sig leanAlphaTheory)} (ρ : Ren (mm0Sig leanAlphaTheory) Γ Δ)
    (a : GTerm Γ exprSort) (b : GTerm (exprSort :: Γ) exprSort) (r : GTerm Γ exprSort) :
    rename (S := S_world) ρ (tSubst a b r) =
      tSubst (rename (S := S_world) ρ a) (rename (S := S_world) (liftRen ρ [exprSort]) b)
        (rename (S := S_world) ρ r) := rfl

theorem rename_tInstExpr {Γ Δ : Ctx (mm0Sig leanAlphaTheory)} (ρ : Ren (mm0Sig leanAlphaTheory) Γ Δ)
    (ls : GTerm Γ levelsSort) (a b : GTerm Γ exprSort) :
    rename (S := S_world) ρ (tInstExpr ls a b) =
      tInstExpr (rename (S := S_world) ρ ls) (rename (S := S_world) ρ a) (rename (S := S_world) ρ b) := rfl

/-! ### Signature-level `ContextAlgebra` for `S_world` -/

/-- `ContextAlgebra` over `S_world` using `core.mm0`'s `empty` and `push`. -/
def leanContextAlgebra : ContextAlgebra S_world where
  scopeSort := scopeSort
  empty := .op (.inl (.inl opEmpty)) .nil
  Entry := Unit
  entryArity _ := [([], exprSort), ([], exprSort)]
  push _ :=
    let M : List (MetaArity S_world) := [([], scopeSort), ([], exprSort), ([], exprSort)]
    let slotG : OSLF.Binding.Term (withMetas S_world M) [] scopeSort :=
      .op (.inr (MetaOp.mk (M := M) ⟨0, by decide⟩)) .nil
    let slotX : OSLF.Binding.Term (withMetas S_world M) [] exprSort :=
      .op (.inr (MetaOp.mk (M := M) ⟨1, by decide⟩)) .nil
    let slotA : OSLF.Binding.Term (withMetas S_world M) [] exprSort :=
      .op (.inr (MetaOp.mk (M := M) ⟨2, by decide⟩)) .nil
    .op (.inl (.inl opPush)) (.cons slotG (.cons slotX (.cons slotA .nil)))

theorem scopeCtx_empty_term :
    (ScopeCtx.empty (alg := leanContextAlgebra) (B := emptyFrame S_world)).term =
      freezeTerm (B := B_world) (tEmpty (Γ := [])) := rfl

theorem scopeCtx_weaken_term {Γ : Ctx (mm0Sig leanAlphaTheory)}
    (s : ScopeCtx leanContextAlgebra (emptyFrame S_world) Γ) :
    (ScopeCtx.weaken exprSort s).term =
      weaken (S := signature S_world (emptyFrame S_world).arity) s.term := rfl

theorem scopeCtx_push_term {Γ : Ctx (mm0Sig leanAlphaTheory)}
    (s : ScopeCtx leanContextAlgebra (emptyFrame S_world) Γ)
    (x A : GTerm Γ exprSort) :
    (ScopeCtx.push () s (.cons (freezeTerm (B := B_world) x)
      (.cons (freezeTerm (B := B_world) A) .nil))).term =
      freezeTerm (B := B_world) (tPush (unfreezeTerm (B := B_world) s.term) x A) := by
  simp only [ScopeCtx.term, leanContextAlgebra, Mettapedia.OSLF.Binding.DerivedSigMor.fill,
    Mettapedia.OSLF.Binding.DerivedSigMor.relabel, Mettapedia.OSLF.Binding.DerivedSigMor.relabelArgs,
    Mettapedia.OSLF.Binding.ContextualAssignment.instantiate,
    Mettapedia.OSLF.Binding.ContextualAssignment.instantiateArgs,
    Mettapedia.OSLF.Binding.ContextualAssignment.apply, tPush, freezeTerm, freezeArgs]
  have hsub : ∀ {Δ : Ctx (mm0Sig leanAlphaTheory)} {s' : (signature S_world (emptyFrame S_world).arity).Srt} (t : FTerm Δ s'),
      OSLF.Binding.bind (Mettapedia.OSLF.Binding.ContextualAssignment.joinSub
        (argsToSub (S := signature S_world (emptyFrame S_world).arity) (bs := []) (Γ := Δ) .nil)
        (Mettapedia.OSLF.Binding.ContextualAssignment.weakenSub
          (S := signature S_world (emptyFrame S_world).arity) []
          (fun _ v => OSLF.Binding.Term.var v))) t = t := by
    intro Δ s' t
    have hfun :
        Mettapedia.OSLF.Binding.ContextualAssignment.joinSub
          (argsToSub (S := signature S_world (emptyFrame S_world).arity) (bs := []) (Γ := Δ) .nil)
          (Mettapedia.OSLF.Binding.ContextualAssignment.weakenSub
            (S := signature S_world (emptyFrame S_world).arity) []
            (fun _ v => OSLF.Binding.Term.var v)) =
        fun _ v => OSLF.Binding.Term.var v := by
      funext r v
      simp only [Mettapedia.OSLF.Binding.ContextualAssignment.joinSub,
        Mettapedia.OSLF.Binding.ContextualAssignment.weakenSub, weakenVar, rename]
    rw [hfun, OSLF.Binding.bind_id]
  congr 1
  refine congrArg₂ Args.cons ?_ (congrArg₂ Args.cons ?_ (congrArg₂ Args.cons ?_ rfl))
  · exact (hsub s.term).trans (freezeTerm_unfreezeTerm s.term).symm
  · exact hsub (freezeTerm (B := B_world) x)
  · exact hsub (freezeTerm (B := B_world) A)

/-! ## Section 2: Native-Binder `MM0Site` Engine (`dummySite`, `citeWorldHyp`, `axiomSite`, `groundChecks`) -/

/-- Eliminate a freshly introduced `exprSort` dummy variable via `MM0Site.dummySite`. -/
def applyDummyExpr {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {t : GTerm Γ claimSort}
    (d : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := exprSort :: Γ) (weaken (S := S_world) t))) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P (mkClaimJ t) :=
  let site : (G_LeanAlpha hypsJ).Site :=
    Sum.inl (MM0Site.dummySite Γ exprSort exprSort_dummyAllowed claimHead)
  let σ : OSLF.Binding.ContextualFamily.Assignment ((G_LeanAlpha hypsJ).rule site).frame.arity
      (emptyFrame S_world).arity :=
    fun () => freezeTerm (B := B_world) t
  have hconcl : ((G_LeanAlpha hypsJ).rule site).conclusion.instantiate σ = mkClaimJ t := by
    let F1 : Frame (mm0Sig leanAlphaTheory) := ⟨Unit, fun () => (Γ, claimHead.val)⟩
    let j0 : Judgment (mm0JudgeArity leanAlphaTheory) F1 :=
      ⟨claimHead, Γ, .cons (generator F1.arity ()) .nil⟩
    have h1 := instantiate_liftRuleJudgment (B := B_world) (F := F1) (σ := fun () => t) j0
    refine Eq.trans h1 ?_
    simp only [j0, Judgment.instantiate, instantiateArgs, instantiate_generator, mkClaimJ]
  have hlen : ((G_LeanAlpha hypsJ).rule site).premises.length = 1 := rfl
  have hprem0 :
      (((G_LeanAlpha hypsJ).rule site).premises.get ⟨0, hlen ▸ Nat.zero_lt_one⟩).instantiate σ =
        mkClaimJ (Γ := exprSort :: Γ) (weaken (S := S_world) t) := by
    let F1 : Frame (mm0Sig leanAlphaTheory) := ⟨Unit, fun () => (Γ, claimHead.val)⟩
    let j1 : Judgment (mm0JudgeArity leanAlphaTheory) F1 :=
      ⟨claimHead, exprSort :: Γ,
        .cons (weaken (S := signature (mm0Sig leanAlphaTheory) F1.arity) (generator F1.arity ())) .nil⟩
    have h1 := instantiate_liftRuleJudgment (B := B_world) (F := F1) (σ := fun () => t) j1
    refine Eq.trans h1 ?_
    have h2 : instantiate (S := mm0Sig leanAlphaTheory) (source := F1.arity) (target := B_world.arity)
        (fun () => t) (weaken (S := signature (mm0Sig leanAlphaTheory) F1.arity) (t := exprSort) (generator F1.arity ())) =
        weaken (S := S_world) (t := exprSort) t := by
      change instantiate (S := mm0Sig leanAlphaTheory) (source := F1.arity) (target := B_world.arity)
          (fun () => t) (rename (S := signature (mm0Sig leanAlphaTheory) F1.arity) (fun _ v => v.succ) (generator F1.arity ())) =
        rename (S := S_world) (fun _ v => v.succ) t
      rw [OSLF.Binding.ContextualFamily.instantiate_rename, instantiate_generator]
      rfl
    simp only [j1, Judgment.instantiate, instantiateArgs, mkClaimJ, freezeJudgment, freezeArgs]
    exact congrArg (fun u : GTerm (exprSort :: Γ) claimSort =>
      (⟨claimHead, (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)), .cons (freezeTerm (B := B_world) u) .nil⟩ :
        Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world))) h2
  hconcl ▸ DerivFrom.rule site σ fun p => by
    have hp : p = ⟨0, hlen ▸ Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp (hlen ▸ p.isLt))
    rw [hp]
    exact hprem0.symm ▸ d

/-- Cite local world hypothesis `i` from `hypsJ` at weakened context `Δ ++ (hypsJ.get i).context`. -/
def citeWorldHyp {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    (i : Fin hypsJ.length) (Δ : Ctx (mm0Sig leanAlphaTheory)) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (weakenJudgment (S := S_world) Δ (freezeJudgment (hypsJ.get i))) :=
  let emptyAssign : OSLF.Binding.ContextualFamily.Assignment
      (emptyFrame S_world).arity (emptyFrame S_world).arity :=
    fun p => PEmpty.elim p
  have hid :
      (weakenJudgment (S := S_world) Δ (freezeJudgment (hypsJ.get i))).instantiate emptyAssign =
        weakenJudgment (S := S_world) Δ (freezeJudgment (hypsJ.get i)) := by
    cases hypsJ.get i with
    | mk hd ctx args =>
        simp only [weakenJudgment, freezeJudgment, Judgment.instantiate]
        congr 1
        rw [← freezeArgs_rename, instantiateArgs_freezeArgs_empty]
  let step : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (((G_LeanAlpha hypsJ).rule (Sum.inr (i, Δ))).conclusion.instantiate emptyAssign) :=
    @DerivFrom.rule S_world (MM0Head leanAlphaTheory) (mm0JudgeArity leanAlphaTheory)
      (G_LeanAlpha hypsJ) (emptyFrame S_world) P (Sum.inr (i, Δ)) emptyAssign (fun p => Fin.elim0 p)
  hid ▸ step

/-! ### Renamings into `allowedVarsIdx` (zero context casts!) -/

/-- Insert one `exprSort` variable at position `Δ₁.length` in `Δ₁ ++ Δ₂`. -/
def weakenAt : (Δ₁ : Ctx (mm0Sig leanAlphaTheory)) → {Δ₂ : Ctx (mm0Sig leanAlphaTheory)} →
    Ren (mm0Sig leanAlphaTheory) (Δ₁ ++ Δ₂) (Δ₁ ++ (exprSort :: Δ₂ : Ctx (mm0Sig leanAlphaTheory)))
  | [], _, _, v => .succ v
  | _ :: _, _, _, .zero => .zero
  | _ :: Δ₁, _, s, .succ v => .succ (weakenAt Δ₁ s v)

theorem weakenAt_ne_weakenVar :
    ∀ (Δ₁ : Ctx (mm0Sig leanAlphaTheory)) {Δ₂ : Ctx (mm0Sig leanAlphaTheory)}
      {s : MM0Sort leanAlphaTheory} (v : Var (Δ₁ ++ Δ₂) s),
      sameVar (S := mm0Sig leanAlphaTheory)
        (weakenVar (S := mm0Sig leanAlphaTheory) Δ₁ (Var.zero : Var (exprSort :: Δ₂ : Ctx (mm0Sig leanAlphaTheory)) exprSort))
        (weakenAt Δ₁ s v) = false
  | [], _, _, _ => rfl
  | _ :: _, _, _, .zero => rfl
  | _ :: Δ₁, _, _, .succ v => weakenAt_ne_weakenVar Δ₁ v

theorem weakenAt_nil {Δ₂ : Ctx (mm0Sig leanAlphaTheory)} :
    weakenAt [] (Δ₂ := Δ₂) = fun _ v => Var.succ v := rfl

/-- Single-variable substitution replacing `.zero : Var (exprSort :: Δ) exprSort` by `a : GTerm Δ exprSort`. -/
def sub0 {Δ : Ctx (mm0Sig leanAlphaTheory)} (a : GTerm Δ exprSort) :
    OSLF.Binding.Sub S_world (exprSort :: Δ : Ctx (mm0Sig leanAlphaTheory)) Δ
  | _, .zero => a
  | _, .succ v => .var v

/-- Substitution replacing `weakenVar Δ₁ .zero` in `Δ₁ ++ exprSort :: Δ₂` by `rename (weakenBy Δ₁) a`. -/
abbrev substAt (Δ₁ : Ctx (mm0Sig leanAlphaTheory)) {Δ₂ : Ctx (mm0Sig leanAlphaTheory)}
    (a : GTerm Δ₂ exprSort) :
    OSLF.Binding.Sub S_world (Δ₁ ++ (exprSort :: Δ₂ : Ctx (mm0Sig leanAlphaTheory))) (Δ₁ ++ Δ₂) :=
  liftSub (S := S_world) (sub0 a) Δ₁

theorem substAt_weakenAt :
    ∀ (Δ₁ : Ctx (mm0Sig leanAlphaTheory)) {Δ₂ : Ctx (mm0Sig leanAlphaTheory)}
      (a : GTerm Δ₂ exprSort) {s : MM0Sort leanAlphaTheory} (v : Var (Δ₁ ++ Δ₂) s),
      substAt Δ₁ a s (weakenAt Δ₁ s v) = OSLF.Binding.Term.var (S := S_world) v
  | [], _, _, _, _ => rfl
  | _ :: _, _, _, _, .zero => rfl
  | _ :: Δ₁, _, a, _, .succ v =>
      congrArg (rename (S := S_world) (fun _ w => w.succ)) (substAt_weakenAt Δ₁ a v)

theorem bind_substAt_rename_weakenAt (Δ₁ : Ctx (mm0Sig leanAlphaTheory))
    {Δ₂ : Ctx (mm0Sig leanAlphaTheory)} (a : GTerm Δ₂ exprSort)
    {s : S_world.Srt} (t : GTerm (Δ₁ ++ Δ₂) s) :
    OSLF.Binding.bind (S := S_world) (substAt Δ₁ a) (rename (S := S_world) (weakenAt Δ₁) t) = t := by
  rw [OSLF.Binding.bind_rename]
  have hid : (fun s' v => substAt Δ₁ a s' (weakenAt Δ₁ s' v)) = fun _ v => OSLF.Binding.Term.var (S := S_world) v :=
    funext fun s' => funext fun v => substAt_weakenAt Δ₁ a v
  rw [hid, OSLF.Binding.bind_id]

theorem substAt_target (Δ₁ : Ctx (mm0Sig leanAlphaTheory)) {Δ₂ : Ctx (mm0Sig leanAlphaTheory)}
    (a : GTerm Δ₂ exprSort) :
    substAt Δ₁ a exprSort (weakenVar (S := mm0Sig leanAlphaTheory) Δ₁ .zero) =
      rename (S := S_world) (weakenBy (S := mm0Sig leanAlphaTheory) Δ₁) a := by
  induction Δ₁ with
  | nil => exact (OSLF.Binding.rename_id a).symm
  | cons s₀ Δ₁ ih =>
      exact (congrArg (rename (S := S_world) (fun _ w => w.succ)) ih).trans
        (OSLF.Binding.rename_comp (S := S_world) _ _ a)

/-- Renaming used when reading a regular metavariable under 1 bound variable `v₀`:
sends `v₀` to `.zero` and every `w ≠ v₀` to `.succ w`. -/
def bindOrWeaken {Γ : Ctx (mm0Sig leanAlphaTheory)} (v₀ : Var Γ exprSort) :
    Ren (mm0Sig leanAlphaTheory) Γ (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)) :=
  fun _ w =>
    if h : sameVar (S := mm0Sig leanAlphaTheory) v₀ w = true then
      (sameVar_eq h).1 ▸ Var.zero
    else
      .succ w

theorem bindOrWeaken_self {Γ : Ctx (mm0Sig leanAlphaTheory)} (v₀ : Var Γ exprSort) :
    bindOrWeaken v₀ exprSort v₀ = .zero := by
  unfold bindOrWeaken
  split
  · rfl
  · rename_i h; exact absurd (sameVar_self (S := mm0Sig leanAlphaTheory) v₀) h

theorem bindOrWeaken_ne {Γ : Ctx (mm0Sig leanAlphaTheory)} (v₀ : Var Γ exprSort)
    {s : MM0Sort leanAlphaTheory} (w : Var Γ s) (hne : sameVar (S := mm0Sig leanAlphaTheory) v₀ w = false) :
    bindOrWeaken v₀ s w = .succ w := by
  simp only [bindOrWeaken, hne, Bool.false_eq_true, ↓reduceDIte]

theorem bindOrWeaken_zero_eq_liftRen {Δ : Ctx (mm0Sig leanAlphaTheory)} :
    bindOrWeaken (Γ := (exprSort :: Δ : Ctx (mm0Sig leanAlphaTheory))) .zero =
      liftRen (Srt := (mm0Sig leanAlphaTheory).Srt) (fun _ v => Var.succ v) [exprSort] := by
  funext s w
  cases w with
  | zero => rfl
  | succ w' => simp only [bindOrWeaken, sameVar, Bool.false_eq_true, ↓reduceDIte]; rfl

theorem bindOrWeaken_zero_weakenAt {Δ₁ Δ₂ : Ctx (mm0Sig leanAlphaTheory)} :
    (fun s w => bindOrWeaken (Γ := (exprSort :: (Δ₁ ++ (exprSort :: Δ₂ : Ctx (mm0Sig leanAlphaTheory))) : Ctx (mm0Sig leanAlphaTheory))) .zero s
      (weakenAt (exprSort :: Δ₁ : Ctx (mm0Sig leanAlphaTheory)) s w)) =
      liftRen (Srt := (mm0Sig leanAlphaTheory).Srt) (fun s w => (weakenAt Δ₁ (Δ₂ := Δ₂) s w).succ) [exprSort] := by
  funext s w
  cases w with
  | zero => rfl
  | succ w' => rfl

theorem findInListVar_allowed_exists {Γ Δ : Ctx (mm0Sig leanAlphaTheory)}
    (forbid : List (Σ s : MM0Sort leanAlphaTheory, Var Γ s))
    (ρ : Ren (mm0Sig leanAlphaTheory) Δ Γ)
    (hAvoid : ∀ s (v : Var Δ s), ∀ f ∈ forbid, sameVar (S := mm0Sig leanAlphaTheory) f.2 (ρ s v) = false)
    (s : MM0Sort leanAlphaTheory) (v : Var Δ s) :
    ∃ sv', findInListVar (S := mm0Sig leanAlphaTheory) (allowedVarsIdx (S := mm0Sig leanAlphaTheory) forbid) ⟨s, ρ s v⟩ = some sv' := by
  obtain ⟨pos, _, hzip⟩ := mem_ctxVars_zipIdx (S := mm0Sig leanAlphaTheory) (ρ s v)
  have hall : ((⟨s, ρ s v⟩ : Σ s', Var Γ s'), pos) ∈ allowedVarsIdx (S := mm0Sig leanAlphaTheory) forbid := by
    refine List.mem_filter.mpr ⟨hzip, ?_⟩
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro htrue
    obtain ⟨f, hf, hsame⟩ := List.any_eq_true.mp htrue
    rw [hAvoid s v f hf] at hsame
    cases hsame
  exact findInListVar_mem hall

/-- Computable renaming from `Δ` into `(allowedVarsIdx forbid).map (·.1.1)` for any `ρ : Ren Δ Γ`
avoiding `forbid`. Avoids all context-equality casts! -/
def toAllowedRen {Γ Δ : Ctx (mm0Sig leanAlphaTheory)}
    (forbid : List (Σ s : MM0Sort leanAlphaTheory, Var Γ s))
    (ρ : Ren (mm0Sig leanAlphaTheory) Δ Γ)
    (hAvoid : ∀ s (v : Var Δ s), ∀ f ∈ forbid, sameVar (S := mm0Sig leanAlphaTheory) f.2 (ρ s v) = false) :
    Ren (mm0Sig leanAlphaTheory) Δ ((allowedVarsIdx (S := mm0Sig leanAlphaTheory) forbid).map fun p => p.1.1) :=
  fun s v =>
    match hfind : findInListVar (S := mm0Sig leanAlphaTheory) (allowedVarsIdx (S := mm0Sig leanAlphaTheory) forbid) ⟨s, ρ s v⟩ with
    | none => False.elim (by obtain ⟨_, h⟩ := findInListVar_allowed_exists forbid ρ hAvoid s v; rw [hfind] at h; cases h)
    | some ⟨s', v'⟩ =>
        have hs : s' = s := by
          have := listVarRen_findInListVar (S := mm0Sig leanAlphaTheory) (allowedVarsIdx (S := mm0Sig leanAlphaTheory) forbid) ⟨s, ρ s v⟩ s' v' hfind
          exact congrArg Sigma.fst this
        hs ▸ v'

theorem listVarRen_toAllowedRen {Γ Δ : Ctx (mm0Sig leanAlphaTheory)}
    (forbid : List (Σ s : MM0Sort leanAlphaTheory, Var Γ s))
    (ρ : Ren (mm0Sig leanAlphaTheory) Δ Γ)
    (hAvoid : ∀ s (v : Var Δ s), ∀ f ∈ forbid, sameVar (S := mm0Sig leanAlphaTheory) f.2 (ρ s v) = false)
    (s : MM0Sort leanAlphaTheory) (v : Var Δ s) :
    listVarRen (S := mm0Sig leanAlphaTheory) (allowedVarsIdx (S := mm0Sig leanAlphaTheory) forbid) s
      (toAllowedRen forbid ρ hAvoid s v) = ρ s v := by
  unfold toAllowedRen
  split
  · rename_i hfind
    obtain ⟨_, h⟩ := findInListVar_allowed_exists forbid ρ hAvoid s v
    rw [hfind] at h; cases h
  · rename_i s' v' hfind
    have heq := listVarRen_findInListVar (S := mm0Sig leanAlphaTheory) (allowedVarsIdx (S := mm0Sig leanAlphaTheory) forbid) ⟨s, ρ s v⟩ s' v' hfind
    have hs : s' = s := congrArg Sigma.fst heq
    subst hs
    exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2

theorem rename_listVarRen_toAllowedRen {Γ Δ : Ctx (mm0Sig leanAlphaTheory)}
    (forbid : List (Σ s : MM0Sort leanAlphaTheory, Var Γ s))
    (ρ : Ren (mm0Sig leanAlphaTheory) Δ Γ)
    (hAvoid : ∀ s (v : Var Δ s), ∀ f ∈ forbid, sameVar (S := mm0Sig leanAlphaTheory) f.2 (ρ s v) = false)
    {s : S_world.Srt} (t : GTerm Δ s) :
    rename (S := S_world) (fun s' v' => listVarRen (S := mm0Sig leanAlphaTheory) (allowedVarsIdx (S := mm0Sig leanAlphaTheory) forbid) s' v')
      (rename (S := S_world) (fun s' v' => toAllowedRen forbid ρ hAvoid s' v') t) =
      rename (S := S_world) (fun s' v' => ρ s' v') t := by
  rw [OSLF.Binding.rename_comp]
  congr 1
  funext s' v
  exact listVarRen_toAllowedRen forbid ρ hAvoid s' v

/-! ### Generic `axiomRule?` evaluation engine (works for all 82 axioms at any symbolic `Γ`) -/

/-- Structural inversion for `ReadsTerm` on a concrete term application `Preterm.applyArgs (.term op.id) args`. -/
theorem readsTerm_applyArgs_inv {T : Theory} {B : Frame (mm0Sig T)}
    {regMap : RegMap T B} {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {s : MM0Sort T} (op : MM0Op T s) {args : List Preterm}
    {bargs : List (Nat × Nat × MM0Sort T)} {rargs : List (Finset Nat × Preterm)}
    {t : OSLF.Binding.Term (signature (mm0Sig T) B.arity) Γ s}
    (hb : collectBoundArgs T 0 op.decl.arguments args = some bargs)
    (hr : collectRegularArgs op.decl op.decl.arguments args = some rargs)
    (hread : ReadsTerm regMap env (Preterm.applyArgs (.term op.id) args) s t) :
    ∃ gargs, t = .op (.inl op) gargs ∧ ReadsArgs regMap env op.decl bargs op.arity rargs gargs := by
  generalize he : Preterm.applyArgs (.term op.id) args = e at hread
  cases hread with
  | bvar =>
      have := congrArg spine he
      rw [spine_applyArgs_term, spine_var] at this
      cases this
  | rvar =>
      have := congrArg spine he
      rw [spine_applyArgs_term, spine_var] at this
      cases this
  | @term _ _ _ op' args' bargs' rargs' gargs hb' hr' hargs' =>
      have hsp := (spine_applyArgs_term op.id args).symm.trans
        ((congrArg spine he).trans (spine_applyArgs_term op'.id args'))
      simp only [Prod.mk.injEq, Preterm.term.injEq] at hsp
      obtain ⟨hid, rfl⟩ := hsp
      have hop : op' = op := by
        rcases op with ⟨id1, d1, hf1, hs1, a1, ha1⟩
        rcases op' with ⟨id2, d2, hf2, hs2, a2, ha2⟩
        simp only at hid
        subst hid
        have hdecl : d2 = d1 := Option.some.inj (hf2.symm.trans hf1)
        subst hdecl
        have har : a2 = a1 := Option.some.inj (ha2.symm.trans ha1)
        subst har
        rfl
      subst hop
      have hbeq : bargs' = bargs := Option.some.inj (hb'.symm.trans hb)
      have hreq : rargs' = rargs := Option.some.inj (hr'.symm.trans hr)
      subst hbeq; subst hreq
      exact ⟨gargs, rfl, hargs'⟩

/-- Generic `bind (argsToSub vargs) t = rename ρ t` when every element of `vargs` is `.var (ρ _ v)`. -/
theorem bind_argsToSub_of_lookupVarArgs {T : Theory} {B : Frame (mm0Sig T)}
    {Γ Δ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Δ}
    {depIdxs : List Nat}
    {vargs : Args (signature (mm0Sig T) B.arity) (Γ.map fun s => ([], s)) Δ}
    (hlk : lookupVarArgs (S := mm0Sig T) (decl := B.arity) env Γ depIdxs = some vargs)
    (ρ : Ren (mm0Sig T) Γ Δ)
    (hmatch : ∀ (p : Nat) (s : MM0Sort T) (v : Var Γ s) (d : Nat),
      (ctxVars Γ)[p]? = some ⟨s, v⟩ → depIdxs[p]? = some d → env d = some ⟨s, ρ s v⟩) :
    ∀ {s : (signature (mm0Sig T) B.arity).Srt} (t : OSLF.Binding.Term (signature (mm0Sig T) B.arity) Γ s),
      OSLF.Binding.bind (S := signature (mm0Sig T) B.arity) (argsToSub vargs) t =
        rename (S := signature (mm0Sig T) B.arity) ρ t := by
  have hsub : argsToSub vargs = fun s' v => .var (ρ s' v) := by
    funext s' v
    induction Γ generalizing depIdxs with
    | nil => exact nomatch v
    | cons s0 Γ' ih =>
        cases depIdxs with
        | nil => simp [lookupVarArgs] at hlk
        | cons d0 ds =>
            simp only [lookupVarArgs, Bind.bind, Option.bind] at hlk
            cases hd0 : env d0 with
            | none => simp [hd0] at hlk
            | some sv0 =>
                rcases sv0 with ⟨s0', v0⟩
                simp only [hd0] at hlk
                split at hlk
                · rename_i hs0; cases hs0
                  cases hrest : lookupVarArgs (S := mm0Sig T) (decl := B.arity) env Γ' ds with
                  | none => simp [hrest] at hlk
                  | some rest =>
                      simp only [hrest, Option.some.injEq] at hlk
                      subst vargs
                      cases v with
                      | zero =>
                          have h0 := hmatch 0 s' .zero d0 rfl rfl
                          have heq : (⟨s', v0⟩ : Σ r, Var Δ r) = ⟨s', ρ s' .zero⟩ :=
                            Option.some.inj (hd0.symm.trans h0)
                          exact congrArg OSLF.Binding.Term.var (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
                      | succ v' =>
                          exact ih hrest (fun s'' w => ρ s'' (.succ w))
                            (fun p s'' w d hcv hdp => by
                              have hcv' : (ctxVars (s0 :: Γ'))[p + 1]? = some ⟨s'', .succ w⟩ := by
                                simp only [ctxVars, List.getElem?_cons_succ, List.getElem?_map, hcv, Option.map_some]
                              exact hmatch (p + 1) s'' (.succ w) d hcv' hdp) v'
                · simp at hlk
  intro s t
  rw [hsub, OSLF.Binding.bind_var_eq_rename]

/-- Canonical frame, ambient `VarEnv`, and `RegMap` produced by `axiomRule?` from `regEntries`. -/
abbrev axFrame {T : Theory} {Γ : Ctx (mm0Sig T)}
    (regEntries : List (Nat × List ((Σ s : MM0Sort T, Var Γ s) × Nat) × MM0Sort T)) :
    Frame (mm0Sig T) :=
  ⟨Fin regEntries.length, fun k => ((regEntries.get k).2.1.map fun p => p.1.1, (regEntries.get k).2.2)⟩

def axEnv0 {T : Theory} (ax : TheoremDecl) {Γ : Ctx (mm0Sig T)}
    (bMap : List (Nat × Σ s : MM0Sort T, Var Γ s)) : VarEnv (mm0Sig T) Γ :=
  fun i => if i < ax.arguments.length then bMap.lookup i else (ctxVars Γ)[i - ax.arguments.length]?

def axRegMap {T : Theory} (ax : TheoremDecl) {Γ : Ctx (mm0Sig T)}
    (bMap : List (Nat × Σ s : MM0Sort T, Var Γ s))
    (regEntries : List (Nat × List ((Σ s : MM0Sort T, Var Γ s) × Nat) × MM0Sort T)) :
    RegMap T (axFrame regEntries) :=
  fun j =>
    match regEntries.findFinIdx? (fun e => e.1 == j) with
    | none => none
    | some k =>
        some ⟨k, (regEntries.get k).2.1.map fun (v, pos) =>
          match bMap.find? (fun p => sameVar p.2.2 v.2) with
          | some (u, _) => u
          | none => ax.arguments.length + pos⟩

/-- Shared specification predicate for `axiomRule?` at any `T`, `ax`, `Γ`, `assign`, `hHead`. -/
abbrev AxiomRuleSpec (T : Theory) (ax : TheoremDecl) (Γ : Ctx (mm0Sig T))
    (assign : BoundAssign T ax Γ) (hHead : MM0Head T) : Prop :=
  ∃ (regEntries : List (Nat × List ((Σ s : MM0Sort T, Var Γ s) × Nat) × MM0Sort T))
    (tC : OSLF.Binding.Term (signature (mm0Sig T) (axFrame regEntries).arity) Γ hHead.val)
    (premsF : List (Judgment (mm0JudgeArity T) (axFrame regEntries))),
    (regularPositions ax.arguments).mapM (axRegEntryFn T ax Γ assign.bMap) = some regEntries ∧
    regEntries.map Prod.fst = regularPositions ax.arguments ∧
    (∀ e ∈ regEntries, ∃ s deps, ax.arguments[e.1]? = some (.regular s deps) ∧
      e.2.2.val = s ∧
      e.2.1 = allowedVarsIdx (S := mm0Sig T)
        ((boundPositions ax.arguments).filterMap fun u => if u ∈ deps then none else assign.bMap.lookup u)) ∧
    ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) ax.conclusion hHead.val tC ∧
    List.Forall₂
      (fun (premJ : Judgment (mm0JudgeArity T) (axFrame regEntries)) (h : Preterm) =>
        ∃ (t : OSLF.Binding.Term (signature (mm0Sig T) (axFrame regEntries).arity) Γ premJ.head.val),
          premJ = ⟨premJ.head, Γ, .cons t .nil⟩ ∧
          ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) h premJ.head.val t)
      premsF ax.hypotheses ∧
    axiomRule? T ax Γ assign.bMap hHead =
      some ⟨axFrame regEntries, premsF, ⟨hHead, Γ, .cons tC .nil⟩⟩

/-- Polymorphic version of `axiomRule?_of_boundAssign` (keeps `T` abstract so `change` in
`axiomRule?` never unfolds concrete `sortSignature`). -/
theorem axiomRule?_of_boundAssign_gen {T : Theory} (hwf : tableWF T = true) {id : Nat} {ax : TheoremDecl}
    (hfound : T.theoremSignature id = some ax)
    (Γ : Ctx (mm0Sig T)) (assign : BoundAssign T ax Γ) (hHead : MM0Head T)
    (hconclType : Preterm.HasType T.termSignature ax.arguments ax.conclusion [] hHead.val.val) :
    AxiomRuleSpec T ax Γ assign hHead := by
  have haxAdm : TheoremDecl.Admissible T.sortSignature T.termSignature ax :=
    tableWF_thm hwf hfound
  obtain ⟨regEntries, hregEntries, hregFst, hregSpec⟩ :=
    mapM_axRegEntries_of_wf haxAdm.context assign.bMap (regularPositions ax.arguments)
      (fun j hj => (mem_regularPositions_iff ax.arguments j).mp hj)
  let F : Frame (mm0Sig T) :=
    ⟨Fin regEntries.length,
     fun k => ((regEntries.get k).2.1.map fun p => p.1.1, (regEntries.get k).2.2)⟩
  let env0 : VarEnv (mm0Sig T) Γ := fun i =>
    if i < ax.arguments.length then assign.bMap.lookup i
    else (ctxVars Γ)[i - ax.arguments.length]?
  let regMapF : RegMap T F := fun j =>
    match regEntries.findFinIdx? (fun e => e.1 == j) with
    | none => none
    | some k =>
        let allowed := (regEntries.get k).2.1
        let depIdxs := allowed.map fun (v, pos) =>
          match assign.bMap.find? (fun p => sameVar p.2.2 v.2) with
          | some (u, _) => u
          | none => ax.arguments.length + pos
        some ⟨k, depIdxs⟩
  have haxSorts : ∀ b ∈ ax.arguments, (T.sortSignature b.sort).isSome = true := by
    intro b hb
    obtain ⟨i, hilt, rfl⟩ := List.mem_iff_getElem.mp hb
    obtain ⟨⟨info, hinfo⟩, _⟩ := context_wf_getElem? haxAdm.context (List.getElem?_eq_getElem hilt)
    simp [hinfo]
  have hF_bd : ∀ i s0, ax.arguments[i]? = some (.bound s0) →
      ∃ ms v, ms.val = s0 ∧ env0 i = some ⟨ms, v⟩ := by
    intro i s0 hi
    have hilt : i < ax.arguments.length := (List.getElem?_eq_some_iff.mp hi).1
    have hmem : i ∈ boundPositions ax.arguments := (mem_boundPositions_iff _ i).mpr ⟨s0, hi⟩
    obtain ⟨ms, v, hlk, hs⟩ := assign.covers i hmem
    simp only [hi, Option.map_some, Binder.sort, Option.some.injEq] at hs
    exact ⟨ms, v, hs.symm, by simp only [env0, hilt, ↓reduceIte]; exact hlk⟩
  have hF_bdSort : ∀ i ms v, env0 i = some ⟨ms, v⟩ →
      ∀ s0, ax.arguments[i]? = some (.bound s0) → ms.val = s0 := by
    intro i ms v hv s0 hi
    obtain ⟨ms', v', hms', hv'⟩ := hF_bd i s0 hi
    have h1 : (⟨ms, v⟩ : Σ s : MM0Sort T, Var Γ s) = ⟨ms', v'⟩ :=
      Option.some.inj (hv.symm.trans hv')
    cases h1; exact hms'
  have hF_regNone : ∀ j s0 deps, ax.arguments[j]? = some (.regular s0 deps) → env0 j = none := by
    intro j s0 deps hj
    have hjlt : j < ax.arguments.length := (List.getElem?_eq_some_iff.mp hj).1
    simp only [env0, hjlt, ↓reduceIte]
    cases hlk : assign.bMap.lookup j with
    | none => exact hlk
    | some _ =>
        have hmem := assign.onlyBound j (by simp [hlk])
        obtain ⟨s', hs'⟩ := (mem_boundPositions_iff _ j).mp hmem
        rw [hj] at hs'; cases hs'
  have hF_regOk : ∀ j s0 deps, ax.arguments[j]? = some (.regular s0 deps) →
      ∃ (k : F.Names) (depIdxs : List Nat),
        regMapF j = some ⟨k, depIdxs⟩ ∧ (F.arity k).2.val = s0 ∧
        List.Forall₂ (fun s' d => ∃ v, env0 d = some ⟨s', v⟩) (F.arity k).1 depIdxs := by
    intro j s0 deps hj
    have hjMem : j ∈ regEntries.map Prod.fst := by
      rw [hregFst]; exact (mem_regularPositions_iff _ j).mpr ⟨s0, deps, hj⟩
    obtain ⟨k, hk, hgk⟩ := findFinIdx?_eq_some_of_nodup hjMem
    obtain ⟨s', deps', hj', hs', hallow⟩ := hregSpec (regEntries.get k) (List.get_mem regEntries k)
    rw [hgk] at hj'
    have hEq : Binder.regular s' deps' = Binder.regular s0 deps := Option.some.inj (hj'.symm.trans hj)
    cases hEq
    refine ⟨k, (regEntries.get k).2.1.map (fun (v, pos) =>
        match assign.bMap.find? (fun p => sameVar p.2.2 v.2) with
        | some (u, _) => u
        | none => ax.arguments.length + pos), by simp [regMapF, hk], hs', ?_⟩
    change List.Forall₂ (fun s' d => ∃ v, env0 d = some ⟨s', v⟩)
      ((regEntries.get k).2.1.map fun p => p.1.1)
      ((regEntries.get k).2.1.map fun (v, pos) =>
        match assign.bMap.find? (fun p => sameVar p.2.2 v.2) with
        | some (u, _) => u
        | none => ax.arguments.length + pos)
    have hallAllowed : ∀ p ∈ (regEntries.get k).2.1, (ctxVars Γ)[p.2]? = some p.1 := by
      intro p hp
      rw [hallow] at hp
      exact List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp hp).1
    generalize (regEntries.get k).2.1 = L at hallAllowed ⊢
    induction L with
    | nil => exact .nil
    | cons p ps ihL =>
        rcases p with ⟨⟨s1, w1⟩, pos1⟩
        refine .cons ?_ (ihL (fun q hq => hallAllowed q (List.mem_cons_of_mem _ hq)))
        cases hfind : assign.bMap.find? (fun q => sameVar q.2.2 w1) with
        | none =>
            have hcv := hallAllowed (⟨s1, w1⟩, pos1) List.mem_cons_self
            refine ⟨w1, ?_⟩
            simp only [hfind, env0, Nat.not_lt.mpr (Nat.le_add_right ax.arguments.length pos1),
              ↓reduceIte, Nat.add_sub_cancel_left]
            exact hcv
        | some qu =>
            rcases qu with ⟨u, ⟨su, vu⟩⟩
            have hsame : sameVar vu w1 = true :=
              List.find?_some (p := fun q : Nat × (Σ s : MM0Sort T, Var Γ s) => sameVar q.2.2 w1) hfind
            have hmemU : (u, ⟨su, vu⟩) ∈ assign.bMap := List.mem_of_find?_eq_some hfind
            have hlkU : assign.bMap.lookup u = some ⟨su, vu⟩ := lookup_of_mem_nodup assign.nodup hmemU
            have huBound : u ∈ boundPositions ax.arguments := assign.onlyBound u (by simp [hlkU])
            obtain ⟨_, huCtx⟩ := (mem_boundPositions_iff _ u).mp huBound
            have hult : u < ax.arguments.length := (List.getElem?_eq_some_iff.mp huCtx).1
            obtain ⟨rfl, heq⟩ := sameVar_eq hsame
            cases heq
            exact ⟨vu, by simp only [hfind, env0, hult, ↓reduceIte]; exact hlkU⟩
  obtain ⟨msC, tC, hmsC, hreadC⟩ := ReadsTerm.of_hasType_gen hwf haxSorts
    (GSLTPresentation.pretermSize ax.conclusion) (Nat.le_refl _) hF_bd hF_bdSort hF_regNone hF_regOk hconclType
  have hmsCEq : msC = hHead.val := Subtype.ext hmsC
  subst hmsCEq
  have hreadJConcl : readJudgment regMapF env0 hHead ax.conclusion =
      some ⟨hHead, Γ, .cons tC .nil⟩ :=
    (readJudgment_eq_some_iff regMapF env0 hHead ax.conclusion _).mpr ⟨tC, hreadC, rfl⟩
  let premFn : Preterm → Option (Judgment (mm0JudgeArity T) F) := fun h => do
    let ⟨s, t⟩ ← readTerm regMapF env0 h
    match hss : T.sortSignature s.val with
    | none => none
    | some info =>
        if hp : info.provable = true then
          some (⟨⟨s, ⟨info, hss, hp⟩⟩, Γ, .cons t .nil⟩ : Judgment (mm0JudgeArity T) F)
        else none
  have hreadHyps :
      ∀ (hs : List Preterm),
        (∀ h ∈ hs, Preterm.IsStatement T.sortSignature T.termSignature ax.arguments h) →
        ∃ prems : List (Judgment (mm0JudgeArity T) F),
          hs.mapM premFn = some prems ∧
          List.Forall₂
            (fun (premJ : Judgment (mm0JudgeArity T) F) (h : Preterm) =>
              ∃ (t : OSLF.Binding.Term (signature (mm0Sig T) F.arity) Γ premJ.head.val),
                premJ = ⟨premJ.head, Γ, .cons t .nil⟩ ∧ ReadsTerm regMapF env0 h premJ.head.val t)
            prems hs := by
    intro hs
    induction hs with
    | nil => intro _; exact ⟨[], rfl, .nil⟩
    | cons h hs ih =>
        intro hall
        obtain ⟨s0, info0, ht0, hinfo0, hprov0⟩ := hall h List.mem_cons_self
        obtain ⟨ms0, t0, hms0, hread0⟩ := ReadsTerm.of_hasType_gen hwf haxSorts
          (GSLTPresentation.pretermSize h) (Nat.le_refl _) hF_bd hF_bdSort hF_regNone hF_regOk ht0
        have hrt0 : readTerm regMapF env0 h = some ⟨ms0, t0⟩ :=
          (readTerm_eq_some_iff regMapF env0 h ms0 t0).mpr hread0
        have hinfoMs : T.sortSignature ms0.val = some info0 := hms0.symm ▸ hinfo0
        obtain ⟨rest, hrest, hfaRest⟩ := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
        let p0 : Judgment (mm0JudgeArity T) F := ⟨⟨ms0, ⟨info0, hinfoMs, hprov0⟩⟩, Γ, .cons t0 .nil⟩
        refine ⟨p0 :: rest, ?_, .cons ⟨t0, rfl, hread0⟩ hfaRest⟩
        rw [List.mapM_cons]
        have hstep : premFn h = some p0 := by
          simp only [premFn, hrt0, Bind.bind, Option.bind]
          split
          · rename_i hn; rw [hinfoMs] at hn; cases hn
          · rename_i info' hi'
            have heq : info' = info0 := Option.some.inj (hi'.symm.trans hinfoMs)
            subst heq
            simp only [hprov0, ↓reduceDIte]
            rfl
        rw [hstep, hrest]; rfl
  obtain ⟨premsF, hpremsMap, hpremsFA⟩ := hreadHyps ax.hypotheses haxAdm.hypotheses
  let rule : ContextualInference (mm0JudgeArity T) := ⟨F, premsF, ⟨hHead, Γ, .cons tC .nil⟩⟩
  have hrmEq : regMapF = axRegMap ax assign.bMap regEntries := rfl
  have henvEq : env0 = axEnv0 ax assign.bMap := rfl
  refine ⟨regEntries, tC, premsF, hregEntries, hregFst, hregSpec,
    hrmEq ▸ henvEq ▸ hreadC, hrmEq ▸ henvEq ▸ hpremsFA, ?_⟩
  unfold axiomRule?
  change (match (regularPositions ax.arguments).mapM (axRegEntryFn T ax Γ assign.bMap) with
    | none => none | some regEntries => _) = some rule
  rw [hregEntries]
  dsimp only
  change (match (do
      let concl ← readJudgment regMapF env0 hHead ax.conclusion
      let prems ← ax.hypotheses.mapM premFn
      pure (concl, prems)) with
    | none => none
    | some (concl, prems) => some ⟨F, prems, concl⟩) = some rule
  rw [hreadJConcl, hpremsMap]
  rfl

/-- For ANY `id`, `ax` with `leanAlphaTheory.theoremSignature id = some ax` and ANY `BoundAssign`
at ANY symbolic `Γ`, `axiomRule? leanAlphaTheory ax Γ assign.bMap claimHead` is `some` and packages
the exact `regEntries`, `F`, `env0`, `regMapF`, conclusion reading `tC`, and premise readings `premsF`. -/
theorem axiomRule?_of_boundAssign {id : Nat} {ax : TheoremDecl}
    (hfound : leanAlphaTheory.theoremSignature id = some ax)
    (Γ : Ctx (mm0Sig leanAlphaTheory))
    (assign : BoundAssign leanAlphaTheory ax Γ) :
    AxiomRuleSpec leanAlphaTheory ax Γ assign claimHead := by
  have haxAdm : TheoremDecl.Admissible leanAlphaTheory.sortSignature leanAlphaTheory.termSignature ax :=
    tableWF_thm leanAlphaTheory_tableWF hfound
  obtain ⟨conclSort, conclInfo, hconclType, hconclInfo, hconclProv⟩ := haxAdm.conclusion
  have hconclClaim : conclSort = claimSortIdx := leanAlpha_provable_sort_eq_claim hconclInfo hconclProv
  subst hconclClaim
  exact axiomRule?_of_boundAssign_gen leanAlphaTheory_tableWF hfound Γ assign claimHead hconclType

theorem applyArgs_ne_var : ∀ (args : List Preterm) (f : Preterm) (j : Nat),
    (∀ k, f ≠ .var k) → f.applyArgs args ≠ .var j
  | [], _, _, hne => hne _
  | _ :: as, _, _, _ => applyArgs_ne_var as _ _ (fun _ h => by cases h)

theorem ctxVars_listVarRen {S : Signature} {Γ : Ctx S} :
    ∀ (L : List ((Σ s : S.Srt, Var Γ s) × Nat)) (p : Nat)
      (s' : S.Srt) (v : Var (L.map fun q => q.1.1) s'),
      (ctxVars (S := S) (L.map fun q => q.1.1))[p]? = some ⟨s', v⟩ →
      ∃ pos, L[p]? = some (⟨s', listVarRen (S := S) L s' v⟩, pos)
  | [], _, _, v, _ => nomatch v
  | ⟨⟨_, _⟩, pos1⟩ :: _, 0, _, _, hcv' => by
      dsimp only [List.map, ctxVars, List.getElem?_cons_zero] at hcv'
      cases hcv'
      exact ⟨pos1, rfl⟩
  | ⟨⟨_, _⟩, _⟩ :: tl, p' + 1, s', v, hcv' => by
      dsimp only [List.map, ctxVars, List.getElem?_cons_succ] at hcv'
      rw [List.getElem?_map] at hcv'
      cases hcv0 : (ctxVars (S := S) (tl.map fun q => q.1.1))[p']? with
      | none => rw [hcv0] at hcv'; cases hcv'
      | some sw =>
          rcases sw with ⟨s2, v2⟩
          rw [hcv0] at hcv'
          cases hcv'
          exact ctxVars_listVarRen tl p' s2 v2 hcv0

/-- Evaluating a regular metavariable `.var j` of an axiom at top level (`bs = []`):
always yields `rename (listVarRen allowed_k) (σ k)`. -/
theorem eval_ax_rvar_nil {ax : TheoremDecl} {Γ : Ctx (mm0Sig leanAlphaTheory)}
    {assign : BoundAssign leanAlphaTheory ax Γ}
    {regEntries : List (Nat × List ((Σ s : MM0Sort leanAlphaTheory, Var Γ s) × Nat) × MM0Sort leanAlphaTheory)}
    (hregFst : regEntries.map Prod.fst = regularPositions ax.arguments)
    (hregSpec : ∀ e ∈ regEntries, ∃ s deps, ax.arguments[e.1]? = some (.regular s deps) ∧
      e.2.2.val = s ∧
      e.2.1 = allowedVarsIdx (S := mm0Sig leanAlphaTheory)
        ((boundPositions ax.arguments).filterMap fun u => if u ∈ deps then none else assign.bMap.lookup u))
    (k : Fin regEntries.length)
    (σ : OSLF.Binding.ContextualFamily.Assignment (axFrame regEntries).arity B_world.arity)
    {s : MM0Sort leanAlphaTheory}
    {tF : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) (axFrame regEntries).arity) Γ s}
    (hread : ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap)
      (.var (regEntries.get k).1) s tF) :
    ∃ hs : (regEntries.get k).2.2 = s,
      instantiate σ tF =
        hs ▸ (rename (S := S_world) (fun s' v' => listVarRen (S := mm0Sig leanAlphaTheory) (regEntries.get k).2.1 s' v') (σ k) :
          GTerm Γ (regEntries.get k).2.2) := by
  let F : Frame (mm0Sig leanAlphaTheory) := axFrame regEntries
  let env0 : VarEnv (mm0Sig leanAlphaTheory) Γ := axEnv0 ax assign.bMap
  obtain ⟨s0, deps0, hj0, _, hallow⟩ := hregSpec (regEntries.get k) (List.get_mem regEntries k)
  have hnodup : (regEntries.map Prod.fst).Nodup := hregFst ▸ regularPositions_nodup ax.arguments
  have hfindK : regEntries.findFinIdx? (fun e => e.1 == (regEntries.get k).1) = some k := by
    have h1 := findFinIdx?_eq_some_of_nodup (j := (regEntries.get k).1)
      (by rw [List.mem_map]; exact ⟨regEntries.get k, List.get_mem _ k, rfl⟩)
    obtain ⟨k', hk', hgk'⟩ := h1
    have hkeq : k' = k := by
      have hinj := (List.nodup_iff_injective_get.mp hnodup)
      have hmap : (regEntries.map Prod.fst).get ⟨k'.val, by simp⟩ = (regEntries.map Prod.fst).get ⟨k.val, by simp⟩ := by
        simpa [List.get_eq_getElem] using hgk'
      have := hinj hmap
      exact Fin.ext (Fin.mk.inj this)
    subst hkeq; exact hk'
  generalize hev : Preterm.var (regEntries.get k).1 = ev at hread
  cases hread with
  | bvar hv =>
      cases hev
      have hjlt : (regEntries.get k).1 < ax.arguments.length := (List.getElem?_eq_some_iff.mp hj0).1
      simp only [axEnv0, hjlt, ↓reduceIte] at hv
      have hbm := assign.onlyBound (regEntries.get k).1 (Option.isSome_iff_exists.mpr ⟨_, hv⟩)
      obtain ⟨_, hbd⟩ := (mem_boundPositions_iff _ _).mp hbm
      rw [hj0] at hbd; cases hbd
  | @rvar _ _ _ name depIdxs vargs _ hreg hlk =>
      cases hev
      simp only [axRegMap, hfindK, Option.some.injEq] at hreg
      cases hreg
      refine ⟨rfl, ?_⟩
      simp only [instantiate]
      apply bind_argsToSub_of_lookupVarArgs (B := B_world)
        (vargs := instantiateArgs σ vargs)
      · have hinstV : ∀ {bs : Ctx (mm0Sig leanAlphaTheory)} {ds : List Nat}
            {va : Args (signature (mm0Sig leanAlphaTheory) F.arity) (bs.map fun s => ([], s)) Γ},
            lookupVarArgs (S := mm0Sig leanAlphaTheory) (decl := F.arity) env0 bs ds = some va →
            lookupVarArgs (S := mm0Sig leanAlphaTheory) (decl := B_world.arity) env0 bs ds = some (instantiateArgs σ va) := by
          intro bs
          induction bs with
          | nil =>
              intro ds va h
              cases ds <;> simp [lookupVarArgs] at h
              subst h; rfl
          | cons s' bs' ih =>
              intro ds va h
              cases ds with
              | nil => simp [lookupVarArgs] at h
              | cons d' ds' =>
                  simp only [lookupVarArgs, Bind.bind, Option.bind] at h
                  cases hd' : env0 d' with
                  | none => simp [hd'] at h
                  | some sv' =>
                      rcases sv' with ⟨s'', v''⟩
                      simp only [hd'] at h
                      split at h
                      · rename_i hs'; subst hs'
                        cases hr : lookupVarArgs (S := mm0Sig leanAlphaTheory) (decl := F.arity) env0 bs' ds' with
                        | none => simp [hr] at h
                        | some rest =>
                            simp only [hr, Option.some.injEq] at h
                            subst va
                            simp only [lookupVarArgs, hd', ↓reduceDIte, ih hr, instantiateArgs, instantiate,
                              Bind.bind, Option.bind]
                      · simp at h
        exact hinstV hlk
      · intro p s' v d hcv hdp
        have hmemA : ∀ q ∈ (regEntries.get k).2.1, (ctxVars Γ)[q.2]? = some q.1 := by
          intro q hq; rw [hallow] at hq
          exact List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp hq).1
        obtain ⟨pos, hlp⟩ := ctxVars_listVarRen (S := mm0Sig leanAlphaTheory) (regEntries.get k).2.1 p s' v hcv
        have hdp' := List.getElem?_map.symm.trans hdp
        have hdp'' := (congrArg (Option.map _) hlp).symm.trans hdp'
        have hdEq := Option.some.inj hdp''
        subst hdEq
        cases hfb : assign.bMap.find? (fun q => sameVar q.2.2 (listVarRen (S := mm0Sig leanAlphaTheory) (regEntries.get k).2.1 s' v)) with
        | none =>
            have hcvG := hmemA _ (List.mem_of_getElem? hlp)
            simp only [hfb, env0, axEnv0, Nat.not_lt.mpr (Nat.le_add_right ax.arguments.length pos),
              ↓reduceIte, Nat.add_sub_cancel_left]
            exact hcvG
        | some qu =>
            rcases qu with ⟨u, ⟨su, vu⟩⟩
            have hsame : sameVar vu (listVarRen (S := mm0Sig leanAlphaTheory) (regEntries.get k).2.1 s' v) = true :=
              List.find?_some (p := fun q : Nat × (Σ s : MM0Sort leanAlphaTheory, Var Γ s) =>
                sameVar q.2.2 (listVarRen (S := mm0Sig leanAlphaTheory) (regEntries.get k).2.1 s' v)) hfb
            have hmemU : (u, ⟨su, vu⟩) ∈ assign.bMap := List.mem_of_find?_eq_some hfb
            have hlkU : assign.bMap.lookup u = some ⟨su, vu⟩ := lookup_of_mem_nodup assign.nodup hmemU
            have huBound := assign.onlyBound u (by simp [hlkU])
            obtain ⟨_, huCtx⟩ := (mem_boundPositions_iff _ u).mp huBound
            have hult : u < ax.arguments.length := (List.getElem?_eq_some_iff.mp huCtx).1
            obtain ⟨rfl, heq⟩ := sameVar_eq hsame
            cases heq
            simp only [hfb, env0, axEnv0, hult, ↓reduceIte]
            exact hlkU
  | term _ _ _ _ =>
      exact absurd hev.symm (applyArgs_ne_var _ _ _ (fun _ h => by cases h))

/-- Evaluating a regular metavariable `.var j` of an axiom under 1 local binder `[(u₀, exprSort)]`
where `assign.bMap.lookup u₀ = some ⟨exprSort, v₀⟩`. -/
theorem eval_ax_rvar_bind1 {ax : TheoremDecl} {Γ : Ctx (mm0Sig leanAlphaTheory)}
    {assign : BoundAssign leanAlphaTheory ax Γ}
    {u₀ : Nat} {v₀ : Var Γ exprSort} (hu₀ : assign.bMap.lookup u₀ = some ⟨exprSort, v₀⟩)
    {regEntries : List (Nat × List ((Σ s : MM0Sort leanAlphaTheory, Var Γ s) × Nat) × MM0Sort leanAlphaTheory)}
    (hregFst : regEntries.map Prod.fst = regularPositions ax.arguments)
    (hregSpec : ∀ e ∈ regEntries, ∃ s deps, ax.arguments[e.1]? = some (.regular s deps) ∧
      e.2.2.val = s ∧
      e.2.1 = allowedVarsIdx (S := mm0Sig leanAlphaTheory)
        ((boundPositions ax.arguments).filterMap fun u => if u ∈ deps then none else assign.bMap.lookup u))
    (k : Fin regEntries.length)
    (σ : OSLF.Binding.ContextualFamily.Assignment (axFrame regEntries).arity B_world.arity)
    {s : MM0Sort leanAlphaTheory}
    {tF : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) (axFrame regEntries).arity)
      ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) s}
    (hread : ReadsTerm (axRegMap ax assign.bMap regEntries)
      (VarEnv.extend (S := mm0Sig leanAlphaTheory) [(u₀, exprSort)] (axEnv0 ax assign.bMap))
      (.var (regEntries.get k).1) s tF) :
    ∃ hs : (regEntries.get k).2.2 = s,
      instantiate σ tF =
        hs ▸ (rename (S := S_world)
          (fun s' w => bindOrWeaken v₀ s' (listVarRen (S := mm0Sig leanAlphaTheory) (regEntries.get k).2.1 s' w)) (σ k) :
          GTerm ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) (regEntries.get k).2.2) := by
  let F : Frame (mm0Sig leanAlphaTheory) := axFrame regEntries
  let env0 : VarEnv (mm0Sig leanAlphaTheory) Γ := axEnv0 ax assign.bMap
  let env1 := VarEnv.extend [(u₀, exprSort)] env0
  obtain ⟨s0, deps0, hj0, _, hallow⟩ := hregSpec (regEntries.get k) (List.get_mem regEntries k)
  have hnodup : (regEntries.map Prod.fst).Nodup := hregFst ▸ regularPositions_nodup ax.arguments
  have hfindK : regEntries.findFinIdx? (fun e => e.1 == (regEntries.get k).1) = some k := by
    obtain ⟨k', hk', hgk'⟩ := findFinIdx?_eq_some_of_nodup (j := (regEntries.get k).1)
      (by rw [List.mem_map]; exact ⟨regEntries.get k, List.get_mem _ k, rfl⟩)
    have hkeq : k' = k := by
      have hinj := (List.nodup_iff_injective_get.mp hnodup)
      have hmap : (regEntries.map Prod.fst).get ⟨k'.val, by simp⟩ = (regEntries.map Prod.fst).get ⟨k.val, by simp⟩ := by
        simpa [List.get_eq_getElem] using hgk'
      exact Fin.ext (Fin.mk.inj (hinj hmap))
    subst hkeq; exact hk'
  have hu0Bound : u₀ ∈ boundPositions ax.arguments := assign.onlyBound u₀ (by simp [hu₀])
  obtain ⟨_, hu0Ctx⟩ := (mem_boundPositions_iff _ u₀).mp hu0Bound
  have hu0lt : u₀ < ax.arguments.length := (List.getElem?_eq_some_iff.mp hu0Ctx).1
  have hjne : (regEntries.get k).1 ≠ u₀ := by
    intro hEq; rw [hEq, hu0Ctx] at hj0; cases hj0
  generalize hev : Preterm.var (regEntries.get k).1 = ev at hread
  cases hread with
  | bvar hv =>
      cases hev
      simp only [VarEnv.extend, VarEnv.cons, hjne, ↓reduceIte, axEnv0] at hv
      have hjlt : (regEntries.get k).1 < ax.arguments.length := (List.getElem?_eq_some_iff.mp hj0).1
      simp only [hjlt, ↓reduceIte] at hv
      cases hlk : assign.bMap.lookup (regEntries.get k).1 with
      | none =>
          have hv' : Option.map (fun sv : Σ s : MM0Sort leanAlphaTheory, Var Γ s =>
              (⟨sv.1, sv.2.succ⟩ : Σ s : MM0Sort leanAlphaTheory, Var (exprSort :: Γ) s)) none = some ⟨s, _⟩ :=
            hlk ▸ hv
          cases hv'
      | some _ =>
          have hbm := assign.onlyBound (regEntries.get k).1 (Option.isSome_iff_exists.mpr ⟨_, hlk⟩)
          obtain ⟨_, hbd⟩ := (mem_boundPositions_iff _ _).mp hbm
          rw [hj0] at hbd; cases hbd
  | @rvar _ _ _ name depIdxs vargs _ hreg hlk =>
      cases hev
      simp only [axRegMap, hfindK, Option.some.injEq] at hreg
      cases hreg
      refine ⟨rfl, ?_⟩
      simp only [instantiate]
      apply bind_argsToSub_of_lookupVarArgs (B := B_world) (env := env1)
        (vargs := instantiateArgs σ vargs)
      · have hinstV : ∀ {bs : Ctx (mm0Sig leanAlphaTheory)} {ds : List Nat}
            {va : Args (signature (mm0Sig leanAlphaTheory) F.arity) (bs.map fun s => ([], s)) ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ)},
            lookupVarArgs (S := mm0Sig leanAlphaTheory) (decl := F.arity) env1 bs ds = some va →
            lookupVarArgs (S := mm0Sig leanAlphaTheory) (decl := B_world.arity) env1 bs ds = some (instantiateArgs σ va) := by
          intro bs
          induction bs with
          | nil =>
              intro ds va h
              cases ds <;> simp [lookupVarArgs] at h
              subst h; rfl
          | cons s' bs' ih =>
              intro ds va h
              cases ds with
              | nil => simp [lookupVarArgs] at h
              | cons d' ds' =>
                  simp only [lookupVarArgs, Bind.bind, Option.bind] at h
                  cases hd' : env1 d' with
                  | none => simp [hd'] at h
                  | some sv' =>
                      rcases sv' with ⟨s'', v''⟩
                      simp only [hd'] at h
                      split at h
                      · rename_i hs'; subst hs'
                        cases hr : lookupVarArgs (S := mm0Sig leanAlphaTheory) (decl := F.arity) env1 bs' ds' with
                        | none => simp [hr] at h
                        | some rest =>
                            simp only [hr, Option.some.injEq] at h
                            subst va
                            simp only [lookupVarArgs, hd', ↓reduceDIte, ih hr, instantiateArgs, instantiate,
                              Bind.bind, Option.bind]
                      · simp at h
        exact hinstV hlk
      · intro p s' v d hcv hdp
        have hmemA : ∀ q ∈ (regEntries.get k).2.1, (ctxVars Γ)[q.2]? = some q.1 := by
          intro q hq; rw [hallow] at hq
          exact List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp hq).1
        obtain ⟨pos, hlp⟩ := ctxVars_listVarRen (S := mm0Sig leanAlphaTheory) (regEntries.get k).2.1 p s' v hcv
        have hdp' := List.getElem?_map.symm.trans hdp
        have hdp'' := (congrArg (Option.map _) hlp).symm.trans hdp'
        have hdEq := Option.some.inj hdp''
        subst hdEq
        set w := listVarRen (S := mm0Sig leanAlphaTheory) (regEntries.get k).2.1 s' v
        cases hfb : assign.bMap.find? (fun q => sameVar q.2.2 w) with
        | none =>
            have hne0 : sameVar (S := mm0Sig leanAlphaTheory) v₀ w = false := by
              by_contra htr
              have htr' : sameVar (S := mm0Sig leanAlphaTheory) v₀ w = true := by
                cases hs : sameVar (S := mm0Sig leanAlphaTheory) v₀ w <;> simp_all
              have hmem0 : (u₀, ⟨exprSort, v₀⟩) ∈ assign.bMap := list_lookup_mem hu₀
              have hnone := List.find?_eq_none.mp hfb (u₀, ⟨exprSort, v₀⟩) hmem0
              simp [htr'] at hnone
            have hneIdx : ax.arguments.length + pos ≠ u₀ := by omega
            have hcvG := hmemA _ (List.mem_of_getElem? hlp)
            simp only [hfb, env1, VarEnv.extend, VarEnv.cons, hneIdx, ↓reduceIte, env0, axEnv0,
              Nat.not_lt.mpr (Nat.le_add_right ax.arguments.length pos),
              Nat.add_sub_cancel_left, hcvG, bindOrWeaken_ne v₀ w hne0]
            rfl
        | some qu =>
            rcases qu with ⟨u, ⟨su, vu⟩⟩
            have hsame : sameVar vu w = true :=
              List.find?_some (p := fun q : Nat × (Σ s : MM0Sort leanAlphaTheory, Var Γ s) => sameVar q.2.2 w) hfb
            have hmemU : (u, ⟨su, vu⟩) ∈ assign.bMap := List.mem_of_find?_eq_some hfb
            have hlkU : assign.bMap.lookup u = some ⟨su, vu⟩ := lookup_of_mem_nodup assign.nodup hmemU
            have huBound := assign.onlyBound u (by simp [hlkU])
            obtain ⟨_, huCtx⟩ := (mem_boundPositions_iff _ u).mp huBound
            have hult : u < ax.arguments.length := (List.getElem?_eq_some_iff.mp huCtx).1
            obtain ⟨rfl, heq⟩ := sameVar_eq hsame
            have hvuw : vu = w := eq_of_heq heq
            rw [← hvuw] at hfb ⊢
            by_cases huEq : u = u₀
            · subst huEq
              have hEqV : (⟨su, vu⟩ : Σ s : MM0Sort leanAlphaTheory, Var Γ s) = ⟨exprSort, v₀⟩ :=
                Option.some.inj (hlkU.symm.trans hu₀)
              cases hEqV
              simp only [hfb, env1, VarEnv.extend, VarEnv.cons, ↓reduceIte, bindOrWeaken_self]
            · have hne0 : sameVar (S := mm0Sig leanAlphaTheory) v₀ vu = false := by
                by_contra htr
                have htr' : sameVar (S := mm0Sig leanAlphaTheory) v₀ vu = true := by
                  cases hs : sameVar (S := mm0Sig leanAlphaTheory) v₀ vu <;> simp_all
                exact huEq (assign.inj u u₀ su exprSort vu v₀ hlkU hu₀ (sameVar_symm (S := mm0Sig leanAlphaTheory) v₀ vu ▸ htr'))
              simp only [hfb, env1, VarEnv.extend, VarEnv.cons, huEq, ↓reduceIte, env0, axEnv0, hult,
                bindOrWeaken_ne v₀ vu hne0]
              exact congrArg (Option.map fun sv : Σ s : MM0Sort leanAlphaTheory, Var Γ s =>
                (⟨sv.1, sv.2.succ⟩ : Σ s : MM0Sort leanAlphaTheory, Var (exprSort :: Γ) s)) hlkU
  | term _ _ _ _ =>
      exact absurd hev.symm (applyArgs_ne_var _ _ _ (fun _ h => by cases h))

/-! ### Lifting ground zero-bound-variable `LChecks [] []` proofs (levels, `inst`, `instList`) -/

/-- Empty `BoundAssign` for any axiom with no bound arguments. -/
def assignZero (ax : TheoremDecl) (Γ : Ctx (mm0Sig leanAlphaTheory))
    (hnb : boundPositions ax.arguments = []) : BoundAssign leanAlphaTheory ax Γ where
  bMap := []
  nodup := List.nodup_nil
  onlyBound _ h := by simp [List.lookup] at h
  covers _ h := by rw [hnb] at h; cases h
  inj _ _ _ _ _ _ h := by simp [List.lookup] at h

theorem convChecks_eq_of_noDefs {c0 : ConvWitness} {e1 e2 : Preterm} {s0 : Nat}
    (h : ConvWitness.Checks leanAlphaTheory.termSignature (fun _ => none) [] c0 e1 e2 s0) :
    e1 = e2 := by
  induction h using ConvWitness.Checks.rec
      (motive_2 := fun _ ls rs _ _ => ls = rs) with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congruence _ _ ih => exact congrArg (Preterm.applyArgs _) ih
  | unfold _ hunf _ => cases hunf with | intro _ hd _ _ _ => cases hd
  | nil => rfl
  | cons _ _ _ _ ih1 ih2 => exact congrArg₂ List.cons ih1 ih2

theorem varEnv_extend_map {xs : List (Nat × MM0Sort leanAlphaTheory)}
    {Θ' Δ' : Ctx (mm0Sig leanAlphaTheory)}
    {env0' : VarEnv (mm0Sig leanAlphaTheory) Θ'} {env' : VarEnv (mm0Sig leanAlphaTheory) Δ'}
    (ρ' : Ren (mm0Sig leanAlphaTheory) Θ' Δ')
    (hm : ∀ i s1 v1, env0' i = some ⟨s1, v1⟩ → env' i = some ⟨s1, ρ' s1 v1⟩) :
    ∀ i s1 v1, VarEnv.extend xs env0' i = some ⟨s1, v1⟩ →
      VarEnv.extend xs env' i = some ⟨s1, liftRen ρ' (xs.map Prod.snd) s1 v1⟩ := by
  induction xs with
  | nil => exact hm
  | cons p xs' ihX =>
      intro i s1 v1 hi
      rcases p with ⟨x, sx⟩
      simp only [VarEnv.extend, VarEnv.cons] at hi ⊢
      by_cases hix : i = x
      · subst hix; simp only [↓reduceIte, Option.some.injEq] at hi ⊢
        cases hi; rfl
      · simp only [hix, ↓reduceIte] at hi ⊢
        cases hprev : VarEnv.extend xs' env0' i with
        | none => simp [hprev] at hi
        | some sv =>
            rcases sv with ⟨s2, v2⟩
            simp only [hprev, Option.map_some, Option.some.injEq] at hi
            cases hi
            have := ihX i s1 v2 hprev
            simp only [this, Option.map_some]; rfl

theorem readsTerm_liftGround {Θ : Ctx (mm0Sig leanAlphaTheory)}
    {env0 : VarEnv (mm0Sig leanAlphaTheory) Θ}
    {a' : Preterm} {s' : MM0Sort leanAlphaTheory}
    {t' : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) (emptyFrame (mm0Sig leanAlphaTheory)).arity) Θ s'}
    (hrt : ReadsTerm (fun _ => none) env0 a' s' t') :
    ∀ {Δ : Ctx (mm0Sig leanAlphaTheory)} (env : VarEnv (mm0Sig leanAlphaTheory) Δ)
      (ρ : Ren (mm0Sig leanAlphaTheory) Θ Δ),
      (∀ i s1 v1, env0 i = some ⟨s1, v1⟩ → env i = some ⟨s1, ρ s1 v1⟩) →
      ReadsTerm regMap_world env a' s'
        (rename (S := S_world) ρ
          (instantiate (S := mm0Sig leanAlphaTheory)
            (source := (emptyFrame (mm0Sig leanAlphaTheory)).arity)
            (target := B_world.arity) (fun p => PEmpty.elim p) t')) := by
  induction hrt using ReadsTerm.rec
      (motive_2 := fun {Θ0} env0' decl bargs ar rargs gargs _ =>
        ∀ {Δ : Ctx (mm0Sig leanAlphaTheory)} (env : VarEnv (mm0Sig leanAlphaTheory) Δ)
          (ρ : Ren (mm0Sig leanAlphaTheory) Θ0 Δ),
          (∀ i s1 v1, env0' i = some ⟨s1, v1⟩ → env i = some ⟨s1, ρ s1 v1⟩) →
          ReadsArgs regMap_world env decl bargs ar rargs
            (renameArgs (S := S_world) ρ
              (instantiateArgs (S := mm0Sig leanAlphaTheory)
                (source := (emptyFrame (mm0Sig leanAlphaTheory)).arity)
                (target := B_world.arity) (fun p => PEmpty.elim p) gargs))) with
  | bvar hv =>
      intro Δ env ρ hmap
      exact .bvar (hmap _ _ _ hv)
  | rvar _ hreg _ => cases hreg
  | term op hb hr _ ih =>
      intro Δ env ρ hmap
      exact .term op hb hr (ih env ρ hmap)
  | nil => exact .nil
  | cons hbl _ _ ihHead ihTail =>
      rename_i Δ env ρ hmap
      have h1 := ihHead (VarEnv.extend _ env) (liftRen ρ _) (varEnv_extend_map ρ hmap)
      have h2 := ihTail env ρ hmap
      have hcast : ∀ {Θ0 : Ctx (mm0Sig leanAlphaTheory)} {bs₁ bs₂ : Ctx (mm0Sig leanAlphaTheory)}
          (hbs : bs₁ = bs₂) {s0 : MM0Sort leanAlphaTheory}
          (ρ0 : Ren (mm0Sig leanAlphaTheory) Θ0 Δ)
          (u : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) (emptyFrame (mm0Sig leanAlphaTheory)).arity) (bs₁ ++ Θ0) s0),
          hbs ▸ rename (S := S_world) (liftRen ρ0 bs₁)
            (instantiate (S := mm0Sig leanAlphaTheory)
              (source := (emptyFrame (mm0Sig leanAlphaTheory)).arity)
              (target := B_world.arity) (fun p => PEmpty.elim p) u) =
          rename (S := S_world) (liftRen ρ0 bs₂)
            (instantiate (S := mm0Sig leanAlphaTheory)
              (source := (emptyFrame (mm0Sig leanAlphaTheory)).arity)
              (target := B_world.arity) (fun p => PEmpty.elim p) (hbs ▸ u)) := by
        rintro _ _ _ rfl _ _ _; rfl
      have hres := ReadsArgs.cons hbl h1 h2
      exact (congrArg (fun x => ReadsArgs regMap_world env _ _ _ _ (Args.cons x _))
        (hcast (buildBinderList_map_snd _ hbl) ρ _)).mp hres

def castMM0Assign {F₁ F₂ : Frame (mm0Sig leanAlphaTheory)} (h : F₁ = F₂)
    (σ : OSLF.Binding.ContextualFamily.Assignment F₂.arity B_world.arity) :
    OSLF.Binding.ContextualFamily.Assignment F₁.arity B_world.arity :=
  h ▸ σ

/-- Helper: given a ground `LChecks [] [] (.theoremApp id args children) e` derivation and
its `ReadsTerm`, extract the exact `MM0Site`, `σ`, conclusion match, and premise match
purely in `Prop` so `groundChecksToDerivFrom` stays tiny and fast. -/
theorem groundChecks_theoremApp_spec {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    (Γ : Ctx (mm0Sig leanAlphaTheory))
    {id : Nat} {args : List Preterm} {children : List ProofWitness} {e : Preterm}
    (hc : LChecks [] [] (.theoremApp id args children) e)
    {t : GTerm [] claimSort}
    (hread : ReadsTerm regMap_world (VarEnv.empty (S := mm0Sig leanAlphaTheory)) e claimSort t)
    (htsSome : (leanAlphaTheory.theoremSignature id).isSome = true)
    (hnb : boundPositions ((leanAlphaTheory.theoremSignature id).get htsSome).arguments = [])
    (hok : (axiomRule? leanAlphaTheory ((leanAlphaTheory.theoremSignature id).get htsSome) Γ
      (assignZero ((leanAlphaTheory.theoremSignature id).get htsSome) Γ hnb).bMap claimHead).isSome = true)
    (hregSome : ((regularPositions ((leanAlphaTheory.theoremSignature id).get htsSome).arguments).mapM
      (axRegEntryFn leanAlphaTheory ((leanAlphaTheory.theoremSignature id).get htsSome) Γ
        (assignZero ((leanAlphaTheory.theoremSignature id).get htsSome) Γ hnb).bMap)).isSome = true)
    (hFrameEq :
      ((axiomRule? leanAlphaTheory ((leanAlphaTheory.theoremSignature id).get htsSome) Γ
        (assignZero ((leanAlphaTheory.theoremSignature id).get htsSome) Γ hnb).bMap claimHead).get hok).frame =
      ⟨Fin (((regularPositions ((leanAlphaTheory.theoremSignature id).get htsSome).arguments).mapM
          (axRegEntryFn leanAlphaTheory ((leanAlphaTheory.theoremSignature id).get htsSome) Γ
            (assignZero ((leanAlphaTheory.theoremSignature id).get htsSome) Γ hnb).bMap)).get hregSome).length,
       fun k => (((((regularPositions ((leanAlphaTheory.theoremSignature id).get htsSome).arguments).mapM
          (axRegEntryFn leanAlphaTheory ((leanAlphaTheory.theoremSignature id).get htsSome) Γ
            (assignZero ((leanAlphaTheory.theoremSignature id).get htsSome) Γ hnb).bMap)).get hregSome).get k).2.1.map fun p => p.1.1,
         ((((regularPositions ((leanAlphaTheory.theoremSignature id).get htsSome).arguments).mapM
          (axRegEntryFn leanAlphaTheory ((leanAlphaTheory.theoremSignature id).get htsSome) Γ
            (assignZero ((leanAlphaTheory.theoremSignature id).get htsSome) Γ hnb).bMap)).get hregSome).get k).2.2)⟩)
    (σB : OSLF.Binding.ContextualFamily.Assignment
      (⟨Fin (((regularPositions ((leanAlphaTheory.theoremSignature id).get htsSome).arguments).mapM
          (axRegEntryFn leanAlphaTheory ((leanAlphaTheory.theoremSignature id).get htsSome) Γ
            (assignZero ((leanAlphaTheory.theoremSignature id).get htsSome) Γ hnb).bMap)).get hregSome).length,
       fun k => (((((regularPositions ((leanAlphaTheory.theoremSignature id).get htsSome).arguments).mapM
          (axRegEntryFn leanAlphaTheory ((leanAlphaTheory.theoremSignature id).get htsSome) Γ
            (assignZero ((leanAlphaTheory.theoremSignature id).get htsSome) Γ hnb).bMap)).get hregSome).get k).2.1.map fun p => p.1.1,
         ((((regularPositions ((leanAlphaTheory.theoremSignature id).get htsSome).arguments).mapM
          (axRegEntryFn leanAlphaTheory ((leanAlphaTheory.theoremSignature id).get htsSome) Γ
            (assignZero ((leanAlphaTheory.theoremSignature id).get htsSome) Γ hnb).bMap)).get hregSome).get k).2.2)⟩ : Frame (mm0Sig leanAlphaTheory)).arity
      B_world.arity)
    (hσB : ∀ k a_k t0,
      args[((((regularPositions ((leanAlphaTheory.theoremSignature id).get htsSome).arguments).mapM
          (axRegEntryFn leanAlphaTheory ((leanAlphaTheory.theoremSignature id).get htsSome) Γ
            (assignZero ((leanAlphaTheory.theoremSignature id).get htsSome) Γ hnb).bMap)).get hregSome).get k).1]? = some a_k →
      readTerm (fun _ => none) (VarEnv.empty (S := mm0Sig leanAlphaTheory)) a_k =
        some ⟨(((((regularPositions ((leanAlphaTheory.theoremSignature id).get htsSome).arguments).mapM
          (axRegEntryFn leanAlphaTheory ((leanAlphaTheory.theoremSignature id).get htsSome) Γ
            (assignZero ((leanAlphaTheory.theoremSignature id).get htsSome) Γ hnb).bMap)).get hregSome).get k).2.2), t0⟩ →
      σB k = rename (S := S_world) (Δ := ((((regularPositions ((leanAlphaTheory.theoremSignature id).get htsSome).arguments).mapM
          (axRegEntryFn leanAlphaTheory ((leanAlphaTheory.theoremSignature id).get htsSome) Γ
            (assignZero ((leanAlphaTheory.theoremSignature id).get htsSome) Γ hnb).bMap)).get hregSome).get k).2.1.map fun p => p.1.1)
        (fun _ (v : Var [] _) => nomatch v)
        (instantiate (S := mm0Sig leanAlphaTheory)
          (source := (emptyFrame (mm0Sig leanAlphaTheory)).arity)
          (target := B_world.arity) (fun p => PEmpty.elim p) t0)) :
    let ax := (leanAlphaTheory.theoremSignature id).get htsSome
    let haxFound : leanAlphaTheory.theoremSignature id = some ax := (Option.some_get htsSome).symm
    let assign := assignZero ax Γ hnb
    let site : (G_LeanAlpha hypsJ).Site := Sum.inl (MM0Site.axiomSite id ax haxFound Γ assign claimHead hok)
    let σB' : OSLF.Binding.ContextualFamily.Assignment
        ((axiomRule? leanAlphaTheory ax Γ assign.bMap claimHead).get hok).frame.arity B_world.arity :=
      castMM0Assign hFrameEq σB
    let σ : OSLF.Binding.ContextualFamily.Assignment ((G_LeanAlpha hypsJ).rule site).frame.arity (emptyFrame S_world).arity :=
      fun k => freezeTerm (B := B_world) (σB' k)
    ((G_LeanAlpha hypsJ).rule site).conclusion.instantiate σ =
      mkClaimJ (Γ := Γ) (rename (S := S_world) (Δ := Γ) (fun _ (v : Var [] _) => nomatch v) t) ∧
    ∀ (p : Fin ((G_LeanAlpha hypsJ).rule site).premises.length),
      ∃ (pf_p : ProofWitness) (h_p : Preterm) (t_p : GTerm [] claimSort) (hlt_ax : p.val < ax.hypotheses.length),
        children[p.val]? = some pf_p ∧
        Preterm.substitute (Substitution.ofList args) (ax.hypotheses[p.val]'hlt_ax) = some h_p ∧
        LChecks [] [] pf_p h_p ∧
        ReadsTerm regMap_world (VarEnv.empty (S := mm0Sig leanAlphaTheory)) h_p claimSort t_p ∧
        (((G_LeanAlpha hypsJ).rule site).premises.get p).instantiate σ =
          mkClaimJ (Γ := Γ) (rename (S := S_world) (Δ := Γ) (fun _ (v : Var [] _) => nomatch v) t_p) := by
  intro ax haxFound assign site σB' σ
  have hinstEx : ∃ inst,
      TheoremDecl.Instantiates leanAlphaTheory.termSignature [] ax args inst ∧
      inst.conclusion = e ∧
      ProofWitness.ChecksList leanAlphaTheory.termSignature (fun _ => none)
        leanAlphaTheory.theoremSignature [] [] children inst.hypotheses := by
    cases hc with
    | theoremApp hf hi hch =>
        have hdeclEq : _ = ax := Option.some.inj (hf.symm.trans haxFound)
        subst hdeclEq
        exact ⟨_, hi, rfl, hch⟩
  have hex := axiomRule?_of_boundAssign haxFound Γ assign
  let regEntries := ((regularPositions ax.arguments).mapM
    (axRegEntryFn leanAlphaTheory ax Γ assign.bMap)).get hregSome
  have hregEq : (regularPositions ax.arguments).mapM
      (axRegEntryFn leanAlphaTheory ax Γ assign.bMap) = some regEntries :=
    (Option.some_get hregSome).symm
  let F : Frame (mm0Sig leanAlphaTheory) :=
    ⟨Fin regEntries.length, fun k => ((regEntries.get k).2.1.map fun p => p.1.1, (regEntries.get k).2.2)⟩
  have hregSpec : ∀ e0 ∈ regEntries, ∃ s deps, ax.arguments[e0.1]? = some (.regular s deps) ∧
      e0.2.2.val = s ∧
      e0.2.1 = allowedVarsIdx (S := mm0Sig leanAlphaTheory)
        ((boundPositions ax.arguments).filterMap fun u => if u ∈ deps then none else assign.bMap.lookup u) := by
    obtain ⟨re, _, _, hre, _, hrs, _⟩ := hex
    have : regEntries = re := Option.some.inj (hregEq.symm.trans hre)
    subst this; exact hrs
  have hcrNil : CtxReading leanAlphaTheory [] [] (VarEnv.empty (S := mm0Sig leanAlphaTheory))
      (emptyFrame (mm0Sig leanAlphaTheory)) (fun _ => none) := {
    bound_some := fun _ _ h => by simp at h
    env_some_bound := fun _ _ _ h => by simp [VarEnv.empty] at h
    reg_none := fun _ _ _ h => by simp at h
    env_inj := fun _ _ _ _ _ _ h => by simp [VarEnv.empty] at h
    env_surj := fun _ v => nomatch v
    reg_some := fun _ _ _ h => by simp at h
    reg_some_ctx := fun _ _ _ h => by cases h
  }
  have hwfNil : Context.WellFormed leanAlphaTheory.sortSignature [] :=
    (Context.check_iff leanAlphaTheory.sortSignature []).mp rfl
  have hliftGround :
      ∀ {a : Preterm} {s : MM0Sort leanAlphaTheory}
        {t0 : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) (emptyFrame (mm0Sig leanAlphaTheory)).arity) [] s},
        ReadsTerm (fun _ => none) (VarEnv.empty (S := mm0Sig leanAlphaTheory)) a s t0 →
        ∀ {Δ : Ctx (mm0Sig leanAlphaTheory)} (env : VarEnv (mm0Sig leanAlphaTheory) Δ),
          ReadsTerm regMap_world env a s
            (rename (S := S_world) (Δ := Δ) (fun _ (v : Var [] _) => nomatch v)
              (instantiate (S := mm0Sig leanAlphaTheory)
                (source := (emptyFrame (mm0Sig leanAlphaTheory)).arity)
                (target := B_world.arity) (fun p => PEmpty.elim p) t0)) := by
    intro a s t0 hr0 Δ env
    exact readsTerm_liftGround hr0 env (fun (s' : (mm0Sig leanAlphaTheory).Srt) (v : Var [] s') => nomatch v) (fun _ _ _ h => by simp [VarEnv.empty] at h)
  have hargRead : ∀ (k : Fin regEntries.length),
      ∃ (a_k : Preterm) (t0 : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) (emptyFrame (mm0Sig leanAlphaTheory)).arity) [] (F.arity k).2),
        args[(regEntries.get k).1]? = some a_k ∧
        LHasType [] a_k (F.arity k).2.val ∧
        readTerm (fun _ => none) (VarEnv.empty (S := mm0Sig leanAlphaTheory)) a_k = some ⟨(F.arity k).2, t0⟩ := by
    intro k
    obtain ⟨inst, hinst, _, _⟩ := hinstEx
    obtain ⟨s0, deps0, hj0, hs0, _⟩ := hregSpec (regEntries.get k) (List.get_mem regEntries k)
    obtain ⟨a_k, ha_k, hfits_k⟩ := forall₂_getElem? hinst.admissible.typed (regEntries.get k).1 hj0
    cases hfits_k with
    | regular htype_k =>
        obtain ⟨ms_k, t0, hms_k, hread0⟩ := ReadsTerm.of_hasType leanAlphaTheory_tableWF hwfNil hcrNil htype_k
        have hmsEq : ms_k = (F.arity k).2 := Subtype.ext (hms_k.trans hs0.symm)
        subst hmsEq
        exact ⟨a_k, t0, ha_k, hs0.symm ▸ htype_k, (readTerm_eq_some_iff _ _ _ _ _).mpr hread0⟩
  let regMapF : RegMap leanAlphaTheory F := axRegMap ax assign.bMap regEntries
  let env0 : VarEnv (mm0Sig leanAlphaTheory) Γ := axEnv0 ax assign.bMap
  let rule := (axiomRule? leanAlphaTheory ax Γ assign.bMap claimHead).get hok
  have hruleEq : ∃ tC premsF, rule = ⟨F, premsF, ⟨claimHead, Γ, .cons tC .nil⟩⟩ ∧
      ReadsTerm regMapF env0 ax.conclusion claimHead.val tC ∧
      List.Forall₂
        (fun (premJ : Judgment (mm0JudgeArity leanAlphaTheory) F) (h : Preterm) =>
          ∃ (t : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) F.arity) Γ premJ.head.val),
            premJ = ⟨premJ.head, Γ, .cons t .nil⟩ ∧
            ReadsTerm regMapF env0 h premJ.head.val t)
        premsF ax.hypotheses := by
    obtain ⟨re, tC, premsF, hre, _, _, hrc, hfa, hrule⟩ := hex
    have hEqRe : re = regEntries := Option.some.inj (hre.symm.trans hregEq)
    subst hEqRe
    exact ⟨tC, premsF, Option.some.inj ((Option.some_get hok).trans hrule), hrc, hfa⟩
  have hrel : SubstEnvRel regMapF regMap_world σB (Substitution.ofList args) ax.arguments.length
      (fun _ => none) env0 (fun _ => none) := {
    bound_sub := fun _ _ h => by cases h
    bound_inj := fun _ _ _ h => by cases h
    env_bound := fun i _ hilt hi => by
      simp only [env0, axEnv0, hilt, ↓reduceIte, assign, assignZero, List.lookup] at hi; cases hi
    reg_ok := fun j k depIdxs _ hreg => by
      cases hf : regEntries.findFinIdx? (fun e => e.1 == j) with
      | none => simp [regMapF, axRegMap, hf] at hreg
      | some k' =>
          simp only [regMapF, axRegMap, hf, Option.some.injEq] at hreg
          cases hreg
          have hkj : (regEntries.get k).1 = j := by
            have hsat : (regEntries[k.val].1 == j) = true := (List.findFinIdx?_eq_some_iff.mp hf).1
            simpa using eq_of_beq hsat
          obtain ⟨a_k, t0, ha_k, htype_k, hrt0⟩ := hargRead k
          have hread0 : ReadsTerm (fun _ => none) (VarEnv.empty (S := mm0Sig leanAlphaTheory)) a_k (F.arity k).2 t0 :=
            (readTerm_eq_some_iff _ _ _ _ _).mp hrt0
          have hσEq := hσB k a_k t0 ha_k hrt0
          refine ⟨a_k, (fun _ => none), hkj ▸ ha_k, hσEq ▸ hliftGround hread0 (fun _ => none), ?_⟩
          intro y hy
          exact False.elim (not_occurs_of_varsBelow (Nat.zero_le y) htype_k.varsBelow hy)
  }
  have hboundFormal : ∀ (u s0 : Nat), ax.arguments[u]? = some (Binder.bound s0) → ∃ y, (none : Option Nat) = some y := by
    intro u s0 hu
    have hmem : u ∈ boundPositions ax.arguments := (mem_boundPositions_iff _ u).mpr ⟨s0, hu⟩
    rw [hnb] at hmem; cases hmem
  have haxAdm := tableWF_thm leanAlphaTheory_tableWF haxFound
  refine ⟨?_, ?_⟩
  · obtain ⟨inst, hinst, hconclEq, _⟩ := hinstEx
    subst hconclEq
    obtain ⟨tC, premsF, hre, hreadC, _⟩ := hruleEq
    have h1 := instantiate_liftRuleJudgment (B := B_world) (σ := σB') rule.conclusion
    refine Eq.trans h1 ?_
    have hinstEq : rule.conclusion.instantiate σB' =
        ⟨claimHead, Γ, .cons (instantiate σB tC) .nil⟩ := by
      have : ∀ (r : ContextualInference (mm0JudgeArity leanAlphaTheory)) (hf : r.frame = F)
          (h : r = ⟨F, premsF, ⟨claimHead, Γ, .cons tC .nil⟩⟩),
          r.conclusion.instantiate (castMM0Assign hf σB) = ⟨claimHead, Γ, .cons (instantiate σB tC) .nil⟩ := by
        intro r hf h; subst h; rfl
      exact this rule hFrameEq hre
    rw [hinstEq]
    have hreadInst : ReadsTerm regMap_world (fun _ => none) inst.conclusion claimHead.val (instantiate σB tC) :=
      hreadC.instantiate_substitute σB (Substitution.ofList args) ax.arguments
        (fun _ => none) hboundFormal ⟨haxAdm.conclusion.choose, haxAdm.conclusion.choose_spec.choose_spec.1⟩
        hinst.conclusion hrel
    have hreadTarget : ReadsTerm regMap_world (fun _ => none) inst.conclusion claimHead.val
        (rename (S := S_world) (Δ := Γ) (fun _ (v : Var [] _) => nomatch v) t) := by
      let rEmpty : Ren (mm0Sig leanAlphaTheory) [] Γ := fun _ v => nomatch v
      have hren := hread.rename_env rEmpty
      have hmapEmpty : VarEnv.mapRen rEmpty (VarEnv.empty (S := mm0Sig leanAlphaTheory)) =
          (fun _ => none) := funext fun _ => rfl
      rw [hmapEmpty] at hren
      exact hren
    obtain ⟨_, htEq⟩ := hreadInst.deterministic hreadTarget
    exact congrArg (fun u => mkClaimJ (Γ := Γ) u) (eq_of_heq htEq)
  · intro p
    obtain ⟨inst, hinst, _, hch⟩ := hinstEx
    obtain ⟨tC, premsF, hre, _, hfaP⟩ := hruleEq
    have hlen1 : premsF.length = ax.hypotheses.length := hfaP.length_eq
    have hlen2 : ax.hypotheses.length = inst.hypotheses.length := hinst.hypotheses.length_eq
    have hlen3 : children.length = inst.hypotheses.length := hch.length_eq
    have hpLt : p.val < premsF.length := by
      have := p.isLt
      change p.val < (rule.premises.map (liftRuleJudgment (B := B_world))).length at this
      rw [List.length_map, hre] at this; exact this
    have hlt_ax : p.val < ax.hypotheses.length := by omega
    let pf_p := children[p.val]'(by omega)
    let h_p := inst.hypotheses[p.val]'(by omega)
    let axh_p := ax.hypotheses[p.val]'hlt_ax
    have hpf_get : children[p.val]? = some pf_p := List.getElem?_eq_getElem (by omega)
    have hh_get : inst.hypotheses[p.val]? = some h_p := List.getElem?_eq_getElem (by omega)
    have haxh_get : ax.hypotheses[p.val]? = some axh_p := List.getElem?_eq_getElem hlt_ax
    have hchk_p : LChecks [] [] pf_p h_p := by
      have : ∀ (cs : List ProofWitness) (es : List Preterm)
          (_ : ProofWitness.ChecksList leanAlphaTheory.termSignature (fun _ => none)
            leanAlphaTheory.theoremSignature [] [] cs es) {i : Nat} {c0 : ProofWitness} {e0 : Preterm},
          cs[i]? = some c0 → es[i]? = some e0 → LChecks [] [] c0 e0 := by
        intro cs
        induction cs with
        | nil => intro es hcL _ _ _ h; simp at h
        | cons c cs' ih =>
            intro es hcL i c0 e0 h1 h2
            cases hcL with
            | cons hc0 hrest =>
                cases i with
                | zero => simp at h1 h2; subst h1; subst h2; exact hc0
                | succ i' => exact ih _ hrest h1 h2
      exact this children inst.hypotheses hch hpf_get hh_get
    have hsub_p : Preterm.Substitutes (Substitution.ofList args) axh_p h_p := by
      obtain ⟨axh_p', hax', hsub⟩ := forall₂_getElem? hinst.hypotheses p.val hh_get
      rw [haxh_get] at hax'; cases hax'; exact hsub
    obtain ⟨h_p0, hget0, tH, hpEq, hreadH⟩ := forall₂_getElem? hfaP p.val haxh_get
    obtain ⟨sH, infoH, htypeH, hinfoH, hprovH⟩ := haxAdm.hypotheses axh_p (List.mem_of_getElem? haxh_get)
    have hsHClaim : sH = claimSortIdx := leanAlpha_provable_sort_eq_claim hinfoH hprovH
    have hhdEq : h_p0.head = claimHead := by
      cases h_p0.head with
      | mk ms hp =>
          have hms : ms.val = claimSortIdx := leanAlpha_provable_sort_eq_claim hp.choose_spec.1 hp.choose_spec.2
          exact Subtype.ext (Subtype.ext hms)
    have hreadH' : ReadsTerm regMap_world (fun _ => none) h_p h_p0.head.val (instantiate σB tH) :=
      hreadH.instantiate_substitute σB (Substitution.ofList args) ax.arguments
        (fun _ => none) hboundFormal ⟨sH, htypeH⟩ hsub_p hrel
    have htypeHp : LHasType [] h_p claimSortIdx := by
      have := htypeH.substitute hinst.admissible.typed hsub_p
      exact hsHClaim ▸ this
    obtain ⟨msP, tP0, hmsP, hreadP0⟩ := ReadsTerm.of_hasType leanAlphaTheory_tableWF hwfNil hcrNil htypeHp
    have hmsPEq : msP = claimSort := Subtype.ext hmsP
    subst hmsPEq
    let tP : GTerm [] claimSort :=
      instantiate (S := mm0Sig leanAlphaTheory)
        (source := (emptyFrame (mm0Sig leanAlphaTheory)).arity)
        (target := B_world.arity) (fun q => PEmpty.elim q) tP0
    have hreadP_empty : ReadsTerm regMap_world (VarEnv.empty (S := mm0Sig leanAlphaTheory)) h_p claimSort tP := by
      have h := hliftGround hreadP0 (VarEnv.empty (S := mm0Sig leanAlphaTheory))
      have hrenEq : rename (S := S_world) (Δ := []) (fun _ (v : Var [] _) => nomatch v) tP = tP :=
        (congrArg (fun ρ => rename (S := S_world) ρ tP) (funext fun _ => funext fun v => nomatch v)).trans
          (OSLF.Binding.rename_id tP)
      exact hrenEq ▸ h
    have hreadP_Γ : ReadsTerm regMap_world (fun _ => none) h_p claimSort
        (rename (S := S_world) (Δ := Γ) (fun _ (v : Var [] _) => nomatch v) tP) :=
      hliftGround hreadP0 (fun _ => none)
    have hsubEq_p : Preterm.substitute (Substitution.ofList args) (ax.hypotheses[p.val]'hlt_ax) = some h_p :=
      (Preterm.substitute_eq_some_iff _ _ _).mpr hsub_p
    refine ⟨pf_p, h_p, tP, hlt_ax, hpf_get, hsubEq_p, hchk_p, hreadP_empty, ?_⟩
    have hgetPrem : ((G_LeanAlpha hypsJ).rule site).premises.get p =
        liftRuleJudgment (B := B_world) (rule.premises.get ⟨p.val, by
          have := p.isLt
          change p.val < (rule.premises.map (liftRuleJudgment (B := B_world))).length at this
          rwa [List.length_map] at this⟩) := by
      simp only [G_LeanAlpha, withHypotheses, liftRule, site, mm0Presentation, List.get_eq_getElem]
      exact List.getElem_map _
    refine Eq.trans (congrArg (Judgment.instantiate σ) hgetPrem) ?_
    refine Eq.trans (instantiate_liftRuleJudgment (B := B_world) (σ := σB') _) ?_
    have hpremInst : (rule.premises.get ⟨p.val, by
          have := p.isLt
          change p.val < (rule.premises.map (liftRuleJudgment (B := B_world))).length at this
          rwa [List.length_map] at this⟩).instantiate σB' =
        ⟨claimHead, Γ, .cons (rename (S := S_world) (Δ := Γ) (fun _ (v : Var [] _) => nomatch v) tP) .nil⟩ := by
      have hcast : ∀ (r : ContextualInference (mm0JudgeArity leanAlphaTheory)) (hf : r.frame = F)
          (h : r = ⟨F, premsF, ⟨claimHead, Γ, .cons tC .nil⟩⟩) (hlt : p.val < r.premises.length),
          (r.premises.get ⟨p.val, hlt⟩).instantiate (castMM0Assign hf σB) =
            (premsF.get ⟨p.val, hpLt⟩).instantiate σB := by
        intro r hf h hlt; subst h; rfl
      rw [hcast rule hFrameEq hre _]
      have hpEq' : premsF.get ⟨p.val, hpLt⟩ = h_p0 := by
        have := List.getElem?_eq_getElem hpLt
        rw [hget0] at this; exact (Option.some.inj this).symm
      rw [hpEq']
      have hinstH : h_p0.instantiate σB = ⟨h_p0.head, Γ, .cons (instantiate σB tH) .nil⟩ := by
        cases h_p0 with | mk hd0 ctx0 args0 => dsimp only at tH hpEq; cases hpEq; rfl
      rw [hinstH]
      have hdet : ∀ (hd : MM0Head leanAlphaTheory) (tH' : GTerm Γ hd.val),
          hd = claimHead →
          ReadsTerm regMap_world (fun _ => none) h_p hd.val tH' →
          (⟨hd, Γ, .cons tH' .nil⟩ : Judgment (mm0JudgeArity leanAlphaTheory) B_world) =
            ⟨claimHead, Γ, .cons (rename (S := S_world) (Δ := Γ) (fun _ (v : Var [] _) => nomatch v) tP) .nil⟩ := by
        rintro _ tH' rfl hr
        obtain ⟨_, he⟩ := hr.deterministic hreadP_Γ
        exact congrArg (fun u => (⟨claimHead, Γ, .cons u .nil⟩ : Judgment (mm0JudgeArity leanAlphaTheory) B_world))
          (eq_of_heq he)
      exact hdet h_p0.head (instantiate σB tH) hhdEq hreadH'
    rw [hpremInst]; rfl

theorem groundChecks_noBound {id : Nat} {args : List Preterm} {children : List ProofWitness} {e : Preterm}
    (hc : LChecks [] [] (.theoremApp id args children) e)
    (htsSome : (leanAlphaTheory.theoremSignature id).isSome = true) :
    boundPositions ((leanAlphaTheory.theoremSignature id).get htsSome).arguments = [] := by
  have haxFound : leanAlphaTheory.theoremSignature id = some ((leanAlphaTheory.theoremSignature id).get htsSome) :=
    (Option.some_get htsSome).symm
  cases hc with
  | theoremApp hf hinst _ =>
      have hdeclEq : _ = (leanAlphaTheory.theoremSignature id).get htsSome :=
        Option.some.inj (hf.symm.trans haxFound)
      subst hdeclEq
      cases hbp : boundPositions _ with
      | nil => rfl
      | cons u _ =>
          have hum : u ∈ boundPositions ((leanAlphaTheory.theoremSignature id).get htsSome).arguments := by
            rw [hbp]; exact List.mem_cons_self
          obtain ⟨s0, hu⟩ := (mem_boundPositions_iff _ u).mp hum
          obtain ⟨_, _, hfits⟩ := forall₂_getElem? hinst.admissible.typed u hu
          cases hfits with | bound h0 => simp at h0

theorem groundChecks_argRead {id : Nat} {args : List Preterm} {children : List ProofWitness} {e : Preterm}
    (Γ : Ctx (mm0Sig leanAlphaTheory))
    (hc : LChecks [] [] (.theoremApp id args children) e)
    (htsSome : (leanAlphaTheory.theoremSignature id).isSome = true)
    (hnb : boundPositions ((leanAlphaTheory.theoremSignature id).get htsSome).arguments = [])
    (hregSome : ((regularPositions ((leanAlphaTheory.theoremSignature id).get htsSome).arguments).mapM
      (axRegEntryFn leanAlphaTheory ((leanAlphaTheory.theoremSignature id).get htsSome) Γ
        (assignZero ((leanAlphaTheory.theoremSignature id).get htsSome) Γ hnb).bMap)).isSome = true) :
    let ax := (leanAlphaTheory.theoremSignature id).get htsSome
    let regEntries := ((regularPositions ax.arguments).mapM
      (axRegEntryFn leanAlphaTheory ax Γ (assignZero ax Γ hnb).bMap)).get hregSome
    ∀ (k : Fin regEntries.length),
      ∃ (a_k : Preterm) (t0 : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) (emptyFrame (mm0Sig leanAlphaTheory)).arity) [] (regEntries.get k).2.2),
        args[(regEntries.get k).1]? = some a_k ∧
        readTerm (fun _ => none) (VarEnv.empty (S := mm0Sig leanAlphaTheory)) a_k = some ⟨(regEntries.get k).2.2, t0⟩ := by
  intro ax regEntries k
  have haxFound : leanAlphaTheory.theoremSignature id = some ax := (Option.some_get htsSome).symm
  have hregEq : (regularPositions ax.arguments).mapM
      (axRegEntryFn leanAlphaTheory ax Γ (assignZero ax Γ hnb).bMap) = some regEntries :=
    (Option.some_get hregSome).symm
  obtain ⟨re, _, _, hre, _, hrs, _⟩ := axiomRule?_of_boundAssign haxFound Γ (assignZero ax Γ hnb)
  have hReEq : regEntries = re := Option.some.inj (hregEq.symm.trans hre)
  have hregSpec : ∃ s deps, ax.arguments[(regEntries.get k).1]? = some (.regular s deps) ∧ (regEntries.get k).2.2.val = s := by
    have ⟨s, deps, hj, hs, _⟩ := hrs (regEntries.get k) (hReEq ▸ List.get_mem regEntries k)
    exact ⟨s, deps, hj, hs⟩
  obtain ⟨s0, deps0, hj0, hs0⟩ := hregSpec
  have hcrNil : CtxReading leanAlphaTheory [] [] (VarEnv.empty (S := mm0Sig leanAlphaTheory))
      (emptyFrame (mm0Sig leanAlphaTheory)) (fun _ => none) := {
    bound_some := fun _ _ h => by simp at h
    env_some_bound := fun _ _ _ h => by simp [VarEnv.empty] at h
    reg_none := fun _ _ _ h => by simp at h
    env_inj := fun _ _ _ _ _ _ h => by simp [VarEnv.empty] at h
    env_surj := fun _ v => nomatch v
    reg_some := fun _ _ _ h => by simp at h
    reg_some_ctx := fun _ _ _ h => by cases h
  }
  have hwfNil : Context.WellFormed leanAlphaTheory.sortSignature [] :=
    (Context.check_iff leanAlphaTheory.sortSignature []).mp rfl
  cases hc with
  | theoremApp hf hinst _ =>
      have hdeclEq : _ = ax := Option.some.inj (hf.symm.trans haxFound)
      subst hdeclEq
      obtain ⟨a_k, ha_k, hfits_k⟩ := forall₂_getElem? hinst.admissible.typed (regEntries.get k).1 hj0
      cases hfits_k with
      | regular htype_k =>
          obtain ⟨ms_k, t0, hms_k, hread0⟩ := ReadsTerm.of_hasType leanAlphaTheory_tableWF hwfNil hcrNil htype_k
          have hmsEq : ms_k = (regEntries.get k).2.2 := Subtype.ext (hms_k.trans hs0.symm)
          subst hmsEq
          exact ⟨a_k, t0, ha_k, (readTerm_eq_some_iff _ _ _ _ _).mpr hread0⟩

/-- Lift any closed ground `LChecks [] [] pf e` proof (such as `Universe.prove`,
`Instantiation.universeProof`, or `Instantiation.listProof`, which use only 0-bound-var
axioms and closed terms) into a closed `DerivFrom` tree in `G_LeanAlpha hypsJ` at ANY `Γ`. -/
def groundChecksToDerivFrom {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    (Γ : Ctx (mm0Sig leanAlphaTheory)) :
    ∀ {pf : ProofWitness} {e : Preterm} (_ : LChecks [] [] pf e)
      {t : GTerm [] claimSort} (_ : ReadsTerm regMap_world (VarEnv.empty (S := mm0Sig leanAlphaTheory)) e claimSort t),
      DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
        (mkClaimJ (Γ := Γ) (rename (S := S_world) (Δ := Γ) (fun _ (v : Var [] _) => nomatch v) t))
  | .hyp idx, _, hc, _, _ => False.elim (by cases hc with | hyp h => simp at h)
  | .conversion c pf', e, hc, t, hread =>
      have hpf : LChecks [] [] pf' e := by
        cases hc with
        | conversion hcc hpf => exact convChecks_eq_of_noDefs hcc ▸ hpf
      groundChecksToDerivFrom Γ hpf hread
  | .theoremApp id args children, e, hc, t, hread =>
      have htsSome : (leanAlphaTheory.theoremSignature id).isSome = true := by
        cases hc with | theoremApp hf _ _ => simp [hf]
      let ax := (leanAlphaTheory.theoremSignature id).get htsSome
      have haxFound : leanAlphaTheory.theoremSignature id = some ax := (Option.some_get htsSome).symm
      have hnb : boundPositions ax.arguments = [] := groundChecks_noBound hc htsSome
      let assign := assignZero ax Γ hnb
      have hex := axiomRule?_of_boundAssign haxFound Γ assign
      have hok : (axiomRule? leanAlphaTheory ax Γ assign.bMap claimHead).isSome = true := by
        obtain ⟨_, _, _, _, _, _, _, _, hrule⟩ := hex; simp [hrule]
      have hregSome : ((regularPositions ax.arguments).mapM
          (axRegEntryFn leanAlphaTheory ax Γ assign.bMap)).isSome = true := by
        obtain ⟨re, _, _, hre, _⟩ := hex; simp [hre]
      let regEntries := ((regularPositions ax.arguments).mapM
        (axRegEntryFn leanAlphaTheory ax Γ assign.bMap)).get hregSome
      let F : Frame (mm0Sig leanAlphaTheory) :=
        ⟨Fin regEntries.length, fun k => ((regEntries.get k).2.1.map fun p => p.1.1, (regEntries.get k).2.2)⟩
      have hFrameEq : ((axiomRule? leanAlphaTheory ax Γ assign.bMap claimHead).get hok).frame = F := by
        obtain ⟨re, _, _, hre, _, _, _, _, hrule⟩ := hex
        have hEqRe : re = regEntries := Option.some.inj (hre.symm.trans (Option.some_get hregSome).symm)
        subst hEqRe
        simp [hrule, F]
      have hargRead := groundChecks_argRead Γ hc htsSome hnb hregSome
      let σB : OSLF.Binding.ContextualFamily.Assignment F.arity B_world.arity := fun k =>
        match ha : args[(regEntries.get k).1]? with
        | none => False.elim (by obtain ⟨_, _, h, _⟩ := hargRead k; rw [ha] at h; cases h)
        | some a_k =>
            match hr : readTerm (fun _ => none) (VarEnv.empty (S := mm0Sig leanAlphaTheory)) a_k with
            | none => False.elim (by obtain ⟨_, _, h1, h2⟩ := hargRead k; rw [ha] at h1; cases h1; rw [hr] at h2; cases h2)
            | some ⟨s', t0⟩ =>
                have hsEq : s' = (F.arity k).2 := by
                  obtain ⟨_, _, h1, h2⟩ := hargRead k
                  rw [ha] at h1; cases h1
                  rw [hr] at h2; cases h2; rfl
                rename (S := S_world) (Δ := (F.arity k).1) (fun _ (v : Var [] _) => nomatch v)
                  (instantiate (S := mm0Sig leanAlphaTheory)
                    (source := (emptyFrame (mm0Sig leanAlphaTheory)).arity)
                    (target := B_world.arity) (fun p => PEmpty.elim p) (hsEq ▸ t0))
      have hσB : ∀ k a_k t0,
          args[(regEntries.get k).1]? = some a_k →
          readTerm (fun _ => none) (VarEnv.empty (S := mm0Sig leanAlphaTheory)) a_k = some ⟨(regEntries.get k).2.2, t0⟩ →
          σB k = rename (S := S_world) (Δ := (regEntries.get k).2.1.map fun p => p.1.1)
            (fun _ (v : Var [] _) => nomatch v)
            (instantiate (S := mm0Sig leanAlphaTheory)
              (source := (emptyFrame (mm0Sig leanAlphaTheory)).arity)
              (target := B_world.arity) (fun p => PEmpty.elim p) t0) := by
        intro k a_k t0 ha_k hrt0
        dsimp only [σB]
        split
        · rename_i hnone; rw [ha_k] at hnone; cases hnone
        · rename_i a_k' ha'; rw [ha_k] at ha'; cases ha'
          split
          · rename_i hnone; rw [hrt0] at hnone; cases hnone
          · rename_i s' t0' hr'; rw [hrt0] at hr'; cases hr'; rfl
      let site : (G_LeanAlpha hypsJ).Site :=
        Sum.inl (MM0Site.axiomSite id ax haxFound Γ assign claimHead hok)
      let σ : OSLF.Binding.ContextualFamily.Assignment ((G_LeanAlpha hypsJ).rule site).frame.arity (emptyFrame S_world).arity :=
        fun k => freezeTerm (B := B_world) (castMM0Assign hFrameEq σB k)
      have hspec := groundChecks_theoremApp_spec (hypsJ := hypsJ) Γ hc hread htsSome hnb hok hregSome hFrameEq σB hσB
      hspec.1 ▸ DerivFrom.rule site σ fun p =>
        have hpSpec := hspec.2 p
        have hplt : p.val < children.length := by
          obtain ⟨_, _, _, _, h1, _⟩ := hpSpec
          exact (List.getElem?_eq_some_iff.mp h1).1
        have hlt_ax : p.val < ax.hypotheses.length := by
          obtain ⟨_, _, _, hlt, _⟩ := hpSpec; exact hlt
        let h_p_opt := Preterm.substitute (Substitution.ofList args) (ax.hypotheses[p.val]'hlt_ax)
        have hsubSome : h_p_opt.isSome = true := by
          obtain ⟨_, _, _, _, _, h2, _⟩ := hpSpec
          exact Option.isSome_iff_exists.mpr ⟨_, h2⟩
        let h_p := h_p_opt.get hsubSome
        have hh_p_eq : h_p_opt = some h_p := (Option.some_get hsubSome).symm
        have hchk_p : LChecks [] [] (children[p.val]'hplt) h_p := by
          obtain ⟨pf', h', _, _, h1, h2, h3, _⟩ := hpSpec
          have hEq1 : pf' = children[p.val]'hplt := Option.some.inj (h1.symm.trans (List.getElem?_eq_getElem hplt))
          have hEq2 : h' = h_p := Option.some.inj (h2.symm.trans hh_p_eq)
          subst hEq1; subst hEq2; exact h3
        have hrtSome : (readTerm regMap_world (VarEnv.empty (S := mm0Sig leanAlphaTheory)) h_p).isSome = true := by
          obtain ⟨_, h', _, _, _, h2, _, h4, _⟩ := hpSpec
          have hEq2 : h' = h_p := Option.some.inj (h2.symm.trans hh_p_eq)
          subst hEq2; rw [(readTerm_eq_some_iff _ _ _ _ _).mpr h4]; rfl
        let resP := (readTerm regMap_world (VarEnv.empty (S := mm0Sig leanAlphaTheory)) h_p).get hrtSome
        have hsP : resP.1 = claimSort := by
          obtain ⟨_, h', _, _, _, h2, _, h4, _⟩ := hpSpec
          have hEq2 : h' = h_p := Option.some.inj (h2.symm.trans hh_p_eq)
          subst hEq2
          have h5 := (readTerm_eq_some_iff _ _ _ _ _).mpr h4
          exact congrArg Sigma.fst (Option.some.inj ((Option.some_get hrtSome).trans h5))
        have hreadP : ReadsTerm regMap_world (VarEnv.empty (S := mm0Sig leanAlphaTheory)) h_p claimSort (hsP ▸ resP.2) := by
          have h0 := (readTerm_eq_some_iff _ _ _ _ _).mp (Option.some_get hrtSome).symm
          have hcast : ∀ (s0 : MM0Sort leanAlphaTheory) (t0 : GTerm [] s0) (hs : s0 = claimSort),
              ReadsTerm regMap_world (VarEnv.empty (S := mm0Sig leanAlphaTheory)) h_p s0 t0 →
              ReadsTerm regMap_world (VarEnv.empty (S := mm0Sig leanAlphaTheory)) h_p claimSort (hs ▸ t0) := by
            rintro _ t0 rfl h; exact h
          exact hcast resP.1 resP.2 hsP h0
        have hPremEq : (((G_LeanAlpha hypsJ).rule site).premises.get p).instantiate σ =
            mkClaimJ (Γ := Γ) (rename (S := S_world) (Δ := Γ) (fun _ (v : Var [] _) => nomatch v) (hsP ▸ resP.2)) := by
          obtain ⟨_, h', _, _, _, h2, _, h4, h5⟩ := hpSpec
          have hEq2 : h' = h_p := Option.some.inj (h2.symm.trans hh_p_eq)
          subst hEq2
          have ⟨_, htEq⟩ := h4.deterministic hreadP
          cases eq_of_heq htEq
          exact h5
        hPremEq.symm ▸ groundChecksToDerivFrom Γ hchk_p hreadP
termination_by pf => sizeOf pf
decreasing_by
  · simp_wf
  · have h1 : sizeOf children[p.val] < sizeOf children := List.sizeOf_lt_of_mem (List.getElem_mem hplt)
    simp_wf; omega

/-! ## Section 2b: Ground Wrappers, Generic `fireAxiomRaw`, and Thin Core Axiom Wrappers -/

/-! ### Polymorphic `ReadsTerm` for closed ground encodings (`num`, `word`, `name`, `level`, `levels`) -/

theorem readsTerm_num {Γ : Ctx (mm0Sig leanAlphaTheory)} (env : VarEnv (mm0Sig leanAlphaTheory) Γ) :
    ∀ n : Nat, ReadsTerm regMap_world env (num n) numSort (tNum n)
  | 0 => ReadsTerm.term (args := []) opZero rfl rfl ReadsArgs.nil
  | n + 1 =>
      ReadsTerm.term (args := [num n]) opNext rfl rfl
        (ReadsArgs.cons (xs := []) (by decide) (readsTerm_num env n) ReadsArgs.nil)

theorem readsTerm_word {Γ : Ctx (mm0Sig leanAlphaTheory)} (env : VarEnv (mm0Sig leanAlphaTheory) Γ)
    (n : Nat) : ReadsTerm regMap_world env (word n) wordSort (tWord n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero =>
          rw [word, tWord]
          exact ReadsTerm.term (args := []) opEndBits rfl rfl ReadsArgs.nil
      | succ k =>
          rw [word, tWord]
          have hsub := ih ((k + 1) / 2) (by omega)
          split
          · exact ReadsTerm.term (args := [word ((k + 1) / 2)]) opBitZero rfl rfl
              (ReadsArgs.cons (xs := []) (by decide) hsub ReadsArgs.nil)
          · exact ReadsTerm.term (args := [word ((k + 1) / 2)]) opBitOne rfl rfl
              (ReadsArgs.cons (xs := []) (by decide) hsub ReadsArgs.nil)

theorem readsTerm_encodeName {Γ : Ctx (mm0Sig leanAlphaTheory)}
    (env : VarEnv (mm0Sig leanAlphaTheory) Γ) :
    ∀ c : Lean.Name, ReadsTerm regMap_world env (encodeName c) nameSort (tName c)
  | .anonymous => ReadsTerm.term (args := []) opAnon rfl rfl ReadsArgs.nil
  | .str p s =>
      ReadsTerm.term (args := [encodeName p, word (textCode s)]) opStrName rfl rfl
        (ReadsArgs.cons (xs := []) (by decide) (readsTerm_encodeName env p)
          (ReadsArgs.cons (xs := []) (by decide) (readsTerm_word env (textCode s)) ReadsArgs.nil))
  | .num p k =>
      ReadsTerm.term (args := [encodeName p, word k]) opNumName rfl rfl
        (ReadsArgs.cons (xs := []) (by decide) (readsTerm_encodeName env p)
          (ReadsArgs.cons (xs := []) (by decide) (readsTerm_word env k) ReadsArgs.nil))

theorem readsTerm_level {Γ : Ctx (mm0Sig leanAlphaTheory)} (env : VarEnv (mm0Sig leanAlphaTheory) Γ) :
    ∀ l : VLevel, ReadsTerm regMap_world env (level l) levelSort (tLevel l)
  | .zero => ReadsTerm.term (args := []) opBase rfl rfl ReadsArgs.nil
  | .param i =>
      ReadsTerm.term (args := [num i]) opParam rfl rfl
        (ReadsArgs.cons (xs := []) (by decide) (readsTerm_num env i) ReadsArgs.nil)
  | .succ l =>
      ReadsTerm.term (args := [level l]) opSucc rfl rfl
        (ReadsArgs.cons (xs := []) (by decide) (readsTerm_level env l) ReadsArgs.nil)
  | .max a b =>
      ReadsTerm.term (args := [level a, level b]) opJoin rfl rfl
        (ReadsArgs.cons (xs := []) (by decide) (readsTerm_level env a)
          (ReadsArgs.cons (xs := []) (by decide) (readsTerm_level env b) ReadsArgs.nil))
  | .imax a b =>
      ReadsTerm.term (args := [level a, level b]) opImax rfl rfl
        (ReadsArgs.cons (xs := []) (by decide) (readsTerm_level env a)
          (ReadsArgs.cons (xs := []) (by decide) (readsTerm_level env b) ReadsArgs.nil))

theorem readsTerm_levels {Γ : Ctx (mm0Sig leanAlphaTheory)}
    (env : VarEnv (mm0Sig leanAlphaTheory) Γ) :
    ∀ ls : List VLevel, ReadsTerm regMap_world env (levels ls) levelsSort (tLevels ls)
  | [] => ReadsTerm.term (args := []) opNil rfl rfl ReadsArgs.nil
  | l :: ls =>
      ReadsTerm.term (args := [level l, levels ls]) opCons rfl rfl
        (ReadsArgs.cons (xs := []) (by decide) (readsTerm_level env l)
          (ReadsArgs.cons (xs := []) (by decide) (readsTerm_levels env ls) ReadsArgs.nil))

theorem readsTerm_equiv (U : Nat) (a b : VLevel) :
    ReadsTerm regMap_world (VarEnv.empty (S := mm0Sig leanAlphaTheory))
      (op .equiv [num U, level a, level b]) claimSort (tEquiv (tNum U) (tLevel a) (tLevel b)) :=
  ReadsTerm.term (args := [num U, level a, level b]) opEquiv rfl rfl
    (ReadsArgs.cons (xs := []) (by decide) (readsTerm_num _ U)
      (ReadsArgs.cons (xs := []) (by decide) (readsTerm_level _ a)
        (ReadsArgs.cons (xs := []) (by decide) (readsTerm_level _ b) ReadsArgs.nil)))

theorem readsTerm_inst (ls : List VLevel) (a b : VLevel) :
    ReadsTerm regMap_world (VarEnv.empty (S := mm0Sig leanAlphaTheory))
      (mkInst (levels ls) (level a) (level b)) claimSort (tInst (tLevels ls) (tLevel a) (tLevel b)) :=
  ReadsTerm.term (args := [levels ls, level a, level b]) opInst rfl rfl
    (ReadsArgs.cons (xs := []) (by decide) (readsTerm_levels _ ls)
      (ReadsArgs.cons (xs := []) (by decide) (readsTerm_level _ a)
        (ReadsArgs.cons (xs := []) (by decide) (readsTerm_level _ b) ReadsArgs.nil)))

theorem readsTerm_instList (ls xs ys : List VLevel) :
    ReadsTerm regMap_world (VarEnv.empty (S := mm0Sig leanAlphaTheory))
      (mkInstList (levels ls) (levels xs) (levels ys)) claimSort
      (tInstList (tLevels ls) (tLevels xs) (tLevels ys)) :=
  ReadsTerm.term (args := [levels ls, levels xs, levels ys]) opInstList rfl rfl
    (ReadsArgs.cons (xs := []) (by decide) (readsTerm_levels _ ls)
      (ReadsArgs.cons (xs := []) (by decide) (readsTerm_levels _ xs)
        (ReadsArgs.cons (xs := []) (by decide) (readsTerm_levels _ ys) ReadsArgs.nil)))

/-! ### 3-line ground `DerivFrom` wrappers for `equiv`, `inst`, `instList` -/

def equivDerivFrom {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    (Γ : Ctx (mm0Sig leanAlphaTheory)) (U : Nat) (a b : VLevel)
    (ha : a.WF U) (hb : b.WF U) (heq : a ≈ b) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := Γ) (tEquiv (tNum U) (tLevel a) (tLevel b))) :=
  have hren :
      rename (S := S_world) (Δ := Γ) (fun _ (v : Var [] _) => nomatch v)
        (tEquiv (tNum U) (tLevel a) (tLevel b)) = tEquiv (tNum U) (tLevel a) (tLevel b) := by
    simp only [tEquiv, rename, renameArgs, liftRen, rename_tNum, rename_tLevel]
  hren ▸ groundChecksToDerivFrom Γ
    (universeProveTotal_checks (ctx := []) (hs := []) ha hb heq) (readsTerm_equiv U a b)

def instLevelDerivFrom {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    (Γ : Ctx (mm0Sig leanAlphaTheory)) (ls : List VLevel) (l : VLevel) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := Γ) (tInst (tLevels ls) (tLevel l) (tLevel (l.inst ls)))) :=
  have hren :
      rename (S := S_world) (Δ := Γ) (fun _ (v : Var [] _) => nomatch v)
        (tInst (tLevels ls) (tLevel l) (tLevel (l.inst ls))) =
      tInst (tLevels ls) (tLevel l) (tLevel (l.inst ls)) := by
    simp only [tInst, rename, renameArgs, liftRen, rename_tLevels, rename_tLevel]
  hren ▸ groundChecksToDerivFrom Γ
    (universeProof_checks (ctx := []) (hs := []) ls l) (readsTerm_inst ls l (l.inst ls))

def instListDerivFrom {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    (Γ : Ctx (mm0Sig leanAlphaTheory)) (ls xs : List VLevel) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := Γ) (tInstList (tLevels ls) (tLevels xs) (tLevels (xs.map (·.inst ls))))) :=
  have hren :
      rename (S := S_world) (Δ := Γ) (fun _ (v : Var [] _) => nomatch v)
        (tInstList (tLevels ls) (tLevels xs) (tLevels (xs.map (·.inst ls)))) =
      tInstList (tLevels ls) (tLevels xs) (tLevels (xs.map (·.inst ls))) := by
    simp only [tInstList, rename, renameArgs, liftRen, rename_tLevels]
  hren ▸ groundChecksToDerivFrom Γ
    (listProof_checks (ctx := []) (hs := []) ls xs) (readsTerm_instList ls xs (xs.map (·.inst ls)))

/-! ### `assignOne`, `assignTwo`, `bindOrWeaken2`, `eval_ax_rvar_bind2`, and `eval_ax_bvar` -/

/-- `BoundAssign` for any axiom whose sole bound argument is `{0 : expr}`. -/
def assignOne (ax : TheoremDecl) (Γ : Ctx (mm0Sig leanAlphaTheory))
    (hb : boundPositions ax.arguments = [0])
    (h0 : ax.arguments[0]? = some (.bound exprSortIdx))
    (v₀ : Var Γ exprSort) : BoundAssign leanAlphaTheory ax Γ where
  bMap := [(0, ⟨exprSort, v₀⟩)]
  nodup := List.nodup_singleton 0
  onlyBound u hu := by
    cases u with
    | zero => rw [hb]; exact List.mem_cons_self
    | succ _ => simp [List.lookup] at hu
  covers u hu := by
    rw [hb, List.mem_singleton] at hu
    subst hu
    exact ⟨exprSort, v₀, rfl, by simp [h0, exprSort, Binder.sort]⟩
  inj u₁ u₂ _ _ _ _ h1 h2 _ := by
    cases u₁ with
    | zero =>
        cases u₂ with
        | zero => rfl
        | succ _ => simp [List.lookup] at h2
    | succ _ => simp [List.lookup] at h1

/-- `BoundAssign` for any axiom whose bound arguments are `{0 1 : expr}`. -/
def assignTwo (ax : TheoremDecl) (Γ : Ctx (mm0Sig leanAlphaTheory))
    (hb : boundPositions ax.arguments = [0, 1])
    (h0 : ax.arguments[0]? = some (.bound exprSortIdx))
    (h1 : ax.arguments[1]? = some (.bound exprSortIdx))
    (v₀ v₁ : Var Γ exprSort)
    (hne : sameVar (S := mm0Sig leanAlphaTheory) v₀ v₁ = false) :
    BoundAssign leanAlphaTheory ax Γ where
  bMap := [(0, ⟨exprSort, v₀⟩), (1, ⟨exprSort, v₁⟩)]
  nodup := by simp
  onlyBound u hu := by
    rcases u with _ | _ | u
    · rw [hb]; simp
    · rw [hb]; simp
    · simp [List.lookup] at hu
  covers u hu := by
    rw [hb] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact ⟨exprSort, v₀, rfl, by simp [h0, exprSort, Binder.sort]⟩
    · exact ⟨exprSort, v₁, rfl, by simp [h1, exprSort, Binder.sort]⟩
  inj u₁ u₂ s₁ s₂ w₁ w₂ hu1 hu2 hs := by
    rcases u₁ with _ | _ | u₁ <;> rcases u₂ with _ | _ | u₂ <;> simp [List.lookup] at hu1 hu2
    · rfl
    · rcases hu1 with ⟨rfl, hw1⟩
      rcases hu2 with ⟨rfl, hw2⟩
      cases hw1; cases hw2
      rw [hne] at hs; cases hs
    · rcases hu1 with ⟨rfl, hw1⟩
      rcases hu2 with ⟨rfl, hw2⟩
      cases hw1; cases hw2
      have hne' : sameVar (S := mm0Sig leanAlphaTheory) v₁ v₀ = false :=
        (sameVar_symm (S := mm0Sig leanAlphaTheory) v₁ v₀).trans hne
      rw [hne'] at hs; cases hs
    · rfl

/-- Renaming used under 2 nested bound variables `u₁` (inner, `v₁ ↦ .zero`) and
`u₀` (outer, `v₀ ↦ .succ .zero`), sending every other `w` to `.succ (.succ w)`. -/
def bindOrWeaken2 {Γ : Ctx (mm0Sig leanAlphaTheory)} (v₀ v₁ : Var Γ exprSort) :
    Ren (mm0Sig leanAlphaTheory) Γ
      ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: (exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) :=
  fun _ w =>
    if h1 : sameVar (S := mm0Sig leanAlphaTheory) v₁ w = true then
      (sameVar_eq h1).1 ▸ Var.zero
    else if h0 : sameVar (S := mm0Sig leanAlphaTheory) v₀ w = true then
      (sameVar_eq h0).1 ▸ Var.succ Var.zero
    else
      .succ (.succ w)

theorem bindOrWeaken2_v1 {Γ : Ctx (mm0Sig leanAlphaTheory)} (v₀ v₁ : Var Γ exprSort) :
    bindOrWeaken2 v₀ v₁ exprSort v₁ = .zero := by
  unfold bindOrWeaken2
  split
  · rfl
  · rename_i h; exact absurd (sameVar_self (S := mm0Sig leanAlphaTheory) v₁) h

theorem bindOrWeaken2_v0 {Γ : Ctx (mm0Sig leanAlphaTheory)} {v₀ v₁ : Var Γ exprSort}
    (hne : sameVar (S := mm0Sig leanAlphaTheory) v₀ v₁ = false) :
    bindOrWeaken2 v₀ v₁ exprSort v₀ = .succ .zero := by
  have hne' : sameVar (S := mm0Sig leanAlphaTheory) v₁ v₀ = false :=
    (sameVar_symm (S := mm0Sig leanAlphaTheory) v₁ v₀).trans hne
  unfold bindOrWeaken2
  simp only [hne', Bool.false_eq_true, ↓reduceDIte]
  split
  · rfl
  · rename_i h; exact absurd (sameVar_self (S := mm0Sig leanAlphaTheory) v₀) h

theorem bindOrWeaken2_ne {Γ : Ctx (mm0Sig leanAlphaTheory)} (v₀ v₁ : Var Γ exprSort)
    {s : MM0Sort leanAlphaTheory} (w : Var Γ s)
    (hne0 : sameVar (S := mm0Sig leanAlphaTheory) v₀ w = false)
    (hne1 : sameVar (S := mm0Sig leanAlphaTheory) v₁ w = false) :
    bindOrWeaken2 v₀ v₁ s w = .succ (.succ w) := by
  simp only [bindOrWeaken2, hne1, hne0, Bool.false_eq_true, ↓reduceDIte]

theorem bindOrWeaken2_succ_zero {Δ : Ctx (mm0Sig leanAlphaTheory)} :
    bindOrWeaken2 (Γ := ((exprSort : (mm0Sig leanAlphaTheory).Srt) ::
        (exprSort : (mm0Sig leanAlphaTheory).Srt) :: Δ)) (.succ .zero) .zero =
      liftRen (Srt := (mm0Sig leanAlphaTheory).Srt) (fun _ v => Var.succ (Var.succ v))
        [exprSort, exprSort] := by
  funext s w
  cases w with
  | zero => rfl
  | succ w' =>
      cases w' with
      | zero => rfl
      | succ w'' => simp only [bindOrWeaken2, sameVar, Bool.false_eq_true, ↓reduceDIte]; rfl

/-- Evaluating a regular metavariable `.var j` of an axiom under 2 local binders
`[(u₁, exprSort), (u₀, exprSort)]` (`u₁ ≠ u₀`, `u₀ ↦ v₀`, `u₁ ↦ v₁`). -/
theorem eval_ax_rvar_bind2 {ax : TheoremDecl} {Γ : Ctx (mm0Sig leanAlphaTheory)}
    {assign : BoundAssign leanAlphaTheory ax Γ}
    {u₀ u₁ : Nat} {v₀ v₁ : Var Γ exprSort}
    (hneU : u₁ ≠ u₀)
    (hu₀ : assign.bMap.lookup u₀ = some ⟨exprSort, v₀⟩)
    (hu₁ : assign.bMap.lookup u₁ = some ⟨exprSort, v₁⟩)
    {regEntries : List (Nat × List ((Σ s : MM0Sort leanAlphaTheory, Var Γ s) × Nat) × MM0Sort leanAlphaTheory)}
    (hregFst : regEntries.map Prod.fst = regularPositions ax.arguments)
    (hregSpec : ∀ e ∈ regEntries, ∃ s deps, ax.arguments[e.1]? = some (.regular s deps) ∧
      e.2.2.val = s ∧
      e.2.1 = allowedVarsIdx (S := mm0Sig leanAlphaTheory)
        ((boundPositions ax.arguments).filterMap fun u => if u ∈ deps then none else assign.bMap.lookup u))
    (k : Fin regEntries.length)
    (σ : OSLF.Binding.ContextualFamily.Assignment (axFrame regEntries).arity B_world.arity)
    {s : MM0Sort leanAlphaTheory}
    {tF : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) (axFrame regEntries).arity)
      ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: (exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) s}
    (hread : ReadsTerm (axRegMap ax assign.bMap regEntries)
      (VarEnv.extend (S := mm0Sig leanAlphaTheory) [(u₁, exprSort), (u₀, exprSort)] (axEnv0 ax assign.bMap))
      (.var (regEntries.get k).1) s tF) :
    ∃ hs : (regEntries.get k).2.2 = s,
      instantiate σ tF =
        hs ▸ (rename (S := S_world)
          (fun s' w => bindOrWeaken2 v₀ v₁ s' (listVarRen (S := mm0Sig leanAlphaTheory) (regEntries.get k).2.1 s' w)) (σ k) :
          GTerm ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: (exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ)
            (regEntries.get k).2.2) := by
  let F : Frame (mm0Sig leanAlphaTheory) := axFrame regEntries
  let env0 : VarEnv (mm0Sig leanAlphaTheory) Γ := axEnv0 ax assign.bMap
  let env2 := VarEnv.extend [(u₁, exprSort), (u₀, exprSort)] env0
  obtain ⟨s0, deps0, hj0, _, hallow⟩ := hregSpec (regEntries.get k) (List.get_mem regEntries k)
  have hnodup : (regEntries.map Prod.fst).Nodup := hregFst ▸ regularPositions_nodup ax.arguments
  have hfindK : regEntries.findFinIdx? (fun e => e.1 == (regEntries.get k).1) = some k := by
    obtain ⟨k', hk', hgk'⟩ := findFinIdx?_eq_some_of_nodup (j := (regEntries.get k).1)
      (by rw [List.mem_map]; exact ⟨regEntries.get k, List.get_mem _ k, rfl⟩)
    have hkeq : k' = k := by
      have hinj := (List.nodup_iff_injective_get.mp hnodup)
      have hmap : (regEntries.map Prod.fst).get ⟨k'.val, by simp⟩ = (regEntries.map Prod.fst).get ⟨k.val, by simp⟩ := by
        simpa [List.get_eq_getElem] using hgk'
      exact Fin.ext (Fin.mk.inj (hinj hmap))
    subst hkeq; exact hk'
  have hu0Bound : u₀ ∈ boundPositions ax.arguments := assign.onlyBound u₀ (by simp [hu₀])
  obtain ⟨_, hu0Ctx⟩ := (mem_boundPositions_iff _ u₀).mp hu0Bound
  have hu0lt : u₀ < ax.arguments.length := (List.getElem?_eq_some_iff.mp hu0Ctx).1
  have hu1Bound : u₁ ∈ boundPositions ax.arguments := assign.onlyBound u₁ (by simp [hu₁])
  obtain ⟨_, hu1Ctx⟩ := (mem_boundPositions_iff _ u₁).mp hu1Bound
  have hu1lt : u₁ < ax.arguments.length := (List.getElem?_eq_some_iff.mp hu1Ctx).1
  have hneV : sameVar (S := mm0Sig leanAlphaTheory) v₀ v₁ = false := by
    by_contra htr
    have htr' : sameVar (S := mm0Sig leanAlphaTheory) v₀ v₁ = true := by
      cases hs : sameVar (S := mm0Sig leanAlphaTheory) v₀ v₁ <;> simp_all
    exact hneU (assign.inj u₀ u₁ exprSort exprSort v₀ v₁ hu₀ hu₁ htr').symm
  have hjne0 : (regEntries.get k).1 ≠ u₀ := fun hEq => by rw [hEq, hu0Ctx] at hj0; cases hj0
  have hjne1 : (regEntries.get k).1 ≠ u₁ := fun hEq => by rw [hEq, hu1Ctx] at hj0; cases hj0
  generalize hev : Preterm.var (regEntries.get k).1 = ev at hread
  cases hread with
  | bvar hv =>
      cases hev
      simp only [VarEnv.extend, VarEnv.cons, hjne1, hjne0, ↓reduceIte, axEnv0] at hv
      have hjlt : (regEntries.get k).1 < ax.arguments.length := (List.getElem?_eq_some_iff.mp hj0).1
      simp only [hjlt, ↓reduceIte] at hv
      cases hlk : assign.bMap.lookup (regEntries.get k).1 with
      | none =>
          have hv' :
              Option.map (fun sv : Σ s : MM0Sort leanAlphaTheory, Var (exprSort :: Γ) s =>
                (⟨sv.1, sv.2.succ⟩ : Σ s : MM0Sort leanAlphaTheory, Var (exprSort :: exprSort :: Γ) s))
                (Option.map (fun sv : Σ s : MM0Sort leanAlphaTheory, Var Γ s =>
                  (⟨sv.1, sv.2.succ⟩ : Σ s : MM0Sort leanAlphaTheory, Var (exprSort :: Γ) s)) none) =
              some ⟨s, _⟩ := hlk ▸ hv
          cases hv'
      | some _ =>
          have hbm := assign.onlyBound (regEntries.get k).1 (Option.isSome_iff_exists.mpr ⟨_, hlk⟩)
          obtain ⟨_, hbd⟩ := (mem_boundPositions_iff _ _).mp hbm
          rw [hj0] at hbd; cases hbd
  | @rvar _ _ _ name depIdxs vargs _ hreg hlk =>
      cases hev
      simp only [axRegMap, hfindK, Option.some.injEq] at hreg
      cases hreg
      refine ⟨rfl, ?_⟩
      simp only [instantiate]
      apply bind_argsToSub_of_lookupVarArgs (B := B_world) (env := env2)
        (vargs := instantiateArgs σ vargs)
      · have hinstV : ∀ {bs : Ctx (mm0Sig leanAlphaTheory)} {ds : List Nat}
            {va : Args (signature (mm0Sig leanAlphaTheory) F.arity) (bs.map fun s => ([], s))
              ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: (exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ)},
            lookupVarArgs (S := mm0Sig leanAlphaTheory) (decl := F.arity) env2 bs ds = some va →
            lookupVarArgs (S := mm0Sig leanAlphaTheory) (decl := B_world.arity) env2 bs ds = some (instantiateArgs σ va) := by
          intro bs
          induction bs with
          | nil =>
              intro ds va h
              cases ds <;> simp [lookupVarArgs] at h
              subst h; rfl
          | cons s' bs' ih =>
              intro ds va h
              cases ds with
              | nil => simp [lookupVarArgs] at h
              | cons d' ds' =>
                  simp only [lookupVarArgs, Bind.bind, Option.bind] at h
                  cases hd' : env2 d' with
                  | none => simp [hd'] at h
                  | some sv' =>
                      rcases sv' with ⟨s'', v''⟩
                      simp only [hd'] at h
                      split at h
                      · rename_i hs'; subst hs'
                        cases hr : lookupVarArgs (S := mm0Sig leanAlphaTheory) (decl := F.arity) env2 bs' ds' with
                        | none => simp [hr] at h
                        | some rest =>
                            simp only [hr, Option.some.injEq] at h
                            subst va
                            simp only [lookupVarArgs, hd', ↓reduceDIte, ih hr, instantiateArgs, instantiate,
                              Bind.bind, Option.bind]
                      · simp at h
        exact hinstV hlk
      · intro p s' v d hcv hdp
        have hmemA : ∀ q ∈ (regEntries.get k).2.1, (ctxVars Γ)[q.2]? = some q.1 := by
          intro q hq; rw [hallow] at hq
          exact List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp hq).1
        obtain ⟨pos, hlp⟩ := ctxVars_listVarRen (S := mm0Sig leanAlphaTheory) (regEntries.get k).2.1 p s' v hcv
        have hdp' := List.getElem?_map.symm.trans hdp
        have hdp'' := (congrArg (Option.map _) hlp).symm.trans hdp'
        have hdEq := Option.some.inj hdp''
        subst hdEq
        set w := listVarRen (S := mm0Sig leanAlphaTheory) (regEntries.get k).2.1 s' v
        cases hfb : assign.bMap.find? (fun q => sameVar q.2.2 w) with
        | none =>
            have hne0 : sameVar (S := mm0Sig leanAlphaTheory) v₀ w = false := by
              by_contra htr
              have htr' : sameVar (S := mm0Sig leanAlphaTheory) v₀ w = true := by
                cases hs : sameVar (S := mm0Sig leanAlphaTheory) v₀ w <;> simp_all
              have hnone := List.find?_eq_none.mp hfb (u₀, ⟨exprSort, v₀⟩) (list_lookup_mem hu₀)
              simp [htr'] at hnone
            have hne1 : sameVar (S := mm0Sig leanAlphaTheory) v₁ w = false := by
              by_contra htr
              have htr' : sameVar (S := mm0Sig leanAlphaTheory) v₁ w = true := by
                cases hs : sameVar (S := mm0Sig leanAlphaTheory) v₁ w <;> simp_all
              have hnone := List.find?_eq_none.mp hfb (u₁, ⟨exprSort, v₁⟩) (list_lookup_mem hu₁)
              simp [htr'] at hnone
            have hneIdx0 : ax.arguments.length + pos ≠ u₀ := by omega
            have hneIdx1 : ax.arguments.length + pos ≠ u₁ := by omega
            have hcvG := hmemA _ (List.mem_of_getElem? hlp)
            simp only [hfb, env2, VarEnv.extend, VarEnv.cons, hneIdx1, hneIdx0, ↓reduceIte, env0, axEnv0,
              Nat.not_lt.mpr (Nat.le_add_right ax.arguments.length pos),
              Nat.add_sub_cancel_left, hcvG, bindOrWeaken2_ne v₀ v₁ w hne0 hne1]
            rfl
        | some qu =>
            rcases qu with ⟨u, ⟨su, vu⟩⟩
            have hsame : sameVar vu w = true :=
              List.find?_some (p := fun q : Nat × (Σ s : MM0Sort leanAlphaTheory, Var Γ s) => sameVar q.2.2 w) hfb
            have hmemU : (u, ⟨su, vu⟩) ∈ assign.bMap := List.mem_of_find?_eq_some hfb
            have hlkU : assign.bMap.lookup u = some ⟨su, vu⟩ := lookup_of_mem_nodup assign.nodup hmemU
            have huBound := assign.onlyBound u (by simp [hlkU])
            obtain ⟨_, huCtx⟩ := (mem_boundPositions_iff _ u).mp huBound
            have hult : u < ax.arguments.length := (List.getElem?_eq_some_iff.mp huCtx).1
            obtain ⟨rfl, heq⟩ := sameVar_eq hsame
            have hvuw : vu = w := eq_of_heq heq
            rw [← hvuw] at hfb ⊢
            by_cases huEq1 : u = u₁
            · subst huEq1
              have hEqV : (⟨su, vu⟩ : Σ s : MM0Sort leanAlphaTheory, Var Γ s) = ⟨exprSort, v₁⟩ :=
                Option.some.inj (hlkU.symm.trans hu₁)
              cases hEqV
              simp only [hfb, env2, VarEnv.extend, VarEnv.cons, ↓reduceIte, bindOrWeaken2_v1]
            · by_cases huEq0 : u = u₀
              · subst huEq0
                have hEqV : (⟨su, vu⟩ : Σ s : MM0Sort leanAlphaTheory, Var Γ s) = ⟨exprSort, v₀⟩ :=
                  Option.some.inj (hlkU.symm.trans hu₀)
                cases hEqV
                simp only [hfb, env2, VarEnv.extend, VarEnv.cons, hneU.symm, ↓reduceIte,
                  bindOrWeaken2_v0 hneV]
                rfl
              · have hne0 : sameVar (S := mm0Sig leanAlphaTheory) v₀ vu = false := by
                  by_contra htr
                  have htr' : sameVar (S := mm0Sig leanAlphaTheory) v₀ vu = true := by
                    cases hs : sameVar (S := mm0Sig leanAlphaTheory) v₀ vu <;> simp_all
                  exact huEq0 (assign.inj u u₀ su exprSort vu v₀ hlkU hu₀ (sameVar_symm (S := mm0Sig leanAlphaTheory) v₀ vu ▸ htr'))
                have hne1 : sameVar (S := mm0Sig leanAlphaTheory) v₁ vu = false := by
                  by_contra htr
                  have htr' : sameVar (S := mm0Sig leanAlphaTheory) v₁ vu = true := by
                    cases hs : sameVar (S := mm0Sig leanAlphaTheory) v₁ vu <;> simp_all
                  exact huEq1 (assign.inj u u₁ su exprSort vu v₁ hlkU hu₁ (sameVar_symm (S := mm0Sig leanAlphaTheory) v₁ vu ▸ htr'))
                simp only [hfb, env2, VarEnv.extend, VarEnv.cons, huEq1, huEq0, ↓reduceIte, env0, axEnv0, hult,
                  bindOrWeaken2_ne v₀ v₁ vu hne0 hne1]
                exact congrArg (Option.map fun sv : Σ s : MM0Sort leanAlphaTheory, Var (exprSort :: Γ) s =>
                  (⟨sv.1, sv.2.succ⟩ : Σ s : MM0Sort leanAlphaTheory, Var (exprSort :: exprSort :: Γ) s))
                  (congrArg (Option.map fun sv : Σ s : MM0Sort leanAlphaTheory, Var Γ s =>
                    (⟨sv.1, sv.2.succ⟩ : Σ s : MM0Sort leanAlphaTheory, Var (exprSort :: Γ) s)) hlkU)
  | term _ _ _ _ =>
      exact absurd hev.symm (applyArgs_ne_var _ _ _ (fun _ h => by cases h))

/-- Evaluating a bound variable `.var u` of an axiom at top level (`env0`). -/
theorem eval_ax_bvar_nil {ax : TheoremDecl} {Γ : Ctx (mm0Sig leanAlphaTheory)}
    {assign : BoundAssign leanAlphaTheory ax Γ}
    {u : Nat} {v : Var Γ exprSort} (hu : assign.bMap.lookup u = some ⟨exprSort, v⟩)
    {regEntries : List (Nat × List ((Σ s : MM0Sort leanAlphaTheory, Var Γ s) × Nat) × MM0Sort leanAlphaTheory)}
    (hregFst : regEntries.map Prod.fst = regularPositions ax.arguments)
    (σ : OSLF.Binding.ContextualFamily.Assignment (axFrame regEntries).arity B_world.arity)
    {tF : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) (axFrame regEntries).arity) Γ exprSort}
    (hread : ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap)
      (.var u) exprSort tF) :
    instantiate σ tF = .var v := by
  have huBound : u ∈ boundPositions ax.arguments := assign.onlyBound u (by simp [hu])
  obtain ⟨_, huCtx⟩ := (mem_boundPositions_iff _ u).mp huBound
  have hult : u < ax.arguments.length := (List.getElem?_eq_some_iff.mp huCtx).1
  have hgen : ∀ {s : MM0Sort leanAlphaTheory}
      {tF' : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) (axFrame regEntries).arity) Γ s},
      ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) (.var u) s tF' →
      ∀ (hs : s = exprSort), instantiate σ (hs ▸ tF') = .var v := by
    intro s tF' hr hs
    generalize hev : Preterm.var u = ev at hr
    cases hr with
    | bvar hv =>
        cases hev; subst hs
        have hlv : axEnv0 ax assign.bMap u = assign.bMap.lookup u := by
          unfold axEnv0; exact ite_eq_left hult
        have heq := Option.some.inj (hv.symm.trans (hlv.trans hu))
        have hvEq := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
        subst hvEq; rfl
    | rvar _ hreg _ =>
        cases hev
        cases hf : regEntries.findFinIdx? (fun e => e.1 == u) with
        | none => unfold axRegMap at hreg; rw [hf] at hreg; cases hreg
        | some k =>
            have hmem : u ∈ regEntries.map Prod.fst := by
              have hsat : (regEntries[k.val].1 == u) = true := (List.findFinIdx?_eq_some_iff.mp hf).1
              exact List.mem_map.mpr ⟨regEntries[k.val], List.getElem_mem k.isLt, eq_of_beq hsat⟩
            rw [hregFst] at hmem
            obtain ⟨_, _, hrg⟩ := (mem_regularPositions_iff _ u).mp hmem
            rw [huCtx] at hrg; cases hrg
    | term _ _ _ _ =>
        exact absurd hev.symm (applyArgs_ne_var _ _ _ (fun _ h => by cases h))
  exact hgen hread rfl

/-- Evaluating the locally bound variable `.var u` directly under `VarEnv.extend [(u, exprSort)] env0`. -/
theorem eval_ax_bvar_bind1_self {ax : TheoremDecl} {Γ : Ctx (mm0Sig leanAlphaTheory)}
    {assign : BoundAssign leanAlphaTheory ax Γ}
    {u : Nat} (hu : (assign.bMap.lookup u).isSome = true)
    {regEntries : List (Nat × List ((Σ s : MM0Sort leanAlphaTheory, Var Γ s) × Nat) × MM0Sort leanAlphaTheory)}
    (hregFst : regEntries.map Prod.fst = regularPositions ax.arguments)
    (σ : OSLF.Binding.ContextualFamily.Assignment (axFrame regEntries).arity B_world.arity)
    {tF : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) (axFrame regEntries).arity)
      ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) exprSort}
    (hread : ReadsTerm (axRegMap ax assign.bMap regEntries)
      (VarEnv.extend (S := mm0Sig leanAlphaTheory) [(u, exprSort)] (axEnv0 ax assign.bMap))
      (.var u) exprSort tF) :
    instantiate σ tF = .var .zero := by
  have huBound : u ∈ boundPositions ax.arguments := assign.onlyBound u hu
  obtain ⟨_, huCtx⟩ := (mem_boundPositions_iff _ u).mp huBound
  have hgen : ∀ {s : MM0Sort leanAlphaTheory}
      {tF' : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) (axFrame regEntries).arity)
        ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) s},
      ReadsTerm (axRegMap ax assign.bMap regEntries)
        (VarEnv.extend (S := mm0Sig leanAlphaTheory) [(u, exprSort)] (axEnv0 ax assign.bMap))
        (.var u) s tF' →
      ∀ (hs : s = exprSort), instantiate σ (hs ▸ tF') = .var .zero := by
    intro s tF' hr hs
    generalize hev : Preterm.var u = ev at hr
    cases hr with
    | bvar hv =>
        cases hev; subst hs
        have hself : VarEnv.extend (S := mm0Sig leanAlphaTheory) [(u, exprSort)] (axEnv0 ax assign.bMap) u =
            some ⟨exprSort, .zero⟩ := by
          simp [VarEnv.extend, VarEnv.cons]
        have heq := Option.some.inj (hself.symm.trans hv)
        have hvEq := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
        subst hvEq; rfl
    | rvar _ hreg _ =>
        cases hev
        cases hf : regEntries.findFinIdx? (fun e => e.1 == u) with
        | none => unfold axRegMap at hreg; rw [hf] at hreg; cases hreg
        | some k =>
            have hmem : u ∈ regEntries.map Prod.fst := by
              have hsat : (regEntries[k.val].1 == u) = true := (List.findFinIdx?_eq_some_iff.mp hf).1
              exact List.mem_map.mpr ⟨regEntries[k.val], List.getElem_mem k.isLt, eq_of_beq hsat⟩
            rw [hregFst] at hmem
            obtain ⟨_, _, hrg⟩ := (mem_regularPositions_iff _ u).mp hmem
            rw [huCtx] at hrg; cases hrg
    | term _ _ _ _ =>
        exact absurd hev.symm (applyArgs_ne_var _ _ _ (fun _ h => by cases h))
  exact hgen hread rfl

/-! ### `regEntry_at`, `regValAt`, `eval_rvar_*_val`, and generic `fireAxiomRaw` -/

theorem regEntry_at {ax : TheoremDecl} {Γ : Ctx (mm0Sig leanAlphaTheory)}
    {assign : BoundAssign leanAlphaTheory ax Γ}
    {regEntries : List (Nat × List ((Σ s : MM0Sort leanAlphaTheory, Var Γ s) × Nat) × MM0Sort leanAlphaTheory)}
    (hregFst : regEntries.map Prod.fst = regularPositions ax.arguments)
    (hregSpec : ∀ e ∈ regEntries, ∃ s deps, ax.arguments[e.1]? = some (.regular s deps) ∧
      e.2.2.val = s ∧
      e.2.1 = allowedVarsIdx (S := mm0Sig leanAlphaTheory)
        ((boundPositions ax.arguments).filterMap fun u => if u ∈ deps then none else assign.bMap.lookup u))
    (k : Fin regEntries.length)
    {j : Nat} (hj : (regularPositions ax.arguments)[k.val]? = some j)
    {s : MM0Sort leanAlphaTheory} {deps : Finset Nat}
    (harg : ax.arguments[j]? = some (.regular s.val deps)) :
    (regEntries.get k).1 = j ∧
    s = (regEntries.get k).2.2 ∧
    (regEntries.get k).2.1 = allowedVarsIdx (S := mm0Sig leanAlphaTheory)
      ((boundPositions ax.arguments).filterMap fun u => if u ∈ deps then none else assign.bMap.lookup u) := by
  have hfst : (regEntries.get k).1 = j := by
    have hget : (regEntries.map Prod.fst)[k.val]? = some (regEntries.get k).1 := by simp
    rw [hregFst] at hget
    exact Option.some.inj (hget.symm.trans hj)
  obtain ⟨s', deps', harg', hs', hallow'⟩ := hregSpec (regEntries.get k) (List.get_mem regEntries k)
  rw [hfst] at harg'
  have heq := Option.some.inj (harg'.symm.trans harg)
  cases heq
  exact ⟨hfst, Subtype.ext hs'.symm, hallow'⟩

/-- Construct the frame assignment term at regular slot `k` by renaming `u : GTerm Δ s`
into `allowedVarsIdx forbid` via `toAllowedRen`. -/
def regValAt {ax : TheoremDecl} {Γ Δ : Ctx (mm0Sig leanAlphaTheory)}
    {assign : BoundAssign leanAlphaTheory ax Γ}
    {regEntries : List (Nat × List ((Σ s : MM0Sort leanAlphaTheory, Var Γ s) × Nat) × MM0Sort leanAlphaTheory)}
    (hregFst : regEntries.map Prod.fst = regularPositions ax.arguments)
    (hregSpec : ∀ e ∈ regEntries, ∃ s deps, ax.arguments[e.1]? = some (.regular s deps) ∧
      e.2.2.val = s ∧
      e.2.1 = allowedVarsIdx (S := mm0Sig leanAlphaTheory)
        ((boundPositions ax.arguments).filterMap fun u => if u ∈ deps then none else assign.bMap.lookup u))
    (k : Fin regEntries.length)
    {j : Nat} (hj : (regularPositions ax.arguments)[k.val]? = some j)
    {s : MM0Sort leanAlphaTheory} {deps : Finset Nat}
    (harg : ax.arguments[j]? = some (.regular s.val deps))
    {forbid : List (Σ s' : MM0Sort leanAlphaTheory, Var Γ s')}
    (hforb : ((boundPositions ax.arguments).filterMap fun u => if u ∈ deps then none else assign.bMap.lookup u) = forbid)
    (ρ : Ren (mm0Sig leanAlphaTheory) Δ Γ)
    (hAvoid : ∀ s' (v : Var Δ s'), ∀ f ∈ forbid, sameVar (S := mm0Sig leanAlphaTheory) f.2 (ρ s' v) = false)
    (u : GTerm Δ s) :
    GTerm ((regEntries.get k).2.1.map fun p => p.1.1) (regEntries.get k).2.2 :=
  let h := regEntry_at hregFst hregSpec k hj harg
  (congrArg (fun L => L.map fun p => p.1.1)
      (h.2.2.trans (congrArg (allowedVarsIdx (S := mm0Sig leanAlphaTheory)) hforb))).symm ▸
    h.2.1 ▸ rename (S := S_world) (toAllowedRen forbid ρ hAvoid) u

private theorem rename_regVal_cast {Γ Θ : Ctx (mm0Sig leanAlphaTheory)}
    {L₁ L₂ : List ((Σ s : MM0Sort leanAlphaTheory, Var Γ s) × Nat)} (hL : L₁ = L₂)
    {s₁ s₂ : MM0Sort leanAlphaTheory} (hs₁ : s₁ = s₂) (hs₂ : s₂ = s₁)
    (θ : Ren (mm0Sig leanAlphaTheory) Γ Θ)
    (t : GTerm (L₂.map (fun (p : (Σ s : MM0Sort leanAlphaTheory, Var Γ s) × Nat) => p.1.1)) s₁) :
    hs₂ ▸ (rename (S := S_world) (fun s' v' => θ s' (listVarRen (S := mm0Sig leanAlphaTheory) L₁ s' v'))
      ((congrArg (fun (L : List ((Σ s : MM0Sort leanAlphaTheory, Var Γ s) × Nat)) =>
        L.map (fun (p : (Σ s : MM0Sort leanAlphaTheory, Var Γ s) × Nat) => p.1.1)) hL).symm ▸ hs₁ ▸ t) : GTerm Θ s₂) =
    rename (S := S_world) (fun s' v' => θ s' (listVarRen (S := mm0Sig leanAlphaTheory) L₂ s' v')) t := by
  subst hL; subst hs₁; rfl

theorem eval_rvar_nil_val {ax : TheoremDecl} {Γ Δ : Ctx (mm0Sig leanAlphaTheory)}
    {assign : BoundAssign leanAlphaTheory ax Γ}
    {regEntries : List (Nat × List ((Σ s : MM0Sort leanAlphaTheory, Var Γ s) × Nat) × MM0Sort leanAlphaTheory)}
    (hregFst : regEntries.map Prod.fst = regularPositions ax.arguments)
    (hregSpec : ∀ e ∈ regEntries, ∃ s deps, ax.arguments[e.1]? = some (.regular s deps) ∧
      e.2.2.val = s ∧
      e.2.1 = allowedVarsIdx (S := mm0Sig leanAlphaTheory)
        ((boundPositions ax.arguments).filterMap fun u => if u ∈ deps then none else assign.bMap.lookup u))
    {σ : OSLF.Binding.ContextualFamily.Assignment (axFrame regEntries).arity B_world.arity}
    (k : Fin regEntries.length)
    {j : Nat} (hj : (regularPositions ax.arguments)[k.val]? = some j)
    {s : MM0Sort leanAlphaTheory} {deps : Finset Nat}
    (harg : ax.arguments[j]? = some (.regular s.val deps))
    {forbid : List (Σ s' : MM0Sort leanAlphaTheory, Var Γ s')}
    (hforb : ((boundPositions ax.arguments).filterMap fun u => if u ∈ deps then none else assign.bMap.lookup u) = forbid)
    {ρ : Ren (mm0Sig leanAlphaTheory) Δ Γ}
    {hAvoid : ∀ s' (v : Var Δ s'), ∀ f ∈ forbid, sameVar (S := mm0Sig leanAlphaTheory) f.2 (ρ s' v) = false}
    {u : GTerm Δ s}
    (hσ : σ k = regValAt hregFst hregSpec k hj harg hforb ρ hAvoid u)
    {tF : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) (axFrame regEntries).arity) Γ s}
    (hread : ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) (.var j) s tF) :
    instantiate σ tF = rename (S := S_world) ρ u := by
  have h := regEntry_at hregFst hregSpec k hj harg
  obtain ⟨hs, hev⟩ := eval_ax_rvar_nil hregFst hregSpec k σ (h.1.symm ▸ hread)
  rw [hev, hσ, regValAt]
  exact (rename_regVal_cast (θ := fun _ w => w)
    (h.2.2.trans (congrArg (allowedVarsIdx (S := mm0Sig leanAlphaTheory)) hforb)) h.2.1 hs
    (rename (S := S_world) (toAllowedRen forbid ρ hAvoid) u)).trans
    (rename_listVarRen_toAllowedRen forbid ρ hAvoid u)

theorem eval_rvar_nil_id {ax : TheoremDecl} {Γ : Ctx (mm0Sig leanAlphaTheory)}
    {assign : BoundAssign leanAlphaTheory ax Γ}
    {regEntries : List (Nat × List ((Σ s : MM0Sort leanAlphaTheory, Var Γ s) × Nat) × MM0Sort leanAlphaTheory)}
    (hregFst : regEntries.map Prod.fst = regularPositions ax.arguments)
    (hregSpec : ∀ e ∈ regEntries, ∃ s deps, ax.arguments[e.1]? = some (.regular s deps) ∧
      e.2.2.val = s ∧
      e.2.1 = allowedVarsIdx (S := mm0Sig leanAlphaTheory)
        ((boundPositions ax.arguments).filterMap fun u => if u ∈ deps then none else assign.bMap.lookup u))
    {σ : OSLF.Binding.ContextualFamily.Assignment (axFrame regEntries).arity B_world.arity}
    (k : Fin regEntries.length)
    {j : Nat} (hj : (regularPositions ax.arguments)[k.val]? = some j)
    {s : MM0Sort leanAlphaTheory} {deps : Finset Nat}
    (harg : ax.arguments[j]? = some (.regular s.val deps))
    (hforb : ((boundPositions ax.arguments).filterMap fun u => if u ∈ deps then none else assign.bMap.lookup u) = [])
    {u : GTerm Γ s}
    (hσ : σ k = regValAt hregFst hregSpec k hj harg hforb (fun _ v => v) (fun _ _ _ h => nomatch h) u)
    {tF : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) (axFrame regEntries).arity) Γ s}
    (hread : ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) (.var j) s tF) :
    instantiate σ tF = u :=
  (eval_rvar_nil_val hregFst hregSpec k hj harg hforb hσ hread).trans (OSLF.Binding.rename_id u)

theorem eval_rvar_bind1_val {ax : TheoremDecl} {Γ Δ : Ctx (mm0Sig leanAlphaTheory)}
    {assign : BoundAssign leanAlphaTheory ax Γ}
    {u₀ : Nat} {v₀ : Var Γ exprSort} (hu₀ : assign.bMap.lookup u₀ = some ⟨exprSort, v₀⟩)
    {regEntries : List (Nat × List ((Σ s : MM0Sort leanAlphaTheory, Var Γ s) × Nat) × MM0Sort leanAlphaTheory)}
    (hregFst : regEntries.map Prod.fst = regularPositions ax.arguments)
    (hregSpec : ∀ e ∈ regEntries, ∃ s deps, ax.arguments[e.1]? = some (.regular s deps) ∧
      e.2.2.val = s ∧
      e.2.1 = allowedVarsIdx (S := mm0Sig leanAlphaTheory)
        ((boundPositions ax.arguments).filterMap fun u => if u ∈ deps then none else assign.bMap.lookup u))
    {σ : OSLF.Binding.ContextualFamily.Assignment (axFrame regEntries).arity B_world.arity}
    (k : Fin regEntries.length)
    {j : Nat} (hj : (regularPositions ax.arguments)[k.val]? = some j)
    {s : MM0Sort leanAlphaTheory} {deps : Finset Nat}
    (harg : ax.arguments[j]? = some (.regular s.val deps))
    {forbid : List (Σ s' : MM0Sort leanAlphaTheory, Var Γ s')}
    (hforb : ((boundPositions ax.arguments).filterMap fun u => if u ∈ deps then none else assign.bMap.lookup u) = forbid)
    {ρ : Ren (mm0Sig leanAlphaTheory) Δ Γ}
    {hAvoid : ∀ s' (v : Var Δ s'), ∀ f ∈ forbid, sameVar (S := mm0Sig leanAlphaTheory) f.2 (ρ s' v) = false}
    {u : GTerm Δ s}
    (hσ : σ k = regValAt hregFst hregSpec k hj harg hforb ρ hAvoid u)
    {tF : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) (axFrame regEntries).arity)
      ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) s}
    (hread : ReadsTerm (axRegMap ax assign.bMap regEntries)
      (VarEnv.extend (S := mm0Sig leanAlphaTheory) [(u₀, exprSort)] (axEnv0 ax assign.bMap))
      (.var j) s tF) :
    instantiate σ tF = rename (S := S_world) (fun s' w => bindOrWeaken v₀ s' (ρ s' w)) u := by
  have h := regEntry_at hregFst hregSpec k hj harg
  obtain ⟨hs, hev⟩ := eval_ax_rvar_bind1 hu₀ hregFst hregSpec k σ (h.1.symm ▸ hread)
  rw [hev, hσ, regValAt]
  refine (rename_regVal_cast (θ := bindOrWeaken v₀)
    (h.2.2.trans (congrArg (allowedVarsIdx (S := mm0Sig leanAlphaTheory)) hforb)) h.2.1 hs
    (rename (S := S_world) (toAllowedRen forbid ρ hAvoid) u)).trans ?_
  refine (OSLF.Binding.rename_comp (S := S_world) _ _ u).trans ?_
  exact congrArg (fun θ => rename (S := S_world) θ u)
    (funext fun s' => funext fun w => congrArg (bindOrWeaken v₀ s') (listVarRen_toAllowedRen forbid ρ hAvoid s' w))

theorem eval_rvar_bind2_val {ax : TheoremDecl} {Γ Δ : Ctx (mm0Sig leanAlphaTheory)}
    {assign : BoundAssign leanAlphaTheory ax Γ}
    {u₀ u₁ : Nat} {v₀ v₁ : Var Γ exprSort} (hneU : u₁ ≠ u₀)
    (hu₀ : assign.bMap.lookup u₀ = some ⟨exprSort, v₀⟩)
    (hu₁ : assign.bMap.lookup u₁ = some ⟨exprSort, v₁⟩)
    {regEntries : List (Nat × List ((Σ s : MM0Sort leanAlphaTheory, Var Γ s) × Nat) × MM0Sort leanAlphaTheory)}
    (hregFst : regEntries.map Prod.fst = regularPositions ax.arguments)
    (hregSpec : ∀ e ∈ regEntries, ∃ s deps, ax.arguments[e.1]? = some (.regular s deps) ∧
      e.2.2.val = s ∧
      e.2.1 = allowedVarsIdx (S := mm0Sig leanAlphaTheory)
        ((boundPositions ax.arguments).filterMap fun u => if u ∈ deps then none else assign.bMap.lookup u))
    {σ : OSLF.Binding.ContextualFamily.Assignment (axFrame regEntries).arity B_world.arity}
    (k : Fin regEntries.length)
    {j : Nat} (hj : (regularPositions ax.arguments)[k.val]? = some j)
    {s : MM0Sort leanAlphaTheory} {deps : Finset Nat}
    (harg : ax.arguments[j]? = some (.regular s.val deps))
    {forbid : List (Σ s' : MM0Sort leanAlphaTheory, Var Γ s')}
    (hforb : ((boundPositions ax.arguments).filterMap fun u => if u ∈ deps then none else assign.bMap.lookup u) = forbid)
    {ρ : Ren (mm0Sig leanAlphaTheory) Δ Γ}
    {hAvoid : ∀ s' (v : Var Δ s'), ∀ f ∈ forbid, sameVar (S := mm0Sig leanAlphaTheory) f.2 (ρ s' v) = false}
    {u : GTerm Δ s}
    (hσ : σ k = regValAt hregFst hregSpec k hj harg hforb ρ hAvoid u)
    {tF : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) (axFrame regEntries).arity)
      ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: (exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) s}
    (hread : ReadsTerm (axRegMap ax assign.bMap regEntries)
      (VarEnv.extend (S := mm0Sig leanAlphaTheory) [(u₁, exprSort), (u₀, exprSort)] (axEnv0 ax assign.bMap))
      (.var j) s tF) :
    instantiate σ tF = rename (S := S_world) (fun s' w => bindOrWeaken2 v₀ v₁ s' (ρ s' w)) u := by
  have h := regEntry_at hregFst hregSpec k hj harg
  obtain ⟨hs, hev⟩ := eval_ax_rvar_bind2 hneU hu₀ hu₁ hregFst hregSpec k σ (h.1.symm ▸ hread)
  rw [hev, hσ, regValAt]
  refine (rename_regVal_cast (θ := bindOrWeaken2 v₀ v₁)
    (h.2.2.trans (congrArg (allowedVarsIdx (S := mm0Sig leanAlphaTheory)) hforb)) h.2.1 hs
    (rename (S := S_world) (toAllowedRen forbid ρ hAvoid) u)).trans ?_
  refine (OSLF.Binding.rename_comp (S := S_world) _ _ u).trans ?_
  exact congrArg (fun θ => rename (S := S_world) θ u)
    (funext fun s' => funext fun w => congrArg (bindOrWeaken2 v₀ v₁ s') (listVarRen_toAllowedRen forbid ρ hAvoid s' w))

/-- Generic `MM0Site.axiomSite` firing theorem for `fireAxiomRaw` (keeps Prop proofs out of the
computable `def` to avoid kernel/equation-generator overhead). -/
theorem fireAxiomRaw_spec {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {id : Nat} {ax : TheoremDecl} (hfound : leanAlphaTheory.theoremSignature id = some ax)
    {Γ : Ctx (mm0Sig leanAlphaTheory)} (assign : BoundAssign leanAlphaTheory ax Γ)
    (hok : (axiomRule? leanAlphaTheory ax Γ assign.bMap claimHead).isSome = true)
    (hregSome : ((regularPositions ax.arguments).mapM
      (axRegEntryFn leanAlphaTheory ax Γ assign.bMap)).isSome = true)
    (hFrameEq : ((axiomRule? leanAlphaTheory ax Γ assign.bMap claimHead).get hok).frame =
      axFrame (((regularPositions ax.arguments).mapM
        (axRegEntryFn leanAlphaTheory ax Γ assign.bMap)).get hregSome))
    {concl : GTerm Γ claimSort}
    {premTerms : Fin ax.hypotheses.length → GTerm Γ claimSort}
    (σB : OSLF.Binding.ContextualFamily.Assignment
      (axFrame (((regularPositions ax.arguments).mapM
        (axRegEntryFn leanAlphaTheory ax Γ assign.bMap)).get hregSome)).arity B_world.arity)
    (hconcl : ∀ tC,
      ReadsTerm (axRegMap ax assign.bMap (((regularPositions ax.arguments).mapM
        (axRegEntryFn leanAlphaTheory ax Γ assign.bMap)).get hregSome))
        (axEnv0 ax assign.bMap) ax.conclusion claimSort tC →
      instantiate σB tC = concl)
    (hpremTerms : ∀ (p : Fin ax.hypotheses.length) tH,
      ReadsTerm (axRegMap ax assign.bMap (((regularPositions ax.arguments).mapM
        (axRegEntryFn leanAlphaTheory ax Γ assign.bMap)).get hregSome))
        (axEnv0 ax assign.bMap) (ax.hypotheses.get p) claimSort tH →
      instantiate σB tH = premTerms p) :
    let site : (G_LeanAlpha hypsJ).Site :=
      Sum.inl (MM0Site.axiomSite id ax hfound Γ assign claimHead hok)
    let σ : OSLF.Binding.ContextualFamily.Assignment ((G_LeanAlpha hypsJ).rule site).frame.arity
      (emptyFrame S_world).arity :=
      fun k => freezeTerm (B := B_world) (castMM0Assign hFrameEq σB k)
    ((G_LeanAlpha hypsJ).rule site).conclusion.instantiate σ = mkClaimJ (Γ := Γ) concl ∧
    ∀ p : Fin ((G_LeanAlpha hypsJ).rule site).premises.length,
      ∃ hlt : p.val < ax.hypotheses.length,
        (((G_LeanAlpha hypsJ).rule site).premises.get p).instantiate σ =
          mkClaimJ (Γ := Γ) (premTerms ⟨p.val, hlt⟩) := by
  intro site σ
  let regEntries := ((regularPositions ax.arguments).mapM
    (axRegEntryFn leanAlphaTheory ax Γ assign.bMap)).get hregSome
  obtain ⟨re, tC, premsF, hre, _, _, hrc, hfa, hrule⟩ := axiomRule?_of_boundAssign hfound Γ assign
  have hEqRe : re = regEntries := Option.some.inj (hre.symm.trans (Option.some_get hregSome).symm)
  subst hEqRe
  let rule := (axiomRule? leanAlphaTheory ax Γ assign.bMap claimHead).get hok
  have hruleEq : rule = ⟨axFrame regEntries, premsF, ⟨claimHead, Γ, .cons tC .nil⟩⟩ :=
    Option.some.inj ((Option.some_get hok).trans hrule)
  constructor
  · have h1 := instantiate_liftRuleJudgment (B := B_world) (σ := castMM0Assign hFrameEq σB) rule.conclusion
    refine Eq.trans h1 ?_
    have hinst : rule.conclusion.instantiate (castMM0Assign hFrameEq σB) =
        ⟨claimHead, Γ, .cons (instantiate σB tC) .nil⟩ := by
      have : ∀ (r : ContextualInference (mm0JudgeArity leanAlphaTheory))
          (hf : r.frame = axFrame regEntries)
          (he : r = ⟨axFrame regEntries, premsF, ⟨claimHead, Γ, .cons tC .nil⟩⟩),
          r.conclusion.instantiate (castMM0Assign hf σB) = ⟨claimHead, Γ, .cons (instantiate σB tC) .nil⟩ := by
        intro r hf he; subst he; rfl
      exact this rule hFrameEq hruleEq
    rw [hinst]
    exact congrArg (fun u => mkClaimJ (Γ := Γ) u) (hconcl tC hrc)
  · intro p
    have hpLt : p.val < premsF.length := by
      have := p.isLt
      change p.val < (rule.premises.map (liftRuleJudgment (B := B_world))).length at this
      rw [List.length_map, hruleEq] at this; exact this
    have hlt_ax : p.val < ax.hypotheses.length := by
      rw [← hfa.length_eq]; exact hpLt
    refine ⟨hlt_ax, ?_⟩
    have hgetPrem : ((G_LeanAlpha hypsJ).rule site).premises.get p =
        liftRuleJudgment (B := B_world) (rule.premises.get ⟨p.val, by
          have := p.isLt
          change p.val < (rule.premises.map (liftRuleJudgment (B := B_world))).length at this
          rwa [List.length_map] at this⟩) := by
      simp only [G_LeanAlpha, withHypotheses, liftRule, site, mm0Presentation, List.get_eq_getElem]
      exact List.getElem_map _
    refine Eq.trans (congrArg (Judgment.instantiate σ) hgetPrem) ?_
    refine Eq.trans (instantiate_liftRuleJudgment (B := B_world) (σ := castMM0Assign hFrameEq σB) _) ?_
    have hcast : ∀ (r : ContextualInference (mm0JudgeArity leanAlphaTheory))
        (hf : r.frame = axFrame regEntries)
        (he : r = ⟨axFrame regEntries, premsF, ⟨claimHead, Γ, .cons tC .nil⟩⟩)
        (hlt : p.val < r.premises.length),
        (r.premises.get ⟨p.val, hlt⟩).instantiate (castMM0Assign hf σB) =
          (premsF.get ⟨p.val, hpLt⟩).instantiate σB := by
      intro r hf he hlt; subst he; rfl
    rw [hcast rule hFrameEq hruleEq _]
    have haxh : ax.hypotheses[p.val]? = some (ax.hypotheses.get ⟨p.val, hlt_ax⟩) :=
      List.getElem?_eq_getElem hlt_ax
    obtain ⟨h_p0, hget0, tH, hpEq, hreadH⟩ := forall₂_getElem? hfa p.val haxh
    have hpEq' : premsF.get ⟨p.val, hpLt⟩ = h_p0 := by
      have := List.getElem?_eq_getElem hpLt
      rw [hget0] at this; exact (Option.some.inj this).symm
    rw [hpEq']
    have hhdEq : h_p0.head = claimHead := by
      cases h_p0.head with
      | mk ms hp =>
          have hms : ms.val = claimSortIdx := leanAlpha_provable_sort_eq_claim hp.choose_spec.1 hp.choose_spec.2
          exact Subtype.ext (Subtype.ext hms)
    have hinstH : h_p0.instantiate σB = ⟨h_p0.head, Γ, .cons (instantiate σB tH) .nil⟩ := by
      cases h_p0 with | mk hd0 ctx0 args0 => dsimp only at tH hpEq; cases hpEq; rfl
    rw [hinstH]
    have hfin : ∀ (hd : MM0Head leanAlphaTheory) (tH' : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) (axFrame regEntries).arity) Γ hd.val),
        hd = claimHead →
        ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap)
          (ax.hypotheses.get ⟨p.val, hlt_ax⟩) hd.val tH' →
        (⟨hd, Γ, .cons (instantiate σB tH') .nil⟩ : Judgment (mm0JudgeArity leanAlphaTheory) B_world) =
          ⟨claimHead, Γ, .cons (premTerms ⟨p.val, hlt_ax⟩) .nil⟩ := by
      rintro _ tH' rfl hr
      exact congrArg (fun u => (⟨claimHead, Γ, .cons u .nil⟩ : Judgment (mm0JudgeArity leanAlphaTheory) B_world))
        (hpremTerms ⟨p.val, hlt_ax⟩ tH' hr)
    exact congrArg freezeJudgment (hfin h_p0.head tH hhdEq hreadH)

/-- Generic computable `MM0Site.axiomSite` firing helper: takes any concrete `leanAlphaTheory`
axiom, a `BoundAssign`, a regular-argument assignment builder, pure-`Prop` conclusion and premise
evaluation proofs, and the premise `DerivFrom` trees. -/
def fireAxiomRaw {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    {id : Nat} {ax : TheoremDecl} (hfound : leanAlphaTheory.theoremSignature id = some ax)
    {Γ : Ctx (mm0Sig leanAlphaTheory)} (assign : BoundAssign leanAlphaTheory ax Γ)
    {concl : GTerm Γ claimSort}
    (mkAssign : (regEntries : List (Nat × List ((Σ s : MM0Sort leanAlphaTheory, Var Γ s) × Nat) × MM0Sort leanAlphaTheory)) →
      regEntries.map Prod.fst = regularPositions ax.arguments →
      (∀ e ∈ regEntries, ∃ s deps, ax.arguments[e.1]? = some (.regular s deps) ∧
        e.2.2.val = s ∧
        e.2.1 = allowedVarsIdx (S := mm0Sig leanAlphaTheory)
          ((boundPositions ax.arguments).filterMap fun u => if u ∈ deps then none else assign.bMap.lookup u)) →
      OSLF.Binding.ContextualFamily.Assignment (axFrame regEntries).arity B_world.arity)
    (hconcl : ∀ regEntries hregFst hregSpec tC,
      ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) ax.conclusion claimSort tC →
      instantiate (mkAssign regEntries hregFst hregSpec) tC = concl)
    (premTerms : Fin ax.hypotheses.length → GTerm Γ claimSort)
    (hpremTerms : ∀ regEntries hregFst hregSpec (p : Fin ax.hypotheses.length) tH,
      ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) (ax.hypotheses.get p) claimSort tH →
      instantiate (mkAssign regEntries hregFst hregSpec) tH = premTerms p)
    (prems : (p : Fin ax.hypotheses.length) →
      DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P (mkClaimJ (Γ := Γ) (premTerms p))) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P (mkClaimJ (Γ := Γ) concl) :=
  have hex := axiomRule?_of_boundAssign hfound Γ assign
  have hok : (axiomRule? leanAlphaTheory ax Γ assign.bMap claimHead).isSome = true := by
    obtain ⟨_, _, _, _, _, _, _, _, hrule⟩ := hex; simp [hrule]
  have hregSome : ((regularPositions ax.arguments).mapM
      (axRegEntryFn leanAlphaTheory ax Γ assign.bMap)).isSome = true := by
    obtain ⟨re, _, _, hre, _⟩ := hex; simp [hre]
  let regEntries := ((regularPositions ax.arguments).mapM
    (axRegEntryFn leanAlphaTheory ax Γ assign.bMap)).get hregSome
  have hregFst : regEntries.map Prod.fst = regularPositions ax.arguments := by
    obtain ⟨re, _, _, hre, hf, _⟩ := hex
    have : re = regEntries := Option.some.inj (hre.symm.trans (Option.some_get hregSome).symm)
    subst this; exact hf
  have hregSpec : ∀ e ∈ regEntries, ∃ s deps, ax.arguments[e.1]? = some (.regular s deps) ∧
      e.2.2.val = s ∧
      e.2.1 = allowedVarsIdx (S := mm0Sig leanAlphaTheory)
        ((boundPositions ax.arguments).filterMap fun u => if u ∈ deps then none else assign.bMap.lookup u) := by
    obtain ⟨re, _, _, hre, _, hs, _⟩ := hex
    have : re = regEntries := Option.some.inj (hre.symm.trans (Option.some_get hregSome).symm)
    subst this; exact hs
  have hFrameEq : ((axiomRule? leanAlphaTheory ax Γ assign.bMap claimHead).get hok).frame = axFrame regEntries := by
    obtain ⟨re, _, _, hre, _, _, _, _, hrule⟩ := hex
    have : re = regEntries := Option.some.inj (hre.symm.trans (Option.some_get hregSome).symm)
    subst this; simp [hrule]
  let σB := mkAssign regEntries hregFst hregSpec
  let site : (G_LeanAlpha hypsJ).Site :=
    Sum.inl (MM0Site.axiomSite id ax hfound Γ assign claimHead hok)
  let σ : OSLF.Binding.ContextualFamily.Assignment ((G_LeanAlpha hypsJ).rule site).frame.arity
      (emptyFrame S_world).arity :=
    fun k => freezeTerm (B := B_world) (castMM0Assign hFrameEq σB k)
  have hspec := fireAxiomRaw_spec (hypsJ := hypsJ) hfound assign hok hregSome hFrameEq σB
    (hconcl regEntries hregFst hregSpec) (hpremTerms regEntries hregFst hregSpec)
  hspec.1 ▸ DerivFrom.rule site σ fun p =>
    have hp := hspec.2 p
    have hlt : p.val < ax.hypotheses.length := hp.choose
    hp.choose_spec.symm ▸ prems ⟨p.val, hlt⟩

/-! ### Structural `ReadsTerm` unpackers for `core.mm0` term constructors -/

private theorem buildBinderList_nil_empty {T : Theory} {decl : TermDecl}
    {bargs : List (Nat × Nat × MM0Sort T)} {xs : List (Nat × MM0Sort T)}
    (h : buildBinderList bargs [] (boundDeps decl.arguments ∅) = some xs) : xs = [] := by
  rw [boundDeps_empty] at h; exact (Option.some.inj h).symm

private theorem buildBinderList_single_zero {decl : TermDecl}
    (hbd : boundDeps decl.arguments {0} = [0]) {u : Nat} {xs : List (Nat × MM0Sort leanAlphaTheory)}
    (h : buildBinderList [(0, u, exprSort)] [exprSort] (boundDeps decl.arguments {0}) = some xs) :
    xs = [(u, exprSort)] := by
  rw [hbd] at h; exact (Option.some.inj h).symm

theorem reads_opZero {B : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory B}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {t : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ numSort}
    (hr : ReadsTerm regMap env (Preterm.applyArgs (.term opZero.id) []) numSort t) :
    t = .op (.inl opZero) .nil := by
  obtain ⟨gargs, rfl, ha⟩ := readsTerm_applyArgs_inv opZero (bargs := []) (rargs := []) rfl rfl hr
  cases ha; rfl

theorem reads_opNext {B : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory B}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {ea : Preterm} {t : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ numSort}
    (hr : ReadsTerm regMap env (Preterm.applyArgs (.term opNext.id) [ea]) numSort t) :
    ∃ ta, t = .op (.inl opNext) (.cons ta .nil) ∧ ReadsTerm regMap env ea numSort ta := by
  obtain ⟨gargs, rfl, ha⟩ := readsTerm_applyArgs_inv opNext (bargs := []) (rargs := [(∅, ea)]) rfl rfl hr
  cases ha with | cons x1 h1 ha => cases buildBinderList_nil_empty x1; cases ha with | nil => exact ⟨_, rfl, h1⟩

theorem reads_opBase {B : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory B}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {t : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ levelSort}
    (hr : ReadsTerm regMap env (Preterm.applyArgs (.term opBase.id) []) levelSort t) :
    t = .op (.inl opBase) .nil := by
  obtain ⟨gargs, rfl, ha⟩ := readsTerm_applyArgs_inv opBase (bargs := []) (rargs := []) rfl rfl hr
  cases ha; rfl

theorem reads_opSucc {B : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory B}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {ea : Preterm} {t : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ levelSort}
    (hr : ReadsTerm regMap env (Preterm.applyArgs (.term opSucc.id) [ea]) levelSort t) :
    ∃ ta, t = .op (.inl opSucc) (.cons ta .nil) ∧ ReadsTerm regMap env ea levelSort ta := by
  obtain ⟨gargs, rfl, ha⟩ := readsTerm_applyArgs_inv opSucc (bargs := []) (rargs := [(∅, ea)]) rfl rfl hr
  cases ha with | cons x1 h1 ha => cases buildBinderList_nil_empty x1; cases ha with | nil => exact ⟨_, rfl, h1⟩

theorem reads_opImax {B : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory B}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {ea eb : Preterm} {t : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ levelSort}
    (hr : ReadsTerm regMap env (Preterm.applyArgs (.term opImax.id) [ea, eb]) levelSort t) :
    ∃ ta tb, t = .op (.inl opImax) (.cons ta (.cons tb .nil)) ∧
      ReadsTerm regMap env ea levelSort ta ∧ ReadsTerm regMap env eb levelSort tb := by
  obtain ⟨gargs, rfl, ha⟩ := readsTerm_applyArgs_inv opImax (bargs := []) (rargs := [(∅, ea), (∅, eb)]) rfl rfl hr
  cases ha with | cons x1 h1 ha =>
    cases buildBinderList_nil_empty x1
    cases ha with | cons x2 h2 ha =>
      cases buildBinderList_nil_empty x2
      cases ha with | nil => exact ⟨_, _, rfl, h1, h2⟩

theorem reads_opNil {B : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory B}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {t : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ levelsSort}
    (hr : ReadsTerm regMap env (Preterm.applyArgs (.term opNil.id) []) levelsSort t) :
    t = .op (.inl opNil) .nil := by
  obtain ⟨gargs, rfl, ha⟩ := readsTerm_applyArgs_inv opNil (bargs := []) (rargs := []) rfl rfl hr
  cases ha; rfl

theorem reads_opCons {B : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory B}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {ea eb : Preterm} {t : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ levelsSort}
    (hr : ReadsTerm regMap env (Preterm.applyArgs (.term opCons.id) [ea, eb]) levelsSort t) :
    ∃ ta tb, t = .op (.inl opCons) (.cons ta (.cons tb .nil)) ∧
      ReadsTerm regMap env ea levelSort ta ∧ ReadsTerm regMap env eb levelsSort tb := by
  obtain ⟨gargs, rfl, ha⟩ := readsTerm_applyArgs_inv opCons (bargs := []) (rargs := [(∅, ea), (∅, eb)]) rfl rfl hr
  cases ha with | cons x1 h1 ha =>
    cases buildBinderList_nil_empty x1
    cases ha with | cons x2 h2 ha =>
      cases buildBinderList_nil_empty x2
      cases ha with | nil => exact ⟨_, _, rfl, h1, h2⟩

theorem reads_opPush {B : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory B}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {eG ex eA : Preterm} {t : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ scopeSort}
    (hr : ReadsTerm regMap env (Preterm.applyArgs (.term opPush.id) [eG, ex, eA]) scopeSort t) :
    ∃ tG tx tA, t = .op (.inl opPush) (.cons tG (.cons tx (.cons tA .nil))) ∧
      ReadsTerm regMap env eG scopeSort tG ∧ ReadsTerm regMap env ex exprSort tx ∧
      ReadsTerm regMap env eA exprSort tA := by
  obtain ⟨gargs, rfl, ha⟩ := readsTerm_applyArgs_inv opPush (bargs := []) (rargs := [(∅, eG), (∅, ex), (∅, eA)]) rfl rfl hr
  cases ha with | cons x1 h1 ha =>
    cases buildBinderList_nil_empty x1
    cases ha with | cons x2 h2 ha =>
      cases buildBinderList_nil_empty x2
      cases ha with | cons x3 h3 ha =>
        cases buildBinderList_nil_empty x3
        cases ha with | nil => exact ⟨_, _, _, rfl, h1, h2, h3⟩

theorem reads_opUniv {B : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory B}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {el : Preterm} {t : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ exprSort}
    (hr : ReadsTerm regMap env (Preterm.applyArgs (.term opUniv.id) [el]) exprSort t) :
    ∃ tl, t = .op (.inl opUniv) (.cons tl .nil) ∧ ReadsTerm regMap env el levelSort tl := by
  obtain ⟨gargs, rfl, ha⟩ := readsTerm_applyArgs_inv opUniv (bargs := []) (rargs := [(∅, el)]) rfl rfl hr
  cases ha with | cons x1 h1 ha => cases buildBinderList_nil_empty x1; cases ha with | nil => exact ⟨_, rfl, h1⟩

theorem reads_opConst {B : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory B}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {ec els : Preterm} {t : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ exprSort}
    (hr : ReadsTerm regMap env (Preterm.applyArgs (.term opConst.id) [ec, els]) exprSort t) :
    ∃ tc tls, t = .op (.inl opConst) (.cons tc (.cons tls .nil)) ∧
      ReadsTerm regMap env ec nameSort tc ∧ ReadsTerm regMap env els levelsSort tls := by
  obtain ⟨gargs, rfl, ha⟩ := readsTerm_applyArgs_inv opConst (bargs := []) (rargs := [(∅, ec), (∅, els)]) rfl rfl hr
  cases ha with | cons x1 h1 ha =>
    cases buildBinderList_nil_empty x1
    cases ha with | cons x2 h2 ha =>
      cases buildBinderList_nil_empty x2
      cases ha with | nil => exact ⟨_, _, rfl, h1, h2⟩

theorem reads_opApp {B : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory B}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {ef ea : Preterm} {t : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ exprSort}
    (hr : ReadsTerm regMap env (Preterm.applyArgs (.term opApp.id) [ef, ea]) exprSort t) :
    ∃ tf ta, t = .op (.inl opApp) (.cons tf (.cons ta .nil)) ∧
      ReadsTerm regMap env ef exprSort tf ∧ ReadsTerm regMap env ea exprSort ta := by
  obtain ⟨gargs, rfl, ha⟩ := readsTerm_applyArgs_inv opApp (bargs := []) (rargs := [(∅, ef), (∅, ea)]) rfl rfl hr
  cases ha with | cons x1 h1 ha =>
    cases buildBinderList_nil_empty x1
    cases ha with | cons x2 h2 ha =>
      cases buildBinderList_nil_empty x2
      cases ha with | nil => exact ⟨_, _, rfl, h1, h2⟩

theorem reads_opLam {B : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory B}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {u : Nat} {eA eb : Preterm}
    {t : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ exprSort}
    (hr : ReadsTerm regMap env (Preterm.applyArgs (.term opLam.id) [.var u, eA, eb]) exprSort t) :
    ∃ tA tb, t = .op (.inl opLam) (.cons tA (.cons tb .nil)) ∧
      ReadsTerm regMap env eA exprSort tA ∧
      ReadsTerm regMap (VarEnv.extend (S := mm0Sig leanAlphaTheory) [(u, exprSort)] env) eb exprSort tb := by
  obtain ⟨gargs, rfl, ha⟩ := readsTerm_applyArgs_inv opLam
    (bargs := [(0, u, exprSort)]) (rargs := [(∅, eA), ({0}, eb)]) rfl rfl hr
  cases ha with | cons x1 hA ha =>
    cases buildBinderList_nil_empty x1
    cases ha with | cons x2 hb ha =>
      cases buildBinderList_single_zero (by decide) x2
      cases ha with | nil => exact ⟨_, _, rfl, hA, hb⟩

theorem reads_opPi {B : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory B}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {u : Nat} {eA eb : Preterm}
    {t : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ exprSort}
    (hr : ReadsTerm regMap env (Preterm.applyArgs (.term opPi.id) [.var u, eA, eb]) exprSort t) :
    ∃ tA tb, t = .op (.inl opPi) (.cons tA (.cons tb .nil)) ∧
      ReadsTerm regMap env eA exprSort tA ∧
      ReadsTerm regMap (VarEnv.extend (S := mm0Sig leanAlphaTheory) [(u, exprSort)] env) eb exprSort tb := by
  obtain ⟨gargs, rfl, ha⟩ := readsTerm_applyArgs_inv opPi
    (bargs := [(0, u, exprSort)]) (rargs := [(∅, eA), ({0}, eb)]) rfl rfl hr
  cases ha with | cons x1 hA ha =>
    cases buildBinderList_nil_empty x1
    cases ha with | cons x2 hb ha =>
      cases buildBinderList_single_zero (by decide) x2
      cases ha with | nil => exact ⟨_, _, rfl, hA, hb⟩

theorem reads_opEquiv {B : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory B}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {en ea eb : Preterm} {t : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ claimSort}
    (hr : ReadsTerm regMap env (Preterm.applyArgs (.term opEquiv.id) [en, ea, eb]) claimSort t) :
    ∃ tn ta tb, t = .op (.inl opEquiv) (.cons tn (.cons ta (.cons tb .nil))) ∧
      ReadsTerm regMap env en numSort tn ∧ ReadsTerm regMap env ea levelSort ta ∧
      ReadsTerm regMap env eb levelSort tb := by
  obtain ⟨gargs, rfl, ha⟩ := readsTerm_applyArgs_inv opEquiv (bargs := []) (rargs := [(∅, en), (∅, ea), (∅, eb)]) rfl rfl hr
  cases ha with | cons x1 h1 ha =>
    cases buildBinderList_nil_empty x1
    cases ha with | cons x2 h2 ha =>
      cases buildBinderList_nil_empty x2
      cases ha with | cons x3 h3 ha =>
        cases buildBinderList_nil_empty x3
        cases ha with | nil => exact ⟨_, _, _, rfl, h1, h2, h3⟩

theorem reads_opSameLevels {B : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory B}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {en ek els ems : Preterm} {t : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ claimSort}
    (hr : ReadsTerm regMap env (Preterm.applyArgs (.term opSameLevels.id) [en, ek, els, ems]) claimSort t) :
    ∃ tn tk tls tms, t = .op (.inl opSameLevels) (.cons tn (.cons tk (.cons tls (.cons tms .nil)))) ∧
      ReadsTerm regMap env en numSort tn ∧ ReadsTerm regMap env ek numSort tk ∧
      ReadsTerm regMap env els levelsSort tls ∧ ReadsTerm regMap env ems levelsSort tms := by
  obtain ⟨gargs, rfl, ha⟩ := readsTerm_applyArgs_inv opSameLevels (bargs := []) (rargs := [(∅, en), (∅, ek), (∅, els), (∅, ems)]) rfl rfl hr
  cases ha with | cons x1 h1 ha =>
    cases buildBinderList_nil_empty x1
    cases ha with | cons x2 h2 ha =>
      cases buildBinderList_nil_empty x2
      cases ha with | cons x3 h3 ha =>
        cases buildBinderList_nil_empty x3
        cases ha with | cons x4 h4 ha =>
          cases buildBinderList_nil_empty x4
          cases ha with | nil => exact ⟨_, _, _, _, rfl, h1, h2, h3, h4⟩

theorem reads_opInst {B : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory B}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {els ea eb : Preterm} {t : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ claimSort}
    (hr : ReadsTerm regMap env (Preterm.applyArgs (.term opInst.id) [els, ea, eb]) claimSort t) :
    ∃ tls ta tb, t = .op (.inl opInst) (.cons tls (.cons ta (.cons tb .nil))) ∧
      ReadsTerm regMap env els levelsSort tls ∧ ReadsTerm regMap env ea levelSort ta ∧
      ReadsTerm regMap env eb levelSort tb := by
  obtain ⟨gargs, rfl, ha⟩ := readsTerm_applyArgs_inv opInst (bargs := []) (rargs := [(∅, els), (∅, ea), (∅, eb)]) rfl rfl hr
  cases ha with | cons x1 h1 ha =>
    cases buildBinderList_nil_empty x1
    cases ha with | cons x2 h2 ha =>
      cases buildBinderList_nil_empty x2
      cases ha with | cons x3 h3 ha =>
        cases buildBinderList_nil_empty x3
        cases ha with | nil => exact ⟨_, _, _, rfl, h1, h2, h3⟩

theorem reads_opInstList {B : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory B}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {els exs eys : Preterm} {t : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ claimSort}
    (hr : ReadsTerm regMap env (Preterm.applyArgs (.term opInstList.id) [els, exs, eys]) claimSort t) :
    ∃ tls txs tys, t = .op (.inl opInstList) (.cons tls (.cons txs (.cons tys .nil))) ∧
      ReadsTerm regMap env els levelsSort tls ∧ ReadsTerm regMap env exs levelsSort txs ∧
      ReadsTerm regMap env eys levelsSort tys := by
  obtain ⟨gargs, rfl, ha⟩ := readsTerm_applyArgs_inv opInstList (bargs := []) (rargs := [(∅, els), (∅, exs), (∅, eys)]) rfl rfl hr
  cases ha with | cons x1 h1 ha =>
    cases buildBinderList_nil_empty x1
    cases ha with | cons x2 h2 ha =>
      cases buildBinderList_nil_empty x2
      cases ha with | cons x3 h3 ha =>
        cases buildBinderList_nil_empty x3
        cases ha with | nil => exact ⟨_, _, _, rfl, h1, h2, h3⟩

theorem reads_opInstExpr {B : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory B}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {els ea eb : Preterm} {t : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ claimSort}
    (hr : ReadsTerm regMap env (Preterm.applyArgs (.term opInstExpr.id) [els, ea, eb]) claimSort t) :
    ∃ tls ta tb, t = .op (.inl opInstExpr) (.cons tls (.cons ta (.cons tb .nil))) ∧
      ReadsTerm regMap env els levelsSort tls ∧ ReadsTerm regMap env ea exprSort ta ∧
      ReadsTerm regMap env eb exprSort tb := by
  obtain ⟨gargs, rfl, ha⟩ := readsTerm_applyArgs_inv opInstExpr (bargs := []) (rargs := [(∅, els), (∅, ea), (∅, eb)]) rfl rfl hr
  cases ha with | cons x1 h1 ha =>
    cases buildBinderList_nil_empty x1
    cases ha with | cons x2 h2 ha =>
      cases buildBinderList_nil_empty x2
      cases ha with | cons x3 h3 ha =>
        cases buildBinderList_nil_empty x3
        cases ha with | nil => exact ⟨_, _, _, rfl, h1, h2, h3⟩

theorem reads_opSubst {B : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory B}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {u : Nat} {ea eb er : Preterm}
    {t : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ claimSort}
    (hr : ReadsTerm regMap env (Preterm.applyArgs (.term opSubst.id) [.var u, ea, eb, er]) claimSort t) :
    ∃ ta tb tr, t = .op (.inl opSubst) (.cons ta (.cons tb (.cons tr .nil))) ∧
      ReadsTerm regMap env ea exprSort ta ∧
      ReadsTerm regMap (VarEnv.extend (S := mm0Sig leanAlphaTheory) [(u, exprSort)] env) eb exprSort tb ∧
      ReadsTerm regMap env er exprSort tr := by
  obtain ⟨gargs, rfl, ha⟩ := readsTerm_applyArgs_inv opSubst
    (bargs := [(0, u, exprSort)]) (rargs := [(∅, ea), ({0}, eb), (∅, er)]) rfl rfl hr
  cases ha with | cons x1 hA ha =>
    cases buildBinderList_nil_empty x1
    cases ha with | cons x2 hb ha =>
      cases buildBinderList_single_zero (by decide) x2
      cases ha with | cons x3 hr' ha =>
        cases buildBinderList_nil_empty x3
        cases ha with | nil => exact ⟨_, _, _, rfl, hA, hb, hr'⟩

theorem reads_opHas {B : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory B}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {eE ec ek eA : Preterm} {t : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ claimSort}
    (hr : ReadsTerm regMap env (Preterm.applyArgs (.term opHas.id) [eE, ec, ek, eA]) claimSort t) :
    ∃ tE tc tk tA, t = .op (.inl opHas) (.cons tE (.cons tc (.cons tk (.cons tA .nil)))) ∧
      ReadsTerm regMap env eE worldSort tE ∧ ReadsTerm regMap env ec nameSort tc ∧
      ReadsTerm regMap env ek numSort tk ∧ ReadsTerm regMap env eA exprSort tA := by
  obtain ⟨gargs, rfl, ha⟩ := readsTerm_applyArgs_inv opHas (bargs := []) (rargs := [(∅, eE), (∅, ec), (∅, ek), (∅, eA)]) rfl rfl hr
  cases ha with | cons x1 h1 ha =>
    cases buildBinderList_nil_empty x1
    cases ha with | cons x2 h2 ha =>
      cases buildBinderList_nil_empty x2
      cases ha with | cons x3 h3 ha =>
        cases buildBinderList_nil_empty x3
        cases ha with | cons x4 h4 ha =>
          cases buildBinderList_nil_empty x4
          cases ha with | nil => exact ⟨_, _, _, _, rfl, h1, h2, h3, h4⟩

theorem reads_opEquation {B : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory B}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {eE ek ea eb eT : Preterm} {t : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ claimSort}
    (hr : ReadsTerm regMap env (Preterm.applyArgs (.term opEquation.id) [eE, ek, ea, eb, eT]) claimSort t) :
    ∃ tE tk ta tb tT, t = .op (.inl opEquation) (.cons tE (.cons tk (.cons ta (.cons tb (.cons tT .nil))))) ∧
      ReadsTerm regMap env eE worldSort tE ∧ ReadsTerm regMap env ek numSort tk ∧
      ReadsTerm regMap env ea exprSort ta ∧ ReadsTerm regMap env eb exprSort tb ∧
      ReadsTerm regMap env eT exprSort tT := by
  obtain ⟨gargs, rfl, ha⟩ := readsTerm_applyArgs_inv opEquation (bargs := []) (rargs := [(∅, eE), (∅, ek), (∅, ea), (∅, eb), (∅, eT)]) rfl rfl hr
  cases ha with | cons x1 h1 ha =>
    cases buildBinderList_nil_empty x1
    cases ha with | cons x2 h2 ha =>
      cases buildBinderList_nil_empty x2
      cases ha with | cons x3 h3 ha =>
        cases buildBinderList_nil_empty x3
        cases ha with | cons x4 h4 ha =>
          cases buildBinderList_nil_empty x4
          cases ha with | cons x5 h5 ha =>
            cases buildBinderList_nil_empty x5
            cases ha with | nil => exact ⟨_, _, _, _, _, rfl, h1, h2, h3, h4, h5⟩

theorem reads_opLookup {B : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory B}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {eG ex eA : Preterm} {t : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ claimSort}
    (hr : ReadsTerm regMap env (Preterm.applyArgs (.term opLookup.id) [eG, ex, eA]) claimSort t) :
    ∃ tG tx tA, t = .op (.inl opLookup) (.cons tG (.cons tx (.cons tA .nil))) ∧
      ReadsTerm regMap env eG scopeSort tG ∧ ReadsTerm regMap env ex exprSort tx ∧
      ReadsTerm regMap env eA exprSort tA := by
  obtain ⟨gargs, rfl, ha⟩ := readsTerm_applyArgs_inv opLookup (bargs := []) (rargs := [(∅, eG), (∅, ex), (∅, eA)]) rfl rfl hr
  cases ha with | cons x1 h1 ha =>
    cases buildBinderList_nil_empty x1
    cases ha with | cons x2 h2 ha =>
      cases buildBinderList_nil_empty x2
      cases ha with | cons x3 h3 ha =>
        cases buildBinderList_nil_empty x3
        cases ha with | nil => exact ⟨_, _, _, rfl, h1, h2, h3⟩

theorem reads_opEq {B : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory B}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {eE en eG ea eb eA : Preterm} {t : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ claimSort}
    (hr : ReadsTerm regMap env (Preterm.applyArgs (.term opEq.id) [eE, en, eG, ea, eb, eA]) claimSort t) :
    ∃ tE tn tG ta tb tA,
      t = .op (.inl opEq) (.cons tE (.cons tn (.cons tG (.cons ta (.cons tb (.cons tA .nil)))))) ∧
      ReadsTerm regMap env eE worldSort tE ∧ ReadsTerm regMap env en numSort tn ∧
      ReadsTerm regMap env eG scopeSort tG ∧ ReadsTerm regMap env ea exprSort ta ∧
      ReadsTerm regMap env eb exprSort tb ∧ ReadsTerm regMap env eA exprSort tA := by
  obtain ⟨gargs, rfl, ha⟩ := readsTerm_applyArgs_inv opEq (bargs := [])
    (rargs := [(∅, eE), (∅, en), (∅, eG), (∅, ea), (∅, eb), (∅, eA)]) rfl rfl hr
  cases ha with | cons x1 h1 ha =>
    cases buildBinderList_nil_empty x1
    cases ha with | cons x2 h2 ha =>
      cases buildBinderList_nil_empty x2
      cases ha with | cons x3 h3 ha =>
        cases buildBinderList_nil_empty x3
        cases ha with | cons x4 h4 ha =>
          cases buildBinderList_nil_empty x4
          cases ha with | cons x5 h5 ha =>
            cases buildBinderList_nil_empty x5
            cases ha with | cons x6 h6 ha =>
              cases buildBinderList_nil_empty x6
              cases ha with | nil => exact ⟨_, _, _, _, _, _, rfl, h1, h2, h3, h4, h5, h6⟩

/-! ### Avoidance & forbid-list helpers for thin `core.mm0` axiom wrappers -/

def levelsNilAxIdx : Nat := 36
def levelsConsAxIdx : Nat := 37

theorem regEntries_length {α : Type} {re : List (Nat × α)} {ps : List Nat}
    (hf : re.map Prod.fst = ps) (m : Nat) (hm : ps.length = m := by rfl) : re.length = m := by
  have := congrArg List.length hf; simp only [List.length_map] at this; exact this.trans hm

theorem avoid_nil {Γ Δ : Ctx (mm0Sig leanAlphaTheory)} {ρ : Ren (mm0Sig leanAlphaTheory) Δ Γ} :
    ∀ s (v : Var Δ s), ∀ f ∈ ([] : List (Σ s' : MM0Sort leanAlphaTheory, Var Γ s')),
      sameVar (S := mm0Sig leanAlphaTheory) f.2 (ρ s v) = false :=
  fun _ _ _ h => nomatch h

theorem avoid_closed {Γ : Ctx (mm0Sig leanAlphaTheory)}
    (forbid : List (Σ s' : MM0Sort leanAlphaTheory, Var Γ s')) :
    ∀ (s : (mm0Sig leanAlphaTheory).Srt) (v : Var ([] : Ctx (mm0Sig leanAlphaTheory)) s), ∀ f ∈ forbid,
      sameVar (S := mm0Sig leanAlphaTheory) f.2 ((fun (s' : (mm0Sig leanAlphaTheory).Srt) (w : Var [] s') => (nomatch w : Var Γ s')) s v) = false :=
  fun _ v => nomatch v

theorem avoid_zero_succ {Γ : Ctx (mm0Sig leanAlphaTheory)} :
    ∀ s (v : Var Γ s),
      ∀ f ∈ ([⟨exprSort, (Var.zero : Var ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) exprSort)⟩] :
        List (Σ s' : MM0Sort leanAlphaTheory, Var ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) s')),
      sameVar (S := mm0Sig leanAlphaTheory) f.2 (Var.succ v) = false := by
  intro s v f hf
  simp only [List.mem_singleton] at hf
  subst hf; rfl

theorem avoid_01_succ2 {Γ : Ctx (mm0Sig leanAlphaTheory)} :
    ∀ s (v : Var Γ s),
      ∀ f ∈ ([⟨exprSort, (Var.succ Var.zero : Var ((exprSort : (mm0Sig leanAlphaTheory).Srt) ::
          (exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) exprSort)⟩,
        ⟨exprSort, (Var.zero : Var ((exprSort : (mm0Sig leanAlphaTheory).Srt) ::
          (exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) exprSort)⟩] :
        List (Σ s' : MM0Sort leanAlphaTheory, Var ((exprSort : (mm0Sig leanAlphaTheory).Srt) ::
          (exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) s')),
      sameVar (S := mm0Sig leanAlphaTheory) f.2 (Var.succ (Var.succ v)) = false := by
  intro s v f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> rfl

theorem avoid_succ0_weakenAt {Γ : Ctx (mm0Sig leanAlphaTheory)} :
    ∀ s (v : Var ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) s),
      ∀ f ∈ ([⟨exprSort, (Var.succ Var.zero : Var ((exprSort : (mm0Sig leanAlphaTheory).Srt) ::
          (exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) exprSort)⟩] :
        List (Σ s' : MM0Sort leanAlphaTheory, Var ((exprSort : (mm0Sig leanAlphaTheory).Srt) ::
          (exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) s')),
      sameVar (S := mm0Sig leanAlphaTheory) f.2 (weakenAt [exprSort] s v) = false := by
  intro s v f hf
  simp only [List.mem_singleton] at hf
  subst hf
  exact weakenAt_ne_weakenVar [exprSort] v

theorem forbid_zero {ax : TheoremDecl} {Γ : Ctx (mm0Sig leanAlphaTheory)}
    (hnb : boundPositions ax.arguments = []) (deps : Finset Nat) :
    ((boundPositions ax.arguments).filterMap fun u =>
      if u ∈ deps then none else (assignZero ax Γ hnb).bMap.lookup u) = [] := by
  rw [hnb]; rfl

theorem forbid_one_empty {ax : TheoremDecl} {Γ : Ctx (mm0Sig leanAlphaTheory)}
    {hb : boundPositions ax.arguments = [0]} {h0 : ax.arguments[0]? = some (.bound exprSortIdx)}
    (v₀ : Var Γ exprSort) :
    ((boundPositions ax.arguments).filterMap fun u =>
      if u ∈ (∅ : Finset Nat) then none else (assignOne ax Γ hb h0 v₀).bMap.lookup u) =
    [⟨exprSort, v₀⟩] := by
  rw [hb]; simp [assignOne]

theorem forbid_one_zero {ax : TheoremDecl} {Γ : Ctx (mm0Sig leanAlphaTheory)}
    {hb : boundPositions ax.arguments = [0]} {h0 : ax.arguments[0]? = some (.bound exprSortIdx)}
    (v₀ : Var Γ exprSort) :
    ((boundPositions ax.arguments).filterMap fun u =>
      if u ∈ ({0} : Finset Nat) then none else (assignOne ax Γ hb h0 v₀).bMap.lookup u) = [] := by
  rw [hb]; simp [assignOne]

theorem forbid_two_empty {ax : TheoremDecl} {Γ : Ctx (mm0Sig leanAlphaTheory)}
    {hb : boundPositions ax.arguments = [0, 1]}
    {h0 : ax.arguments[0]? = some (.bound exprSortIdx)}
    {h1 : ax.arguments[1]? = some (.bound exprSortIdx)}
    (v₀ v₁ : Var Γ exprSort) (hne : sameVar (S := mm0Sig leanAlphaTheory) v₀ v₁ = false) :
    ((boundPositions ax.arguments).filterMap fun u =>
      if u ∈ (∅ : Finset Nat) then none else (assignTwo ax Γ hb h0 h1 v₀ v₁ hne).bMap.lookup u) =
    [⟨exprSort, v₀⟩, ⟨exprSort, v₁⟩] := by
  rw [hb]; simp [assignTwo, List.lookup]

theorem forbid_two_zero {ax : TheoremDecl} {Γ : Ctx (mm0Sig leanAlphaTheory)}
    {hb : boundPositions ax.arguments = [0, 1]}
    {h0 : ax.arguments[0]? = some (.bound exprSortIdx)}
    {h1 : ax.arguments[1]? = some (.bound exprSortIdx)}
    (v₀ v₁ : Var Γ exprSort) (hne : sameVar (S := mm0Sig leanAlphaTheory) v₀ v₁ = false) :
    ((boundPositions ax.arguments).filterMap fun u =>
      if u ∈ ({0} : Finset Nat) then none else (assignTwo ax Γ hb h0 h1 v₀ v₁ hne).bMap.lookup u) =
    [⟨exprSort, v₁⟩] := by
  rw [hb]; simp [assignTwo, List.lookup]

theorem forbid_two_one {ax : TheoremDecl} {Γ : Ctx (mm0Sig leanAlphaTheory)}
    {hb : boundPositions ax.arguments = [0, 1]}
    {h0 : ax.arguments[0]? = some (.bound exprSortIdx)}
    {h1 : ax.arguments[1]? = some (.bound exprSortIdx)}
    (v₀ v₁ : Var Γ exprSort) (hne : sameVar (S := mm0Sig leanAlphaTheory) v₀ v₁ = false) :
    ((boundPositions ax.arguments).filterMap fun u =>
      if u ∈ ({1} : Finset Nat) then none else (assignTwo ax Γ hb h0 h1 v₀ v₁ hne).bMap.lookup u) =
    [⟨exprSort, v₀⟩] := by
  rw [hb]; simp [assignTwo, List.lookup]

theorem forbid_two_both {ax : TheoremDecl} {Γ : Ctx (mm0Sig leanAlphaTheory)}
    {hb : boundPositions ax.arguments = [0, 1]}
    {h0 : ax.arguments[0]? = some (.bound exprSortIdx)}
    {h1 : ax.arguments[1]? = some (.bound exprSortIdx)}
    (v₀ v₁ : Var Γ exprSort) (hne : sameVar (S := mm0Sig leanAlphaTheory) v₀ v₁ = false) :
    ((boundPositions ax.arguments).filterMap fun u =>
      if u ∈ ({0, 1} : Finset Nat) then none else (assignTwo ax Γ hb h0 h1 v₀ v₁ hne).bMap.lookup u) = [] := by
  rw [hb]; simp [assignTwo, List.lookup]

/-! ### 0-bound-variable `core.mm0` axiom wrappers -/

def fire_levelsNil {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} (U : Nat) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := Γ) (tSameLevels (tNum U) (tNum 0) (tLevels []) (tLevels []))) :=
  fireAxiomRaw (theoremSignature_axDecl levelsNilAxIdx) (assignZero _ Γ rfl)
    (mkAssign := fun _ hf hs k =>
      match k with
      | ⟨0, hlt⟩ => regValAt hf hs ⟨0, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil (tNum U)
      | ⟨k + 1, hk⟩ => False.elim (by have := regEntries_length hf 1; omega))
    (hconcl := fun _ hf hs tC hread => by
      obtain ⟨tn, tk, tls, tms, rfl, hn, hk, hls, hms⟩ := reads_opSameLevels hread
      have hlen := regEntries_length hf 1
      rw [reads_opZero hk, reads_opNil hls, reads_opNil hms]
      simp only [instantiate, instantiateArgs, tSameLevels, tNum, tLevels]
      rw [eval_rvar_nil_id hf hs ⟨0, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hn])
    (premTerms := fun p => Fin.elim0 p)
    (hpremTerms := fun _ _ _ p => Fin.elim0 p)
    (prems := fun p => Fin.elim0 p)

def fire_levelsCons {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} (U k : Nat) (a b : VLevel) (xs ys : List VLevel)
    (d0 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := Γ) (tEquiv (tNum U) (tLevel a) (tLevel b))))
    (d1 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := Γ) (tSameLevels (tNum U) (tNum k) (tLevels xs) (tLevels ys)))) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := Γ) (tSameLevels (tNum U) (tNum (k + 1)) (tLevels (a :: xs)) (tLevels (b :: ys)))) :=
  fireAxiomRaw (theoremSignature_axDecl levelsConsAxIdx) (assignZero _ Γ rfl)
    (mkAssign := fun _ hf hs j =>
      match j with
      | ⟨0, hlt⟩ => regValAt hf hs ⟨0, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil (tNum U)
      | ⟨1, hlt⟩ => regValAt hf hs ⟨1, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil (tNum k)
      | ⟨2, hlt⟩ => regValAt hf hs ⟨2, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil (tLevel a)
      | ⟨3, hlt⟩ => regValAt hf hs ⟨3, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil (tLevel b)
      | ⟨4, hlt⟩ => regValAt hf hs ⟨4, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil (tLevels xs)
      | ⟨5, hlt⟩ => regValAt hf hs ⟨5, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil (tLevels ys)
      | ⟨m + 6, hm⟩ => False.elim (by have := regEntries_length hf 6; omega))
    (hconcl := fun _ hf hs tC hread => by
      obtain ⟨tn, tk, tls, tms, rfl, hn, hk, hls, hms⟩ := reads_opSameLevels hread
      obtain ⟨tk', rfl, hk'⟩ := reads_opNext hk
      obtain ⟨ta, txs, rfl, ha, hxs⟩ := reads_opCons hls
      obtain ⟨tb, tys, rfl, hb, hys⟩ := reads_opCons hms
      have hlen := regEntries_length hf 6
      simp only [instantiate, instantiateArgs, tSameLevels, tNum, tLevels]
      rw [eval_rvar_nil_id hf hs ⟨0, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hn,
          eval_rvar_nil_id hf hs ⟨1, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hk',
          eval_rvar_nil_id hf hs ⟨2, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl ha,
          eval_rvar_nil_id hf hs ⟨4, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hxs,
          eval_rvar_nil_id hf hs ⟨3, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hb,
          eval_rvar_nil_id hf hs ⟨5, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hys])
    (premTerms := fun p => match p with
      | ⟨0, _⟩ => tEquiv (tNum U) (tLevel a) (tLevel b)
      | ⟨1, _⟩ => tSameLevels (tNum U) (tNum k) (tLevels xs) (tLevels ys))
    (hpremTerms := fun _ hf hs p tH hread => by
      have hlen := regEntries_length hf 6
      match p with
      | ⟨0, _⟩ =>
          obtain ⟨tn, ta, tb, rfl, hn, ha, hb⟩ := reads_opEquiv hread
          simp only [instantiate, instantiateArgs, tEquiv]
          rw [eval_rvar_nil_id hf hs ⟨0, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hn,
              eval_rvar_nil_id hf hs ⟨2, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl ha,
              eval_rvar_nil_id hf hs ⟨3, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hb]
      | ⟨1, _⟩ =>
          obtain ⟨tn, tk, tls, tms, rfl, hn, hk, hls, hms⟩ := reads_opSameLevels hread
          simp only [instantiate, instantiateArgs, tSameLevels]
          rw [eval_rvar_nil_id hf hs ⟨0, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hn,
              eval_rvar_nil_id hf hs ⟨1, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hk,
              eval_rvar_nil_id hf hs ⟨4, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hls,
              eval_rvar_nil_id hf hs ⟨5, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hms])
    (prems := fun p => match p with | ⟨0, _⟩ => d0 | ⟨1, _⟩ => d1)

/-- Build `tSameLevels (tNum U) (tNum ls.length) (tLevels ls) (tLevels ms)` by grafting directly
onto per-index `equiv` derivations `ds : (i : Fin ls.length) → DerivFrom ... (tEquiv ...)`! -/
def sameLevelsDerivFrom {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} (U : Nat) :
    ∀ (ls ms : List VLevel), ls.length = ms.length →
      ((i : Fin ls.length) → DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
        (mkClaimJ (Γ := Γ) (tEquiv (tNum U) (tLevel (ls.getD i.val .zero)) (tLevel (ms.getD i.val .zero))))) →
      DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
        (mkClaimJ (Γ := Γ) (tSameLevels (tNum U) (tNum ls.length) (tLevels ls) (tLevels ms)))
  | [], [], _, _ => fire_levelsNil U
  | a :: xs, b :: ys, hlen, ds =>
      fire_levelsCons U xs.length a b xs ys (ds ⟨0, Nat.zero_lt_succ _⟩)
        (sameLevelsDerivFrom U xs ys (Nat.succ.inj hlen) fun i => ds ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
  | [], _ :: _, hlen, _ => False.elim (by cases hlen)
  | _ :: _, [], hlen, _ => False.elim (by cases hlen)

def fire_instSort {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} (ls : List VLevel) (a b : VLevel)
    (d0 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := Γ) (tInst (tLevels ls) (tLevel a) (tLevel b)))) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := Γ) (tInstExpr (tLevels ls) (tUniv (tLevel a)) (tUniv (tLevel b)))) :=
  fireAxiomRaw (theoremSignature_axDecl instSortAxIdx) (assignZero _ Γ rfl)
    (mkAssign := fun _ hf hs k =>
      match k with
      | ⟨0, hlt⟩ => regValAt hf hs ⟨0, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil (tLevels ls)
      | ⟨1, hlt⟩ => regValAt hf hs ⟨1, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil (tLevel a)
      | ⟨2, hlt⟩ => regValAt hf hs ⟨2, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil (tLevel b)
      | ⟨m + 3, hm⟩ => False.elim (by have := regEntries_length hf 3; omega))
    (hconcl := fun _ hf hs tC hread => by
      obtain ⟨tls, ta, tb, rfl, hls, ha, hb⟩ := reads_opInstExpr hread
      obtain ⟨ta', rfl, ha'⟩ := reads_opUniv ha
      obtain ⟨tb', rfl, hb'⟩ := reads_opUniv hb
      have hlen := regEntries_length hf 3
      simp only [instantiate, instantiateArgs, tInstExpr, tUniv]
      rw [eval_rvar_nil_id hf hs ⟨0, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hls,
          eval_rvar_nil_id hf hs ⟨1, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl ha',
          eval_rvar_nil_id hf hs ⟨2, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hb'])
    (premTerms := fun _ => tInst (tLevels ls) (tLevel a) (tLevel b))
    (hpremTerms := fun _ hf hs p tH hread => by
      have hp : p = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp p.isLt); subst hp
      obtain ⟨tls, ta, tb, rfl, hls, ha, hb⟩ := reads_opInst hread
      have hlen := regEntries_length hf 3
      simp only [instantiate, instantiateArgs, tInst]
      rw [eval_rvar_nil_id hf hs ⟨0, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hls,
          eval_rvar_nil_id hf hs ⟨1, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl ha,
          eval_rvar_nil_id hf hs ⟨2, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hb])
    (prems := fun _ => d0)

def fire_instConst {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} (ls : List VLevel) (c : Lean.Name) (xs ys : List VLevel)
    (d0 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := Γ) (tInstList (tLevels ls) (tLevels xs) (tLevels ys)))) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := Γ) (tInstExpr (tLevels ls) (tConst (tName c) (tLevels xs)) (tConst (tName c) (tLevels ys)))) :=
  fireAxiomRaw (theoremSignature_axDecl instConstAxIdx) (assignZero _ Γ rfl)
    (mkAssign := fun _ hf hs k =>
      match k with
      | ⟨0, hlt⟩ => regValAt hf hs ⟨0, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil (tLevels ls)
      | ⟨1, hlt⟩ => regValAt hf hs ⟨1, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil (tName c)
      | ⟨2, hlt⟩ => regValAt hf hs ⟨2, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil (tLevels xs)
      | ⟨3, hlt⟩ => regValAt hf hs ⟨3, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil (tLevels ys)
      | ⟨m + 4, hm⟩ => False.elim (by have := regEntries_length hf 4; omega))
    (hconcl := fun _ hf hs tC hread => by
      obtain ⟨tls, ta, tb, rfl, hls, ha, hb⟩ := reads_opInstExpr hread
      obtain ⟨tc1, txs, rfl, hc1, hxs⟩ := reads_opConst ha
      obtain ⟨tc2, tys, rfl, hc2, hys⟩ := reads_opConst hb
      have hlen := regEntries_length hf 4
      simp only [instantiate, instantiateArgs, tInstExpr, tConst]
      rw [eval_rvar_nil_id hf hs ⟨0, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hls,
          eval_rvar_nil_id hf hs ⟨1, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hc1,
          eval_rvar_nil_id hf hs ⟨2, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hxs,
          eval_rvar_nil_id hf hs ⟨1, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hc2,
          eval_rvar_nil_id hf hs ⟨3, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hys])
    (premTerms := fun _ => tInstList (tLevels ls) (tLevels xs) (tLevels ys))
    (hpremTerms := fun _ hf hs p tH hread => by
      have hp : p = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp p.isLt); subst hp
      obtain ⟨tls, txs, tys, rfl, hls, hxs, hys⟩ := reads_opInstList hread
      have hlen := regEntries_length hf 4
      simp only [instantiate, instantiateArgs, tInstList]
      rw [eval_rvar_nil_id hf hs ⟨0, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hls,
          eval_rvar_nil_id hf hs ⟨2, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hxs,
          eval_rvar_nil_id hf hs ⟨3, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hys])
    (prems := fun _ => d0)

def fire_instApp {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} (ls : List VLevel) {a b c d : GTerm Γ exprSort}
    (d0 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P (mkClaimJ (tInstExpr (tLevels ls) a b)))
    (d1 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P (mkClaimJ (tInstExpr (tLevels ls) c d))) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (tInstExpr (tLevels ls) (tApp a c) (tApp b d))) :=
  fireAxiomRaw (theoremSignature_axDecl instAppAxIdx) (assignZero _ Γ rfl)
    (mkAssign := fun _ hf hs k =>
      match k with
      | ⟨0, hlt⟩ => regValAt hf hs ⟨0, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil (tLevels ls)
      | ⟨1, hlt⟩ => regValAt hf hs ⟨1, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil a
      | ⟨2, hlt⟩ => regValAt hf hs ⟨2, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil b
      | ⟨3, hlt⟩ => regValAt hf hs ⟨3, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil c
      | ⟨4, hlt⟩ => regValAt hf hs ⟨4, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil d
      | ⟨m + 5, hm⟩ => False.elim (by have := regEntries_length hf 5; omega))
    (hconcl := fun _ hf hs tC hread => by
      obtain ⟨tls, t1, t2, rfl, hls, h1, h2⟩ := reads_opInstExpr hread
      obtain ⟨ta, tc, rfl, ha, hc⟩ := reads_opApp h1
      obtain ⟨tb, td, rfl, hb, hd⟩ := reads_opApp h2
      have hlen := regEntries_length hf 5
      simp only [instantiate, instantiateArgs, tInstExpr, tApp]
      rw [eval_rvar_nil_id hf hs ⟨0, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hls,
          eval_rvar_nil_id hf hs ⟨1, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl ha,
          eval_rvar_nil_id hf hs ⟨3, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hc,
          eval_rvar_nil_id hf hs ⟨2, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hb,
          eval_rvar_nil_id hf hs ⟨4, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hd])
    (premTerms := fun p => match p with
      | ⟨0, _⟩ => tInstExpr (tLevels ls) a b
      | ⟨1, _⟩ => tInstExpr (tLevels ls) c d)
    (hpremTerms := fun _ hf hs p tH hread => by
      have hlen := regEntries_length hf 5
      match p with
      | ⟨0, _⟩ =>
          obtain ⟨tls, ta, tb, rfl, hls, ha, hb⟩ := reads_opInstExpr hread
          simp only [instantiate, instantiateArgs, tInstExpr]
          rw [eval_rvar_nil_id hf hs ⟨0, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hls,
              eval_rvar_nil_id hf hs ⟨1, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl ha,
              eval_rvar_nil_id hf hs ⟨2, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hb]
      | ⟨1, _⟩ =>
          obtain ⟨tls, tc, td, rfl, hls, hc, hd⟩ := reads_opInstExpr hread
          simp only [instantiate, instantiateArgs, tInstExpr]
          rw [eval_rvar_nil_id hf hs ⟨0, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hls,
              eval_rvar_nil_id hf hs ⟨3, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hc,
              eval_rvar_nil_id hf hs ⟨4, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hd])
    (prems := fun p => match p with | ⟨0, _⟩ => d0 | ⟨1, _⟩ => d1)

def fire_symm {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {n : GTerm Γ numSort} {G : GTerm Γ scopeSort}
    {a b A : GTerm Γ exprSort}
    (d0 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P (mkClaimJ (tEq n G a b A))) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P (mkClaimJ (tEq n G b a A)) :=
  fireAxiomRaw (theoremSignature_axDecl symmAxIdx) (assignZero _ Γ rfl)
    (mkAssign := fun _ hf hs k =>
      match k with
      | ⟨0, hlt⟩ => regValAt hf hs ⟨0, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil tWorld
      | ⟨1, hlt⟩ => regValAt hf hs ⟨1, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil n
      | ⟨2, hlt⟩ => regValAt hf hs ⟨2, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil G
      | ⟨3, hlt⟩ => regValAt hf hs ⟨3, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil a
      | ⟨4, hlt⟩ => regValAt hf hs ⟨4, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil b
      | ⟨5, hlt⟩ => regValAt hf hs ⟨5, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil A
      | ⟨m + 6, hm⟩ => False.elim (by have := regEntries_length hf 6; omega))
    (hconcl := fun _ hf hs tC hread => by
      obtain ⟨tE, tn, tG, tb, ta, tA, rfl, hE, hn, hG, hb, ha, hA⟩ := reads_opEq hread
      have hlen := regEntries_length hf 6
      simp only [instantiate, instantiateArgs, tEq]
      rw [eval_rvar_nil_id hf hs ⟨0, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hE,
          eval_rvar_nil_id hf hs ⟨1, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hn,
          eval_rvar_nil_id hf hs ⟨2, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hG,
          eval_rvar_nil_id hf hs ⟨4, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hb,
          eval_rvar_nil_id hf hs ⟨3, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl ha,
          eval_rvar_nil_id hf hs ⟨5, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hA])
    (premTerms := fun _ => tEq n G a b A)
    (hpremTerms := fun _ hf hs p tH hread => by
      have hp : p = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp p.isLt); subst hp
      obtain ⟨tE, tn, tG, ta, tb, tA, rfl, hE, hn, hG, ha, hb, hA⟩ := reads_opEq hread
      have hlen := regEntries_length hf 6
      simp only [instantiate, instantiateArgs, tEq]
      rw [eval_rvar_nil_id hf hs ⟨0, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hE,
          eval_rvar_nil_id hf hs ⟨1, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hn,
          eval_rvar_nil_id hf hs ⟨2, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hG,
          eval_rvar_nil_id hf hs ⟨3, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl ha,
          eval_rvar_nil_id hf hs ⟨4, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hb,
          eval_rvar_nil_id hf hs ⟨5, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hA])
    (prems := fun _ => d0)

def fire_trans {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {n : GTerm Γ numSort} {G : GTerm Γ scopeSort}
    {a b c A : GTerm Γ exprSort}
    (d0 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P (mkClaimJ (tEq n G a b A)))
    (d1 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P (mkClaimJ (tEq n G b c A))) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P (mkClaimJ (tEq n G a c A)) :=
  fireAxiomRaw (theoremSignature_axDecl transAxIdx) (assignZero _ Γ rfl)
    (mkAssign := fun _ hf hs k =>
      match k with
      | ⟨0, hlt⟩ => regValAt hf hs ⟨0, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil tWorld
      | ⟨1, hlt⟩ => regValAt hf hs ⟨1, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil n
      | ⟨2, hlt⟩ => regValAt hf hs ⟨2, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil G
      | ⟨3, hlt⟩ => regValAt hf hs ⟨3, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil a
      | ⟨4, hlt⟩ => regValAt hf hs ⟨4, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil b
      | ⟨5, hlt⟩ => regValAt hf hs ⟨5, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil c
      | ⟨6, hlt⟩ => regValAt hf hs ⟨6, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil A
      | ⟨m + 7, hm⟩ => False.elim (by have := regEntries_length hf 7; omega))
    (hconcl := fun _ hf hs tC hread => by
      obtain ⟨tE, tn, tG, ta, tc, tA, rfl, hE, hn, hG, ha, hc, hA⟩ := reads_opEq hread
      have hlen := regEntries_length hf 7
      simp only [instantiate, instantiateArgs, tEq]
      rw [eval_rvar_nil_id hf hs ⟨0, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hE,
          eval_rvar_nil_id hf hs ⟨1, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hn,
          eval_rvar_nil_id hf hs ⟨2, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hG,
          eval_rvar_nil_id hf hs ⟨3, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl ha,
          eval_rvar_nil_id hf hs ⟨5, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hc,
          eval_rvar_nil_id hf hs ⟨6, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hA])
    (premTerms := fun p => match p with
      | ⟨0, _⟩ => tEq n G a b A
      | ⟨1, _⟩ => tEq n G b c A)
    (hpremTerms := fun _ hf hs p tH hread => by
      have hlen := regEntries_length hf 7
      match p with
      | ⟨0, _⟩ =>
          obtain ⟨tE, tn, tG, ta, tb, tA, rfl, hE, hn, hG, ha, hb, hA⟩ := reads_opEq hread
          simp only [instantiate, instantiateArgs, tEq]
          rw [eval_rvar_nil_id hf hs ⟨0, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hE,
              eval_rvar_nil_id hf hs ⟨1, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hn,
              eval_rvar_nil_id hf hs ⟨2, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hG,
              eval_rvar_nil_id hf hs ⟨3, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl ha,
              eval_rvar_nil_id hf hs ⟨4, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hb,
              eval_rvar_nil_id hf hs ⟨6, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hA]
      | ⟨1, _⟩ =>
          obtain ⟨tE, tn, tG, tb, tc, tA, rfl, hE, hn, hG, hb, hc, hA⟩ := reads_opEq hread
          simp only [instantiate, instantiateArgs, tEq]
          rw [eval_rvar_nil_id hf hs ⟨0, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hE,
              eval_rvar_nil_id hf hs ⟨1, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hn,
              eval_rvar_nil_id hf hs ⟨2, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hG,
              eval_rvar_nil_id hf hs ⟨4, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hb,
              eval_rvar_nil_id hf hs ⟨5, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hc,
              eval_rvar_nil_id hf hs ⟨6, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hA])
    (prems := fun p => match p with | ⟨0, _⟩ => d0 | ⟨1, _⟩ => d1)

def fire_sortEq {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {n : GTerm Γ numSort} {G : GTerm Γ scopeSort}
    {a b : GTerm Γ levelSort}
    (d0 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P (mkClaimJ (tEquiv n a b))) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (tEq n G (tUniv a) (tUniv b) (tUniv (tSucc a)))) :=
  fireAxiomRaw (theoremSignature_axDecl sortEqAxIdx) (assignZero _ Γ rfl)
    (mkAssign := fun _ hf hs k =>
      match k with
      | ⟨0, hlt⟩ => regValAt hf hs ⟨0, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil tWorld
      | ⟨1, hlt⟩ => regValAt hf hs ⟨1, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil n
      | ⟨2, hlt⟩ => regValAt hf hs ⟨2, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil G
      | ⟨3, hlt⟩ => regValAt hf hs ⟨3, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil a
      | ⟨4, hlt⟩ => regValAt hf hs ⟨4, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil b
      | ⟨m + 5, hm⟩ => False.elim (by have := regEntries_length hf 5; omega))
    (hconcl := fun _ hf hs tC hread => by
      obtain ⟨tE, tn, tG, t1, t2, t3, rfl, hE, hn, hG, h1, h2, h3⟩ := reads_opEq hread
      obtain ⟨ta, rfl, ha⟩ := reads_opUniv h1
      obtain ⟨tb, rfl, hb⟩ := reads_opUniv h2
      obtain ⟨ts, rfl, hs'⟩ := reads_opUniv h3
      obtain ⟨ta2, rfl, ha2⟩ := reads_opSucc hs'
      have hlen := regEntries_length hf 5
      simp only [instantiate, instantiateArgs, tEq, tUniv, tSucc]
      rw [eval_rvar_nil_id hf hs ⟨0, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hE,
          eval_rvar_nil_id hf hs ⟨1, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hn,
          eval_rvar_nil_id hf hs ⟨2, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hG,
          eval_rvar_nil_id hf hs ⟨3, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl ha,
          eval_rvar_nil_id hf hs ⟨4, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hb,
          eval_rvar_nil_id hf hs ⟨3, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl ha2])
    (premTerms := fun _ => tEquiv n a b)
    (hpremTerms := fun _ hf hs p tH hread => by
      have hp : p = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp p.isLt); subst hp
      obtain ⟨tn, ta, tb, rfl, hn, ha, hb⟩ := reads_opEquiv hread
      have hlen := regEntries_length hf 5
      simp only [instantiate, instantiateArgs, tEquiv]
      rw [eval_rvar_nil_id hf hs ⟨1, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hn,
          eval_rvar_nil_id hf hs ⟨3, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl ha,
          eval_rvar_nil_id hf hs ⟨4, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hb])
    (prems := fun _ => d0)

def fire_constEq {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {n k : GTerm Γ numSort} {G : GTerm Γ scopeSort}
    {c : GTerm Γ nameSort} {A T : GTerm Γ exprSort} {ls ms : GTerm Γ levelsSort}
    (d0 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P (mkClaimJ (tHas c k A)))
    (d1 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P (mkClaimJ (tSameLevels n k ls ms)))
    (d2 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P (mkClaimJ (tInstExpr ls A T))) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (tEq n G (tConst c ls) (tConst c ms) T)) :=
  fireAxiomRaw (theoremSignature_axDecl constEqAxIdx) (assignZero _ Γ rfl)
    (mkAssign := fun _ hf hs j =>
      match j with
      | ⟨0, hlt⟩ => regValAt hf hs ⟨0, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil tWorld
      | ⟨1, hlt⟩ => regValAt hf hs ⟨1, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil n
      | ⟨2, hlt⟩ => regValAt hf hs ⟨2, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil G
      | ⟨3, hlt⟩ => regValAt hf hs ⟨3, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil c
      | ⟨4, hlt⟩ => regValAt hf hs ⟨4, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil k
      | ⟨5, hlt⟩ => regValAt hf hs ⟨5, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil A
      | ⟨6, hlt⟩ => regValAt hf hs ⟨6, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil T
      | ⟨7, hlt⟩ => regValAt hf hs ⟨7, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil ls
      | ⟨8, hlt⟩ => regValAt hf hs ⟨8, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil ms
      | ⟨m + 9, hm⟩ => False.elim (by have := regEntries_length hf 9; omega))
    (hconcl := fun _ hf hs tC hread => by
      obtain ⟨tE, tn, tG, t1, t2, tT, rfl, hE, hn, hG, h1, h2, hT⟩ := reads_opEq hread
      obtain ⟨tc1, tls, rfl, hc1, hls⟩ := reads_opConst h1
      obtain ⟨tc2, tms, rfl, hc2, hms⟩ := reads_opConst h2
      have hlen := regEntries_length hf 9
      simp only [instantiate, instantiateArgs, tEq, tConst]
      rw [eval_rvar_nil_id hf hs ⟨0, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hE,
          eval_rvar_nil_id hf hs ⟨1, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hn,
          eval_rvar_nil_id hf hs ⟨2, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hG,
          eval_rvar_nil_id hf hs ⟨3, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hc1,
          eval_rvar_nil_id hf hs ⟨7, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hls,
          eval_rvar_nil_id hf hs ⟨3, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hc2,
          eval_rvar_nil_id hf hs ⟨8, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hms,
          eval_rvar_nil_id hf hs ⟨6, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hT])
    (premTerms := fun p => match p with
      | ⟨0, _⟩ => tHas c k A
      | ⟨1, _⟩ => tSameLevels n k ls ms
      | ⟨2, _⟩ => tInstExpr ls A T)
    (hpremTerms := fun _ hf hs p tH hread => by
      have hlen := regEntries_length hf 9
      match p with
      | ⟨0, _⟩ =>
          obtain ⟨tE, tc, tk, tA, rfl, hE, hc, hk, hA⟩ := reads_opHas hread
          simp only [instantiate, instantiateArgs, tHas]
          rw [eval_rvar_nil_id hf hs ⟨0, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hE,
              eval_rvar_nil_id hf hs ⟨3, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hc,
              eval_rvar_nil_id hf hs ⟨4, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hk,
              eval_rvar_nil_id hf hs ⟨5, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hA]
      | ⟨1, _⟩ =>
          obtain ⟨tn, tk, tls, tms, rfl, hn, hk, hls, hms⟩ := reads_opSameLevels hread
          simp only [instantiate, instantiateArgs, tSameLevels]
          rw [eval_rvar_nil_id hf hs ⟨1, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hn,
              eval_rvar_nil_id hf hs ⟨4, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hk,
              eval_rvar_nil_id hf hs ⟨7, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hls,
              eval_rvar_nil_id hf hs ⟨8, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hms]
      | ⟨2, _⟩ =>
          obtain ⟨tls, tA, tT, rfl, hls, hA, hT⟩ := reads_opInstExpr hread
          simp only [instantiate, instantiateArgs, tInstExpr]
          rw [eval_rvar_nil_id hf hs ⟨7, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hls,
              eval_rvar_nil_id hf hs ⟨5, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hA,
              eval_rvar_nil_id hf hs ⟨6, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hT])
    (prems := fun p => match p with | ⟨0, _⟩ => d0 | ⟨1, _⟩ => d1 | ⟨2, _⟩ => d2)

def fire_conv {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {n : GTerm Γ numSort} {G : GTerm Γ scopeSort}
    {A B a b : GTerm Γ exprSort} {u : GTerm Γ levelSort}
    (d0 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P (mkClaimJ (tEq n G A B (tUniv u))))
    (d1 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P (mkClaimJ (tEq n G a b A))) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P (mkClaimJ (tEq n G a b B)) :=
  fireAxiomRaw (theoremSignature_axDecl convAxIdx) (assignZero _ Γ rfl)
    (mkAssign := fun _ hf hs k =>
      match k with
      | ⟨0, hlt⟩ => regValAt hf hs ⟨0, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil tWorld
      | ⟨1, hlt⟩ => regValAt hf hs ⟨1, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil n
      | ⟨2, hlt⟩ => regValAt hf hs ⟨2, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil G
      | ⟨3, hlt⟩ => regValAt hf hs ⟨3, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil A
      | ⟨4, hlt⟩ => regValAt hf hs ⟨4, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil B
      | ⟨5, hlt⟩ => regValAt hf hs ⟨5, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil a
      | ⟨6, hlt⟩ => regValAt hf hs ⟨6, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil b
      | ⟨7, hlt⟩ => regValAt hf hs ⟨7, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil u
      | ⟨m + 8, hm⟩ => False.elim (by have := regEntries_length hf 8; omega))
    (hconcl := fun _ hf hs tC hread => by
      obtain ⟨tE, tn, tG, ta, tb, tB, rfl, hE, hn, hG, ha, hb, hB⟩ := reads_opEq hread
      have hlen := regEntries_length hf 8
      simp only [instantiate, instantiateArgs, tEq]
      rw [eval_rvar_nil_id hf hs ⟨0, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hE,
          eval_rvar_nil_id hf hs ⟨1, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hn,
          eval_rvar_nil_id hf hs ⟨2, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hG,
          eval_rvar_nil_id hf hs ⟨5, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl ha,
          eval_rvar_nil_id hf hs ⟨6, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hb,
          eval_rvar_nil_id hf hs ⟨4, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hB])
    (premTerms := fun p => match p with
      | ⟨0, _⟩ => tEq n G A B (tUniv u)
      | ⟨1, _⟩ => tEq n G a b A)
    (hpremTerms := fun _ hf hs p tH hread => by
      have hlen := regEntries_length hf 8
      match p with
      | ⟨0, _⟩ =>
          obtain ⟨tE, tn, tG, tA, tB, tu', rfl, hE, hn, hG, hA, hB, hu'⟩ := reads_opEq hread
          obtain ⟨tu, rfl, hu⟩ := reads_opUniv hu'
          simp only [instantiate, instantiateArgs, tEq, tUniv]
          rw [eval_rvar_nil_id hf hs ⟨0, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hE,
              eval_rvar_nil_id hf hs ⟨1, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hn,
              eval_rvar_nil_id hf hs ⟨2, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hG,
              eval_rvar_nil_id hf hs ⟨3, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hA,
              eval_rvar_nil_id hf hs ⟨4, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hB,
              eval_rvar_nil_id hf hs ⟨7, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hu]
      | ⟨1, _⟩ =>
          obtain ⟨tE, tn, tG, ta, tb, tA, rfl, hE, hn, hG, ha, hb, hA⟩ := reads_opEq hread
          simp only [instantiate, instantiateArgs, tEq]
          rw [eval_rvar_nil_id hf hs ⟨0, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hE,
              eval_rvar_nil_id hf hs ⟨1, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hn,
              eval_rvar_nil_id hf hs ⟨2, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hG,
              eval_rvar_nil_id hf hs ⟨5, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl ha,
              eval_rvar_nil_id hf hs ⟨6, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hb,
              eval_rvar_nil_id hf hs ⟨3, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hA])
    (prems := fun p => match p with | ⟨0, _⟩ => d0 | ⟨1, _⟩ => d1)

def fire_proofIrrel {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {n : GTerm Γ numSort} {G : GTerm Γ scopeSort}
    {p h k : GTerm Γ exprSort}
    (d0 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P (mkClaimJ (tEq n G p p (tUniv tBase))))
    (d1 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P (mkClaimJ (tEq n G h h p)))
    (d2 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P (mkClaimJ (tEq n G k k p))) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P (mkClaimJ (tEq n G h k p)) :=
  fireAxiomRaw (theoremSignature_axDecl proofIrrelAxIdx) (assignZero _ Γ rfl)
    (mkAssign := fun _ hf hs j =>
      match j with
      | ⟨0, hlt⟩ => regValAt hf hs ⟨0, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil tWorld
      | ⟨1, hlt⟩ => regValAt hf hs ⟨1, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil n
      | ⟨2, hlt⟩ => regValAt hf hs ⟨2, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil G
      | ⟨3, hlt⟩ => regValAt hf hs ⟨3, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil p
      | ⟨4, hlt⟩ => regValAt hf hs ⟨4, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil h
      | ⟨5, hlt⟩ => regValAt hf hs ⟨5, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil k
      | ⟨m + 6, hm⟩ => False.elim (by have := regEntries_length hf 6; omega))
    (hconcl := fun _ hf hs tC hread => by
      obtain ⟨tE, tn, tG, th, tk, tp, rfl, hE, hn, hG, hh, hk, hp⟩ := reads_opEq hread
      have hlen := regEntries_length hf 6
      simp only [instantiate, instantiateArgs, tEq]
      rw [eval_rvar_nil_id hf hs ⟨0, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hE,
          eval_rvar_nil_id hf hs ⟨1, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hn,
          eval_rvar_nil_id hf hs ⟨2, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hG,
          eval_rvar_nil_id hf hs ⟨4, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hh,
          eval_rvar_nil_id hf hs ⟨5, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hk,
          eval_rvar_nil_id hf hs ⟨3, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hp])
    (premTerms := fun q => match q with
      | ⟨0, _⟩ => tEq n G p p (tUniv tBase)
      | ⟨1, _⟩ => tEq n G h h p
      | ⟨2, _⟩ => tEq n G k k p)
    (hpremTerms := fun _ hf hs q tH hread => by
      have hlen := regEntries_length hf 6
      match q with
      | ⟨0, _⟩ =>
          obtain ⟨tE, tn, tG, tp1, tp2, tu, rfl, hE, hn, hG, hp1, hp2, hu⟩ := reads_opEq hread
          obtain ⟨tb, rfl, hb⟩ := reads_opUniv hu
          rw [reads_opBase hb]
          simp only [instantiate, instantiateArgs, tEq, tUniv, tBase]
          rw [eval_rvar_nil_id hf hs ⟨0, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hE,
              eval_rvar_nil_id hf hs ⟨1, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hn,
              eval_rvar_nil_id hf hs ⟨2, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hG,
              eval_rvar_nil_id hf hs ⟨3, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hp1,
              eval_rvar_nil_id hf hs ⟨3, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hp2]
      | ⟨1, _⟩ =>
          obtain ⟨tE, tn, tG, th1, th2, tp, rfl, hE, hn, hG, hh1, hh2, hp⟩ := reads_opEq hread
          simp only [instantiate, instantiateArgs, tEq]
          rw [eval_rvar_nil_id hf hs ⟨0, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hE,
              eval_rvar_nil_id hf hs ⟨1, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hn,
              eval_rvar_nil_id hf hs ⟨2, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hG,
              eval_rvar_nil_id hf hs ⟨4, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hh1,
              eval_rvar_nil_id hf hs ⟨4, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hh2,
              eval_rvar_nil_id hf hs ⟨3, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hp]
      | ⟨2, _⟩ =>
          obtain ⟨tE, tn, tG, tk1, tk2, tp, rfl, hE, hn, hG, hk1, hk2, hp⟩ := reads_opEq hread
          simp only [instantiate, instantiateArgs, tEq]
          rw [eval_rvar_nil_id hf hs ⟨0, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hE,
              eval_rvar_nil_id hf hs ⟨1, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hn,
              eval_rvar_nil_id hf hs ⟨2, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hG,
              eval_rvar_nil_id hf hs ⟨5, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hk1,
              eval_rvar_nil_id hf hs ⟨5, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hk2,
              eval_rvar_nil_id hf hs ⟨3, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hp])
    (prems := fun q => match q with | ⟨0, _⟩ => d0 | ⟨1, _⟩ => d1 | ⟨2, _⟩ => d2)

def fire_extra {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {n k : GTerm Γ numSort} {G : GTerm Γ scopeSort}
    {a b T l r A : GTerm Γ exprSort} {ls : GTerm Γ levelsSort}
    (d0 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P (mkClaimJ (tEquation k a b T)))
    (d1 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P (mkClaimJ (tSameLevels n k ls ls)))
    (d2 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P (mkClaimJ (tInstExpr ls a l)))
    (d3 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P (mkClaimJ (tInstExpr ls b r)))
    (d4 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P (mkClaimJ (tInstExpr ls T A))) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P (mkClaimJ (tEq n G l r A)) :=
  fireAxiomRaw (theoremSignature_axDecl extraAxIdx) (assignZero _ Γ rfl)
    (mkAssign := fun _ hf hs j =>
      match j with
      | ⟨0, hlt⟩ => regValAt hf hs ⟨0, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil tWorld
      | ⟨1, hlt⟩ => regValAt hf hs ⟨1, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil n
      | ⟨2, hlt⟩ => regValAt hf hs ⟨2, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil G
      | ⟨3, hlt⟩ => regValAt hf hs ⟨3, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil k
      | ⟨4, hlt⟩ => regValAt hf hs ⟨4, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil a
      | ⟨5, hlt⟩ => regValAt hf hs ⟨5, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil b
      | ⟨6, hlt⟩ => regValAt hf hs ⟨6, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil T
      | ⟨7, hlt⟩ => regValAt hf hs ⟨7, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil l
      | ⟨8, hlt⟩ => regValAt hf hs ⟨8, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil r
      | ⟨9, hlt⟩ => regValAt hf hs ⟨9, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil A
      | ⟨10, hlt⟩ => regValAt hf hs ⟨10, hlt⟩ rfl rfl (forbid_zero rfl ∅) (fun _ v => v) avoid_nil ls
      | ⟨m + 11, hm⟩ => False.elim (by have := regEntries_length hf 11; omega))
    (hconcl := fun _ hf hs tC hread => by
      obtain ⟨tE, tn, tG, tl, tr, tA, rfl, hE, hn, hG, hl, hr, hA⟩ := reads_opEq hread
      have hlen := regEntries_length hf 11
      simp only [instantiate, instantiateArgs, tEq]
      rw [eval_rvar_nil_id hf hs ⟨0, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hE,
          eval_rvar_nil_id hf hs ⟨1, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hn,
          eval_rvar_nil_id hf hs ⟨2, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hG,
          eval_rvar_nil_id hf hs ⟨7, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hl,
          eval_rvar_nil_id hf hs ⟨8, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hr,
          eval_rvar_nil_id hf hs ⟨9, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hA])
    (premTerms := fun q => match q with
      | ⟨0, _⟩ => tEquation k a b T
      | ⟨1, _⟩ => tSameLevels n k ls ls
      | ⟨2, _⟩ => tInstExpr ls a l
      | ⟨3, _⟩ => tInstExpr ls b r
      | ⟨4, _⟩ => tInstExpr ls T A)
    (hpremTerms := fun _ hf hs q tH hread => by
      have hlen := regEntries_length hf 11
      match q with
      | ⟨0, _⟩ =>
          obtain ⟨tE, tk, ta, tb, tT, rfl, hE, hk, ha, hb, hT⟩ := reads_opEquation hread
          simp only [instantiate, instantiateArgs, tEquation]
          rw [eval_rvar_nil_id hf hs ⟨0, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hE,
              eval_rvar_nil_id hf hs ⟨3, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hk,
              eval_rvar_nil_id hf hs ⟨4, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl ha,
              eval_rvar_nil_id hf hs ⟨5, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hb,
              eval_rvar_nil_id hf hs ⟨6, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hT]
      | ⟨1, _⟩ =>
          obtain ⟨tn, tk, tls1, tls2, rfl, hn, hk, hls1, hls2⟩ := reads_opSameLevels hread
          simp only [instantiate, instantiateArgs, tSameLevels]
          rw [eval_rvar_nil_id hf hs ⟨1, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hn,
              eval_rvar_nil_id hf hs ⟨3, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hk,
              eval_rvar_nil_id hf hs ⟨10, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hls1,
              eval_rvar_nil_id hf hs ⟨10, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hls2]
      | ⟨2, _⟩ =>
          obtain ⟨tls, ta, tl, rfl, hls, ha, hl⟩ := reads_opInstExpr hread
          simp only [instantiate, instantiateArgs, tInstExpr]
          rw [eval_rvar_nil_id hf hs ⟨10, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hls,
              eval_rvar_nil_id hf hs ⟨4, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl ha,
              eval_rvar_nil_id hf hs ⟨7, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hl]
      | ⟨3, _⟩ =>
          obtain ⟨tls, tb, tr, rfl, hls, hb, hr⟩ := reads_opInstExpr hread
          simp only [instantiate, instantiateArgs, tInstExpr]
          rw [eval_rvar_nil_id hf hs ⟨10, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hls,
              eval_rvar_nil_id hf hs ⟨5, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hb,
              eval_rvar_nil_id hf hs ⟨8, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hr]
      | ⟨4, _⟩ =>
          obtain ⟨tls, tT, tA, rfl, hls, hT, hA⟩ := reads_opInstExpr hread
          simp only [instantiate, instantiateArgs, tInstExpr]
          rw [eval_rvar_nil_id hf hs ⟨10, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hls,
              eval_rvar_nil_id hf hs ⟨6, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hT,
              eval_rvar_nil_id hf hs ⟨9, by omega⟩ rfl rfl (forbid_zero rfl ∅) rfl hA])
    (prems := fun q => match q with
      | ⟨0, _⟩ => d0 | ⟨1, _⟩ => d1 | ⟨2, _⟩ => d2 | ⟨3, _⟩ => d3 | ⟨4, _⟩ => d4)

/-! ### 1-bound-variable and 2-bound-variable `core.mm0` axiom wrappers -/

theorem bindOrWeaken_zero_succ {Γ : Ctx (mm0Sig leanAlphaTheory)} :
    (fun (s : (mm0Sig leanAlphaTheory).Srt) (w : Var Γ s) =>
      bindOrWeaken (Γ := ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ)) .zero s (.succ w)) =
    fun _ w => .succ (.succ w) := by
  funext s w; rfl

theorem bindOrWeaken_succ0_succ {Γ : Ctx (mm0Sig leanAlphaTheory)} :
    (fun (s : (mm0Sig leanAlphaTheory).Srt) (w : Var ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) s) =>
      bindOrWeaken (Γ := ((exprSort : (mm0Sig leanAlphaTheory).Srt) ::
        (exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ)) (.succ .zero) s (.succ w)) =
    liftRen (Srt := (mm0Sig leanAlphaTheory).Srt) (fun _ v => .succ (.succ v)) [exprSort] := by
  funext s w
  cases w with
  | zero => exact bindOrWeaken_self (.succ .zero)
  | succ w' => rfl

theorem rename_bindOrWeaken_zero {Γ : Ctx (mm0Sig leanAlphaTheory)} {s : S_world.Srt}
    (b : GTerm ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) s) :
    rename (S := S_world) (fun s' w => bindOrWeaken (Γ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory))) .zero s' w) b =
      rename (S := S_world) (liftRen (Srt := (mm0Sig leanAlphaTheory).Srt) (fun _ v => v.succ) [exprSort]) b :=
  congrArg (fun θ => rename (S := S_world) θ b) bindOrWeaken_zero_eq_liftRen

theorem rename_bindOrWeaken_zero_succ {Γ : Ctx (mm0Sig leanAlphaTheory)} {s : S_world.Srt}
    (b : GTerm Γ s) :
    rename (S := S_world) (fun s' w => bindOrWeaken (Γ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory))) .zero s' w.succ) b =
      rename (S := S_world) (liftRen (Srt := (mm0Sig leanAlphaTheory).Srt) (fun _ v => v.succ) [exprSort])
        (rename (S := S_world) (fun _ v => v.succ) b) :=
  (congrArg (fun θ => rename (S := S_world) θ b) bindOrWeaken_zero_succ).trans
    (OSLF.Binding.rename_comp (S := S_world) (fun _ v => v.succ)
      (liftRen (Srt := (mm0Sig leanAlphaTheory).Srt) (fun _ v => v.succ) [exprSort]) b).symm

theorem rename_bindOrWeaken_succ0_succ {Γ : Ctx (mm0Sig leanAlphaTheory)} {s : S_world.Srt}
    (A : GTerm ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) s) :
    rename (S := S_world) (fun s' w => bindOrWeaken (Γ := (exprSort :: exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory))) (.succ .zero) s' w.succ) A =
      rename (S := S_world) (liftRen (Srt := (mm0Sig leanAlphaTheory).Srt) (fun _ v => v.succ.succ) [exprSort]) A :=
  congrArg (fun θ => rename (S := S_world) θ A) bindOrWeaken_succ0_succ

theorem rename_bindOrWeaken2_succ_zero {Γ : Ctx (mm0Sig leanAlphaTheory)} {s : S_world.Srt}
    (t : GTerm ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: (exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) s) :
    rename (S := S_world) (fun s' w => bindOrWeaken2 (Γ := (exprSort :: exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory))) (.succ .zero) .zero s' w) t =
      rename (S := S_world) (liftRen (Srt := (mm0Sig leanAlphaTheory).Srt) (fun _ v => v.succ.succ) [exprSort, exprSort]) t :=
  congrArg (fun θ => rename (S := S_world) θ t) bindOrWeaken2_succ_zero

theorem rename_bindOrWeaken_zero_weakenAt {Γ : Ctx (mm0Sig leanAlphaTheory)} {s : S_world.Srt}
    (r : GTerm ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) s) :
    rename (S := S_world) (fun s' w => bindOrWeaken (Γ := (exprSort :: exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory))) .zero s' (weakenAt [exprSort] s' w)) r =
      rename (S := S_world) (liftRen (Srt := (mm0Sig leanAlphaTheory).Srt) (fun _ v => v.succ.succ) [exprSort]) r :=
  congrArg (fun θ => rename (S := S_world) θ r) (by funext s' w; cases w <;> rfl)

theorem weaken_weaken_eq {Γ : Ctx (mm0Sig leanAlphaTheory)} {s : S_world.Srt} (t : GTerm Γ s) :
    weaken (S := S_world) (t := exprSort) (weaken (S := S_world) (t := exprSort) t) =
      rename (S := S_world) (fun _ v => .succ (.succ v)) t :=
  OSLF.Binding.rename_comp (S := S_world) _ _ t

def fire_instVar {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} (ls : List VLevel) (v₀ : Var Γ exprSort) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := Γ) (tInstExpr (tLevels ls) (.var v₀) (.var v₀))) :=
  fireAxiomRaw (theoremSignature_axDecl instVarAxIdx) (assignOne _ Γ rfl rfl v₀)
    (mkAssign := fun _ hf hs k =>
      match k with
      | ⟨0, hlt⟩ => regValAt hf hs ⟨0, hlt⟩ rfl rfl (forbid_one_empty v₀) (fun (s' : (mm0Sig leanAlphaTheory).Srt) (v : Var [] s') => nomatch v) (avoid_closed _) (tLevels ls)
      | ⟨m + 1, hm⟩ => False.elim (by have := regEntries_length hf 1; omega))
    (hconcl := fun _ hf hs tC hread => by
      obtain ⟨tls, tx1, tx2, rfl, hls, hx1, hx2⟩ := reads_opInstExpr hread
      have hlen := regEntries_length hf 1
      simp only [instantiate, instantiateArgs, tInstExpr]
      rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_one_empty v₀) rfl hls,
          rename_tLevels,
          eval_ax_bvar_nil (u := 0) (v := v₀) rfl hf _ hx1,
          eval_ax_bvar_nil (u := 0) (v := v₀) rfl hf _ hx2])
    (premTerms := fun p => Fin.elim0 p)
    (hpremTerms := fun _ _ _ p => Fin.elim0 p)
    (prems := fun p => Fin.elim0 p)

def fire_instLam {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} (ls : List VLevel)
    {a b : GTerm Γ exprSort} {c d : GTerm ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) exprSort}
    (d0 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
        (tInstExpr (tLevels ls) (weaken (S := S_world) a) (weaken (S := S_world) b))))
    (d1 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
        (tInstExpr (tLevels ls) c d))) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := Γ) (tInstExpr (tLevels ls) (tLam a c) (tLam b d))) :=
  applyDummyExpr <|
    have hwk :
        tInstExpr (Γ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory))) (tLevels ls)
          (tLam (weaken (S := S_world) a) (rename (S := S_world) (liftRen (fun _ v => v.succ) [exprSort]) c))
          (tLam (weaken (S := S_world) b) (rename (S := S_world) (liftRen (fun _ v => v.succ) [exprSort]) d)) =
        weaken (S := S_world) (tInstExpr (tLevels ls) (tLam a c) (tLam b d)) := by
      simp only [weaken, rename_tInstExpr, rename_tLevels, rename_tLam]; rfl
    hwk ▸ fireAxiomRaw (theoremSignature_axDecl instLamAxIdx)
      (assignOne _ (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)) rfl rfl .zero)
      (mkAssign := fun _ hf hs k =>
        match k with
        | ⟨0, hlt⟩ => regValAt hf hs ⟨0, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun (s' : (mm0Sig leanAlphaTheory).Srt) (v : Var [] s') => nomatch v) (avoid_closed _) (tLevels ls)
        | ⟨1, hlt⟩ => regValAt hf hs ⟨1, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun _ v => v.succ) avoid_zero_succ a
        | ⟨2, hlt⟩ => regValAt hf hs ⟨2, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun _ v => v.succ) avoid_zero_succ b
        | ⟨3, hlt⟩ => regValAt hf hs ⟨3, hlt⟩ rfl rfl (forbid_one_zero .zero) (fun _ v => v) avoid_nil c
        | ⟨4, hlt⟩ => regValAt hf hs ⟨4, hlt⟩ rfl rfl (forbid_one_zero .zero) (fun _ v => v) avoid_nil d
        | ⟨m + 5, hm⟩ => False.elim (by have := regEntries_length hf 5; omega))
      (hconcl := fun _ hf hs tC hread => by
        obtain ⟨tls, t1, t2, rfl, hls, h1, h2⟩ := reads_opInstExpr hread
        obtain ⟨ta, tc, rfl, ha, hc⟩ := reads_opLam h1
        obtain ⟨tb, td, rfl, hb, hd⟩ := reads_opLam h2
        have hlen := regEntries_length hf 5
        simp only [instantiate, instantiateArgs, tInstExpr, tLam]
        rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hls, rename_tLevels,
            eval_rvar_nil_val hf hs ⟨1, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl ha,
            eval_rvar_bind1_val (u₀ := 0) (v₀ := .zero) rfl hf hs ⟨3, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hc,
            eval_rvar_nil_val hf hs ⟨2, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hb,
            eval_rvar_bind1_val (u₀ := 0) (v₀ := .zero) rfl hf hs ⟨4, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hd,
            bindOrWeaken_zero_eq_liftRen]; rfl)
      (premTerms := fun p => match p with
        | ⟨0, _⟩ => tInstExpr (tLevels ls) (weaken (S := S_world) a) (weaken (S := S_world) b)
        | ⟨1, _⟩ => tInstExpr (tLevels ls) c d)
      (hpremTerms := fun _ hf hs p tH hread => by
        have hlen := regEntries_length hf 5
        match p with
        | ⟨0, _⟩ =>
            obtain ⟨tls, ta, tb, rfl, hls, ha, hb⟩ := reads_opInstExpr hread
            simp only [instantiate, instantiateArgs, tInstExpr]
            rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hls, rename_tLevels,
                eval_rvar_nil_val hf hs ⟨1, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl ha,
                eval_rvar_nil_val hf hs ⟨2, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hb]; rfl
        | ⟨1, _⟩ =>
            obtain ⟨tls, tc, td, rfl, hls, hc, hd⟩ := reads_opInstExpr hread
            simp only [instantiate, instantiateArgs, tInstExpr]
            rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hls, rename_tLevels,
                eval_rvar_nil_id hf hs ⟨3, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hc,
                eval_rvar_nil_id hf hs ⟨4, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hd])
      (prems := fun p => match p with | ⟨0, _⟩ => d0 | ⟨1, _⟩ => d1)

def fire_instPi {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} (ls : List VLevel)
    {a b : GTerm Γ exprSort} {c d : GTerm ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) exprSort}
    (d0 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
        (tInstExpr (tLevels ls) (weaken (S := S_world) a) (weaken (S := S_world) b))))
    (d1 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
        (tInstExpr (tLevels ls) c d))) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := Γ) (tInstExpr (tLevels ls) (tPi a c) (tPi b d))) :=
  applyDummyExpr <|
    have hwk :
        tInstExpr (Γ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory))) (tLevels ls)
          (tPi (weaken (S := S_world) a) (rename (S := S_world) (liftRen (fun _ v => v.succ) [exprSort]) c))
          (tPi (weaken (S := S_world) b) (rename (S := S_world) (liftRen (fun _ v => v.succ) [exprSort]) d)) =
        weaken (S := S_world) (tInstExpr (tLevels ls) (tPi a c) (tPi b d)) := by
      simp only [weaken, rename_tInstExpr, rename_tLevels, rename_tPi]; rfl
    hwk ▸ fireAxiomRaw (theoremSignature_axDecl instPiAxIdx)
      (assignOne _ (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)) rfl rfl .zero)
      (mkAssign := fun _ hf hs k =>
        match k with
        | ⟨0, hlt⟩ => regValAt hf hs ⟨0, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun (s' : (mm0Sig leanAlphaTheory).Srt) (v : Var [] s') => nomatch v) (avoid_closed _) (tLevels ls)
        | ⟨1, hlt⟩ => regValAt hf hs ⟨1, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun _ v => v.succ) avoid_zero_succ a
        | ⟨2, hlt⟩ => regValAt hf hs ⟨2, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun _ v => v.succ) avoid_zero_succ b
        | ⟨3, hlt⟩ => regValAt hf hs ⟨3, hlt⟩ rfl rfl (forbid_one_zero .zero) (fun _ v => v) avoid_nil c
        | ⟨4, hlt⟩ => regValAt hf hs ⟨4, hlt⟩ rfl rfl (forbid_one_zero .zero) (fun _ v => v) avoid_nil d
        | ⟨m + 5, hm⟩ => False.elim (by have := regEntries_length hf 5; omega))
      (hconcl := fun _ hf hs tC hread => by
        obtain ⟨tls, t1, t2, rfl, hls, h1, h2⟩ := reads_opInstExpr hread
        obtain ⟨ta, tc, rfl, ha, hc⟩ := reads_opPi h1
        obtain ⟨tb, td, rfl, hb, hd⟩ := reads_opPi h2
        have hlen := regEntries_length hf 5
        simp only [instantiate, instantiateArgs, tInstExpr, tPi]
        rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hls, rename_tLevels,
            eval_rvar_nil_val hf hs ⟨1, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl ha,
            eval_rvar_bind1_val (u₀ := 0) (v₀ := .zero) rfl hf hs ⟨3, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hc,
            eval_rvar_nil_val hf hs ⟨2, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hb,
            eval_rvar_bind1_val (u₀ := 0) (v₀ := .zero) rfl hf hs ⟨4, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hd,
            bindOrWeaken_zero_eq_liftRen]; rfl)
      (premTerms := fun p => match p with
        | ⟨0, _⟩ => tInstExpr (tLevels ls) (weaken (S := S_world) a) (weaken (S := S_world) b)
        | ⟨1, _⟩ => tInstExpr (tLevels ls) c d)
      (hpremTerms := fun _ hf hs p tH hread => by
        have hlen := regEntries_length hf 5
        match p with
        | ⟨0, _⟩ =>
            obtain ⟨tls, ta, tb, rfl, hls, ha, hb⟩ := reads_opInstExpr hread
            simp only [instantiate, instantiateArgs, tInstExpr]
            rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hls, rename_tLevels,
                eval_rvar_nil_val hf hs ⟨1, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl ha,
                eval_rvar_nil_val hf hs ⟨2, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hb]; rfl
        | ⟨1, _⟩ =>
            obtain ⟨tls, tc, td, rfl, hls, hc, hd⟩ := reads_opInstExpr hread
            simp only [instantiate, instantiateArgs, tInstExpr]
            rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hls, rename_tLevels,
                eval_rvar_nil_id hf hs ⟨3, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hc,
                eval_rvar_nil_id hf hs ⟨4, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hd])
      (prems := fun p => match p with | ⟨0, _⟩ => d0 | ⟨1, _⟩ => d1)

def fire_substVar {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} (a : GTerm Γ exprSort) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := Γ) (tSubst a (.var .zero) a)) :=
  applyDummyExpr <|
    fireAxiomRaw (theoremSignature_axDecl substVarAxIdx)
      (assignOne _ (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)) rfl rfl .zero)
      (mkAssign := fun _ hf hs k =>
        match k with
        | ⟨0, hlt⟩ => regValAt hf hs ⟨0, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun _ v => v.succ) avoid_zero_succ a
        | ⟨m + 1, hm⟩ => False.elim (by have := regEntries_length hf 1; omega))
      (hconcl := fun _ hf hs tC hread => by
        obtain ⟨ta1, tx, ta2, rfl, ha1, hx, ha2⟩ := reads_opSubst hread
        have hlen := regEntries_length hf 1
        simp only [weaken, rename_tSubst]
        simp only [instantiate, instantiateArgs, tSubst]
        rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl ha1,
            eval_ax_bvar_bind1_self (u := 0) rfl hf _ hx,
            eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl ha2]; rfl)
      (premTerms := fun p => Fin.elim0 p)
      (hpremTerms := fun _ _ _ p => Fin.elim0 p)
      (prems := fun p => Fin.elim0 p)

def fire_substFresh {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} (a b : GTerm Γ exprSort) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := Γ) (tSubst a (weaken (S := S_world) b) b)) :=
  applyDummyExpr <|
    fireAxiomRaw (theoremSignature_axDecl substFreshAxIdx)
      (assignOne _ (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)) rfl rfl .zero)
      (mkAssign := fun _ hf hs k =>
        match k with
        | ⟨0, hlt⟩ => regValAt hf hs ⟨0, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun _ v => v.succ) avoid_zero_succ a
        | ⟨1, hlt⟩ => regValAt hf hs ⟨1, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun _ v => v.succ) avoid_zero_succ b
        | ⟨m + 2, hm⟩ => False.elim (by have := regEntries_length hf 2; omega))
      (hconcl := fun _ hf hs tC hread => by
        obtain ⟨ta, tb1, tb2, rfl, ha, hb1, hb2⟩ := reads_opSubst hread
        have hlen := regEntries_length hf 2
        simp only [weaken, rename_tSubst]
        simp only [instantiate, instantiateArgs, tSubst]
        rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl ha,
            eval_rvar_bind1_val (u₀ := 0) (v₀ := .zero) rfl hf hs ⟨1, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hb1,
            eval_rvar_nil_val hf hs ⟨1, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hb2,
            rename_bindOrWeaken_zero_succ b]; rfl)
      (premTerms := fun p => Fin.elim0 p)
      (hpremTerms := fun _ _ _ p => Fin.elim0 p)
      (prems := fun p => Fin.elim0 p)

def fire_substApp {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {a g u : GTerm Γ exprSort}
    {f t : GTerm ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) exprSort}
    (d0 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
        (tSubst (weaken (S := S_world) a)
          (rename (S := S_world) (liftRen (fun _ v => v.succ) [exprSort]) f) (weaken (S := S_world) g))))
    (d1 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
        (tSubst (weaken (S := S_world) a)
          (rename (S := S_world) (liftRen (fun _ v => v.succ) [exprSort]) t) (weaken (S := S_world) u)))) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := Γ) (tSubst a (tApp f t) (tApp g u))) :=
  applyDummyExpr <|
    fireAxiomRaw (theoremSignature_axDecl substAppAxIdx)
      (assignOne _ (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)) rfl rfl .zero)
      (mkAssign := fun _ hf hs k =>
        match k with
        | ⟨0, hlt⟩ => regValAt hf hs ⟨0, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun _ v => v.succ) avoid_zero_succ a
        | ⟨1, hlt⟩ => regValAt hf hs ⟨1, hlt⟩ rfl rfl (forbid_one_zero .zero) (fun _ v => v) avoid_nil f
        | ⟨2, hlt⟩ => regValAt hf hs ⟨2, hlt⟩ rfl rfl (forbid_one_zero .zero) (fun _ v => v) avoid_nil t
        | ⟨3, hlt⟩ => regValAt hf hs ⟨3, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun _ v => v.succ) avoid_zero_succ g
        | ⟨4, hlt⟩ => regValAt hf hs ⟨4, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun _ v => v.succ) avoid_zero_succ u
        | ⟨m + 5, hm⟩ => False.elim (by have := regEntries_length hf 5; omega))
      (hconcl := fun _ hf hs tC hread => by
        obtain ⟨ta, t1, t2, rfl, ha, h1, h2⟩ := reads_opSubst hread
        obtain ⟨tf, tt, rfl, hf', ht'⟩ := reads_opApp h1
        obtain ⟨tg, tu, rfl, hg', hu'⟩ := reads_opApp h2
        have hlen := regEntries_length hf 5
        simp only [weaken, rename_tSubst, rename_tApp]
        simp only [instantiate, instantiateArgs, tSubst, tApp]
        rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl ha,
            eval_rvar_bind1_val (u₀ := 0) (v₀ := .zero) rfl hf hs ⟨1, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hf',
            eval_rvar_bind1_val (u₀ := 0) (v₀ := .zero) rfl hf hs ⟨2, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl ht',
            eval_rvar_nil_val hf hs ⟨3, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hg',
            eval_rvar_nil_val hf hs ⟨4, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hu',
            rename_bindOrWeaken_zero f, rename_bindOrWeaken_zero t])
      (premTerms := fun p => match p with
        | ⟨0, _⟩ => tSubst (weaken (S := S_world) a)
            (rename (S := S_world) (liftRen (fun _ v => v.succ) [exprSort]) f) (weaken (S := S_world) g)
        | ⟨1, _⟩ => tSubst (weaken (S := S_world) a)
            (rename (S := S_world) (liftRen (fun _ v => v.succ) [exprSort]) t) (weaken (S := S_world) u))
      (hpremTerms := fun _ hf hs p tH hread => by
        have hlen := regEntries_length hf 5
        match p with
        | ⟨0, _⟩ =>
            obtain ⟨ta, tf, tg, rfl, ha, hf', hg'⟩ := reads_opSubst hread
            simp only [weaken, instantiate, instantiateArgs, tSubst]
            rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl ha,
                eval_rvar_bind1_val (u₀ := 0) (v₀ := .zero) rfl hf hs ⟨1, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hf',
                eval_rvar_nil_val hf hs ⟨3, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hg',
                rename_bindOrWeaken_zero f]; rfl
        | ⟨1, _⟩ =>
            obtain ⟨ta, tt, tu, rfl, ha, ht', hu'⟩ := reads_opSubst hread
            simp only [weaken, instantiate, instantiateArgs, tSubst]
            rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl ha,
                eval_rvar_bind1_val (u₀ := 0) (v₀ := .zero) rfl hf hs ⟨2, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl ht',
                eval_rvar_nil_val hf hs ⟨4, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hu',
                rename_bindOrWeaken_zero t]; rfl)
      (prems := fun p => match p with | ⟨0, _⟩ => d0 | ⟨1, _⟩ => d1)

def fire_here {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    {Γ Δ : Ctx (mm0Sig leanAlphaTheory)} (v₀ : Var Γ exprSort)
    (ρ : Ren (mm0Sig leanAlphaTheory) Δ Γ)
    (hAvoid : ∀ s (v : Var Δ s), sameVar (S := mm0Sig leanAlphaTheory) v₀ (ρ s v) = false)
    (G : GTerm Δ scopeSort) (A : GTerm Δ exprSort) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := Γ) (tLookup (tPush (rename (S := S_world) ρ G) (.var v₀) (rename (S := S_world) ρ A))
        (.var v₀) (rename (S := S_world) ρ A))) :=
  have hAv : ∀ s (v : Var Δ s), ∀ f ∈ ([⟨exprSort, v₀⟩] : List (Σ s' : MM0Sort leanAlphaTheory, Var Γ s')),
      sameVar (S := mm0Sig leanAlphaTheory) f.2 (ρ s v) = false := by
    intro s v f hf; simp only [List.mem_singleton] at hf; subst hf; exact hAvoid s v
  fireAxiomRaw (theoremSignature_axDecl hereAxIdx) (assignOne _ Γ rfl rfl v₀)
    (mkAssign := fun _ hf hs k =>
      match k with
      | ⟨0, hlt⟩ => regValAt hf hs ⟨0, hlt⟩ rfl rfl (forbid_one_empty v₀) ρ hAv G
      | ⟨1, hlt⟩ => regValAt hf hs ⟨1, hlt⟩ rfl rfl (forbid_one_empty v₀) ρ hAv A
      | ⟨m + 2, hm⟩ => False.elim (by have := regEntries_length hf 2; omega))
    (hconcl := fun _ hf hs tC hread => by
      obtain ⟨tP, tx2, tA2, rfl, hP, hx2, hA2⟩ := reads_opLookup hread
      obtain ⟨tG, tx1, tA1, rfl, hG, hx1, hA1⟩ := reads_opPush hP
      have hlen := regEntries_length hf 2
      simp only [instantiate, instantiateArgs, tLookup, tPush]
      rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_one_empty v₀) rfl hG,
          eval_ax_bvar_nil (u := 0) (v := v₀) rfl hf _ hx1,
          eval_rvar_nil_val hf hs ⟨1, by omega⟩ rfl rfl (forbid_one_empty v₀) rfl hA1,
          eval_ax_bvar_nil (u := 0) (v := v₀) rfl hf _ hx2,
          eval_rvar_nil_val hf hs ⟨1, by omega⟩ rfl rfl (forbid_one_empty v₀) rfl hA2])
    (premTerms := fun p => Fin.elim0 p)
    (hpremTerms := fun _ _ _ p => Fin.elim0 p)
    (prems := fun p => Fin.elim0 p)

def fire_var {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} (U : Nat) (v₀ : Var Γ exprSort)
    {G : GTerm Γ scopeSort} {A : GTerm Γ exprSort}
    (d0 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P (mkClaimJ (tLookup G (.var v₀) A))) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (tEq (tNum U) G (.var v₀) (.var v₀) A)) :=
  fireAxiomRaw (theoremSignature_axDecl varAxIdx) (assignOne _ Γ rfl rfl v₀)
    (mkAssign := fun _ hf hs k =>
      match k with
      | ⟨0, hlt⟩ => regValAt hf hs ⟨0, hlt⟩ rfl rfl (forbid_one_empty v₀) (fun (s' : (mm0Sig leanAlphaTheory).Srt) (v : Var [] s') => nomatch v) (avoid_closed _) tWorld
      | ⟨1, hlt⟩ => regValAt hf hs ⟨1, hlt⟩ rfl rfl (forbid_one_empty v₀) (fun (s' : (mm0Sig leanAlphaTheory).Srt) (v : Var [] s') => nomatch v) (avoid_closed _) (tNum U)
      | ⟨2, hlt⟩ => regValAt hf hs ⟨2, hlt⟩ rfl rfl (forbid_one_zero v₀) (fun _ v => v) avoid_nil G
      | ⟨3, hlt⟩ => regValAt hf hs ⟨3, hlt⟩ rfl rfl (forbid_one_zero v₀) (fun _ v => v) avoid_nil A
      | ⟨m + 4, hm⟩ => False.elim (by have := regEntries_length hf 4; omega))
    (hconcl := fun _ hf hs tC hread => by
      obtain ⟨tE, tn, tG, tx1, tx2, tA, rfl, hE, hn, hG, hx1, hx2, hA⟩ := reads_opEq hread
      have hlen := regEntries_length hf 4
      simp only [instantiate, instantiateArgs, tEq]
      rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_one_empty v₀) rfl hE, rename_tWorld,
          eval_rvar_nil_val hf hs ⟨1, by omega⟩ rfl rfl (forbid_one_empty v₀) rfl hn, rename_tNum,
          eval_rvar_nil_id hf hs ⟨2, by omega⟩ rfl rfl (forbid_one_zero v₀) rfl hG,
          eval_ax_bvar_nil (u := 0) (v := v₀) rfl hf _ hx1,
          eval_ax_bvar_nil (u := 0) (v := v₀) rfl hf _ hx2,
          eval_rvar_nil_id hf hs ⟨3, by omega⟩ rfl rfl (forbid_one_zero v₀) rfl hA])
    (premTerms := fun _ => tLookup G (.var v₀) A)
    (hpremTerms := fun _ hf hs p tH hread => by
      have hp : p = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp p.isLt); subst hp
      obtain ⟨tG, tx, tA, rfl, hG, hx, hA⟩ := reads_opLookup hread
      have hlen := regEntries_length hf 4
      simp only [instantiate, instantiateArgs, tLookup]
      rw [eval_rvar_nil_id hf hs ⟨2, by omega⟩ rfl rfl (forbid_one_zero v₀) rfl hG,
          eval_ax_bvar_nil (u := 0) (v := v₀) rfl hf _ hx,
          eval_rvar_nil_id hf hs ⟨3, by omega⟩ rfl rfl (forbid_one_zero v₀) rfl hA])
    (prems := fun _ => d0)

def fire_appEq {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} (U : Nat) {G : GTerm Γ scopeSort}
    {f g a b A R : GTerm Γ exprSort} {B : GTerm ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) exprSort}
    (d0 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
        (tEq (tNum U) (weaken (S := S_world) G) (weaken (S := S_world) f) (weaken (S := S_world) g)
          (weaken (S := S_world) (tPi A B)))))
    (d1 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
        (tEq (tNum U) (weaken (S := S_world) G) (weaken (S := S_world) a) (weaken (S := S_world) b)
          (weaken (S := S_world) A))))
    (d2 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
        (tSubst (weaken (S := S_world) a)
          (rename (S := S_world) (liftRen (fun _ v => v.succ) [exprSort]) B) (weaken (S := S_world) R)))) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := Γ) (tEq (tNum U) G (tApp f a) (tApp g b) R)) :=
  applyDummyExpr <|
    fireAxiomRaw (theoremSignature_axDecl appEqAxIdx)
      (assignOne _ (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)) rfl rfl .zero)
      (mkAssign := fun _ hf hs k =>
        match k with
        | ⟨0, hlt⟩ => regValAt hf hs ⟨0, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun (s' : (mm0Sig leanAlphaTheory).Srt) (v : Var [] s') => nomatch v) (avoid_closed _) tWorld
        | ⟨1, hlt⟩ => regValAt hf hs ⟨1, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun (s' : (mm0Sig leanAlphaTheory).Srt) (v : Var [] s') => nomatch v) (avoid_closed _) (tNum U)
        | ⟨2, hlt⟩ => regValAt hf hs ⟨2, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun _ v => v.succ) avoid_zero_succ G
        | ⟨3, hlt⟩ => regValAt hf hs ⟨3, hlt⟩ rfl rfl (forbid_one_zero .zero) (fun _ v => v) avoid_nil (weaken (S := S_world) f)
        | ⟨4, hlt⟩ => regValAt hf hs ⟨4, hlt⟩ rfl rfl (forbid_one_zero .zero) (fun _ v => v) avoid_nil (weaken (S := S_world) g)
        | ⟨5, hlt⟩ => regValAt hf hs ⟨5, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun _ v => v.succ) avoid_zero_succ a
        | ⟨6, hlt⟩ => regValAt hf hs ⟨6, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun _ v => v.succ) avoid_zero_succ b
        | ⟨7, hlt⟩ => regValAt hf hs ⟨7, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun _ v => v.succ) avoid_zero_succ A
        | ⟨8, hlt⟩ => regValAt hf hs ⟨8, hlt⟩ rfl rfl (forbid_one_zero .zero) (fun _ v => v) avoid_nil B
        | ⟨9, hlt⟩ => regValAt hf hs ⟨9, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun _ v => v.succ) avoid_zero_succ R
        | ⟨m + 10, hm⟩ => False.elim (by have := regEntries_length hf 10; omega))
      (hconcl := fun _ hf hs tC hread => by
        obtain ⟨tE, tn, tG, t1, t2, tR, rfl, hE, hn, hG, h1, h2, hR⟩ := reads_opEq hread
        obtain ⟨tf, ta, rfl, hf', ha'⟩ := reads_opApp h1
        obtain ⟨tg, tb, rfl, hg', hb'⟩ := reads_opApp h2
        have hlen := regEntries_length hf 10
        simp only [weaken, rename_tEq, rename_tNum, rename_tApp]
        simp only [instantiate, instantiateArgs, tEq, tApp]
        rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hE, rename_tWorld,
            eval_rvar_nil_val hf hs ⟨1, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hn, rename_tNum,
            eval_rvar_nil_val hf hs ⟨2, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hG,
            eval_rvar_nil_id hf hs ⟨3, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hf',
            eval_rvar_nil_val hf hs ⟨5, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl ha',
            eval_rvar_nil_id hf hs ⟨4, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hg',
            eval_rvar_nil_val hf hs ⟨6, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hb',
            eval_rvar_nil_val hf hs ⟨9, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hR])
      (premTerms := fun p => match p with
        | ⟨0, _⟩ => tEq (tNum U) (weaken (S := S_world) G) (weaken (S := S_world) f)
            (weaken (S := S_world) g) (weaken (S := S_world) (tPi A B))
        | ⟨1, _⟩ => tEq (tNum U) (weaken (S := S_world) G) (weaken (S := S_world) a)
            (weaken (S := S_world) b) (weaken (S := S_world) A)
        | ⟨2, _⟩ => tSubst (weaken (S := S_world) a)
            (rename (S := S_world) (liftRen (fun _ v => v.succ) [exprSort]) B) (weaken (S := S_world) R))
      (hpremTerms := fun _ hf hs p tH hread => by
        have hlen := regEntries_length hf 10
        match p with
        | ⟨0, _⟩ =>
            obtain ⟨tE, tn, tG, tf, tg, tp, rfl, hE, hn, hG, hf', hg', hp⟩ := reads_opEq hread
            obtain ⟨tA, tB, rfl, hA, hB⟩ := reads_opPi hp
            simp only [weaken, rename_tPi]
            simp only [instantiate, instantiateArgs, tEq, tPi]
            rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hE, rename_tWorld,
                eval_rvar_nil_val hf hs ⟨1, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hn, rename_tNum,
                eval_rvar_nil_val hf hs ⟨2, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hG,
                eval_rvar_nil_id hf hs ⟨3, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hf',
                eval_rvar_nil_id hf hs ⟨4, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hg',
                eval_rvar_nil_val hf hs ⟨7, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hA,
                eval_rvar_bind1_val (u₀ := 0) (v₀ := .zero) rfl hf hs ⟨8, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hB,
                rename_bindOrWeaken_zero B]
        | ⟨1, _⟩ =>
            obtain ⟨tE, tn, tG, ta, tb, tA, rfl, hE, hn, hG, ha, hb, hA⟩ := reads_opEq hread
            simp only [weaken, instantiate, instantiateArgs, tEq]
            rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hE, rename_tWorld,
                eval_rvar_nil_val hf hs ⟨1, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hn, rename_tNum,
                eval_rvar_nil_val hf hs ⟨2, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hG,
                eval_rvar_nil_val hf hs ⟨5, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl ha,
                eval_rvar_nil_val hf hs ⟨6, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hb,
                eval_rvar_nil_val hf hs ⟨7, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hA]
        | ⟨2, _⟩ =>
            obtain ⟨ta, tB, tR, rfl, ha, hB, hR⟩ := reads_opSubst hread
            simp only [weaken, instantiate, instantiateArgs, tSubst]
            rw [eval_rvar_nil_val hf hs ⟨5, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl ha,
                eval_rvar_bind1_val (u₀ := 0) (v₀ := .zero) rfl hf hs ⟨8, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hB,
                eval_rvar_nil_val hf hs ⟨9, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hR,
                rename_bindOrWeaken_zero B]; rfl)
      (prems := fun p => match p with | ⟨0, _⟩ => d0 | ⟨1, _⟩ => d1 | ⟨2, _⟩ => d2)

def fire_lamEq {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} (U : Nat) (u : VLevel)
    {G : GTerm Γ scopeSort} {A C : GTerm Γ exprSort}
    {b d B : GTerm ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) exprSort}
    (d0 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
        (tEq (tNum U) (weaken (S := S_world) G) (weaken (S := S_world) A) (weaken (S := S_world) C)
          (tUniv (tLevel u)))))
    (d1 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
        (tEq (tNum U) (tPush (weaken (S := S_world) G) (.var .zero) (weaken (S := S_world) A)) b d B))) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := Γ) (tEq (tNum U) G (tLam A b) (tLam C d) (tPi A B))) :=
  applyDummyExpr <|
    fireAxiomRaw (theoremSignature_axDecl lamEqAxIdx)
      (assignOne _ (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)) rfl rfl .zero)
      (mkAssign := fun _ hf hs k =>
        match k with
        | ⟨0, hlt⟩ => regValAt hf hs ⟨0, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun (s' : (mm0Sig leanAlphaTheory).Srt) (v : Var [] s') => nomatch v) (avoid_closed _) tWorld
        | ⟨1, hlt⟩ => regValAt hf hs ⟨1, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun (s' : (mm0Sig leanAlphaTheory).Srt) (v : Var [] s') => nomatch v) (avoid_closed _) (tNum U)
        | ⟨2, hlt⟩ => regValAt hf hs ⟨2, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun _ v => v.succ) avoid_zero_succ G
        | ⟨3, hlt⟩ => regValAt hf hs ⟨3, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun _ v => v.succ) avoid_zero_succ A
        | ⟨4, hlt⟩ => regValAt hf hs ⟨4, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun _ v => v.succ) avoid_zero_succ C
        | ⟨5, hlt⟩ => regValAt hf hs ⟨5, hlt⟩ rfl rfl (forbid_one_zero .zero) (fun _ v => v) avoid_nil b
        | ⟨6, hlt⟩ => regValAt hf hs ⟨6, hlt⟩ rfl rfl (forbid_one_zero .zero) (fun _ v => v) avoid_nil d
        | ⟨7, hlt⟩ => regValAt hf hs ⟨7, hlt⟩ rfl rfl (forbid_one_zero .zero) (fun _ v => v) avoid_nil B
        | ⟨8, hlt⟩ => regValAt hf hs ⟨8, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun (s' : (mm0Sig leanAlphaTheory).Srt) (v : Var [] s') => nomatch v) (avoid_closed _) (tLevel u)
        | ⟨m + 9, hm⟩ => False.elim (by have := regEntries_length hf 9; omega))
      (hconcl := fun _ hf hs tC hread => by
        obtain ⟨tE, tn, tG, t1, t2, t3, rfl, hE, hn, hG, h1, h2, h3⟩ := reads_opEq hread
        obtain ⟨tA1, tb, rfl, hA1, hb⟩ := reads_opLam h1
        obtain ⟨tC1, td, rfl, hC1, hd⟩ := reads_opLam h2
        obtain ⟨tA2, tB, rfl, hA2, hB⟩ := reads_opPi h3
        have hlen := regEntries_length hf 9
        simp only [weaken, rename_tEq, rename_tNum, rename_tLam, rename_tPi]
        simp only [instantiate, instantiateArgs, tEq, tLam, tPi]
        rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hE, rename_tWorld,
            eval_rvar_nil_val hf hs ⟨1, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hn, rename_tNum,
            eval_rvar_nil_val hf hs ⟨2, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hG,
            eval_rvar_nil_val hf hs ⟨3, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hA1,
            eval_rvar_bind1_val (u₀ := 0) (v₀ := .zero) rfl hf hs ⟨5, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hb,
            eval_rvar_nil_val hf hs ⟨4, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hC1,
            eval_rvar_bind1_val (u₀ := 0) (v₀ := .zero) rfl hf hs ⟨6, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hd,
            eval_rvar_nil_val hf hs ⟨3, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hA2,
            eval_rvar_bind1_val (u₀ := 0) (v₀ := .zero) rfl hf hs ⟨7, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hB,
            rename_bindOrWeaken_zero b, rename_bindOrWeaken_zero d, rename_bindOrWeaken_zero B])
      (premTerms := fun p => match p with
        | ⟨0, _⟩ => tEq (tNum U) (weaken (S := S_world) G) (weaken (S := S_world) A)
            (weaken (S := S_world) C) (tUniv (tLevel u))
        | ⟨1, _⟩ => tEq (tNum U) (tPush (weaken (S := S_world) G) (.var .zero) (weaken (S := S_world) A)) b d B)
      (hpremTerms := fun _ hf hs p tH hread => by
        have hlen := regEntries_length hf 9
        match p with
        | ⟨0, _⟩ =>
            obtain ⟨tE, tn, tG, tA, tC', tu', rfl, hE, hn, hG, hA, hC', hu'⟩ := reads_opEq hread
            obtain ⟨tu, rfl, hu⟩ := reads_opUniv hu'
            simp only [weaken, instantiate, instantiateArgs, tEq, tUniv]
            rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hE, rename_tWorld,
                eval_rvar_nil_val hf hs ⟨1, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hn, rename_tNum,
                eval_rvar_nil_val hf hs ⟨2, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hG,
                eval_rvar_nil_val hf hs ⟨3, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hA,
                eval_rvar_nil_val hf hs ⟨4, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hC',
                eval_rvar_nil_val hf hs ⟨8, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hu, rename_tLevel]
        | ⟨1, _⟩ =>
            obtain ⟨tE, tn, tP, tb, td, tB, rfl, hE, hn, hP, hb, hd, hB⟩ := reads_opEq hread
            obtain ⟨tG, tx, tA, rfl, hG, hx, hA⟩ := reads_opPush hP
            simp only [weaken, instantiate, instantiateArgs, tEq, tPush]
            rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hE, rename_tWorld,
                eval_rvar_nil_val hf hs ⟨1, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hn, rename_tNum,
                eval_rvar_nil_val hf hs ⟨2, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hG,
                eval_ax_bvar_nil (u := 0) (v := .zero) rfl hf _ hx,
                eval_rvar_nil_val hf hs ⟨3, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hA,
                eval_rvar_nil_id hf hs ⟨5, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hb,
                eval_rvar_nil_id hf hs ⟨6, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hd,
                eval_rvar_nil_id hf hs ⟨7, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hB])
      (prems := fun p => match p with | ⟨0, _⟩ => d0 | ⟨1, _⟩ => d1)

def fire_piEq {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} (U : Nat) (u v : VLevel)
    {G : GTerm Γ scopeSort} {A C : GTerm Γ exprSort}
    {b d : GTerm ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) exprSort}
    (d0 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
        (tEq (tNum U) (weaken (S := S_world) G) (weaken (S := S_world) A) (weaken (S := S_world) C)
          (tUniv (tLevel u)))))
    (d1 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
        (tEq (tNum U) (tPush (weaken (S := S_world) G) (.var .zero) (weaken (S := S_world) A))
          b d (tUniv (tLevel v))))) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := Γ) (tEq (tNum U) G (tPi A b) (tPi C d) (tUniv (tImax (tLevel u) (tLevel v))))) :=
  applyDummyExpr <|
    fireAxiomRaw (theoremSignature_axDecl piEqAxIdx)
      (assignOne _ (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)) rfl rfl .zero)
      (mkAssign := fun _ hf hs k =>
        match k with
        | ⟨0, hlt⟩ => regValAt hf hs ⟨0, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun (s' : (mm0Sig leanAlphaTheory).Srt) (v : Var [] s') => nomatch v) (avoid_closed _) tWorld
        | ⟨1, hlt⟩ => regValAt hf hs ⟨1, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun (s' : (mm0Sig leanAlphaTheory).Srt) (v : Var [] s') => nomatch v) (avoid_closed _) (tNum U)
        | ⟨2, hlt⟩ => regValAt hf hs ⟨2, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun _ v => v.succ) avoid_zero_succ G
        | ⟨3, hlt⟩ => regValAt hf hs ⟨3, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun _ v => v.succ) avoid_zero_succ A
        | ⟨4, hlt⟩ => regValAt hf hs ⟨4, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun _ v => v.succ) avoid_zero_succ C
        | ⟨5, hlt⟩ => regValAt hf hs ⟨5, hlt⟩ rfl rfl (forbid_one_zero .zero) (fun _ v => v) avoid_nil b
        | ⟨6, hlt⟩ => regValAt hf hs ⟨6, hlt⟩ rfl rfl (forbid_one_zero .zero) (fun _ v => v) avoid_nil d
        | ⟨7, hlt⟩ => regValAt hf hs ⟨7, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun (s' : (mm0Sig leanAlphaTheory).Srt) (v : Var [] s') => nomatch v) (avoid_closed _) (tLevel u)
        | ⟨8, hlt⟩ => regValAt hf hs ⟨8, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun (s' : (mm0Sig leanAlphaTheory).Srt) (v : Var [] s') => nomatch v) (avoid_closed _) (tLevel v)
        | ⟨m + 9, hm⟩ => False.elim (by have := regEntries_length hf 9; omega))
      (hconcl := fun _ hf hs tC hread => by
        obtain ⟨tE, tn, tG, t1, t2, t3, rfl, hE, hn, hG, h1, h2, h3⟩ := reads_opEq hread
        obtain ⟨tA1, tb, rfl, hA1, hb⟩ := reads_opPi h1
        obtain ⟨tC1, td, rfl, hC1, hd⟩ := reads_opPi h2
        obtain ⟨tim, rfl, him⟩ := reads_opUniv h3
        obtain ⟨tu, tv, rfl, hu, hv⟩ := reads_opImax him
        have hlen := regEntries_length hf 9
        simp only [weaken, rename_tEq, rename_tNum, rename_tPi, rename_tUniv]
        simp only [tImax, rename, renameArgs, liftRen, rename_tLevel, instantiate, instantiateArgs, tEq, tPi, tUniv]
        rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hE, rename_tWorld,
            eval_rvar_nil_val hf hs ⟨1, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hn, rename_tNum,
            eval_rvar_nil_val hf hs ⟨2, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hG,
            eval_rvar_nil_val hf hs ⟨3, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hA1,
            eval_rvar_bind1_val (u₀ := 0) (v₀ := .zero) rfl hf hs ⟨5, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hb,
            eval_rvar_nil_val hf hs ⟨4, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hC1,
            eval_rvar_bind1_val (u₀ := 0) (v₀ := .zero) rfl hf hs ⟨6, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hd,
            eval_rvar_nil_val hf hs ⟨7, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hu, rename_tLevel,
            eval_rvar_nil_val hf hs ⟨8, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hv, rename_tLevel,
            rename_bindOrWeaken_zero b, rename_bindOrWeaken_zero d])
      (premTerms := fun p => match p with
        | ⟨0, _⟩ => tEq (tNum U) (weaken (S := S_world) G) (weaken (S := S_world) A)
            (weaken (S := S_world) C) (tUniv (tLevel u))
        | ⟨1, _⟩ => tEq (tNum U) (tPush (weaken (S := S_world) G) (.var .zero) (weaken (S := S_world) A))
            b d (tUniv (tLevel v)))
      (hpremTerms := fun _ hf hs p tH hread => by
        have hlen := regEntries_length hf 9
        match p with
        | ⟨0, _⟩ =>
            obtain ⟨tE, tn, tG, tA, tC', tu', rfl, hE, hn, hG, hA, hC', hu'⟩ := reads_opEq hread
            obtain ⟨tu, rfl, hu⟩ := reads_opUniv hu'
            simp only [weaken, instantiate, instantiateArgs, tEq, tUniv]
            rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hE, rename_tWorld,
                eval_rvar_nil_val hf hs ⟨1, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hn, rename_tNum,
                eval_rvar_nil_val hf hs ⟨2, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hG,
                eval_rvar_nil_val hf hs ⟨3, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hA,
                eval_rvar_nil_val hf hs ⟨4, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hC',
                eval_rvar_nil_val hf hs ⟨7, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hu, rename_tLevel]
        | ⟨1, _⟩ =>
            obtain ⟨tE, tn, tP, tb, td, tv', rfl, hE, hn, hP, hb, hd, hv'⟩ := reads_opEq hread
            obtain ⟨tG, tx, tA, rfl, hG, hx, hA⟩ := reads_opPush hP
            obtain ⟨tv, rfl, hv⟩ := reads_opUniv hv'
            simp only [weaken, instantiate, instantiateArgs, tEq, tPush, tUniv]
            rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hE, rename_tWorld,
                eval_rvar_nil_val hf hs ⟨1, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hn, rename_tNum,
                eval_rvar_nil_val hf hs ⟨2, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hG,
                eval_ax_bvar_nil (u := 0) (v := .zero) rfl hf _ hx,
                eval_rvar_nil_val hf hs ⟨3, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hA,
                eval_rvar_nil_id hf hs ⟨5, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hb,
                eval_rvar_nil_id hf hs ⟨6, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hd,
                eval_rvar_nil_val hf hs ⟨8, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hv, rename_tLevel])
      (prems := fun p => match p with | ⟨0, _⟩ => d0 | ⟨1, _⟩ => d1)

def fire_beta {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} (U : Nat) {G : GTerm Γ scopeSort}
    {A a r T : GTerm Γ exprSort}
    {b B : GTerm ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) exprSort}
    (d0 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
        (tEq (tNum U) (tPush (weaken (S := S_world) G) (.var .zero) (weaken (S := S_world) A)) b b B)))
    (d1 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
        (tEq (tNum U) (weaken (S := S_world) G) (weaken (S := S_world) a) (weaken (S := S_world) a)
          (weaken (S := S_world) A))))
    (d2 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
        (tSubst (weaken (S := S_world) a)
          (rename (S := S_world) (liftRen (fun _ v => v.succ) [exprSort]) b) (weaken (S := S_world) r))))
    (d3 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
        (tSubst (weaken (S := S_world) a)
          (rename (S := S_world) (liftRen (fun _ v => v.succ) [exprSort]) B) (weaken (S := S_world) T)))) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := Γ) (tEq (tNum U) G (tApp (tLam A b) a) r T)) :=
  applyDummyExpr <|
    fireAxiomRaw (theoremSignature_axDecl betaAxIdx)
      (assignOne _ (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)) rfl rfl .zero)
      (mkAssign := fun _ hf hs k =>
        match k with
        | ⟨0, hlt⟩ => regValAt hf hs ⟨0, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun (s' : (mm0Sig leanAlphaTheory).Srt) (v : Var [] s') => nomatch v) (avoid_closed _) tWorld
        | ⟨1, hlt⟩ => regValAt hf hs ⟨1, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun (s' : (mm0Sig leanAlphaTheory).Srt) (v : Var [] s') => nomatch v) (avoid_closed _) (tNum U)
        | ⟨2, hlt⟩ => regValAt hf hs ⟨2, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun _ v => v.succ) avoid_zero_succ G
        | ⟨3, hlt⟩ => regValAt hf hs ⟨3, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun _ v => v.succ) avoid_zero_succ A
        | ⟨4, hlt⟩ => regValAt hf hs ⟨4, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun _ v => v.succ) avoid_zero_succ a
        | ⟨5, hlt⟩ => regValAt hf hs ⟨5, hlt⟩ rfl rfl (forbid_one_zero .zero) (fun _ v => v) avoid_nil b
        | ⟨6, hlt⟩ => regValAt hf hs ⟨6, hlt⟩ rfl rfl (forbid_one_zero .zero) (fun _ v => v) avoid_nil B
        | ⟨7, hlt⟩ => regValAt hf hs ⟨7, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun _ v => v.succ) avoid_zero_succ r
        | ⟨8, hlt⟩ => regValAt hf hs ⟨8, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun _ v => v.succ) avoid_zero_succ T
        | ⟨m + 9, hm⟩ => False.elim (by have := regEntries_length hf 9; omega))
      (hconcl := fun _ hf hs tC hread => by
        obtain ⟨tE, tn, tG, t1, tr, tT, rfl, hE, hn, hG, h1, hr, hT⟩ := reads_opEq hread
        obtain ⟨tl, ta, rfl, hl, ha⟩ := reads_opApp h1
        obtain ⟨tA, tb, rfl, hA, hb⟩ := reads_opLam hl
        have hlen := regEntries_length hf 9
        simp only [weaken, rename_tEq, rename_tNum, rename_tApp, rename_tLam]
        simp only [instantiate, instantiateArgs, tEq, tApp, tLam]
        rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hE, rename_tWorld,
            eval_rvar_nil_val hf hs ⟨1, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hn, rename_tNum,
            eval_rvar_nil_val hf hs ⟨2, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hG,
            eval_rvar_nil_val hf hs ⟨3, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hA,
            eval_rvar_bind1_val (u₀ := 0) (v₀ := .zero) rfl hf hs ⟨5, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hb,
            eval_rvar_nil_val hf hs ⟨4, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl ha,
            eval_rvar_nil_val hf hs ⟨7, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hr,
            eval_rvar_nil_val hf hs ⟨8, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hT,
            rename_bindOrWeaken_zero b])
      (premTerms := fun p => match p with
        | ⟨0, _⟩ => tEq (tNum U) (tPush (weaken (S := S_world) G) (.var .zero) (weaken (S := S_world) A)) b b B
        | ⟨1, _⟩ => tEq (tNum U) (weaken (S := S_world) G) (weaken (S := S_world) a)
            (weaken (S := S_world) a) (weaken (S := S_world) A)
        | ⟨2, _⟩ => tSubst (weaken (S := S_world) a)
            (rename (S := S_world) (liftRen (fun _ v => v.succ) [exprSort]) b) (weaken (S := S_world) r)
        | ⟨3, _⟩ => tSubst (weaken (S := S_world) a)
            (rename (S := S_world) (liftRen (fun _ v => v.succ) [exprSort]) B) (weaken (S := S_world) T))
      (hpremTerms := fun _ hf hs p tH hread => by
        have hlen := regEntries_length hf 9
        match p with
        | ⟨0, _⟩ =>
            obtain ⟨tE, tn, tP, tb1, tb2, tB, rfl, hE, hn, hP, hb1, hb2, hB⟩ := reads_opEq hread
            obtain ⟨tG, tx, tA, rfl, hG, hx, hA⟩ := reads_opPush hP
            simp only [weaken, instantiate, instantiateArgs, tEq, tPush]
            rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hE, rename_tWorld,
                eval_rvar_nil_val hf hs ⟨1, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hn, rename_tNum,
                eval_rvar_nil_val hf hs ⟨2, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hG,
                eval_ax_bvar_nil (u := 0) (v := .zero) rfl hf _ hx,
                eval_rvar_nil_val hf hs ⟨3, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hA,
                eval_rvar_nil_id hf hs ⟨5, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hb1,
                eval_rvar_nil_id hf hs ⟨5, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hb2,
                eval_rvar_nil_id hf hs ⟨6, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hB]
        | ⟨1, _⟩ =>
            obtain ⟨tE, tn, tG, ta1, ta2, tA, rfl, hE, hn, hG, ha1, ha2, hA⟩ := reads_opEq hread
            simp only [weaken, instantiate, instantiateArgs, tEq]
            rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hE, rename_tWorld,
                eval_rvar_nil_val hf hs ⟨1, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hn, rename_tNum,
                eval_rvar_nil_val hf hs ⟨2, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hG,
                eval_rvar_nil_val hf hs ⟨4, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl ha1,
                eval_rvar_nil_val hf hs ⟨4, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl ha2,
                eval_rvar_nil_val hf hs ⟨3, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hA]
        | ⟨2, _⟩ =>
            obtain ⟨ta, tb, tr, rfl, ha, hb, hr⟩ := reads_opSubst hread
            simp only [weaken, instantiate, instantiateArgs, tSubst]
            rw [eval_rvar_nil_val hf hs ⟨4, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl ha,
                eval_rvar_bind1_val (u₀ := 0) (v₀ := .zero) rfl hf hs ⟨5, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hb,
                eval_rvar_nil_val hf hs ⟨7, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hr,
                rename_bindOrWeaken_zero b]; rfl
        | ⟨3, _⟩ =>
            obtain ⟨ta, tB, tT, rfl, ha, hB, hT⟩ := reads_opSubst hread
            simp only [weaken, instantiate, instantiateArgs, tSubst]
            rw [eval_rvar_nil_val hf hs ⟨4, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl ha,
                eval_rvar_bind1_val (u₀ := 0) (v₀ := .zero) rfl hf hs ⟨6, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hB,
                eval_rvar_nil_val hf hs ⟨8, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hT,
                rename_bindOrWeaken_zero B]; rfl)
      (prems := fun p => match p with | ⟨0, _⟩ => d0 | ⟨1, _⟩ => d1 | ⟨2, _⟩ => d2 | ⟨3, _⟩ => d3)

def fire_eta {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} (U : Nat) {G : GTerm Γ scopeSort}
    {A f : GTerm Γ exprSort} {B : GTerm ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) exprSort}
    (d0 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
        (tEq (tNum U) (weaken (S := S_world) G) (weaken (S := S_world) f) (weaken (S := S_world) f)
          (weaken (S := S_world) (tPi A B))))) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := Γ) (tEq (tNum U) G (tLam A (tApp (weaken (S := S_world) f) (.var .zero))) f (tPi A B))) :=
  applyDummyExpr <|
    fireAxiomRaw (theoremSignature_axDecl etaAxIdx)
      (assignOne _ (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)) rfl rfl .zero)
      (mkAssign := fun _ hf hs k =>
        match k with
        | ⟨0, hlt⟩ => regValAt hf hs ⟨0, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun (s' : (mm0Sig leanAlphaTheory).Srt) (v : Var [] s') => nomatch v) (avoid_closed _) tWorld
        | ⟨1, hlt⟩ => regValAt hf hs ⟨1, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun (s' : (mm0Sig leanAlphaTheory).Srt) (v : Var [] s') => nomatch v) (avoid_closed _) (tNum U)
        | ⟨2, hlt⟩ => regValAt hf hs ⟨2, hlt⟩ rfl rfl (forbid_one_zero .zero) (fun _ v => v) avoid_nil (weaken (S := S_world) G)
        | ⟨3, hlt⟩ => regValAt hf hs ⟨3, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun _ v => v.succ) avoid_zero_succ A
        | ⟨4, hlt⟩ => regValAt hf hs ⟨4, hlt⟩ rfl rfl (forbid_one_empty .zero) (fun _ v => v.succ) avoid_zero_succ f
        | ⟨5, hlt⟩ => regValAt hf hs ⟨5, hlt⟩ rfl rfl (forbid_one_zero .zero) (fun _ v => v) avoid_nil B
        | ⟨m + 6, hm⟩ => False.elim (by have := regEntries_length hf 6; omega))
      (hconcl := fun _ hf hs tC hread => by
        obtain ⟨tE, tn, tG, t1, tf2, t3, rfl, hE, hn, hG, h1, hf2, h3⟩ := reads_opEq hread
        obtain ⟨tA1, tapp, rfl, hA1, happ⟩ := reads_opLam h1
        obtain ⟨tf1, tx, rfl, hf1, hx⟩ := reads_opApp happ
        obtain ⟨tA2, tB, rfl, hA2, hB⟩ := reads_opPi h3
        have hlen := regEntries_length hf 6
        simp only [weaken, rename_tEq, rename_tNum, rename_tLam, rename_tApp, rename_tPi]
        simp only [instantiate, instantiateArgs, tEq, tLam, tApp, tPi]
        rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hE, rename_tWorld,
            eval_rvar_nil_val hf hs ⟨1, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hn, rename_tNum,
            eval_rvar_nil_id hf hs ⟨2, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hG,
            eval_rvar_nil_val hf hs ⟨3, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hA1,
            eval_rvar_bind1_val (u₀ := 0) (v₀ := .zero) rfl hf hs ⟨4, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hf1,
            eval_ax_bvar_bind1_self (u := 0) rfl hf _ hx,
            eval_rvar_nil_val hf hs ⟨4, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hf2,
            eval_rvar_nil_val hf hs ⟨3, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hA2,
            eval_rvar_bind1_val (u₀ := 0) (v₀ := .zero) rfl hf hs ⟨5, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hB,
            rename_bindOrWeaken_zero_succ f, rename_bindOrWeaken_zero B]; rfl)
      (premTerms := fun _ =>
        tEq (tNum U) (weaken (S := S_world) G) (weaken (S := S_world) f) (weaken (S := S_world) f)
          (weaken (S := S_world) (tPi A B)))
      (hpremTerms := fun _ hf hs p tH hread => by
        have hp : p = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp p.isLt); subst hp
        obtain ⟨tE, tn, tG, tf1, tf2, tp, rfl, hE, hn, hG, hf1, hf2, hp'⟩ := reads_opEq hread
        obtain ⟨tA, tB, rfl, hA, hB⟩ := reads_opPi hp'
        have hlen := regEntries_length hf 6
        simp only [weaken, rename_tPi]
        simp only [instantiate, instantiateArgs, tEq, tPi]
        rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hE, rename_tWorld,
            eval_rvar_nil_val hf hs ⟨1, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hn, rename_tNum,
            eval_rvar_nil_id hf hs ⟨2, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hG,
            eval_rvar_nil_val hf hs ⟨4, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hf1,
            eval_rvar_nil_val hf hs ⟨4, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hf2,
            eval_rvar_nil_val hf hs ⟨3, by omega⟩ rfl rfl (forbid_one_empty .zero) rfl hA,
            eval_rvar_bind1_val (u₀ := 0) (v₀ := .zero) rfl hf hs ⟨5, by omega⟩ rfl rfl (forbid_one_zero .zero) rfl hB,
            rename_bindOrWeaken_zero B])
      (prems := fun _ => d0)

def fire_there {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    {Γ Δ : Ctx (mm0Sig leanAlphaTheory)} (v₀ v₁ : Var Γ exprSort)
    (hne : sameVar (S := mm0Sig leanAlphaTheory) v₀ v₁ = false)
    (ρ : Ren (mm0Sig leanAlphaTheory) Δ Γ)
    (hAvoid : ∀ s (v : Var Δ s), sameVar (S := mm0Sig leanAlphaTheory) v₁ (ρ s v) = false)
    (G : GTerm Δ scopeSort) (A B : GTerm Δ exprSort)
    (d0 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := Γ) (tLookup (rename (S := S_world) ρ G) (.var v₀) (rename (S := S_world) ρ A)))) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := Γ) (tLookup (tPush (rename (S := S_world) ρ G) (.var v₁) (rename (S := S_world) ρ B))
        (.var v₀) (rename (S := S_world) ρ A))) :=
  have hAv : ∀ s (v : Var Δ s), ∀ f ∈ ([⟨exprSort, v₁⟩] : List (Σ s' : MM0Sort leanAlphaTheory, Var Γ s')),
      sameVar (S := mm0Sig leanAlphaTheory) f.2 (ρ s v) = false := by
    intro s v f hf; simp only [List.mem_singleton] at hf; subst hf; exact hAvoid s v
  fireAxiomRaw (theoremSignature_axDecl thereAxIdx) (assignTwo _ Γ rfl rfl rfl v₀ v₁ hne)
    (mkAssign := fun _ hf hs k =>
      match k with
      | ⟨0, hlt⟩ => regValAt hf hs ⟨0, hlt⟩ rfl rfl (forbid_two_zero v₀ v₁ hne) ρ hAv G
      | ⟨1, hlt⟩ => regValAt hf hs ⟨1, hlt⟩ rfl rfl (forbid_two_zero v₀ v₁ hne) ρ hAv A
      | ⟨2, hlt⟩ => regValAt hf hs ⟨2, hlt⟩ rfl rfl (forbid_two_zero v₀ v₁ hne) ρ hAv B
      | ⟨m + 3, hm⟩ => False.elim (by have := regEntries_length hf 3; omega))
    (hconcl := fun _ hf hs tC hread => by
      obtain ⟨tP, tx, tA, rfl, hP, hx, hA⟩ := reads_opLookup hread
      obtain ⟨tG, ty, tB, rfl, hG, hy, hB⟩ := reads_opPush hP
      have hlen := regEntries_length hf 3
      simp only [instantiate, instantiateArgs, tLookup, tPush]
      rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_two_zero v₀ v₁ hne) rfl hG,
          eval_ax_bvar_nil (u := 1) (v := v₁) rfl hf _ hy,
          eval_rvar_nil_val hf hs ⟨2, by omega⟩ rfl rfl (forbid_two_zero v₀ v₁ hne) rfl hB,
          eval_ax_bvar_nil (u := 0) (v := v₀) rfl hf _ hx,
          eval_rvar_nil_val hf hs ⟨1, by omega⟩ rfl rfl (forbid_two_zero v₀ v₁ hne) rfl hA])
    (premTerms := fun _ => tLookup (rename (S := S_world) ρ G) (.var v₀) (rename (S := S_world) ρ A))
    (hpremTerms := fun _ hf hs p tH hread => by
      have hp : p = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp p.isLt); subst hp
      obtain ⟨tG, tx, tA, rfl, hG, hx, hA⟩ := reads_opLookup hread
      have hlen := regEntries_length hf 3
      simp only [instantiate, instantiateArgs, tLookup]
      rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_two_zero v₀ v₁ hne) rfl hG,
          eval_ax_bvar_nil (u := 0) (v := v₀) rfl hf _ hx,
          eval_rvar_nil_val hf hs ⟨1, by omega⟩ rfl rfl (forbid_two_zero v₀ v₁ hne) rfl hA])
    (prems := fun _ => d0)

def fire_substLam {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {a c : GTerm Γ exprSort}
    {A r : GTerm ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) exprSort}
    {s : GTerm ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: (exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) exprSort}
    (d0 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := (exprSort :: exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
        (tSubst (rename (S := S_world) (fun _ v => v.succ.succ) a)
          (rename (S := S_world) (liftRen (fun _ v => v.succ.succ) [exprSort]) A)
          (rename (S := S_world) (fun _ v => v.succ.succ) c))))
    (d1 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := (exprSort :: exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
        (tSubst (rename (S := S_world) (fun _ v => v.succ.succ) a)
          (rename (S := S_world) (bindOrWeaken (.succ .zero)) s)
          (rename (S := S_world) (weakenAt [exprSort]) r)))) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := Γ) (tSubst a (tLam A s) (tLam c r))) :=
  applyDummyExpr <| applyDummyExpr <|
    have hwk2 :
        tSubst (Γ := (exprSort :: exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
          (rename (S := S_world) (fun _ v => v.succ.succ) a)
          (tLam (rename (S := S_world) (liftRen (fun _ v => v.succ.succ) [exprSort]) A)
            (rename (S := S_world) (liftRen (fun _ v => v.succ.succ) [exprSort, exprSort]) s))
          (tLam (rename (S := S_world) (fun _ v => v.succ.succ) c)
            (rename (S := S_world) (liftRen (fun _ v => v.succ.succ) [exprSort]) r)) =
        weaken (S := S_world) (weaken (S := S_world) (tSubst a (tLam A s) (tLam c r))) :=
      (by simp only [rename_tSubst, rename_tLam]
          exact congrArg (fun u => tSubst _ (tLam _ u) _)
            (congrArg (fun θ => rename (S := S_world) θ s)
              (by funext s' w; cases w with | zero => rfl | succ w' => cases w' <;> rfl)) :
        _ = rename (S := S_world) (fun _ v => v.succ.succ) (tSubst a (tLam A s) (tLam c r))).trans
        (weaken_weaken_eq (tSubst a (tLam A s) (tLam c r))).symm
    hwk2 ▸ fireAxiomRaw (theoremSignature_axDecl substLamAxIdx)
      (assignTwo _ (exprSort :: exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)) rfl rfl rfl (.succ .zero) .zero rfl)
      (mkAssign := fun _ hf hs k =>
        match k with
        | ⟨0, hlt⟩ => regValAt hf hs ⟨0, hlt⟩ rfl rfl (forbid_two_empty (.succ .zero) .zero rfl) (fun _ v => v.succ.succ) avoid_01_succ2 a
        | ⟨1, hlt⟩ => regValAt hf hs ⟨1, hlt⟩ rfl rfl (forbid_two_zero (.succ .zero) .zero rfl) (fun _ v => v.succ) avoid_zero_succ A
        | ⟨2, hlt⟩ => regValAt hf hs ⟨2, hlt⟩ rfl rfl (forbid_two_empty (.succ .zero) .zero rfl) (fun _ v => v.succ.succ) avoid_01_succ2 c
        | ⟨3, hlt⟩ => regValAt hf hs ⟨3, hlt⟩ rfl rfl (forbid_two_both (.succ .zero) .zero rfl) (fun _ v => v) avoid_nil s
        | ⟨4, hlt⟩ => regValAt hf hs ⟨4, hlt⟩ rfl rfl (forbid_two_one (.succ .zero) .zero rfl) (weakenAt [exprSort]) avoid_succ0_weakenAt r
        | ⟨m + 5, hm⟩ => False.elim (by have := regEntries_length hf 5; omega))
      (hconcl := fun _ hf hs tC hread => by
        obtain ⟨ta, t1, t2, rfl, ha, h1, h2⟩ := reads_opSubst hread
        obtain ⟨tb, ts, rfl, hb, hs'⟩ := reads_opLam h1
        obtain ⟨tc, tt, rfl, hc, ht⟩ := reads_opLam h2
        have hlen := regEntries_length hf 5
        simp only [instantiate, instantiateArgs, tSubst, tLam]
        rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_two_empty (.succ .zero) .zero rfl) rfl ha,
            eval_rvar_bind1_val (u₀ := 0) (v₀ := .succ .zero) rfl hf hs ⟨1, by omega⟩ rfl rfl (forbid_two_zero (.succ .zero) .zero rfl) rfl hb,
            eval_rvar_bind2_val (u₀ := 0) (u₁ := 1) (v₀ := .succ .zero) (v₁ := .zero) (by decide) rfl rfl
              hf hs ⟨3, by omega⟩ rfl rfl (forbid_two_both (.succ .zero) .zero rfl) rfl hs',
            eval_rvar_nil_val hf hs ⟨2, by omega⟩ rfl rfl (forbid_two_empty (.succ .zero) .zero rfl) rfl hc,
            eval_rvar_bind1_val (u₀ := 1) (v₀ := .zero) rfl hf hs ⟨4, by omega⟩ rfl rfl (forbid_two_one (.succ .zero) .zero rfl) rfl ht,
            rename_bindOrWeaken_succ0_succ A, rename_bindOrWeaken2_succ_zero s, rename_bindOrWeaken_zero_weakenAt r]; rfl)
      (premTerms := fun p => match p with
        | ⟨0, _⟩ => tSubst (rename (S := S_world) (fun _ v => v.succ.succ) a)
            (rename (S := S_world) (liftRen (fun _ v => v.succ.succ) [exprSort]) A)
            (rename (S := S_world) (fun _ v => v.succ.succ) c)
        | ⟨1, _⟩ => tSubst (rename (S := S_world) (fun _ v => v.succ.succ) a)
            (rename (S := S_world) (bindOrWeaken (.succ .zero)) s)
            (rename (S := S_world) (weakenAt [exprSort]) r))
      (hpremTerms := fun _ hf hs p tH hread => by
        have hlen := regEntries_length hf 5
        match p with
        | ⟨0, _⟩ =>
            obtain ⟨ta, tb, tc, rfl, ha, hb, hc⟩ := reads_opSubst hread
            simp only [instantiate, instantiateArgs, tSubst]
            rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_two_empty (.succ .zero) .zero rfl) rfl ha,
                eval_rvar_bind1_val (u₀ := 0) (v₀ := .succ .zero) rfl hf hs ⟨1, by omega⟩ rfl rfl (forbid_two_zero (.succ .zero) .zero rfl) rfl hb,
                eval_rvar_nil_val hf hs ⟨2, by omega⟩ rfl rfl (forbid_two_empty (.succ .zero) .zero rfl) rfl hc,
                rename_bindOrWeaken_succ0_succ A]; rfl
        | ⟨1, _⟩ =>
            obtain ⟨ta, ts, tt, rfl, ha, hs', ht⟩ := reads_opSubst hread
            simp only [instantiate, instantiateArgs, tSubst]
            rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_two_empty (.succ .zero) .zero rfl) rfl ha,
                eval_rvar_bind1_val (u₀ := 0) (v₀ := .succ .zero) rfl hf hs ⟨3, by omega⟩ rfl rfl (forbid_two_both (.succ .zero) .zero rfl) rfl hs',
                eval_rvar_nil_val hf hs ⟨4, by omega⟩ rfl rfl (forbid_two_one (.succ .zero) .zero rfl) rfl ht])
      (prems := fun p => match p with | ⟨0, _⟩ => d0 | ⟨1, _⟩ => d1)

def fire_substPi {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {a c : GTerm Γ exprSort}
    {A r : GTerm ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) exprSort}
    {s : GTerm ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: (exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) exprSort}
    (d0 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := (exprSort :: exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
        (tSubst (rename (S := S_world) (fun _ v => v.succ.succ) a)
          (rename (S := S_world) (liftRen (fun _ v => v.succ.succ) [exprSort]) A)
          (rename (S := S_world) (fun _ v => v.succ.succ) c))))
    (d1 : DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := (exprSort :: exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
        (tSubst (rename (S := S_world) (fun _ v => v.succ.succ) a)
          (rename (S := S_world) (bindOrWeaken (.succ .zero)) s)
          (rename (S := S_world) (weakenAt [exprSort]) r)))) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := Γ) (tSubst a (tPi A s) (tPi c r))) :=
  applyDummyExpr <| applyDummyExpr <|
    have hwk2 :
        tSubst (Γ := (exprSort :: exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
          (rename (S := S_world) (fun _ v => v.succ.succ) a)
          (tPi (rename (S := S_world) (liftRen (fun _ v => v.succ.succ) [exprSort]) A)
            (rename (S := S_world) (liftRen (fun _ v => v.succ.succ) [exprSort, exprSort]) s))
          (tPi (rename (S := S_world) (fun _ v => v.succ.succ) c)
            (rename (S := S_world) (liftRen (fun _ v => v.succ.succ) [exprSort]) r)) =
        weaken (S := S_world) (weaken (S := S_world) (tSubst a (tPi A s) (tPi c r))) :=
      (by simp only [rename_tSubst, rename_tPi]
          exact congrArg (fun u => tSubst _ (tPi _ u) _)
            (congrArg (fun θ => rename (S := S_world) θ s)
              (by funext s' w; cases w with | zero => rfl | succ w' => cases w' <;> rfl)) :
        _ = rename (S := S_world) (fun _ v => v.succ.succ) (tSubst a (tPi A s) (tPi c r))).trans
        (weaken_weaken_eq (tSubst a (tPi A s) (tPi c r))).symm
    hwk2 ▸ fireAxiomRaw (theoremSignature_axDecl substPiAxIdx)
      (assignTwo _ (exprSort :: exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)) rfl rfl rfl (.succ .zero) .zero rfl)
      (mkAssign := fun _ hf hs k =>
        match k with
        | ⟨0, hlt⟩ => regValAt hf hs ⟨0, hlt⟩ rfl rfl (forbid_two_empty (.succ .zero) .zero rfl) (fun _ v => v.succ.succ) avoid_01_succ2 a
        | ⟨1, hlt⟩ => regValAt hf hs ⟨1, hlt⟩ rfl rfl (forbid_two_zero (.succ .zero) .zero rfl) (fun _ v => v.succ) avoid_zero_succ A
        | ⟨2, hlt⟩ => regValAt hf hs ⟨2, hlt⟩ rfl rfl (forbid_two_empty (.succ .zero) .zero rfl) (fun _ v => v.succ.succ) avoid_01_succ2 c
        | ⟨3, hlt⟩ => regValAt hf hs ⟨3, hlt⟩ rfl rfl (forbid_two_both (.succ .zero) .zero rfl) (fun _ v => v) avoid_nil s
        | ⟨4, hlt⟩ => regValAt hf hs ⟨4, hlt⟩ rfl rfl (forbid_two_one (.succ .zero) .zero rfl) (weakenAt [exprSort]) avoid_succ0_weakenAt r
        | ⟨m + 5, hm⟩ => False.elim (by have := regEntries_length hf 5; omega))
      (hconcl := fun _ hf hs tC hread => by
        obtain ⟨ta, t1, t2, rfl, ha, h1, h2⟩ := reads_opSubst hread
        obtain ⟨tb, ts, rfl, hb, hs'⟩ := reads_opPi h1
        obtain ⟨tc, tt, rfl, hc, ht⟩ := reads_opPi h2
        have hlen := regEntries_length hf 5
        simp only [instantiate, instantiateArgs, tSubst, tPi]
        rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_two_empty (.succ .zero) .zero rfl) rfl ha,
            eval_rvar_bind1_val (u₀ := 0) (v₀ := .succ .zero) rfl hf hs ⟨1, by omega⟩ rfl rfl (forbid_two_zero (.succ .zero) .zero rfl) rfl hb,
            eval_rvar_bind2_val (u₀ := 0) (u₁ := 1) (v₀ := .succ .zero) (v₁ := .zero) (by decide) rfl rfl
              hf hs ⟨3, by omega⟩ rfl rfl (forbid_two_both (.succ .zero) .zero rfl) rfl hs',
            eval_rvar_nil_val hf hs ⟨2, by omega⟩ rfl rfl (forbid_two_empty (.succ .zero) .zero rfl) rfl hc,
            eval_rvar_bind1_val (u₀ := 1) (v₀ := .zero) rfl hf hs ⟨4, by omega⟩ rfl rfl (forbid_two_one (.succ .zero) .zero rfl) rfl ht,
            rename_bindOrWeaken_succ0_succ A, rename_bindOrWeaken2_succ_zero s, rename_bindOrWeaken_zero_weakenAt r]; rfl)
      (premTerms := fun p => match p with
        | ⟨0, _⟩ => tSubst (rename (S := S_world) (fun _ v => v.succ.succ) a)
            (rename (S := S_world) (liftRen (fun _ v => v.succ.succ) [exprSort]) A)
            (rename (S := S_world) (fun _ v => v.succ.succ) c)
        | ⟨1, _⟩ => tSubst (rename (S := S_world) (fun _ v => v.succ.succ) a)
            (rename (S := S_world) (bindOrWeaken (.succ .zero)) s)
            (rename (S := S_world) (weakenAt [exprSort]) r))
      (hpremTerms := fun _ hf hs p tH hread => by
        have hlen := regEntries_length hf 5
        match p with
        | ⟨0, _⟩ =>
            obtain ⟨ta, tb, tc, rfl, ha, hb, hc⟩ := reads_opSubst hread
            simp only [instantiate, instantiateArgs, tSubst]
            rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_two_empty (.succ .zero) .zero rfl) rfl ha,
                eval_rvar_bind1_val (u₀ := 0) (v₀ := .succ .zero) rfl hf hs ⟨1, by omega⟩ rfl rfl (forbid_two_zero (.succ .zero) .zero rfl) rfl hb,
                eval_rvar_nil_val hf hs ⟨2, by omega⟩ rfl rfl (forbid_two_empty (.succ .zero) .zero rfl) rfl hc,
                rename_bindOrWeaken_succ0_succ A]; rfl
        | ⟨1, _⟩ =>
            obtain ⟨ta, ts, tt, rfl, ha, hs', ht⟩ := reads_opSubst hread
            simp only [instantiate, instantiateArgs, tSubst]
            rw [eval_rvar_nil_val hf hs ⟨0, by omega⟩ rfl rfl (forbid_two_empty (.succ .zero) .zero rfl) rfl ha,
                eval_rvar_bind1_val (u₀ := 0) (v₀ := .succ .zero) rfl hf hs ⟨3, by omega⟩ rfl rfl (forbid_two_both (.succ .zero) .zero rfl) rfl hs',
                eval_rvar_nil_val hf hs ⟨4, by omega⟩ rfl rfl (forbid_two_one (.succ .zero) .zero rfl) rfl ht])
      (prems := fun p => match p with | ⟨0, _⟩ => d0 | ⟨1, _⟩ => d1)

/-! ## Section 3a: Native Expression Encoding, Structural `substDerivFrom` / `instExprDerivFrom`, and Apart `ReadsTerm` -/

/-- Lift a variable valuation under one native `exprSort` binder (`0 ↦ .zero`, `i + 1 ↦ weaken (ρ i)`). -/
def pushEnv {Γ : Ctx (mm0Sig leanAlphaTheory)} (ρ : Nat → GTerm Γ exprSort) :
    Nat → GTerm ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) exprSort
  | 0 => .var .zero
  | i + 1 => weaken (S := S_world) (ρ i)

/-- Encode a Lean `VExpr` into a native-binder `GTerm Γ exprSort` under valuation `ρ`. -/
def encExprEnv {Γ : Ctx (mm0Sig leanAlphaTheory)} (ρ : Nat → GTerm Γ exprSort) :
    VExpr → GTerm Γ exprSort
  | .bvar i => ρ i
  | .sort l => tUniv (tLevel l)
  | .const c ls => tConst (tName c) (tLevels ls)
  | .app f a => tApp (encExprEnv ρ f) (encExprEnv ρ a)
  | .lam A b => tLam (encExprEnv ρ A) (encExprEnv (pushEnv ρ) b)
  | .forallE A b => tPi (encExprEnv ρ A) (encExprEnv (pushEnv ρ) b)

/-- Canonical encoding of a closed `VExpr` in any context `Γ`. -/
def encExprClosed (Γ : Ctx (mm0Sig leanAlphaTheory)) (e : VExpr) : GTerm Γ exprSort :=
  encExprEnv (fun _ => tUniv tBase) e

theorem encExprEnv_congr {Γ : Ctx (mm0Sig leanAlphaTheory)}
    {ρ₁ ρ₂ : Nat → GTerm Γ exprSort} (h : ∀ i, ρ₁ i = ρ₂ i) :
    ∀ e : VExpr, encExprEnv ρ₁ e = encExprEnv ρ₂ e
  | .bvar i => h i
  | .sort _ => rfl
  | .const _ _ => rfl
  | .app f a => congrArg₂ tApp (encExprEnv_congr h f) (encExprEnv_congr h a)
  | .lam A b =>
      congrArg₂ tLam (encExprEnv_congr h A)
        (encExprEnv_congr (fun i => by cases i with | zero => rfl | succ j => exact congrArg (weaken (S := S_world)) (h j)) b)
  | .forallE A b =>
      congrArg₂ tPi (encExprEnv_congr h A)
        (encExprEnv_congr (fun i => by cases i with | zero => rfl | succ j => exact congrArg (weaken (S := S_world)) (h j)) b)

theorem encExprEnv_closed {Γ : Ctx (mm0Sig leanAlphaTheory)} :
    ∀ {k : Nat} {ρ₁ ρ₂ : Nat → GTerm Γ exprSort} {e : VExpr},
      e.ClosedN k → (∀ i < k, ρ₁ i = ρ₂ i) → encExprEnv ρ₁ e = encExprEnv ρ₂ e
  | _, _, _, .bvar i, hcl, h => h i hcl
  | _, _, _, .sort _, _, _ => rfl
  | _, _, _, .const _ _, _, _ => rfl
  | _, _, _, .app f a, hcl, h =>
      congrArg₂ tApp (encExprEnv_closed hcl.1 h) (encExprEnv_closed hcl.2 h)
  | _, _, _, .lam A b, hcl, h =>
      congrArg₂ tLam (encExprEnv_closed hcl.1 h)
        (encExprEnv_closed hcl.2 fun i hi => by
          cases i with
          | zero => rfl
          | succ j => exact congrArg (weaken (S := S_world)) (h j (Nat.lt_of_succ_lt_succ hi)))
  | _, _, _, .forallE A b, hcl, h =>
      congrArg₂ tPi (encExprEnv_closed hcl.1 h)
        (encExprEnv_closed hcl.2 fun i hi => by
          cases i with
          | zero => rfl
          | succ j => exact congrArg (weaken (S := S_world)) (h j (Nat.lt_of_succ_lt_succ hi)))

theorem encExprEnv_closed0 {Γ : Ctx (mm0Sig leanAlphaTheory)}
    (ρ : Nat → GTerm Γ exprSort) {e : VExpr} (hcl : e.ClosedN 0) :
    encExprEnv ρ e = encExprClosed Γ e :=
  encExprEnv_closed hcl (fun _ h => absurd h (Nat.not_lt_zero _))

theorem rename_encExprEnv {Γ Δ : Ctx (mm0Sig leanAlphaTheory)}
    (θ : Ren (mm0Sig leanAlphaTheory) Γ Δ) (ρ : Nat → GTerm Γ exprSort) :
    ∀ e : VExpr, rename (S := S_world) θ (encExprEnv ρ e) =
      encExprEnv (fun i => rename (S := S_world) θ (ρ i)) e
  | .bvar _ => rfl
  | .sort l => by simp only [encExprEnv, rename_tUniv, rename_tLevel]
  | .const c ls => by simp only [encExprEnv, rename_tConst, rename_tName, rename_tLevels]
  | .app f a => by simp only [encExprEnv, rename_tApp, rename_encExprEnv θ ρ f, rename_encExprEnv θ ρ a]
  | .lam A b => by
      simp only [encExprEnv, rename_tLam, rename_encExprEnv θ ρ A,
        rename_encExprEnv (liftRen θ [exprSort]) (pushEnv ρ) b]
      congr 1
      apply encExprEnv_congr
      intro i
      cases i with
      | zero => rfl
      | succ j =>
          simp only [pushEnv, weaken]
          exact (OSLF.Binding.rename_comp (S := S_world) (fun _ v => v.succ) (liftRen θ [exprSort]) (ρ j)).trans
            (OSLF.Binding.rename_comp (S := S_world) θ (fun _ v => v.succ) (ρ j)).symm
  | .forallE A b => by
      simp only [encExprEnv, rename_tPi, rename_encExprEnv θ ρ A,
        rename_encExprEnv (liftRen θ [exprSort]) (pushEnv ρ) b]
      congr 1
      apply encExprEnv_congr
      intro i
      cases i with
      | zero => rfl
      | succ j =>
          simp only [pushEnv, weaken]
          exact (OSLF.Binding.rename_comp (S := S_world) (fun _ v => v.succ) (liftRen θ [exprSort]) (ρ j)).trans
            (OSLF.Binding.rename_comp (S := S_world) θ (fun _ v => v.succ) (ρ j)).symm

theorem rename_encExprClosed {Γ Δ : Ctx (mm0Sig leanAlphaTheory)}
    (θ : Ren (mm0Sig leanAlphaTheory) Γ Δ) {e : VExpr} (hcl : e.ClosedN 0) :
    rename (S := S_world) θ (encExprClosed Γ e) = encExprClosed Δ e :=
  (rename_encExprEnv θ _ e).trans (encExprEnv_closed0 _ hcl)

theorem encExprEnv_rename {Γ : Ctx (mm0Sig leanAlphaTheory)} :
    ∀ (f : Nat → Nat) (ρ : Nat → GTerm Γ exprSort) (e : VExpr),
      encExprEnv ρ (LeanHypothetical.rename f e) = encExprEnv (fun i => ρ (f i)) e
  | _, _, .bvar _ => rfl
  | _, _, .sort _ => rfl
  | _, _, .const _ _ => rfl
  | f, ρ, .app g a =>
      congrArg₂ tApp (encExprEnv_rename f ρ g) (encExprEnv_rename f ρ a)
  | f, ρ, .lam A b => by
      simp only [LeanHypothetical.rename, encExprEnv, encExprEnv_rename f ρ A,
        encExprEnv_rename (Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.liftK 1 f) (pushEnv ρ) b]
      congr 1
      apply encExprEnv_congr
      intro i
      cases i with
      | zero => rfl
      | succ j =>
          have hlk : Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.liftK 1 f (j + 1) = f j + 1 := by
            unfold Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.liftK; simp
          rw [hlk]; rfl
  | f, ρ, .forallE A b => by
      simp only [LeanHypothetical.rename, encExprEnv, encExprEnv_rename f ρ A,
        encExprEnv_rename (Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.liftK 1 f) (pushEnv ρ) b]
      congr 1
      apply encExprEnv_congr
      intro i
      cases i with
      | zero => rfl
      | succ j =>
          have hlk : Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.liftK 1 f (j + 1) = f j + 1 := by
            unfold Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.liftK; simp
          rw [hlk]; rfl

theorem encExprEnv_lift {Γ : Ctx (mm0Sig leanAlphaTheory)}
    (ρ : Nat → GTerm Γ exprSort) (e : VExpr) :
    encExprEnv (pushEnv ρ) e.lift = weaken (S := S_world) (encExprEnv ρ e) := by
  rw [LeanHypothetical.lift_eq, encExprEnv_rename]
  exact (rename_encExprEnv (fun _ v => v.succ) ρ e).symm

theorem encExprEnv_inst_gen :
    ∀ (b : VExpr) {Γ : Ctx (mm0Sig leanAlphaTheory)} (k : Nat) (a : VExpr)
      (ρ : Nat → GTerm Γ exprSort) (t : GTerm Γ exprSort),
      encExprEnv ρ (a.liftN k) = t →
      encExprEnv ρ (b.inst a k) =
        encExprEnv (fun i => if i < k then ρ i else if i = k then t else ρ (i - 1)) b
  | .bvar i, _, k, a, ρ, t, ht => by
      show encExprEnv ρ (VExpr.instVar i a k) = _
      unfold VExpr.instVar
      by_cases h1 : i < k
      · simp only [h1, ↓reduceIte, encExprEnv]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : i = k
        · subst h2; simp only [h1, ↓reduceIte, encExprEnv, ht]
        · simp only [h1, h2, ↓reduceIte, encExprEnv]
  | .sort _, _, _, _, _, _, _ => rfl
  | .const _ _, _, _, _, _, _, _ => rfl
  | .app f u, _, k, a, ρ, t, ht =>
      congrArg₂ tApp (encExprEnv_inst_gen f k a ρ t ht) (encExprEnv_inst_gen u k a ρ t ht)
  | .lam A body, _, k, a, ρ, t, ht => by
      simp only [VExpr.inst, encExprEnv]
      congr 1
      · exact encExprEnv_inst_gen A k a ρ t ht
      · have hlift : a.liftN (k + 1) = (a.liftN k).lift := by
          rw [LeanHypothetical.lift_eq, LeanHypothetical.liftN_eq, LeanHypothetical.liftN_eq,
            Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.liftK_zero,
            Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.liftK_zero,
            ← LeanHypothetical.rename_comp]
          rfl
        have ht' : encExprEnv (pushEnv ρ) (a.liftN (k + 1)) = weaken (S := S_world) t := by
          rw [hlift, encExprEnv_lift, ht]
        refine (encExprEnv_inst_gen body (k + 1) a (pushEnv ρ) (weaken (S := S_world) t) ht').trans ?_
        apply encExprEnv_congr
        intro i
        cases i with
        | zero => simp [pushEnv]
        | succ j =>
            simp only [pushEnv]
            by_cases h1 : j < k
            · simp only [show j + 1 < k + 1 by omega, h1, ↓reduceIte]
            · simp only [show ¬ (j + 1 < k + 1) by omega, h1, ↓reduceIte]
              by_cases h2 : j = k
              · subst h2; simp only [↓reduceIte]
              · simp only [show j + 1 ≠ k + 1 by omega, h2, ↓reduceIte]
                have hsub : j + 1 - 1 = (j - 1) + 1 := by omega
                rw [hsub]
  | .forallE A body, _, k, a, ρ, t, ht => by
      simp only [VExpr.inst, encExprEnv]
      congr 1
      · exact encExprEnv_inst_gen A k a ρ t ht
      · have hlift : a.liftN (k + 1) = (a.liftN k).lift := by
          rw [LeanHypothetical.lift_eq, LeanHypothetical.liftN_eq, LeanHypothetical.liftN_eq,
            Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.liftK_zero,
            Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.liftK_zero,
            ← LeanHypothetical.rename_comp]
          rfl
        have ht' : encExprEnv (pushEnv ρ) (a.liftN (k + 1)) = weaken (S := S_world) t := by
          rw [hlift, encExprEnv_lift, ht]
        refine (encExprEnv_inst_gen body (k + 1) a (pushEnv ρ) (weaken (S := S_world) t) ht').trans ?_
        apply encExprEnv_congr
        intro i
        cases i with
        | zero => simp [pushEnv]
        | succ j =>
            simp only [pushEnv]
            by_cases h1 : j < k
            · simp only [show j + 1 < k + 1 by omega, h1, ↓reduceIte]
            · simp only [show ¬ (j + 1 < k + 1) by omega, h1, ↓reduceIte]
              by_cases h2 : j = k
              · subst h2; simp only [↓reduceIte]
              · simp only [show j + 1 ≠ k + 1 by omega, h2, ↓reduceIte]
                have hsub : j + 1 - 1 = (j - 1) + 1 := by omega
                rw [hsub]

theorem encExprEnv_inst {Γ : Ctx (mm0Sig leanAlphaTheory)}
    (ρ : Nat → GTerm Γ exprSort) (b a : VExpr) :
    encExprEnv ρ (b.inst a) =
      encExprEnv (fun i => match i with | 0 => encExprEnv ρ a | j + 1 => ρ j) b := by
  have ha0 : a.liftN 0 = a := by
    rw [LeanHypothetical.liftN_eq,
      Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.liftK_zero,
      LeanHypothetical.rename_add_zero]
  refine (encExprEnv_inst_gen b 0 a ρ (encExprEnv ρ a) (by rw [ha0])).trans ?_
  apply encExprEnv_congr
  intro i
  cases i <;> simp

/-! ### Structural `substDerivFrom` and `instExprDerivFrom` -/

/-- Turn an optional substitution map (`none` = hole `.zero`, `some t` = weakened `t`) into a valuation. -/
def fromOpt {Γ : Ctx (mm0Sig leanAlphaTheory)} (env : Nat → Option (GTerm Γ exprSort)) :
    Nat → GTerm ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) exprSort
  | i => match env i with
    | none => .var .zero
    | some t => weaken (S := S_world) t

/-- Pure structural recursion on `VExpr` proving `subst` in `G_LeanAlpha`. -/
def substDerivFrom {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type} :
    (b : VExpr) → {Γ : Ctx (mm0Sig leanAlphaTheory)} → (a : GTerm Γ exprSort) →
    (env : Nat → Option (GTerm Γ exprSort)) →
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := Γ) (tSubst a (encExprEnv (fromOpt env) b)
        (encExprEnv (fun i => (env i).getD a) b)))
  | .bvar i, Γ, a, env => by
      cases h : env i with
      | none =>
          simp only [encExprEnv, fromOpt, h, Option.getD_none]
          exact fire_substVar a
      | some t =>
          simp only [encExprEnv, fromOpt, h, Option.getD_some]
          exact fire_substFresh a t
  | .sort l, Γ, a, _ =>
      have hwk : tUniv (Γ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory))) (tLevel l) =
          weaken (S := S_world) (tUniv (tLevel l)) := by
        simp only [weaken, rename_tUniv, rename_tLevel]
      congrArg (fun u => mkClaimJ (Γ := Γ) (tSubst a u (tUniv (tLevel l)))) hwk.symm ▸
        fire_substFresh a (tUniv (tLevel l))
  | .const c ls, Γ, a, _ =>
      have hwk : tConst (Γ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory))) (tName c) (tLevels ls) =
          weaken (S := S_world) (tConst (tName c) (tLevels ls)) := by
        simp only [weaken, rename_tConst, rename_tName, rename_tLevels]
      congrArg (fun u => mkClaimJ (Γ := Γ) (tSubst a u (tConst (tName c) (tLevels ls)))) hwk.symm ▸
        fire_substFresh a (tConst (tName c) (tLevels ls))
  | .app f u, Γ, a, env =>
      let env' : Nat → Option (GTerm ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) exprSort) :=
        fun i => (env i).map (weaken (S := S_world))
      have hfrom : ∀ e : VExpr,
          encExprEnv (fromOpt env') e =
            rename (S := S_world) (liftRen (fun _ v => v.succ) [exprSort]) (encExprEnv (fromOpt env) e) := fun e =>
        (encExprEnv_congr (fun i => by
          cases h : env i with
          | none => simp only [env', fromOpt, h, Option.map_none]; rfl
          | some t =>
              simp only [env', fromOpt, h, Option.map_some, weaken]
              exact (OSLF.Binding.rename_comp (S := S_world) (fun _ v => v.succ) (fun _ v => v.succ) t).trans
                (OSLF.Binding.rename_comp (S := S_world) (fun _ v => v.succ) (liftRen (fun _ v => v.succ) [exprSort]) t).symm) e).trans
          (rename_encExprEnv (liftRen (fun _ v => v.succ) [exprSort]) (fromOpt env) e).symm
      have hget : ∀ e : VExpr,
          encExprEnv (fun i => (env' i).getD (weaken (S := S_world) a)) e =
            weaken (S := S_world) (encExprEnv (fun i => (env i).getD a) e) := fun e =>
        (encExprEnv_congr (fun i => by cases h : env i <;> simp [env', h, weaken]) e).trans
          (rename_encExprEnv (fun _ v => v.succ) (fun i => (env i).getD a) e).symm
      let d0 :=
        congrArg (mkClaimJ (Γ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory))))
          (congrArg₂ (tSubst (weaken (S := S_world) a)) (hfrom f) (hget f)) ▸
          substDerivFrom f (weaken (S := S_world) a) env'
      let d1 :=
        congrArg (mkClaimJ (Γ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory))))
          (congrArg₂ (tSubst (weaken (S := S_world) a)) (hfrom u) (hget u)) ▸
          substDerivFrom u (weaken (S := S_world) a) env'
      fire_substApp d0 d1
  | .lam A body, Γ, a, env =>
      let a2 : GTerm ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: (exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) exprSort :=
        rename (S := S_world) (fun _ v => v.succ.succ) a
      let envA : Nat → Option (GTerm ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: (exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) exprSort) :=
        fun i => (env i).map (rename (S := S_world) (fun _ v => v.succ.succ))
      let envB : Nat → Option (GTerm ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: (exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) exprSort) :=
        fun j => match j with
          | 0 => some (.var .zero)
          | i + 1 => (env i).map (rename (S := S_world) (fun _ v => v.succ.succ))
      have hfromA :
          encExprEnv (fromOpt envA) A =
            rename (S := S_world) (liftRen (fun _ v => v.succ.succ) [exprSort]) (encExprEnv (fromOpt env) A) :=
        (encExprEnv_congr (fun i => by
          cases h : env i with
          | none => simp only [envA, fromOpt, h, Option.map_none]; rfl
          | some t =>
              simp only [envA, fromOpt, h, Option.map_some, weaken]
              exact (OSLF.Binding.rename_comp (S := S_world) (fun _ v => v.succ.succ) (fun _ v => v.succ) t).trans
                (OSLF.Binding.rename_comp (S := S_world) (fun _ v => v.succ) (liftRen (fun _ v => v.succ.succ) [exprSort]) t).symm) A).trans
          (rename_encExprEnv (liftRen (fun _ v => v.succ.succ) [exprSort]) (fromOpt env) A).symm
      have hgetA :
          encExprEnv (fun i => (envA i).getD a2) A =
            rename (S := S_world) (fun _ v => v.succ.succ) (encExprEnv (fun i => (env i).getD a) A) :=
        (encExprEnv_congr (fun i => by cases h : env i <;> simp [envA, a2, h]) A).trans
          (rename_encExprEnv (fun _ v => v.succ.succ) (fun i => (env i).getD a) A).symm
      have hfromB :
          encExprEnv (fromOpt envB) body =
            rename (S := S_world) (bindOrWeaken (.succ .zero)) (encExprEnv (pushEnv (fromOpt env)) body) :=
        (encExprEnv_congr (fun j => by
          cases j with
          | zero => rfl
          | succ i =>
              cases h : env i with
              | none => simp only [envB, fromOpt, pushEnv, h, Option.map_none]; rfl
              | some t =>
                  simp only [envB, fromOpt, pushEnv, h, Option.map_some, weaken]
                  refine (OSLF.Binding.rename_comp (S := S_world) (Δ := (exprSort :: exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
                    (Θ := (exprSort :: exprSort :: exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
                    (fun _ v => v.succ.succ) (fun _ v => v.succ) t).trans ?_
                  refine ((OSLF.Binding.rename_comp (S := S_world) (Δ := (exprSort :: exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
                    (Θ := (exprSort :: exprSort :: exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
                    (fun _ v => v.succ) (bindOrWeaken (.succ .zero)) (rename (S := S_world) (fun _ v => v.succ) t)).trans ?_).symm
                  refine (OSLF.Binding.rename_comp (S := S_world) (Δ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
                    (Θ := (exprSort :: exprSort :: exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
                    (fun _ v => v.succ) _ t).trans ?_
                  exact congrArg (fun θ => rename (S := S_world) θ t)
                    (by funext s v; exact bindOrWeaken_ne (.succ .zero) v.succ.succ rfl)) body).trans
          (rename_encExprEnv (bindOrWeaken (.succ .zero)) (pushEnv (fromOpt env)) body).symm
      have hgetB :
          encExprEnv (fun j => (envB j).getD a2) body =
            rename (S := S_world) (weakenAt [exprSort]) (encExprEnv (pushEnv (fun i => (env i).getD a)) body) :=
        (encExprEnv_congr (fun j => by
          cases j with
          | zero => rfl
          | succ i =>
              cases h : env i with
              | none =>
                  simp only [envB, a2, pushEnv, h, Option.map_none, Option.getD_none, weaken]
                  exact (OSLF.Binding.rename_comp (S := S_world) (fun _ v => v.succ) (weakenAt [exprSort]) a).symm
              | some t =>
                  simp only [envB, pushEnv, h, Option.map_some, Option.getD_some, weaken]
                  exact (OSLF.Binding.rename_comp (S := S_world) (fun _ v => v.succ) (weakenAt [exprSort]) t).symm) body).trans
          (rename_encExprEnv (weakenAt [exprSort]) (pushEnv (fun i => (env i).getD a)) body).symm
      let d0 :=
        congrArg (mkClaimJ (Γ := (exprSort :: exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory))))
          (congrArg₂ (tSubst a2) hfromA hgetA) ▸
          substDerivFrom A a2 envA
      let d1 :=
        congrArg (mkClaimJ (Γ := (exprSort :: exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory))))
          (congrArg₂ (tSubst a2) hfromB hgetB) ▸
          substDerivFrom body a2 envB
      fire_substLam d0 d1
  | .forallE A body, Γ, a, env =>
      let a2 : GTerm ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: (exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) exprSort :=
        rename (S := S_world) (fun _ v => v.succ.succ) a
      let envA : Nat → Option (GTerm ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: (exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) exprSort) :=
        fun i => (env i).map (rename (S := S_world) (fun _ v => v.succ.succ))
      let envB : Nat → Option (GTerm ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: (exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) exprSort) :=
        fun j => match j with
          | 0 => some (.var .zero)
          | i + 1 => (env i).map (rename (S := S_world) (fun _ v => v.succ.succ))
      have hfromA :
          encExprEnv (fromOpt envA) A =
            rename (S := S_world) (liftRen (fun _ v => v.succ.succ) [exprSort]) (encExprEnv (fromOpt env) A) :=
        (encExprEnv_congr (fun i => by
          cases h : env i with
          | none => simp only [envA, fromOpt, h, Option.map_none]; rfl
          | some t =>
              simp only [envA, fromOpt, h, Option.map_some, weaken]
              exact (OSLF.Binding.rename_comp (S := S_world) (fun _ v => v.succ.succ) (fun _ v => v.succ) t).trans
                (OSLF.Binding.rename_comp (S := S_world) (fun _ v => v.succ) (liftRen (fun _ v => v.succ.succ) [exprSort]) t).symm) A).trans
          (rename_encExprEnv (liftRen (fun _ v => v.succ.succ) [exprSort]) (fromOpt env) A).symm
      have hgetA :
          encExprEnv (fun i => (envA i).getD a2) A =
            rename (S := S_world) (fun _ v => v.succ.succ) (encExprEnv (fun i => (env i).getD a) A) :=
        (encExprEnv_congr (fun i => by cases h : env i <;> simp [envA, a2, h]) A).trans
          (rename_encExprEnv (fun _ v => v.succ.succ) (fun i => (env i).getD a) A).symm
      have hfromB :
          encExprEnv (fromOpt envB) body =
            rename (S := S_world) (bindOrWeaken (.succ .zero)) (encExprEnv (pushEnv (fromOpt env)) body) :=
        (encExprEnv_congr (fun j => by
          cases j with
          | zero => rfl
          | succ i =>
              cases h : env i with
              | none => simp only [envB, fromOpt, pushEnv, h, Option.map_none]; rfl
              | some t =>
                  simp only [envB, fromOpt, pushEnv, h, Option.map_some, weaken]
                  refine (OSLF.Binding.rename_comp (S := S_world) (Δ := (exprSort :: exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
                    (Θ := (exprSort :: exprSort :: exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
                    (fun _ v => v.succ.succ) (fun _ v => v.succ) t).trans ?_
                  refine ((OSLF.Binding.rename_comp (S := S_world) (Δ := (exprSort :: exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
                    (Θ := (exprSort :: exprSort :: exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
                    (fun _ v => v.succ) (bindOrWeaken (.succ .zero)) (rename (S := S_world) (fun _ v => v.succ) t)).trans ?_).symm
                  refine (OSLF.Binding.rename_comp (S := S_world) (Δ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
                    (Θ := (exprSort :: exprSort :: exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
                    (fun _ v => v.succ) _ t).trans ?_
                  exact congrArg (fun θ => rename (S := S_world) θ t)
                    (by funext s v; exact bindOrWeaken_ne (.succ .zero) v.succ.succ rfl)) body).trans
          (rename_encExprEnv (bindOrWeaken (.succ .zero)) (pushEnv (fromOpt env)) body).symm
      have hgetB :
          encExprEnv (fun j => (envB j).getD a2) body =
            rename (S := S_world) (weakenAt [exprSort]) (encExprEnv (pushEnv (fun i => (env i).getD a)) body) :=
        (encExprEnv_congr (fun j => by
          cases j with
          | zero => rfl
          | succ i =>
              cases h : env i with
              | none =>
                  simp only [envB, a2, pushEnv, h, Option.map_none, Option.getD_none, weaken]
                  exact (OSLF.Binding.rename_comp (S := S_world) (fun _ v => v.succ) (weakenAt [exprSort]) a).symm
              | some t =>
                  simp only [envB, pushEnv, h, Option.map_some, Option.getD_some, weaken]
                  exact (OSLF.Binding.rename_comp (S := S_world) (fun _ v => v.succ) (weakenAt [exprSort]) t).symm) body).trans
          (rename_encExprEnv (weakenAt [exprSort]) (pushEnv (fun i => (env i).getD a)) body).symm
      let d0 :=
        congrArg (mkClaimJ (Γ := (exprSort :: exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory))))
          (congrArg₂ (tSubst a2) hfromA hgetA) ▸
          substDerivFrom A a2 envA
      let d1 :=
        congrArg (mkClaimJ (Γ := (exprSort :: exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory))))
          (congrArg₂ (tSubst a2) hfromB hgetB) ▸
          substDerivFrom body a2 envB
      fire_substPi d0 d1

/-- Convenience wrapper for `subst` on `b.inst a` under `weaken` (exact premise shape of `appEq` and `beta`). -/
def substInstWeakenDerivFrom {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} (ρ : Nat → GTerm Γ exprSort) (b a : VExpr) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory)))
        (tSubst (weaken (S := S_world) (encExprEnv ρ a))
          (rename (S := S_world) (liftRen (fun _ v => v.succ) [exprSort]) (encExprEnv (pushEnv ρ) b))
          (weaken (S := S_world) (encExprEnv ρ (b.inst a))))) :=
  let env : Nat → Option (GTerm ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) exprSort) :=
    fun i => match i with | 0 => none | j + 1 => some (weaken (S := S_world) (ρ j))
  have h1 : encExprEnv (fromOpt env) b =
      rename (S := S_world) (liftRen (fun _ v => v.succ) [exprSort]) (encExprEnv (pushEnv ρ) b) :=
    (encExprEnv_congr (fun i => by
      cases i with
      | zero => rfl
      | succ j =>
          simp only [env, fromOpt, pushEnv, weaken]
          exact (OSLF.Binding.rename_comp (S := S_world) (fun _ v => v.succ) (fun _ v => v.succ) (ρ j)).trans
            (OSLF.Binding.rename_comp (S := S_world) (fun _ v => v.succ) (liftRen (fun _ v => v.succ) [exprSort]) (ρ j)).symm) b).trans
      (rename_encExprEnv (liftRen (fun _ v => v.succ) [exprSort]) (pushEnv ρ) b).symm
  have h2 : encExprEnv (fun i => (env i).getD (weaken (S := S_world) (encExprEnv ρ a))) b =
      weaken (S := S_world) (encExprEnv ρ (b.inst a)) := by
    rw [encExprEnv_inst]
    exact (encExprEnv_congr (fun i => by cases i <;> rfl) b).trans
      (rename_encExprEnv (fun _ v => v.succ) _ b).symm
  congrArg (mkClaimJ (Γ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory))))
    (congrArg₂ (tSubst (weaken (S := S_world) (encExprEnv ρ a))) h1 h2) ▸
    substDerivFrom b (weaken (S := S_world) (encExprEnv ρ a)) env

/-- Turn an optional variable map (`none` = `tUniv tBase`, `some v` = `.var v`) into a valuation. -/
def fromOptVar {Γ : Ctx (mm0Sig leanAlphaTheory)} (ρ : Nat → Option (Var Γ exprSort)) :
    Nat → GTerm Γ exprSort
  | i => match ρ i with
    | none => tUniv tBase
    | some v => .var v

/-- Lift an optional variable map under one binder (`0 ↦ some .zero`, `i + 1 ↦ (ρ i).map .succ`). -/
def pushOptVar {Γ : Ctx (mm0Sig leanAlphaTheory)} (ρ : Nat → Option (Var Γ exprSort)) :
    Nat → Option (Var ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) exprSort)
  | 0 => some .zero
  | i + 1 => (ρ i).map Var.succ

/-- Pure structural recursion on `VExpr` proving `instExpr` in `G_LeanAlpha` (unconditional!). -/
def instExprDerivFrom {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    (ls : List VLevel) :
    (e : VExpr) → {Γ : Ctx (mm0Sig leanAlphaTheory)} → (ρ : Nat → Option (Var Γ exprSort)) →
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := Γ) (tInstExpr (tLevels ls)
        (encExprEnv (fromOptVar ρ) e) (encExprEnv (fromOptVar ρ) (e.instL ls))))
  | .bvar i, Γ, ρ => by
      cases h : ρ i with
      | none =>
          simp only [VExpr.instL, encExprEnv, fromOptVar, h]
          exact fire_instSort ls .zero .zero (instLevelDerivFrom Γ ls .zero)
      | some v =>
          simp only [VExpr.instL, encExprEnv, fromOptVar, h]
          exact fire_instVar ls v
  | .sort l, Γ, _ =>
      fire_instSort ls l (l.inst ls) (instLevelDerivFrom Γ ls l)
  | .const c xs, Γ, _ =>
      fire_instConst ls c xs (xs.map (·.inst ls)) (instListDerivFrom Γ ls xs)
  | .app f a, _, ρ =>
      fire_instApp ls (instExprDerivFrom ls f ρ) (instExprDerivFrom ls a ρ)
  | .lam A b, Γ, ρ =>
      let ρ' : Nat → Option (Var ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) exprSort) :=
        fun i => (ρ i).map Var.succ
      have hwk : ∀ e : VExpr,
          encExprEnv (fromOptVar ρ') e = weaken (S := S_world) (encExprEnv (fromOptVar ρ) e) := fun e =>
        (encExprEnv_congr (fun i => by
          cases h : ρ i with
          | none => simp only [ρ', fromOptVar, h]; rfl
          | some v => simp only [ρ', fromOptVar, h]; rfl) e).trans
          (rename_encExprEnv (fun _ v => v.succ) (fromOptVar ρ) e).symm
      have hpush : ∀ e : VExpr,
          encExprEnv (fromOptVar (pushOptVar ρ)) e = encExprEnv (pushEnv (fromOptVar ρ)) e := fun e =>
        encExprEnv_congr (fun i => by
          cases i with
          | zero => rfl
          | succ j => cases h : ρ j <;> simp only [pushOptVar, pushEnv, fromOptVar, h] <;> rfl) e
      let d0 :=
        congrArg (mkClaimJ (Γ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory))))
          (congrArg₂ (tInstExpr (tLevels ls)) (hwk A) (hwk (A.instL ls))) ▸
          instExprDerivFrom ls A ρ'
      let d1 :=
        congrArg (mkClaimJ (Γ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory))))
          (congrArg₂ (tInstExpr (tLevels ls)) (hpush b) (hpush (b.instL ls))) ▸
          instExprDerivFrom ls b (pushOptVar ρ)
      fire_instLam ls d0 d1
  | .forallE A b, Γ, ρ =>
      let ρ' : Nat → Option (Var ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: Γ) exprSort) :=
        fun i => (ρ i).map Var.succ
      have hwk : ∀ e : VExpr,
          encExprEnv (fromOptVar ρ') e = weaken (S := S_world) (encExprEnv (fromOptVar ρ) e) := fun e =>
        (encExprEnv_congr (fun i => by
          cases h : ρ i with
          | none => simp only [ρ', fromOptVar, h]; rfl
          | some v => simp only [ρ', fromOptVar, h]; rfl) e).trans
          (rename_encExprEnv (fun _ v => v.succ) (fromOptVar ρ) e).symm
      have hpush : ∀ e : VExpr,
          encExprEnv (fromOptVar (pushOptVar ρ)) e = encExprEnv (pushEnv (fromOptVar ρ)) e := fun e =>
        encExprEnv_congr (fun i => by
          cases i with
          | zero => rfl
          | succ j => cases h : ρ j <;> simp only [pushOptVar, pushEnv, fromOptVar, h] <;> rfl) e
      let d0 :=
        congrArg (mkClaimJ (Γ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory))))
          (congrArg₂ (tInstExpr (tLevels ls)) (hwk A) (hwk (A.instL ls))) ▸
          instExprDerivFrom ls A ρ'
      let d1 :=
        congrArg (mkClaimJ (Γ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory))))
          (congrArg₂ (tInstExpr (tLevels ls)) (hpush b) (hpush (b.instL ls))) ▸
          instExprDerivFrom ls b (pushOptVar ρ)
      fire_instPi ls d0 d1

/-- `instExpr` on closed expressions at any context `Γ`. -/
def instExprClosedDerivFrom {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    (Γ : Ctx (mm0Sig leanAlphaTheory)) (ls : List VLevel) (e : VExpr) :
    DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
      (mkClaimJ (Γ := Γ) (tInstExpr (tLevels ls) (encExprClosed Γ e) (encExprClosed Γ (e.instL ls)))) :=
  instExprDerivFrom ls e (fun _ => none)

/-! ### `ReadsTerm` for `world` and `ApartEncoding` (`exprApart`, `declarationApart`, `equationApart`, `judgmentApart`) -/

theorem readsTerm_world {Γ : Ctx (mm0Sig leanAlphaTheory)}
    {env : VarEnv (mm0Sig leanAlphaTheory) Γ} (h0 : env 0 = none) :
    ReadsTerm regMap_world env world worldSort tWorld :=
  ReadsTerm.rvar h0 rfl rfl

theorem readsTerm_apartTerm {Γ : Ctx (mm0Sig leanAlphaTheory)}
    {env : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {σ : Nat → Term} {next m : Nat} {e : VExpr} {ρ : Nat → GTerm Γ exprSort}
    (hnext : 1 ≤ next)
    (hcl : e.ClosedN m)
    (hvars : ∀ i < m, AllVarsIn 1 next (σ i))
    (hσ : ∀ i < m, ReadsTerm regMap_world env (σ i) exprSort (ρ i)) :
    ReadsTerm regMap_world env (apartTerm σ next e).1 exprSort (encExprEnv ρ e) := by
  induction e generalizing Γ env σ next m ρ with
  | bvar i => exact hσ i hcl
  | sort l =>
      exact ReadsTerm.term (args := [level l]) opUniv rfl rfl
        (ReadsArgs.cons (xs := []) (by decide) (readsTerm_level env l) ReadsArgs.nil)
  | const c ls =>
      exact ReadsTerm.term (args := [encodeName c, levels ls]) opConst rfl rfl
        (ReadsArgs.cons (xs := []) (by decide) (readsTerm_encodeName env c)
          (ReadsArgs.cons (xs := []) (by decide) (readsTerm_levels env ls) ReadsArgs.nil))
  | app f a ihf iha =>
      have hf := ihf hnext hcl.1 hvars hσ
      have ha := iha hnext hcl.2 hvars hσ
      exact ReadsTerm.term (args := [(apartTerm σ next f).1, (apartTerm σ next a).1])
        opApp rfl rfl
        (ReadsArgs.cons (xs := []) (by decide) hf
          (ReadsArgs.cons (xs := []) (by decide) ha ReadsArgs.nil))
  | lam A b ihA ihb =>
      have hvarsA : ∀ i < m, AllVarsIn 1 (next + 1) (σ i) := fun i hi =>
        allVarsIn_mono le_rfl (by omega) (hvars i hi)
      have hA := ihA (by omega) hcl.1 hvarsA hσ
      have hvars' : ∀ i < m + 1, AllVarsIn 1 (next + 1) (LeanLogic.bind (.var next) σ i) := by
        rintro (_ | i) hi
        · exact ⟨by omega, by omega⟩
        · exact allVarsIn_mono le_rfl (by omega) (hvars i (by omega))
      have hσ' : ∀ i < m + 1, ReadsTerm regMap_world (VarEnv.cons next exprSort env)
          (LeanLogic.bind (.var next) σ i) exprSort (pushEnv ρ i) := by
        rintro (_ | i) hi
        · exact ReadsTerm.bvar (by simp [VarEnv.cons])
        · have hwk := (hσ i (by omega)).rename_env (Δ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory))) (fun _ v => v.succ)
          refine hwk.congr_env fun j hj => ?_
          have hjne : j ≠ next := by
            intro heq
            subst heq
            exact not_occurs_of_allVarsIn_ge (hvars i (by omega)) le_rfl
              ((occurs_iff_pretermOccurs j (σ i)).mpr hj)
          refine ⟨by simp [VarEnv.cons, VarEnv.mapRen, hjne], ?_⟩
          intro name depIdxs _ hreg d hd
          cases j with
          | zero => simp [regMap_world] at hreg; cases hreg; cases hd
          | succ _ => simp [regMap_world] at hreg
      have hb := ihb (by omega) hcl.2 hvars' hσ'
      exact ReadsTerm.term
        (args := [.var next, (apartTerm σ (next + 1) A).1, (apartTerm (LeanLogic.bind (.var next) σ) (next + 1) b).1])
        opLam rfl rfl
        (ReadsArgs.cons (xs := []) rfl hA
          (ReadsArgs.cons (xs := [(next, exprSort)]) rfl hb ReadsArgs.nil))
  | forallE A b ihA ihb =>
      have hvarsA : ∀ i < m, AllVarsIn 1 (next + 1) (σ i) := fun i hi =>
        allVarsIn_mono le_rfl (by omega) (hvars i hi)
      have hA := ihA (by omega) hcl.1 hvarsA hσ
      have hvars' : ∀ i < m + 1, AllVarsIn 1 (next + 1) (LeanLogic.bind (.var next) σ i) := by
        rintro (_ | i) hi
        · exact ⟨by omega, by omega⟩
        · exact allVarsIn_mono le_rfl (by omega) (hvars i (by omega))
      have hσ' : ∀ i < m + 1, ReadsTerm regMap_world (VarEnv.cons next exprSort env)
          (LeanLogic.bind (.var next) σ i) exprSort (pushEnv ρ i) := by
        rintro (_ | i) hi
        · exact ReadsTerm.bvar (by simp [VarEnv.cons])
        · have hwk := (hσ i (by omega)).rename_env (Δ := (exprSort :: Γ : Ctx (mm0Sig leanAlphaTheory))) (fun _ v => v.succ)
          refine hwk.congr_env fun j hj => ?_
          have hjne : j ≠ next := by
            intro heq
            subst heq
            exact not_occurs_of_allVarsIn_ge (hvars i (by omega)) le_rfl
              ((occurs_iff_pretermOccurs j (σ i)).mpr hj)
          refine ⟨by simp [VarEnv.cons, VarEnv.mapRen, hjne], ?_⟩
          intro name depIdxs _ hreg d hd
          cases j with
          | zero => simp [regMap_world] at hreg; cases hreg; cases hd
          | succ _ => simp [regMap_world] at hreg
      have hb := ihb (by omega) hcl.2 hvars' hσ'
      exact ReadsTerm.term
        (args := [.var next, (apartTerm σ (next + 1) A).1, (apartTerm (LeanLogic.bind (.var next) σ) (next + 1) b).1])
        opPi rfl rfl
        (ReadsArgs.cons (xs := []) rfl hA
          (ReadsArgs.cons (xs := [(next, exprSort)]) rfl hb ReadsArgs.nil))

theorem readsTerm_exprApart {Γ : Ctx (mm0Sig leanAlphaTheory)}
    (env : VarEnv (mm0Sig leanAlphaTheory) Γ) {e : VExpr} (hcl : e.ClosedN 0) :
    ReadsTerm regMap_world env (exprApart e) exprSort (encExprClosed Γ e) :=
  readsTerm_apartTerm le_rfl hcl (fun _ h => absurd h (Nat.not_lt_zero _))
    (fun _ h => absurd h (Nat.not_lt_zero _))

theorem readsTerm_declarationApart {Γ : Ctx (mm0Sig leanAlphaTheory)}
    {env : VarEnv (mm0Sig leanAlphaTheory) Γ} (h0 : env 0 = none)
    {c : Lean.Name} {ci : VConstant} (hcl : ci.type.ClosedN 0) :
    ReadsTerm regMap_world env (declarationApart c ci) claimSort
      (tHas (tName c) (tNum ci.uvars) (encExprClosed Γ ci.type)) :=
  ReadsTerm.term (args := [world, encodeName c, num ci.uvars, exprApart ci.type]) opHas rfl rfl
    (ReadsArgs.cons (xs := []) (by decide) (readsTerm_world h0)
      (ReadsArgs.cons (xs := []) (by decide) (readsTerm_encodeName env c)
        (ReadsArgs.cons (xs := []) (by decide) (readsTerm_num env ci.uvars)
          (ReadsArgs.cons (xs := []) (by decide) (readsTerm_exprApart env hcl) ReadsArgs.nil))))

theorem readsTerm_equationApart {Γ : Ctx (mm0Sig leanAlphaTheory)}
    {env : VarEnv (mm0Sig leanAlphaTheory) Γ} (h0 : env 0 = none)
    {df : VDefEq} (hl : df.lhs.ClosedN 0) (hr : df.rhs.ClosedN 0) (ht : df.type.ClosedN 0) :
    ReadsTerm regMap_world env (equationApart df) claimSort
      (tEquation (tNum df.uvars) (encExprClosed Γ df.lhs) (encExprClosed Γ df.rhs) (encExprClosed Γ df.type)) :=
  ReadsTerm.term
    (args := [world, num df.uvars, exprApart df.lhs, exprApart df.rhs, exprApart df.type])
    opEquation rfl rfl
    (ReadsArgs.cons (xs := []) (by decide) (readsTerm_world h0)
      (ReadsArgs.cons (xs := []) (by decide) (readsTerm_num env df.uvars)
        (ReadsArgs.cons (xs := []) (by decide) (readsTerm_exprApart env hl)
          (ReadsArgs.cons (xs := []) (by decide) (readsTerm_exprApart env hr)
            (ReadsArgs.cons (xs := []) (by decide) (readsTerm_exprApart env ht) ReadsArgs.nil)))))

theorem readsTerm_judgmentApart {Γ : Ctx (mm0Sig leanAlphaTheory)}
    {env : VarEnv (mm0Sig leanAlphaTheory) Γ} (h0 : env 0 = none)
    {U : Nat} {l r A : VExpr} (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0) :
    ReadsTerm regMap_world env (judgmentApart U l r A) claimSort
      (tEq (tNum U) tEmpty (encExprClosed Γ l) (encExprClosed Γ r) (encExprClosed Γ A)) :=
  ReadsTerm.term
    (args := [world, num U, op .empty, exprApart l, exprApart r, exprApart A])
    opEq rfl rfl
    (ReadsArgs.cons (xs := []) (by decide) (readsTerm_world h0)
      (ReadsArgs.cons (xs := []) (by decide) (readsTerm_num env U)
        (ReadsArgs.cons (xs := []) (by decide)
          (ReadsTerm.term (args := []) opEmpty rfl rfl ReadsArgs.nil)
          (ReadsArgs.cons (xs := []) (by decide) (readsTerm_exprApart env hl)
            (ReadsArgs.cons (xs := []) (by decide) (readsTerm_exprApart env hr)
              (ReadsArgs.cons (xs := []) (by decide) (readsTerm_exprApart env hA) ReadsArgs.nil))))))

/-! ## Section 3b: `LeanCtx`, `envCited`, `restrictCited`, `hypsJOfFacts`, `realizeHypRen`, and `leanToMM0TMap` -/

/-! ### Frame lifting and `unfreezeTerm` helpers -/

mutual

/-- Lift a `GTerm` in `S_world` into `signature S_world F.arity` for any auxiliary frame `F`. -/
def liftToFrame {F : Frame S_world} :
    {Γ : Ctx (mm0Sig leanAlphaTheory)} → {s : S_world.Srt} →
    GTerm Γ s → OSLF.Binding.Term (signature S_world F.arity) Γ s
  | _, _, .var v => .var v
  | _, _, .op o args => .op (.inl o) (liftArgsToFrame args)

def liftArgsToFrame {F : Frame S_world} :
    {as : List (MetaArity S_world)} → {Γ : Ctx (mm0Sig leanAlphaTheory)} →
    Args S_world as Γ → Args (signature S_world F.arity) as Γ
  | [], _, .nil => .nil
  | _ :: _, _, .cons t rest => .cons (liftToFrame t) (liftArgsToFrame rest)

end

mutual

theorem instantiate_liftToFrame {F : Frame S_world}
    (σ : OSLF.Binding.ContextualFamily.Assignment F.arity (emptyFrame S_world).arity) :
    ∀ {Γ : Ctx (mm0Sig leanAlphaTheory)} {s : S_world.Srt} (t : GTerm Γ s),
      instantiate σ (liftToFrame (F := F) t) = freezeTerm (B := B_world) t
  | _, _, .var _ => rfl
  | _, _, .op _ args => congrArg _ (instantiateArgs_liftArgsToFrame σ args)

theorem instantiateArgs_liftArgsToFrame {F : Frame S_world}
    (σ : OSLF.Binding.ContextualFamily.Assignment F.arity (emptyFrame S_world).arity) :
    ∀ {as : List (MetaArity S_world)} {Γ : Ctx (mm0Sig leanAlphaTheory)} (args : Args S_world as Γ),
      instantiateArgs σ (liftArgsToFrame (F := F) args) = freezeArgs (B := B_world) args
  | [], _, .nil => rfl
  | _ :: _, _, .cons t rest =>
      congrArg₂ Args.cons (instantiate_liftToFrame σ t) (instantiateArgs_liftArgsToFrame σ rest)

end

theorem unfreezeTerm_rename {Γ Δ : Ctx (mm0Sig leanAlphaTheory)} {s : S_world.Srt}
    (r : Ren (mm0Sig leanAlphaTheory) Γ Δ) (t : FTerm Γ s) :
    unfreezeTerm (B := B_world) (rename (S := signature S_world (emptyFrame S_world).arity) r t) =
      rename (S := S_world) r (unfreezeTerm (B := B_world) t) := by
  have h1 : freezeTerm (B := B_world) (rename (S := S_world) r (unfreezeTerm (B := B_world) t)) =
      rename (S := signature S_world (emptyFrame S_world).arity) r t := by
    rw [freezeTerm_rename, freezeTerm_unfreezeTerm]
  rw [← h1, unfreezeTerm_freezeTerm]

theorem weakenJudgment_mkClaimJ {Γ Δ : Ctx (mm0Sig leanAlphaTheory)} (t : GTerm Γ claimSort) :
    weakenJudgment (S := S_world) Δ (mkClaimJ (Γ := Γ) t) =
      mkClaimJ (Γ := Δ ++ Γ) (rename (S := S_world) (weakenBy (S := mm0Sig leanAlphaTheory) Δ) t) := by
  have hwk : weakenBy (S := S_world) (Γ := Γ) Δ = weakenBy (S := mm0Sig leanAlphaTheory) (Γ := Γ) Δ := by
    induction Δ with
    | nil => rfl
    | cons _ _ ih => funext s v; exact congrArg Var.succ (congrFun (congrFun ih s) v)
  simp only [weakenJudgment, mkClaimJ, freezeJudgment]
  congr 1
  rw [hwk]
  exact (freezeArgs_rename (B := B_world) (as := [([], claimSort)])
    (weakenBy (S := mm0Sig leanAlphaTheory) Δ) (.cons t .nil)).symm

/-! ### `ScopeCtx` base and dependent `LeanCtx` -/

/-- Empty scope in `exprCtx base`, built by `base` weakenings of `ScopeCtx.empty`. -/
def scopeCtxEmpty : (base : Nat) → ScopeCtx leanContextAlgebra (emptyFrame S_world) (exprCtx base)
  | 0 => ScopeCtx.empty
  | k + 1 =>
      (ScopeCtx.weaken (exprSort : (mm0Sig leanAlphaTheory).Srt) (scopeCtxEmpty k) :
        ScopeCtx leanContextAlgebra (emptyFrame S_world) ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: exprCtx k))

theorem scopeCtxEmpty_term (base : Nat) :
    (scopeCtxEmpty base).term = freezeTerm (B := B_world) (tEmpty (Γ := exprCtx base)) := by
  induction base with
  | zero => exact scopeCtx_empty_term
  | succ k ih =>
      change weaken (S := signature S_world (emptyFrame S_world).arity) (scopeCtxEmpty k).term =
        freezeTerm (B := B_world) (tEmpty (Γ := exprCtx (k + 1)))
      rw [ih]
      exact (freezeTerm_rename (B := B_world) (fun _ v => v.succ) (tEmpty (Γ := exprCtx k))).symm

/-- Dependent telescope context representation over `base` public expression variables. -/
inductive LeanCtx (base : Nat) : (n : Nat) → List LJ → Type where
  | empty : LeanCtx base 0 []
  | weakenDummy {n : Nat} {Hs : List LJ} (c : LeanCtx base n Hs) : LeanCtx base n Hs
  | pushBinder {n : Nat} {Hs : List LJ} (c : LeanCtx base n Hs) (A : VExpr) :
      LeanCtx base (n + 1) (lookupJ (.bvar 0) A.lift :: Hs.map (actJ model leanDecls (· + 1)))

namespace LeanCtx

abbrev emptyCtx (base : Nat) : LeanCtx base 0 [] := .empty

def extraCtx {base n Hs} : LeanCtx base n Hs → Ctx (mm0Sig leanAlphaTheory)
  | .empty => []
  | .weakenDummy c => exprSort :: c.extraCtx
  | .pushBinder c _ => exprSort :: c.extraCtx

abbrev objCtx {base n Hs} (c : LeanCtx base n Hs) : Ctx (mm0Sig leanAlphaTheory) :=
  c.extraCtx ++ exprCtx base

def vars {base n Hs} : (c : LeanCtx base n Hs) → Fin n → Var c.objCtx exprSort
  | .empty, i => Fin.elim0 i
  | .weakenDummy c, i => .succ (c.vars i)
  | .pushBinder _ _, ⟨0, _⟩ => .zero
  | .pushBinder c _, ⟨k + 1, hk⟩ => .succ (c.vars ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

def varEnv {base n Hs} (c : LeanCtx base n Hs) : Nat → GTerm c.objCtx exprSort
  | k => if h : k < n then .var (c.vars ⟨k, h⟩) else tUniv tBase

abbrev encExpr {base n Hs} (c : LeanCtx base n Hs) (e : VExpr) : GTerm c.objCtx exprSort :=
  encExprEnv c.varEnv e

def scopeCtx {base n Hs} : (c : LeanCtx base n Hs) →
    ScopeCtx leanContextAlgebra (emptyFrame S_world) c.objCtx
  | .empty => scopeCtxEmpty base
  | .weakenDummy c =>
      (ScopeCtx.weaken (exprSort : (mm0Sig leanAlphaTheory).Srt) c.scopeCtx :
        ScopeCtx leanContextAlgebra (emptyFrame S_world) ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: c.objCtx))
  | .pushBinder c A =>
      (ScopeCtx.push ()
        (ScopeCtx.weaken (exprSort : (mm0Sig leanAlphaTheory).Srt) c.scopeCtx)
        (.cons (freezeTerm (B := B_world) (.var .zero))
          (.cons (freezeTerm (B := B_world) (weaken (S := S_world) (c.encExpr A))) .nil)) :
        ScopeCtx leanContextAlgebra (emptyFrame S_world) ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: c.objCtx))

abbrev scopeTerm {base n Hs} (c : LeanCtx base n Hs) : GTerm c.objCtx scopeSort :=
  unfreezeTerm (B := B_world) c.scopeCtx.term

theorem scopeTerm_empty (base : Nat) :
    (LeanCtx.emptyCtx base).scopeTerm = tEmpty (Γ := exprCtx base) :=
  (congrArg (unfreezeTerm (B := B_world)) (scopeCtxEmpty_term base)).trans
    (unfreezeTerm_freezeTerm _)

theorem scopeTerm_weakenDummy {base n Hs} (c : LeanCtx base n Hs) :
    c.weakenDummy.scopeTerm = weaken (S := S_world) c.scopeTerm := by
  simp only [scopeTerm, scopeCtx, weaken]
  exact unfreezeTerm_rename (fun _ v => v.succ) c.scopeCtx.term

theorem scopeTerm_pushBinder {base n Hs} (c : LeanCtx base n Hs) (A : VExpr) :
    (c.pushBinder A).scopeTerm =
      tPush (weaken (S := S_world) c.scopeTerm) (.var .zero) (weaken (S := S_world) (c.encExpr A)) :=
  (congrArg (unfreezeTerm (B := B_world))
    (scopeCtx_push_term (Γ := (exprSort : (mm0Sig leanAlphaTheory).Srt) :: c.objCtx)
      c.weakenDummy.scopeCtx
      (.var .zero) (weaken (S := S_world) (c.encExpr A)))).trans
    ((unfreezeTerm_freezeTerm (B := B_world)
      (tPush c.weakenDummy.scopeTerm (.var .zero) (weaken (S := S_world) (c.encExpr A)))).trans
      (congrArg (fun g => tPush g (.var .zero) (weaken (S := S_world) (c.encExpr A)))
        c.scopeTerm_weakenDummy))

theorem encExpr_empty (base : Nat) (e : VExpr) :
    (LeanCtx.emptyCtx base).encExpr e = encExprClosed (exprCtx base) e :=
  encExprEnv_congr (fun i => by simp only [emptyCtx, varEnv]; split <;> [omega; rfl]) e

theorem encExpr_weakenDummy {base n Hs} (c : LeanCtx base n Hs) (e : VExpr) :
    c.weakenDummy.encExpr e = weaken (S := S_world) (c.encExpr e) :=
  (encExprEnv_congr (fun k => by
    simp only [varEnv]
    split
    · rfl
    · rfl) e).trans
    (rename_encExprEnv (fun _ v => v.succ) c.varEnv e).symm

theorem encExpr_pushBinder {base n Hs} (c : LeanCtx base n Hs) (A e : VExpr) :
    (c.pushBinder A).encExpr e = encExprEnv (pushEnv c.varEnv) e :=
  encExprEnv_congr (fun k => by
    cases k with
    | zero => simp only [varEnv, pushEnv, vars, Nat.zero_lt_succ, ↓reduceDIte]; rfl
    | succ j =>
        simp only [varEnv, pushEnv, vars, weaken]
        by_cases h : j < n
        · simp only [show j + 1 < n + 1 by omega, h, ↓reduceDIte]; rfl
        · simp only [show ¬ (j + 1 < n + 1) by omega, h, ↓reduceDIte]; rfl) e

theorem encExpr_pushBinder_lift {base n Hs} (c : LeanCtx base n Hs) (A e : VExpr) :
    (c.pushBinder A).encExpr e.lift = weaken (S := S_world) (c.encExpr e) :=
  (c.encExpr_pushBinder A e.lift).trans (encExprEnv_lift c.varEnv e)

theorem encExpr_closed0 {base n Hs} (c : LeanCtx base n Hs) {e : VExpr} (hcl : e.ClosedN 0) :
    c.encExpr e = encExprClosed c.objCtx e :=
  encExprEnv_closed0 c.varEnv hcl

/-- Single scope-hole frame for `TMap.ctxFrame`. -/
def scopeFrame {base n Hs} (c : LeanCtx base n Hs) : Frame S_world :=
  ⟨Unit, fun () => (c.objCtx, scopeSort)⟩

/-- Extended frame `extend S_world (emptyFrame S_world) (c.scopeFrame)`. -/
abbrev openFrame {base n Hs} (c : LeanCtx base n Hs) : Frame S_world :=
  extend S_world (emptyFrame S_world) c.scopeFrame

/-- Concrete scope assignment filling the `scopeFrame` hole with `c.scopeCtx.term`. -/
def scopeAssign {base n Hs} (c : LeanCtx base n Hs) :
    OSLF.Binding.ContextualFamily.Assignment c.scopeFrame.arity (emptyFrame S_world).arity
  | () => c.scopeCtx.term

/-- Open scope hole generator in `c.openFrame`. -/
def scopeHole {base n Hs} (c : LeanCtx base n Hs) :
    OSLF.Binding.Term (signature S_world c.openFrame.arity) c.objCtx scopeSort :=
  generator c.openFrame.arity (Sum.inr ())

/-- Helper defining `openJ` by structural pattern match on tag index and argument list. -/
def openJAux {base n Hs} (U : Nat) (c : LeanCtx base n Hs) :
    Nat → List LVal → Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) c.openFrame
  | 0, [.expr a, .expr b, .expr A] =>
      ⟨claimHead, c.objCtx, .cons (.op (.inl (.inl opEq))
        (.cons (liftToFrame tWorld)
          (.cons (liftToFrame (tNum U))
            (.cons c.scopeHole
              (.cons (liftToFrame (c.encExpr a))
                (.cons (liftToFrame (c.encExpr b))
                  (.cons (liftToFrame (c.encExpr A)) .nil))))))) .nil⟩
  | 1, [.expr x, .expr A] =>
      match x with
      | .bvar k =>
          if hk : k < n then
            ⟨claimHead, c.objCtx, .cons (.op (.inl (.inl opLookup))
              (.cons c.scopeHole
                (.cons (liftToFrame (.var (c.vars ⟨k, hk⟩)))
                  (.cons (liftToFrame (c.encExpr A)) .nil)))) .nil⟩
          else
            ⟨claimHead, c.objCtx, .cons (.op (.inl (.inl opEq))
              (.cons (liftToFrame tWorld)
                (.cons (liftToFrame (tNum U))
                  (.cons c.scopeHole
                    (.cons (liftToFrame (c.encExpr (.bvar k)))
                      (.cons (liftToFrame (c.encExpr (.bvar k)))
                        (.cons (liftToFrame (c.encExpr A)) .nil))))))) .nil⟩
      | x =>
          ⟨claimHead, c.objCtx, .cons (.op (.inl (.inl opEq))
            (.cons (liftToFrame tWorld)
              (.cons (liftToFrame (tNum U))
                (.cons c.scopeHole
                  (.cons (liftToFrame (c.encExpr x))
                    (.cons (liftToFrame (c.encExpr x))
                      (.cons (liftToFrame (c.encExpr A)) .nil))))))) .nil⟩
  | 2, [.level l, .level m] =>
      ⟨claimHead, c.objCtx, .cons (liftToFrame (tEquiv (tNum U) (tLevel l) (tLevel m))) .nil⟩
  | _, _ =>
      ⟨claimHead, c.objCtx, .cons (liftToFrame (tEquiv (tNum U) tBase tBase)) .nil⟩

/-- Open target judgment for `j : LJ` with scope left in `c.scopeHole`. -/
abbrev openJ {base n Hs} (U : Nat) (c : LeanCtx base n Hs) (j : LJ) :
    Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) c.openFrame :=
  c.openJAux U j.1.val j.2

private theorem inst_scopeHole {base n Hs} (c : LeanCtx base n Hs) :
    instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign) c.scopeHole =
      freezeTerm (B := B_world) c.scopeTerm := by
  have h1 := instantiate_generator (S := S_world) (source := c.openFrame.arity)
    (target := (emptyFrame S_world).arity)
    (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign) (Sum.inr ())
  exact h1.trans (freezeTerm_unfreezeTerm c.scopeCtx.term).symm

private abbrev closedClaimJ {Γ : Ctx (mm0Sig leanAlphaTheory)}
    (t : OSLF.Binding.Term (signature S_world (emptyFrame S_world).arity) Γ claimSort) :
    Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) :=
  ⟨claimHead, Γ, .cons (bs := []) t .nil⟩

private theorem inst_opEq_term {base n Hs} (U : Nat) (c : LeanCtx base n Hs)
    (a b A : GTerm c.objCtx exprSort) :
    let σ := copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign
    closedClaimJ (Γ := c.objCtx)
      (OSLF.Binding.Term.op (S := signature S_world (emptyFrame S_world).arity) (Sum.inl (Sum.inl opEq))
        (.cons (instantiate σ (liftToFrame tWorld))
          (.cons (instantiate σ (liftToFrame (tNum U)))
            (.cons (instantiate σ c.scopeHole)
              (.cons (instantiate σ (liftToFrame a))
                (.cons (instantiate σ (liftToFrame b))
                  (.cons (instantiate σ (liftToFrame A)) .nil))))))) =
      mkClaimJ (Γ := c.objCtx) (tEq (tNum U) c.scopeTerm a b A) :=
  let σ := copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign
  congrArg (closedClaimJ (Γ := c.objCtx))
    (congrArg (OSLF.Binding.Term.op (S := signature S_world (emptyFrame S_world).arity) (Sum.inl (Sum.inl opEq)))
      (congrArg₂ (Args.cons (bs := [])) (instantiate_liftToFrame σ tWorld)
        (congrArg₂ (Args.cons (bs := [])) (instantiate_liftToFrame σ (tNum U))
          (congrArg₂ (Args.cons (bs := [])) (inst_scopeHole c)
            (congrArg₂ (Args.cons (bs := [])) (instantiate_liftToFrame σ a)
              (congrArg₂ (Args.cons (bs := [])) (instantiate_liftToFrame σ b)
                (congrArg₂ (Args.cons (bs := [])) (instantiate_liftToFrame σ A) rfl)))))))

theorem inst_openJ_eqJ {base n Hs} (U : Nat) (c : LeanCtx base n Hs) (a b A : VExpr) :
    (c.openJ U (eqJ a b A)).instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign) =
      mkClaimJ (Γ := c.objCtx) (tEq (tNum U) c.scopeTerm (c.encExpr a) (c.encExpr b) (c.encExpr A)) :=
  inst_opEq_term U c (c.encExpr a) (c.encExpr b) (c.encExpr A)

theorem inst_openJ_lookupJ_bvar {base n Hs} (U : Nat) (c : LeanCtx base n Hs)
    {k : Nat} (hk : k < n) (A : VExpr) :
    (c.openJ U (lookupJ (.bvar k) A)).instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign) =
      mkClaimJ (Γ := c.objCtx) (tLookup c.scopeTerm (.var (c.vars ⟨k, hk⟩)) (c.encExpr A)) := by
  have hopen : c.openJ U (lookupJ (.bvar k) A) =
      ⟨claimHead, c.objCtx, .cons (.op (.inl (.inl opLookup))
        (.cons c.scopeHole
          (.cons (liftToFrame (.var (c.vars ⟨k, hk⟩)))
            (.cons (liftToFrame (c.encExpr A)) .nil)))) .nil⟩ := by
    show (if hk' : k < n then _ else _) = _
    rw [dite_eq_left hk]
  rw [hopen]
  let σ := copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign
  exact congrArg (closedClaimJ (Γ := c.objCtx))
    (congrArg (OSLF.Binding.Term.op (S := signature S_world (emptyFrame S_world).arity) (Sum.inl (Sum.inl opLookup)))
      (congrArg₂ (Args.cons (bs := [])) (inst_scopeHole c)
        (congrArg₂ (Args.cons (bs := [])) (instantiate_liftToFrame σ (.var (c.vars ⟨k, hk⟩)))
          (congrArg₂ (Args.cons (bs := [])) (instantiate_liftToFrame σ (c.encExpr A)) rfl))))

theorem inst_openJ_lookupJ_bvar_ge {base n Hs} (U : Nat) (c : LeanCtx base n Hs)
    {k : Nat} (hge : ¬ k < n) (A : VExpr) :
    (c.openJ U (lookupJ (.bvar k) A)).instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign) =
      mkClaimJ (Γ := c.objCtx)
        (tEq (tNum U) c.scopeTerm (c.encExpr (.bvar k)) (c.encExpr (.bvar k)) (c.encExpr A)) := by
  have hopen : c.openJ U (lookupJ (.bvar k) A) =
      ⟨claimHead, c.objCtx, .cons (.op (.inl (.inl opEq))
        (.cons (liftToFrame tWorld)
          (.cons (liftToFrame (tNum U))
            (.cons c.scopeHole
              (.cons (liftToFrame (c.encExpr (.bvar k)))
                (.cons (liftToFrame (c.encExpr (.bvar k)))
                  (.cons (liftToFrame (c.encExpr A)) .nil))))))) .nil⟩ := by
    show (if hk' : k < n then _ else _) = _
    rw [dite_eq_right hge]
  rw [hopen]
  exact inst_opEq_term U c (c.encExpr (.bvar k)) (c.encExpr (.bvar k)) (c.encExpr A)

theorem inst_openJ_lookupJ_nonBvar {base n Hs} (U : Nat) (c : LeanCtx base n Hs)
    {x : VExpr} (hnb : ∀ k, x ≠ .bvar k) (A : VExpr) :
    (c.openJ U (lookupJ x A)).instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign) =
      mkClaimJ (Γ := c.objCtx)
        (tEq (tNum U) c.scopeTerm (c.encExpr x) (c.encExpr x) (c.encExpr A)) := by
  cases x with
  | bvar k => exact absurd rfl (hnb k)
  | sort _ | const _ _ | app _ _ | lam _ _ | forallE _ _ =>
      exact inst_opEq_term U c (c.encExpr _) (c.encExpr _) (c.encExpr A)

theorem inst_openJ_levelJ {base n Hs} (U : Nat) (c : LeanCtx base n Hs) (l m : VLevel) :
    (c.openJ U (levelJ l m)).instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign) =
      mkClaimJ (Γ := c.objCtx) (tEquiv (tNum U) (tLevel l) (tLevel m)) :=
  congrArg (closedClaimJ (Γ := c.objCtx))
    (instantiate_liftToFrame (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign)
      (tEquiv (tNum U) (tLevel l) (tLevel m)))

end LeanCtx

/-! ### Restricting `LeanHypothetical.Derives` to world-cited facts (`envCited`, `restrictCited`) -/

/-- Environment restricted to constants and definitional equations explicitly present in `hs`. -/
def envCited (env : VEnv) (hs : List Term) : VEnv where
  constants c := match env.constants c with
    | some ci => if declarationApart c ci ∈ hs then some ci else none
    | none => none
  defeqs df := env.defeqs df ∧ equationApart df ∈ hs

theorem leanRow_concl_ne_level (o : Fin leanRows.length) {l m : VLevel}
    (i : Instance model leanDecls leanRows[o] (levelJ l m)) : False := by
  have hc := i.concl
  fin_cases o <;> simp [leanRows, varRow, symmRow, transRow, sortEqRow, appRow, lamRow, piRow,
    convRow, betaRow, etaRow, proofIrrelRow, readCall_eqC, levelJ, eqJ] at hc

/-- Any `LeanHypothetical` derivation of a `levelJ` judgment is environment-independent. -/
def restrictLevelDeriv {env₁ env₂ : VEnv} {U n : Nat} {H : List LJ} {l m : VLevel} :
    LeanHypothetical.Derives env₁ U ⟨n, H, levelJ l m⟩ →
    LeanHypothetical.Derives env₂ U ⟨n, H, levelJ l m⟩
  | .node (.inl x) _ => .node (.inl x) fun p => nomatch p
  | .node (.inr ⟨.inl o, i⟩) _ => False.elim (leanRow_concl_ne_level o i)
  | .node (.inr ⟨.inr (.const _ _), ⟨_, hv⟩⟩) _ =>
      False.elim (by have := hv.2.2.2.2.2; simp [levelJ, eqJ] at this)
  | .node (.inr ⟨.inr (.defeq _), ⟨_, hv⟩⟩) _ =>
      False.elim (by have := hv.2.2.2.2.2.2; simp [levelJ, eqJ] at this)
  | .node (.inr ⟨.inr .level, ⟨x, hv⟩⟩) _ =>
      .node (.inr ⟨.inr .level, ⟨x, hv⟩⟩) fun s => Empty.elim s

/-- Restrict any derivation covered by `AllCitedInFacts hs` into `envCited env hs`. -/
def restrictCited {env : VEnv} {U : Nat} {hs : List Term} :
    {p : Sequent (Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.judgments model leanDecls)} →
    (d : LeanHypothetical.Derives env U p) → AllCitedInFacts hs d →
    LeanHypothetical.Derives (envCited env hs) U p
  | _, .node (.inl x) _, _ => .node (.inl x) fun p => nomatch p
  | _, .node (.inr ⟨.inl o, i⟩) prems, hAll =>
      .node (.inr ⟨.inl o, i⟩) fun s => restrictCited (prems s) (hAll s)
  | _, .node (.inr ⟨.inr (.const c k), ⟨(ci, ls, ms), hv⟩⟩) prems, hAll =>
      have hc' : (envCited env hs).constants c = some ci := by
        have hmem : declarationApart c ci ∈ hs := hAll
        show (match env.constants c with
          | some ci' => if declarationApart c ci' ∈ hs then some ci' else none
          | none => none) = some ci
        rw [hv.1]
        dsimp only
        simp only [hmem, ↓reduceIte]
      .node (.inr ⟨.inr (.const c k), ⟨(ci, ls, ms), ⟨hc', hv.2⟩⟩⟩) fun s =>
        restrictLevelDeriv (prems s)
  | _, .node (.inr ⟨.inr (.defeq k), ⟨(df, ls), hv⟩⟩) prems, hAll =>
      have hd' : (envCited env hs).defeqs df := ⟨hv.1, hAll⟩
      .node (.inr ⟨.inr (.defeq k), ⟨(df, ls), ⟨hd', hv.2⟩⟩⟩) fun s =>
        restrictLevelDeriv (prems s)
  | _, .node (.inr ⟨.inr .level, ⟨x, hv⟩⟩) _, _ =>
      .node (.inr ⟨.inr .level, ⟨x, hv⟩⟩) fun s => Empty.elim s

/-! ### Reading world hypotheses (`hypsJOfFacts`) and citing them in `G_LeanAlpha` -/

theorem readJudgment_worldHyp_isSome (base : Nat) {f : Term}
    (hf : WorldHypReady (pubCtx base) f) :
    (readJudgment regMap_world (envPub base) claimHead f).isSome = true := by
  have hty : LHasType (pubCtx base) f claimSortIdx := derives_hasType_claim_of_worldHyp hf
  obtain ⟨ms, t, hms, hread⟩ :=
    ReadsTerm.of_hasType leanAlphaTheory_tableWF (pubCtx_wf base) (pubCtxReading base) hty
  have hmsEq : ms = claimSort := Subtype.ext hms
  subst hmsEq
  have hrj := (readJudgment_eq_some_iff regMap_world (envPub base) claimHead f
    ⟨claimHead, exprCtx base, .cons t .nil⟩).mpr ⟨t, hread, rfl⟩
  rw [hrj]; rfl

/-- Computable GSLT judgment list read from `WorldHypReady` world facts `hs`. -/
def hypsJOfFacts (base : Nat) :
    (hs : List Term) → (∀ f ∈ hs, WorldHypReady (pubCtx base) f) →
    List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)
  | [], _ => []
  | f :: fs, hready =>
      (readJudgment regMap_world (envPub base) claimHead f).get
          (readJudgment_worldHyp_isSome base (hready f List.mem_cons_self)) ::
        hypsJOfFacts base fs (fun g hg => hready g (List.mem_cons_of_mem _ hg))

theorem hypsJOfFacts_forall2 (base : Nat) :
    ∀ (hs : List Term) (hready : ∀ f ∈ hs, WorldHypReady (pubCtx base) f),
      List.Forall₂
        (fun (h : Preterm) (j : Judgment (mm0JudgeArity leanAlphaTheory) B_world) =>
          ∃ t, j = ⟨j.head, exprCtx base, .cons t .nil⟩ ∧
            ReadsTerm regMap_world (envPub base) h j.head.val t)
        hs (hypsJOfFacts base hs hready)
  | [], _ => .nil
  | f :: fs, hready => by
      refine .cons ?_ (hypsJOfFacts_forall2 base fs (fun g hg => hready g (List.mem_cons_of_mem _ hg)))
      have hsome := readJudgment_worldHyp_isSome base (hready f List.mem_cons_self)
      have heq : readJudgment regMap_world (envPub base) claimHead f =
          some ((readJudgment regMap_world (envPub base) claimHead f).get hsome) :=
        (Option.some_get hsome).symm
      obtain ⟨t, hread, hj⟩ := (readJudgment_eq_some_iff regMap_world (envPub base) claimHead f _).mp heq
      generalize hget : (readJudgment regMap_world (envPub base) claimHead f).get hsome = j at hj ⊢
      subst hj
      exact ⟨t, rfl, hread⟩

/-- Computably locate `f ∈ hs` inside `hypsJOfFacts base hs hready`. -/
def findWorldFactIdx (base : Nat) (f : Term) :
    (hs : List Term) → (hready : ∀ g ∈ hs, WorldHypReady (pubCtx base) g) → (hmem : f ∈ hs) →
    { i : Fin (hypsJOfFacts base hs hready).length //
      (hypsJOfFacts base hs hready).get i =
        (readJudgment regMap_world (envPub base) claimHead f).get
          (readJudgment_worldHyp_isSome base (hready f hmem)) }
  | [], _, hmem => False.elim (by cases hmem)
  | g :: gs, hready, hmem =>
      if h : g = f then
        ⟨⟨0, Nat.zero_lt_succ _⟩, by subst h; rfl⟩
      else
        have hmem' : f ∈ gs := by
          rcases List.mem_cons.mp hmem with rfl | htl
          · exact absurd rfl h
          · exact htl
        match findWorldFactIdx base f gs (fun x hx => hready x (List.mem_cons_of_mem _ hx)) hmem' with
        | ⟨i, hi⟩ => ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, hi⟩

/-- Cite a constant world fact `declarationApart c ci ∈ hs` at any `c : LeanCtx base n Hs`. -/
def citeDeclaration {base n Hs} {hs : List Term}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    (hready : ∀ g ∈ hs, WorldHypReady (pubCtx base) g)
    (ctx : LeanCtx base n Hs) {cn : Lean.Name} {ci : VConstant}
    (hcl : ci.type.ClosedN 0) (hmem : declarationApart cn ci ∈ hs) :
    DerivFrom (G_LeanAlpha (hypsJOfFacts base hs hready)) (emptyFrame S_world) P
      (mkClaimJ (Γ := ctx.objCtx) (tHas (tName cn) (tNum ci.uvars) (encExprClosed ctx.objCtx ci.type))) :=
  let ⟨idx, hidx⟩ := findWorldFactIdx base (declarationApart cn ci) hs hready hmem
  have hget : (hypsJOfFacts base hs hready).get idx =
      ⟨claimHead, exprCtx base, .cons (tHas (tName cn) (tNum ci.uvars) (encExprClosed (exprCtx base) ci.type)) .nil⟩ := by
    rw [hidx]
    have hread := readsTerm_declarationApart (env := envPub base) (c := cn) rfl hcl
    have hrj := (readJudgment_eq_some_iff regMap_world (envPub base) claimHead (declarationApart cn ci) _).mpr
      ⟨_, hread, rfl⟩
    exact LeanHypothetical.get_of_eq hrj _
  have hconcl :
      weakenJudgment (S := S_world) ctx.extraCtx (freezeJudgment ((hypsJOfFacts base hs hready).get idx)) =
        mkClaimJ (Γ := ctx.objCtx) (tHas (tName cn) (tNum ci.uvars) (encExprClosed ctx.objCtx ci.type)) := by
    rw [hget]
    change weakenJudgment (S := S_world) ctx.extraCtx
      (mkClaimJ (Γ := exprCtx base) (tHas (tName cn) (tNum ci.uvars) (encExprClosed (exprCtx base) ci.type))) = _
    rw [weakenJudgment_mkClaimJ]
    congr 1
    change tHas (rename (S := S_world) (weakenBy (S := mm0Sig leanAlphaTheory) ctx.extraCtx) (tName cn))
      (rename (S := S_world) (weakenBy (S := mm0Sig leanAlphaTheory) ctx.extraCtx) (tNum ci.uvars))
      (rename (S := S_world) (weakenBy (S := mm0Sig leanAlphaTheory) ctx.extraCtx) (encExprClosed (exprCtx base) ci.type)) = _
    rw [rename_tName, rename_tNum, rename_encExprClosed _ hcl]
  hconcl ▸ citeWorldHyp idx ctx.extraCtx

/-- Cite an equation world fact `equationApart df ∈ hs` at any `ctx : LeanCtx base n Hs`. -/
def citeEquation {base n Hs} {hs : List Term}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    (hready : ∀ g ∈ hs, WorldHypReady (pubCtx base) g)
    (ctx : LeanCtx base n Hs) {df : VDefEq}
    (hl : df.lhs.ClosedN 0) (hr : df.rhs.ClosedN 0) (ht : df.type.ClosedN 0)
    (hmem : equationApart df ∈ hs) :
    DerivFrom (G_LeanAlpha (hypsJOfFacts base hs hready)) (emptyFrame S_world) P
      (mkClaimJ (Γ := ctx.objCtx) (tEquation (tNum df.uvars)
        (encExprClosed ctx.objCtx df.lhs) (encExprClosed ctx.objCtx df.rhs) (encExprClosed ctx.objCtx df.type))) :=
  let ⟨idx, hidx⟩ := findWorldFactIdx base (equationApart df) hs hready hmem
  have hget : (hypsJOfFacts base hs hready).get idx =
      ⟨claimHead, exprCtx base, .cons (tEquation (tNum df.uvars)
        (encExprClosed (exprCtx base) df.lhs) (encExprClosed (exprCtx base) df.rhs)
        (encExprClosed (exprCtx base) df.type)) .nil⟩ := by
    rw [hidx]
    have hread := readsTerm_equationApart (env := envPub base) (df := df) rfl hl hr ht
    have hrj := (readJudgment_eq_some_iff regMap_world (envPub base) claimHead (equationApart df) _).mpr
      ⟨_, hread, rfl⟩
    exact LeanHypothetical.get_of_eq hrj _
  have hconcl :
      weakenJudgment (S := S_world) ctx.extraCtx (freezeJudgment ((hypsJOfFacts base hs hready).get idx)) =
        mkClaimJ (Γ := ctx.objCtx) (tEquation (tNum df.uvars)
          (encExprClosed ctx.objCtx df.lhs) (encExprClosed ctx.objCtx df.rhs) (encExprClosed ctx.objCtx df.type)) := by
    rw [hget]
    change weakenJudgment (S := S_world) ctx.extraCtx
      (mkClaimJ (Γ := exprCtx base) (tEquation (tNum df.uvars)
        (encExprClosed (exprCtx base) df.lhs) (encExprClosed (exprCtx base) df.rhs)
        (encExprClosed (exprCtx base) df.type))) = _
    rw [weakenJudgment_mkClaimJ]
    congr 1
    change tEquation (rename (S := S_world) (weakenBy (S := mm0Sig leanAlphaTheory) ctx.extraCtx) (tNum df.uvars))
      (rename (S := S_world) (weakenBy (S := mm0Sig leanAlphaTheory) ctx.extraCtx) (encExprClosed (exprCtx base) df.lhs))
      (rename (S := S_world) (weakenBy (S := mm0Sig leanAlphaTheory) ctx.extraCtx) (encExprClosed (exprCtx base) df.rhs))
      (rename (S := S_world) (weakenBy (S := mm0Sig leanAlphaTheory) ctx.extraCtx) (encExprClosed (exprCtx base) df.type)) = _
    rw [rename_tNum, rename_encExprClosed _ hl, rename_encExprClosed _ hr, rename_encExprClosed _ ht]
  hconcl ▸ citeWorldHyp idx ctx.extraCtx

/-! ### Realizing context hypotheses (`realizeHypRen`, `realizeHyp`) -/

/-- `Type`-valued inverse of `Var.map` on a mapped hypothesis list. -/
def unmapVar {α β : Type} (g : α → β) :
    ∀ {L : List α} {b : β},
      Mettapedia.TypeTheory.TelescopeJudgment.Var (L.map g) b →
      Σ a : α, Mettapedia.TypeTheory.TelescopeJudgment.Var L a × PLift (g a = b)
  | [], _, x => nomatch x
  | a :: _, _, .here => ⟨a, (.here, ⟨rfl⟩)⟩
  | _ :: _, _, .there x =>
      match unmapVar g x with
      | ⟨a', (y, ⟨h⟩)⟩ => ⟨a', (.there y, ⟨h⟩)⟩

/-- Injective GSLT variable renaming (preserves `sameVar` inequality). -/
def RenInj {Δ Γ : Ctx (mm0Sig leanAlphaTheory)} (θ : Ren (mm0Sig leanAlphaTheory) Δ Γ) : Prop :=
  ∀ {s₁ s₂} (v₁ : Var Δ s₁) (v₂ : Var Δ s₂),
    sameVar (S := mm0Sig leanAlphaTheory) (θ s₁ v₁) (θ s₂ v₂) = true →
    sameVar (S := mm0Sig leanAlphaTheory) v₁ v₂ = true

theorem renInj_id {Γ : Ctx (mm0Sig leanAlphaTheory)} :
    RenInj (fun _ (v : Var Γ _) => v) :=
  fun _ _ h => h

theorem renInj_succ {Δ Γ : Ctx (mm0Sig leanAlphaTheory)} {s₀ : MM0Sort leanAlphaTheory}
    {θ : Ren (mm0Sig leanAlphaTheory) (s₀ :: Δ) Γ} (hInj : RenInj θ) :
    RenInj (fun s (v : Var Δ s) => θ s v.succ) :=
  fun v₁ v₂ h => hInj v₁.succ v₂.succ h

theorem renInj_zero_ne_succ {Δ Γ : Ctx (mm0Sig leanAlphaTheory)}
    {θ : Ren (mm0Sig leanAlphaTheory) ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: Δ) Γ}
    (hInj : RenInj θ) (s : MM0Sort leanAlphaTheory) (v : Var Δ s) :
    sameVar (S := mm0Sig leanAlphaTheory) (θ exprSort .zero) (θ s v.succ) = false := by
  cases hs : sameVar (S := mm0Sig leanAlphaTheory) (θ exprSort .zero) (θ s v.succ) with
  | false => rfl
  | true => exact absurd (hInj .zero v.succ hs) (by simp [sameVar])

theorem renInj_succ_ne_zero {Δ Γ : Ctx (mm0Sig leanAlphaTheory)}
    {θ : Ren (mm0Sig leanAlphaTheory) ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: Δ) Γ}
    (hInj : RenInj θ) (v : Var Δ exprSort) :
    sameVar (S := mm0Sig leanAlphaTheory) (θ exprSort v.succ) (θ exprSort .zero) = false :=
  (sameVar_symm (S := mm0Sig leanAlphaTheory) _ _).trans (renInj_zero_ne_succ hInj exprSort v)

/-- Realize any hypothesis `x : Var Hs j` in `c : LeanCtx base n Hs` under an injective renaming `θ`
as a `here`/`there` lookup chain in `G_LeanAlpha`. -/
def realizeHypRen {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    {P : Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world) → Type}
    {base : Nat} :
    ∀ {n : Nat} {Hs : List LJ} (c : LeanCtx base n Hs)
      {Γ : Ctx (mm0Sig leanAlphaTheory)} (θ : Ren (mm0Sig leanAlphaTheory) c.objCtx Γ),
      RenInj θ → {j : LJ} → Mettapedia.TypeTheory.TelescopeJudgment.Var Hs j →
      Σ' (k : Nat) (hk : k < n) (A : VExpr) (_ : j = lookupJ (.bvar k) A),
        DerivFrom (G_LeanAlpha hypsJ) (emptyFrame S_world) P
          (mkClaimJ (Γ := Γ) (tLookup (rename (S := S_world) θ c.scopeTerm)
            (.var (θ exprSort (c.vars ⟨k, hk⟩))) (rename (S := S_world) θ (c.encExpr A))))
  | _, _, .empty, _, _, _, _, x => nomatch x
  | _, _, .weakenDummy c, Γ, θ, hInj, j, x => by
      let θ' : Ren (mm0Sig leanAlphaTheory) c.objCtx Γ := fun s v => θ s v.succ
      obtain ⟨k, hk, A, hjeq, d⟩ := realizeHypRen c θ' (renInj_succ hInj) x
      have hsc : rename (S := S_world) θ c.weakenDummy.scopeTerm = rename (S := S_world) θ' c.scopeTerm := by
        rw [c.scopeTerm_weakenDummy]
        exact OSLF.Binding.rename_comp (S := S_world) (fun _ v => v.succ) θ c.scopeTerm
      have henc : rename (S := S_world) θ (c.weakenDummy.encExpr A) = rename (S := S_world) θ' (c.encExpr A) := by
        rw [c.encExpr_weakenDummy]
        exact OSLF.Binding.rename_comp (S := S_world) (fun _ v => v.succ) θ (c.encExpr A)
      exact ⟨k, hk, A, hjeq,
        congrArg (mkClaimJ (Γ := Γ)) (congrArg₂ (fun g a => tLookup g (.var (θ' exprSort (c.vars ⟨k, hk⟩))) a)
          hsc.symm henc.symm) ▸ d⟩
  | _, _, .pushBinder c B, Γ, θ, hInj, _, .here => by
      let θ' : Ren (mm0Sig leanAlphaTheory) c.objCtx Γ := fun s v => θ s v.succ
      have hsc : rename (S := S_world) θ (c.pushBinder B).scopeTerm =
          tPush (rename (S := S_world) θ' c.scopeTerm) (.var (θ exprSort .zero))
            (rename (S := S_world) θ' (c.encExpr B)) := by
        rw [c.scopeTerm_pushBinder]
        exact congrArg₂ (fun g a => tPush g (.var (θ exprSort .zero)) a)
          (OSLF.Binding.rename_comp (S := S_world) (fun _ v => v.succ) θ c.scopeTerm)
          (OSLF.Binding.rename_comp (S := S_world) (fun _ v => v.succ) θ (c.encExpr B))
      have henc : rename (S := S_world) θ ((c.pushBinder B).encExpr B.lift) =
          rename (S := S_world) θ' (c.encExpr B) := by
        rw [c.encExpr_pushBinder_lift]
        exact OSLF.Binding.rename_comp (S := S_world) (fun _ v => v.succ) θ (c.encExpr B)
      let d := fire_here (hypsJ := hypsJ) (P := P) (θ exprSort .zero) θ'
        (renInj_zero_ne_succ hInj) c.scopeTerm (c.encExpr B)
      exact ⟨0, Nat.zero_lt_succ _, B.lift, rfl,
        congrArg (mkClaimJ (Γ := Γ)) (congrArg₂ (fun g a => tLookup g (.var (θ exprSort .zero)) a)
          hsc.symm henc.symm) ▸ d⟩
  | _, _, .pushBinder c B, Γ, θ, hInj, j, .there x' => by
      let θ' : Ren (mm0Sig leanAlphaTheory) c.objCtx Γ := fun s v => θ s v.succ
      obtain ⟨j₀, x₀, ⟨hj₀⟩⟩ := unmapVar (actJ model leanDecls (· + 1)) x'
      obtain ⟨k', hk', A', hjeq', d₀⟩ := realizeHypRen c θ' (renInj_succ hInj) x₀
      have hjeq : j = lookupJ (.bvar (k' + 1)) A'.lift := by
        rw [← hj₀, hjeq', act_lookupJ, LeanHypothetical.lift_eq]; rfl
      have hsc : rename (S := S_world) θ (c.pushBinder B).scopeTerm =
          tPush (rename (S := S_world) θ' c.scopeTerm) (.var (θ exprSort .zero))
            (rename (S := S_world) θ' (c.encExpr B)) := by
        rw [c.scopeTerm_pushBinder]
        exact congrArg₂ (fun g a => tPush g (.var (θ exprSort .zero)) a)
          (OSLF.Binding.rename_comp (S := S_world) (fun _ v => v.succ) θ c.scopeTerm)
          (OSLF.Binding.rename_comp (S := S_world) (fun _ v => v.succ) θ (c.encExpr B))
      have henc : rename (S := S_world) θ ((c.pushBinder B).encExpr A'.lift) =
          rename (S := S_world) θ' (c.encExpr A') := by
        rw [c.encExpr_pushBinder_lift]
        exact OSLF.Binding.rename_comp (S := S_world) (fun _ v => v.succ) θ (c.encExpr A')
      let d := fire_there (hypsJ := hypsJ) (P := P)
        (θ' exprSort (c.vars ⟨k', hk'⟩)) (θ exprSort .zero)
        (renInj_succ_ne_zero hInj (c.vars ⟨k', hk'⟩))
        θ' (renInj_zero_ne_succ hInj) c.scopeTerm (c.encExpr A') (c.encExpr B) d₀
      exact ⟨k' + 1, Nat.succ_lt_succ hk', A'.lift, hjeq,
        congrArg (mkClaimJ (Γ := Γ)) (congrArg₂ (fun g a => tLookup g (.var (θ' exprSort (c.vars ⟨k', hk'⟩))) a)
          hsc.symm henc.symm) ▸ d⟩

/-! ### Computable `Instance` unpackers for the 11 `leanRows` -/

theorem formalE_isSome_of_eq {a : Assign LVal} {x : String} {e : VExpr}
    (h : formalE a x = some e) : (formalE a x).isSome = true := by rw [h]; rfl

theorem formal1_isSome_of_eq {a : Assign LVal} {x : String} {e : VExpr}
    (h : formal1 a x = some e) : (formal1 a x).isSome = true := by rw [h]; rfl

theorem formalL_isSome_of_eq {a : Assign LVal} {x : String} {l : VLevel}
    (h : formalL a x = some l) : (formalL a x).isSome = true := by rw [h]; rfl

theorem binderA_isSome_lam {j : LJ}
    (i : Instance model leanDecls leanRows[LeanHypothetical.rowOp 5] j) :
    (formalE i.assign "A").isSome = true := by
  have hc : readCall model leanDecls [] i.assign
      (LeanHypothetical.eqC (LeanHypothetical.lamP (LeanHypothetical.fv "A") "b")
        (LeanHypothetical.lamP (LeanHypothetical.fv "C") "d")
        (LeanHypothetical.piP (LeanHypothetical.fv "A") "B")) = some j := i.concl
  simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_lam_nil,
    LeanHypothetical.readExpr_pi_nil, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
  obtain ⟨_, ⟨A, hA, _⟩, _⟩ := hc
  exact formalE_isSome_of_eq hA

theorem binderA_isSome_pi {j : LJ}
    (i : Instance model leanDecls leanRows[LeanHypothetical.rowOp 6] j) :
    (formalE i.assign "A").isSome = true := by
  have hc : readCall model leanDecls [] i.assign
      (LeanHypothetical.eqC (LeanHypothetical.piP (LeanHypothetical.fv "A") "b")
        (LeanHypothetical.piP (LeanHypothetical.fv "C") "d")
        (LeanHypothetical.sortP (LeanHypothetical.ap "lean:imax"
          [LeanHypothetical.fv "u", LeanHypothetical.fv "v"]))) = some j := i.concl
  simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_pi_nil,
    Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
  obtain ⟨_, ⟨A, hA, _⟩, _⟩ := hc
  exact formalE_isSome_of_eq hA

theorem binderA_isSome_beta {j : LJ}
    (i : Instance model leanDecls leanRows[LeanHypothetical.rowOp 8] j) :
    (formalE i.assign "A").isSome = true := by
  have hc : readCall model leanDecls [] i.assign
      (LeanHypothetical.eqC
        (LeanHypothetical.ap "lean:app"
          [LeanHypothetical.lamP (LeanHypothetical.fv "A") "e", LeanHypothetical.fv "a"])
        (LeanHypothetical.inst "e" (LeanHypothetical.fv "a"))
        (LeanHypothetical.inst "B" (LeanHypothetical.fv "a"))) = some j := i.concl
  simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_app,
    LeanHypothetical.readExpr_lam_nil, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
  obtain ⟨_, ⟨_, ⟨A, hA, _⟩, _⟩, _⟩ := hc
  exact formalE_isSome_of_eq hA

theorem binderAssumes_eq {env : VEnv} {U : Nat} {o : Fin leanRows.length} {j : LJ}
    (i : Instance model leanDecls leanRows[o] j)
    (s : Fin (slots leanRows[o]).length)
    (hsc : (slots leanRows[o])[s].scope = [("x", LeanHypothetical.E)])
    (hf : (slots leanRows[o])[s].facts =
      [([("x", LeanHypothetical.E)],
        LeanHypothetical.lookupC (LeanHypothetical.fv "x") (LeanHypothetical.fv "A"))])
    {A : VExpr} (hA : formalE i.assign "A" = some A) {n : contexts.Ctx} (Hs : List LJ) :
    List.append (α := LJ)
      ((LeanLogicSource.theory env U leanRows).assumes (o := Sum.inl o) (Γ := n) i s)
      (weakenHyps (Jd := Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.judgments model leanDecls)
        weakening.wk (Γ := n) ((LeanLogicSource.theory env U leanRows).binds (Sum.inl o) s) Hs) =
      lookupJ (.bvar 0) A.lift :: Hs.map (actJ model leanDecls (· + 1)) := by
  have e := LeanHypothetical.readFacts_binder i.assign hA
  rw [← hf, ← show (slots leanRows[o])[s].scope.length = 1 by rw [hsc]; rfl] at e
  change List.append (α := LJ)
    (Option.get (readFacts model leanDecls (slots leanRows[o])[s].scope.length i.assign
      (slots leanRows[o])[s].facts) _)
    (weakenHyps (Jd := Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.judgments model leanDecls)
      weakening.wk (Γ := n) (((slots leanRows[o])[s].scope.map Prod.snd).reverse) Hs) = _
  rw [LeanHypothetical.get_of_eq e, hsc]
  rfl

theorem sig_premise_eq {env : VEnv} {U : Nat} {n : contexts.Ctx} (o : Fin leanRows.length) {j : LJ}
    (i : Instance model leanDecls leanRows[o] j)
    (s : Fin (slots leanRows[o]).length) {j' : LJ}
    (hr : readCall model leanDecls
        (Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.names (slots leanRows[o])[s].scope)
        i.assign (slots leanRows[o])[s].call = some j') :
    (LeanLogicSource.theory env U leanRows).premise (o := Sum.inl o) (Γ := n) i s = j' :=
  LeanHypothetical.get_of_eq hr _

/-- Shared slot-context extension for `leanToMM0TMap` (one definition, used by both `slotCtx` and `realizeRule`). -/
def leanSlotCtx (env : VEnv) (U base : Nat) (hs : List Term)
    {o : (LeanLogicSource.theory (envCited env hs) U leanRows).Op}
    {n : contexts.Ctx} {Hs : List LJ} {j₀ : LJ}
    (c : LeanCtx base n Hs)
    (i : (LeanLogicSource.theory (envCited env hs) U leanRows).Inst o (Γ := n) j₀)
    (s : (LeanLogicSource.theory (envCited env hs) U leanRows).Slot o) :
    LeanCtx base (contexts.extAll n ((LeanLogicSource.theory (envCited env hs) U leanRows).binds o s))
      (List.append (α := LJ)
        ((LeanLogicSource.theory (envCited env hs) U leanRows).assumes (Γ := n) i s)
        (weakenHyps (Jd := Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.judgments model leanDecls)
          weakening.wk (Γ := n) ((LeanLogicSource.theory (envCited env hs) U leanRows).binds o s) Hs)) :=
  match o, i, s with
  | .inl ⟨0, _⟩, _, ⟨0, _⟩ => c
  | .inl ⟨0, _⟩, _, ⟨k + 1, hlt⟩ => False.elim (by have : k + 1 < 1 := hlt; omega)
  | .inl ⟨1, _⟩, _, ⟨0, _⟩ => c
  | .inl ⟨1, _⟩, _, ⟨k + 1, hlt⟩ => False.elim (by have : k + 1 < 1 := hlt; omega)
  | .inl ⟨2, _⟩, _, ⟨0, _⟩ => c
  | .inl ⟨2, _⟩, _, ⟨1, _⟩ => c
  | .inl ⟨2, _⟩, _, ⟨k + 2, hlt⟩ => False.elim (by have : k + 2 < 2 := hlt; omega)
  | .inl ⟨3, _⟩, _, ⟨0, _⟩ => c
  | .inl ⟨3, _⟩, _, ⟨k + 1, hlt⟩ => False.elim (by have : k + 1 < 1 := hlt; omega)
  | .inl ⟨4, _⟩, _, ⟨0, _⟩ => c.weakenDummy
  | .inl ⟨4, _⟩, _, ⟨1, _⟩ => c.weakenDummy
  | .inl ⟨4, _⟩, _, ⟨k + 2, hlt⟩ => False.elim (by have : k + 2 < 2 := hlt; omega)
  | .inl ⟨5, _⟩, _, ⟨0, _⟩ => c.weakenDummy
  | .inl ⟨5, _⟩, i, ⟨1, hlt⟩ =>
      let hA := binderA_isSome_lam i
      let A := (formalE i.assign "A").get hA
      (binderAssumes_eq (env := envCited env hs) (U := U) (n := n) i ⟨1, hlt⟩ rfl rfl
        (Option.some_get hA).symm Hs).symm ▸ c.pushBinder A
  | .inl ⟨5, _⟩, _, ⟨k + 2, hlt⟩ => False.elim (by have : k + 2 < 2 := hlt; omega)
  | .inl ⟨6, _⟩, _, ⟨0, _⟩ => c.weakenDummy
  | .inl ⟨6, _⟩, i, ⟨1, hlt⟩ =>
      let hA := binderA_isSome_pi i
      let A := (formalE i.assign "A").get hA
      (binderAssumes_eq (env := envCited env hs) (U := U) (n := n) i ⟨1, hlt⟩ rfl rfl
        (Option.some_get hA).symm Hs).symm ▸ c.pushBinder A
  | .inl ⟨6, _⟩, _, ⟨k + 2, hlt⟩ => False.elim (by have : k + 2 < 2 := hlt; omega)
  | .inl ⟨7, _⟩, _, ⟨0, _⟩ => c
  | .inl ⟨7, _⟩, _, ⟨1, _⟩ => c
  | .inl ⟨7, _⟩, _, ⟨k + 2, hlt⟩ => False.elim (by have : k + 2 < 2 := hlt; omega)
  | .inl ⟨8, _⟩, i, ⟨0, hlt⟩ =>
      let hA := binderA_isSome_beta i
      let A := (formalE i.assign "A").get hA
      (binderAssumes_eq (env := envCited env hs) (U := U) (n := n) i ⟨0, hlt⟩ rfl rfl
        (Option.some_get hA).symm Hs).symm ▸ c.pushBinder A
  | .inl ⟨8, _⟩, _, ⟨1, _⟩ => c.weakenDummy
  | .inl ⟨8, _⟩, _, ⟨k + 2, hlt⟩ => False.elim (by have : k + 2 < 2 := hlt; omega)
  | .inl ⟨9, _⟩, _, ⟨0, _⟩ => c.weakenDummy
  | .inl ⟨9, _⟩, _, ⟨k + 1, hlt⟩ => False.elim (by have : k + 1 < 1 := hlt; omega)
  | .inl ⟨10, _⟩, _, ⟨0, _⟩ => c
  | .inl ⟨10, _⟩, _, ⟨1, _⟩ => c
  | .inl ⟨10, _⟩, _, ⟨2, _⟩ => c
  | .inl ⟨10, _⟩, _, ⟨k + 3, hlt⟩ => False.elim (by have : k + 3 < 3 := hlt; omega)
  | .inl ⟨k + 11, hlt⟩, _, _ => False.elim (by have : k + 11 < 11 := hlt; omega)
  | .inr (.const _ _), _, _ => c
  | .inr (.defeq _), _, _ => c
  | .inr .level, _, s => Empty.elim s

/-! ### The single `TMap` realizing all 14 Lean rules (`leanToMM0TMap`) -/

abbrev mkRowSlot (k m : Nat)
    (hk : k < leanRows.length := by decide)
    (hm : m < (slots leanRows[(⟨k, hk⟩ : Fin leanRows.length)]).length := by decide) :
    Fin (slots leanRows[(⟨k, hk⟩ : Fin leanRows.length)]).length := ⟨m, hm⟩

theorem openJ_cast_ctx {base n : Nat} {Hs₁ Hs₂ : List LJ} (U : Nat)
    (hEq : Hs₁ = Hs₂) (c' : LeanCtx base n Hs₂) (j' : LJ) :
    ((hEq.symm ▸ c' : LeanCtx base n Hs₁).openJ U j').instantiate
      (copair S_world (idAssign (emptyFrame S_world)) (hEq.symm ▸ c' : LeanCtx base n Hs₁).scopeAssign) =
    (c'.openJ U j').instantiate (copair S_world (idAssign (emptyFrame S_world)) c'.scopeAssign) := by
  subst hEq; rfl

def leanRealizeRow0to4 (env : VEnv) (U base : Nat) (hs : List Term)
    (hready : ∀ f ∈ hs, WorldHypReady (pubCtx base) f)
    {n : Nat} {Hs : List LJ} {j : LJ} (c : LeanCtx base n Hs) :
    (k : Nat) → (hk : k < leanRows.length) → (hk5 : k < 5) →
    (i : (LeanLogicSource.theory (envCited env hs) U leanRows).Inst (Γ := n) (.inl ⟨k, hk⟩) j) →
    DerivFrom (G_LeanAlpha (hypsJOfFacts base hs hready)) (emptyFrame S_world)
      (fun k' =>
        (s : (LeanLogicSource.theory (envCited env hs) U leanRows).Slot (.inl ⟨k, hk⟩)) ×
          PLift (((leanSlotCtx env U base hs c i s).openJ U
              ((LeanLogicSource.theory (envCited env hs) U leanRows).premise (Γ := n) i s)).instantiate
            (copair S_world (idAssign (emptyFrame S_world))
              (leanSlotCtx env U base hs c i s).scopeAssign) = k'))
      ((c.openJ U j).instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign))
  | 0, _, _, i => by
      -- Rule 0: Var
      let σ := LeanLogicSource.theory (envCited env hs) U leanRows
      have hinfo : (formalE i.assign "x").isSome = true ∧ (formalE i.assign "T").isSome = true := by
        have hc : readCall model leanDecls [] i.assign
            (LeanHypothetical.eqC (LeanHypothetical.fv "x") (LeanHypothetical.fv "x") (LeanHypothetical.fv "T")) = some j := i.concl
        simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
          Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
        obtain ⟨x, hx, _, _, T, hT, _⟩ := hc
        exact ⟨formalE_isSome_of_eq hx, formalE_isSome_of_eq hT⟩
      let x := (formalE i.assign "x").get hinfo.1
      let T := (formalE i.assign "T").get hinfo.2
      have hx : formalE i.assign "x" = some x := (Option.some_get hinfo.1).symm
      have hT : formalE i.assign "T" = some T := (Option.some_get hinfo.2).symm
      have hj : j = eqJ x x T := by
        have hc : readCall model leanDecls [] i.assign
            (LeanHypothetical.eqC (LeanHypothetical.fv "x") (LeanHypothetical.fv "x") (LeanHypothetical.fv "T")) = some j := i.concl
        simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
          hx, hT, Option.bind_some, Option.map_some, Option.some.injEq] at hc
        exact hc.symm
      have hp0 : σ.premise (o := .inl (LeanHypothetical.rowOp 0)) (Γ := n) i (mkRowSlot 0 0) = lookupJ x T :=
        sig_premise_eq (LeanHypothetical.rowOp 0) i (mkRowSlot 0 0) (by
          show readCall model leanDecls [] i.assign (LeanHypothetical.lookupC (LeanHypothetical.fv "x") (LeanHypothetical.fv "T")) = _
          simp only [LeanHypothetical.readCall_lookupC, LeanHypothetical.readExpr_fv_nil, hx, hT,
            Option.bind_some, Option.map_some])
      have hgoal : (c.openJ U j).instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign) =
          mkClaimJ (Γ := c.objCtx) (tEq (tNum U) c.scopeTerm (c.encExpr x) (c.encExpr x) (c.encExpr T)) := by
        rw [hj, c.inst_openJ_eqJ]
      refine hgoal.symm ▸ ?_
      match hxcase : x with
      | .bvar k =>
          by_cases hk : k < n
          · have hprem :
                ((leanSlotCtx env U base hs c i (mkRowSlot 0 0)).openJ U (σ.premise (Γ := n) i (mkRowSlot 0 0))).instantiate
                  (copair S_world (idAssign (emptyFrame S_world)) (leanSlotCtx env U base hs c i (mkRowSlot 0 0)).scopeAssign) =
                mkClaimJ (Γ := c.objCtx) (tLookup c.scopeTerm (.var (c.vars ⟨k, hk⟩)) (c.encExpr T)) :=
              (congrArg (fun j' => (c.openJ U j').instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign)) hp0).trans
                (c.inst_openJ_lookupJ_bvar U hk T)
            have hvarEnc : c.encExpr (.bvar k) = .var (c.vars ⟨k, hk⟩) := by
              simp only [LeanCtx.encExpr, encExprEnv, LeanCtx.varEnv, hk, ↓reduceDIte]
            have hbody : mkClaimJ (Γ := c.objCtx)
                (tEq (tNum U) c.scopeTerm (.var (c.vars ⟨k, hk⟩)) (.var (c.vars ⟨k, hk⟩)) (c.encExpr T)) =
              mkClaimJ (Γ := c.objCtx)
                (tEq (tNum U) c.scopeTerm (c.encExpr (.bvar k)) (c.encExpr (.bvar k)) (c.encExpr T)) := by
              rw [hvarEnc]
            exact hbody ▸ fire_var U (c.vars ⟨k, hk⟩) (.prem ⟨mkRowSlot 0 0, ⟨hprem⟩⟩)
          · have hprem :
                ((leanSlotCtx env U base hs c i (mkRowSlot 0 0)).openJ U (σ.premise (Γ := n) i (mkRowSlot 0 0))).instantiate
                  (copair S_world (idAssign (emptyFrame S_world)) (leanSlotCtx env U base hs c i (mkRowSlot 0 0)).scopeAssign) =
                mkClaimJ (Γ := c.objCtx)
                  (tEq (tNum U) c.scopeTerm (c.encExpr (.bvar k)) (c.encExpr (.bvar k)) (c.encExpr T)) :=
              (congrArg (fun j' => (c.openJ U j').instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign)) hp0).trans
                (c.inst_openJ_lookupJ_bvar_ge U hk T)
            exact .prem ⟨mkRowSlot 0 0, ⟨hprem⟩⟩
      | .sort l | .const cn ls | .app f a | .lam A b | .forallE A b =>
          have hprem :
              ((leanSlotCtx env U base hs c i (mkRowSlot 0 0)).openJ U (σ.premise (Γ := n) i (mkRowSlot 0 0))).instantiate
                (copair S_world (idAssign (emptyFrame S_world)) (leanSlotCtx env U base hs c i (mkRowSlot 0 0)).scopeAssign) =
              mkClaimJ (Γ := c.objCtx)
                (tEq (tNum U) c.scopeTerm (c.encExpr _) (c.encExpr _) (c.encExpr T)) :=
            (congrArg (fun j' => (c.openJ U j').instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign)) hp0).trans
              (c.inst_openJ_lookupJ_nonBvar U (fun _ h => by cases h) T)
          exact .prem ⟨mkRowSlot 0 0, ⟨hprem⟩⟩
  | 1, _, _, i => by
      -- Rule 1: Symm
      let σ := LeanLogicSource.theory (envCited env hs) U leanRows
      have hinfo : (formalE i.assign "a").isSome = true ∧
          (formalE i.assign "b").isSome = true ∧ (formalE i.assign "T").isSome = true := by
        have hc : readCall model leanDecls [] i.assign
            (LeanHypothetical.eqC (LeanHypothetical.fv "b") (LeanHypothetical.fv "a") (LeanHypothetical.fv "T")) = some j := i.concl
        simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
          Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
        obtain ⟨b, hb, a, ha, T, hT, _⟩ := hc
        exact ⟨formalE_isSome_of_eq ha, formalE_isSome_of_eq hb, formalE_isSome_of_eq hT⟩
      let a := (formalE i.assign "a").get hinfo.1
      let b := (formalE i.assign "b").get hinfo.2.1
      let T := (formalE i.assign "T").get hinfo.2.2
      have ha : formalE i.assign "a" = some a := (Option.some_get hinfo.1).symm
      have hb : formalE i.assign "b" = some b := (Option.some_get hinfo.2.1).symm
      have hT : formalE i.assign "T" = some T := (Option.some_get hinfo.2.2).symm
      have hj : j = eqJ b a T := by
        have hc : readCall model leanDecls [] i.assign
            (LeanHypothetical.eqC (LeanHypothetical.fv "b") (LeanHypothetical.fv "a") (LeanHypothetical.fv "T")) = some j := i.concl
        simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
          ha, hb, hT, Option.bind_some, Option.map_some, Option.some.injEq] at hc
        exact hc.symm
      have hp0 : σ.premise (o := .inl (LeanHypothetical.rowOp 1)) (Γ := n) i (mkRowSlot 1 0) = eqJ a b T :=
        sig_premise_eq (LeanHypothetical.rowOp 1) i (mkRowSlot 1 0) (by
          show readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "a") (LeanHypothetical.fv "b") (LeanHypothetical.fv "T")) = _
          simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil, ha, hb, hT,
            Option.bind_some, Option.map_some])
      have hgoal : (c.openJ U j).instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign) =
          mkClaimJ (Γ := c.objCtx) (tEq (tNum U) c.scopeTerm (c.encExpr b) (c.encExpr a) (c.encExpr T)) := by
        rw [hj, c.inst_openJ_eqJ]
      refine hgoal.symm ▸ fire_symm (.prem ⟨mkRowSlot 1 0, ⟨?_⟩⟩)
      exact (congrArg (fun j' => (c.openJ U j').instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign)) hp0).trans
        (c.inst_openJ_eqJ U a b T)
  | 2, _, _, i => by
      -- Rule 2: Trans
      let σ := LeanLogicSource.theory (envCited env hs) U leanRows
      have hinfo : (formalE i.assign "a").isSome = true ∧ (formalE i.assign "b").isSome = true ∧
          (formalE i.assign "c").isSome = true ∧ (formalE i.assign "T").isSome = true := by
        have hc : readCall model leanDecls [] i.assign
            (LeanHypothetical.eqC (LeanHypothetical.fv "a") (LeanHypothetical.fv "c") (LeanHypothetical.fv "T")) = some j := i.concl
        simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
          Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
        obtain ⟨a, ha, c', hc', T, hT, _⟩ := hc
        have hr0 := i.premises (slots leanRows[LeanHypothetical.rowOp 2])[mkRowSlot 2 0] (List.getElem_mem _)
        change (readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "a") (LeanHypothetical.fv "b") (LeanHypothetical.fv "T"))).isSome = true at hr0
        simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil, ha, hT,
          Option.bind_some] at hr0
        cases hb : formalE i.assign "b" with
        | none => simp [hb] at hr0
        | some b => exact ⟨formalE_isSome_of_eq ha, rfl,
            formalE_isSome_of_eq hc', formalE_isSome_of_eq hT⟩
      let a := (formalE i.assign "a").get hinfo.1
      let b := (formalE i.assign "b").get hinfo.2.1
      let c' := (formalE i.assign "c").get hinfo.2.2.1
      let T := (formalE i.assign "T").get hinfo.2.2.2
      have ha : formalE i.assign "a" = some a := (Option.some_get hinfo.1).symm
      have hb : formalE i.assign "b" = some b := (Option.some_get hinfo.2.1).symm
      have hc' : formalE i.assign "c" = some c' := (Option.some_get hinfo.2.2.1).symm
      have hT : formalE i.assign "T" = some T := (Option.some_get hinfo.2.2.2).symm
      have hj : j = eqJ a c' T := by
        have hc : readCall model leanDecls [] i.assign
            (LeanHypothetical.eqC (LeanHypothetical.fv "a") (LeanHypothetical.fv "c") (LeanHypothetical.fv "T")) = some j := i.concl
        simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
          ha, hc', hT, Option.bind_some, Option.map_some, Option.some.injEq] at hc
        exact hc.symm
      have hp0 : σ.premise (o := .inl (LeanHypothetical.rowOp 2)) (Γ := n) i (mkRowSlot 2 0) = eqJ a b T :=
        sig_premise_eq (LeanHypothetical.rowOp 2) i (mkRowSlot 2 0) (by
          show readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "a") (LeanHypothetical.fv "b") (LeanHypothetical.fv "T")) = _
          simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil, ha, hb, hT,
            Option.bind_some, Option.map_some])
      have hp1 : σ.premise (o := .inl (LeanHypothetical.rowOp 2)) (Γ := n) i (mkRowSlot 2 1) = eqJ b c' T :=
        sig_premise_eq (LeanHypothetical.rowOp 2) i (mkRowSlot 2 1) (by
          show readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "b") (LeanHypothetical.fv "c") (LeanHypothetical.fv "T")) = _
          simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil, hb, hc', hT,
            Option.bind_some, Option.map_some])
      have hgoal : (c.openJ U j).instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign) =
          mkClaimJ (Γ := c.objCtx) (tEq (tNum U) c.scopeTerm (c.encExpr a) (c.encExpr c') (c.encExpr T)) := by
        rw [hj, c.inst_openJ_eqJ]
      refine hgoal.symm ▸ fire_trans (b := c.encExpr b) (.prem ⟨mkRowSlot 2 0, ⟨?_⟩⟩) (.prem ⟨mkRowSlot 2 1, ⟨?_⟩⟩)
      · exact (congrArg (fun j' => (c.openJ U j').instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign)) hp0).trans
          (c.inst_openJ_eqJ U a b T)
      · exact (congrArg (fun j' => (c.openJ U j').instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign)) hp1).trans
          (c.inst_openJ_eqJ U b c' T)
  | 3, _, _, i => by
      -- Rule 3: SortEq
      let σ := LeanLogicSource.theory (envCited env hs) U leanRows
      have hinfo : (formalL i.assign "l").isSome = true ∧ (formalL i.assign "m").isSome = true := by
        have hc : readCall model leanDecls [] i.assign
            (LeanHypothetical.eqC (LeanHypothetical.sortP (LeanHypothetical.fv "l"))
              (LeanHypothetical.sortP (LeanHypothetical.fv "m"))
              (LeanHypothetical.sortP (LeanHypothetical.ap "lean:succ" [LeanHypothetical.fv "l"]))) = some j := i.concl
        simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_sort,
          LeanHypothetical.readLevel_fv, LeanHypothetical.readLevel_succ,
          Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
        obtain ⟨_, ⟨l, hl, _⟩, _, ⟨m, hm, _⟩, _⟩ := hc
        exact ⟨formalL_isSome_of_eq hl, formalL_isSome_of_eq hm⟩
      let l := (formalL i.assign "l").get hinfo.1
      let m := (formalL i.assign "m").get hinfo.2
      have hl : formalL i.assign "l" = some l := (Option.some_get hinfo.1).symm
      have hm : formalL i.assign "m" = some m := (Option.some_get hinfo.2).symm
      have hj : j = eqJ (.sort l) (.sort m) (.sort (.succ l)) := by
        have hc : readCall model leanDecls [] i.assign
            (LeanHypothetical.eqC (LeanHypothetical.sortP (LeanHypothetical.fv "l"))
              (LeanHypothetical.sortP (LeanHypothetical.fv "m"))
              (LeanHypothetical.sortP (LeanHypothetical.ap "lean:succ" [LeanHypothetical.fv "l"]))) = some j := i.concl
        simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_sort,
          LeanHypothetical.readLevel_fv, LeanHypothetical.readLevel_succ, hl, hm,
          Option.bind_some, Option.map_some, Option.some.injEq] at hc
        exact hc.symm
      have hp0 : σ.premise (o := .inl (LeanHypothetical.rowOp 3)) (Γ := n) i (mkRowSlot 3 0) = levelJ l m :=
        sig_premise_eq (LeanHypothetical.rowOp 3) i (mkRowSlot 3 0) (by
          show readCall model leanDecls [] i.assign (LeanHypothetical.levelC (LeanHypothetical.fv "l") (LeanHypothetical.fv "m")) = _
          simp only [LeanHypothetical.readCall_levelC, LeanHypothetical.readLevel_fv, hl, hm,
            Option.bind_some, Option.map_some])
      have hgoal : (c.openJ U j).instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign) =
          mkClaimJ (Γ := c.objCtx) (tEq (tNum U) c.scopeTerm (tUniv (tLevel l)) (tUniv (tLevel m)) (tUniv (tSucc (tLevel l)))) := by
        rw [hj, c.inst_openJ_eqJ]; rfl
      refine hgoal.symm ▸ fire_sortEq (.prem ⟨mkRowSlot 3 0, ⟨?_⟩⟩)
      exact (congrArg (fun j' => (c.openJ U j').instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign)) hp0).trans
        (c.inst_openJ_levelJ U l m)
  | 4, _, _, i => by
      -- Rule 4: App
      let σ := LeanLogicSource.theory (envCited env hs) U leanRows
      have hinfo : (formalE i.assign "f").isSome = true ∧ (formalE i.assign "g").isSome = true ∧
          (formalE i.assign "a").isSome = true ∧ (formalE i.assign "c").isSome = true ∧
          (formalE i.assign "A").isSome = true ∧ (formal1 i.assign "B").isSome = true := by
        have hc : readCall model leanDecls [] i.assign
            (LeanHypothetical.eqC (LeanHypothetical.ap "lean:app" [LeanHypothetical.fv "f", LeanHypothetical.fv "a"])
              (LeanHypothetical.ap "lean:app" [LeanHypothetical.fv "g", LeanHypothetical.fv "c"])
              (LeanHypothetical.inst "B" (LeanHypothetical.fv "a"))) = some j := i.concl
        simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_app,
          LeanHypothetical.readExpr_inst_nil, LeanHypothetical.readExpr_fv_nil,
          Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
        obtain ⟨_, ⟨f, hf, a, ha, _⟩, _, ⟨g, hg, c', hc', _⟩, _, ⟨B, hB, _, _, _⟩, _⟩ := hc
        have hr1 := i.premises (slots leanRows[LeanHypothetical.rowOp 4])[mkRowSlot 4 1] (List.getElem_mem _)
        change (readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "a") (LeanHypothetical.fv "c") (LeanHypothetical.fv "A"))).isSome = true at hr1
        simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil, ha, hc',
          Option.bind_some] at hr1
        cases hA : formalE i.assign "A" with
        | none => simp [hA] at hr1
        | some A =>
            exact ⟨formalE_isSome_of_eq hf, formalE_isSome_of_eq hg, formalE_isSome_of_eq ha,
              formalE_isSome_of_eq hc', rfl, formal1_isSome_of_eq hB⟩
      let f := (formalE i.assign "f").get hinfo.1
      let g := (formalE i.assign "g").get hinfo.2.1
      let a := (formalE i.assign "a").get hinfo.2.2.1
      let c' := (formalE i.assign "c").get hinfo.2.2.2.1
      let A := (formalE i.assign "A").get hinfo.2.2.2.2.1
      let B := (formal1 i.assign "B").get hinfo.2.2.2.2.2
      have hf : formalE i.assign "f" = some f := (Option.some_get hinfo.1).symm
      have hg : formalE i.assign "g" = some g := (Option.some_get hinfo.2.1).symm
      have ha : formalE i.assign "a" = some a := (Option.some_get hinfo.2.2.1).symm
      have hc' : formalE i.assign "c" = some c' := (Option.some_get hinfo.2.2.2.1).symm
      have hA : formalE i.assign "A" = some A := (Option.some_get hinfo.2.2.2.2.1).symm
      have hB : formal1 i.assign "B" = some B := (Option.some_get hinfo.2.2.2.2.2).symm
      have hj : j = eqJ (.app f a) (.app g c') (B.inst a) := by
        have hc : readCall model leanDecls [] i.assign
            (LeanHypothetical.eqC (LeanHypothetical.ap "lean:app" [LeanHypothetical.fv "f", LeanHypothetical.fv "a"])
              (LeanHypothetical.ap "lean:app" [LeanHypothetical.fv "g", LeanHypothetical.fv "c"])
              (LeanHypothetical.inst "B" (LeanHypothetical.fv "a"))) = some j := i.concl
        simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_app,
          LeanHypothetical.readExpr_inst_nil, LeanHypothetical.readExpr_fv_nil,
          hf, hg, ha, hc', hB, Option.bind_some, Option.map_some, Option.some.injEq] at hc
        exact hc.symm
      have hp0 : σ.premise (o := .inl (LeanHypothetical.rowOp 4)) (Γ := n) i (mkRowSlot 4 0) = eqJ f g (.forallE A B) :=
        sig_premise_eq (LeanHypothetical.rowOp 4) i (mkRowSlot 4 0) (by
          show readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "f") (LeanHypothetical.fv "g") (LeanHypothetical.piP (LeanHypothetical.fv "A") "B")) = _
          simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
            LeanHypothetical.readExpr_pi_nil, hf, hg, hA, hB, Option.bind_some, Option.map_some])
      have hp1 : σ.premise (o := .inl (LeanHypothetical.rowOp 4)) (Γ := n) i (mkRowSlot 4 1) = eqJ a c' A :=
        sig_premise_eq (LeanHypothetical.rowOp 4) i (mkRowSlot 4 1) (by
          show readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "a") (LeanHypothetical.fv "c") (LeanHypothetical.fv "A")) = _
          simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
            ha, hc', hA, Option.bind_some, Option.map_some])
      have hgoal : (c.openJ U j).instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign) =
          mkClaimJ (Γ := c.objCtx) (tEq (tNum U) c.scopeTerm (tApp (c.encExpr f) (c.encExpr a))
            (tApp (c.encExpr g) (c.encExpr c')) (c.encExpr (B.inst a))) := by
        rw [hj, c.inst_openJ_eqJ]; rfl
      refine hgoal.symm ▸ fire_appEq U (A := c.encExpr A) (B := encExprEnv (pushEnv c.varEnv) B)
        (.prem ⟨mkRowSlot 4 0, ⟨?_⟩⟩) (.prem ⟨mkRowSlot 4 1, ⟨?_⟩⟩)
        (substInstWeakenDerivFrom c.varEnv B a)
      · refine (congrArg (fun j' => (c.weakenDummy.openJ U j').instantiate (copair S_world (idAssign (emptyFrame S_world)) c.weakenDummy.scopeAssign)) hp0).trans ?_
        rw [c.weakenDummy.inst_openJ_eqJ, c.scopeTerm_weakenDummy,
          c.encExpr_weakenDummy f, c.encExpr_weakenDummy g, c.encExpr_weakenDummy (.forallE A B)]
        rfl
      · refine (congrArg (fun j' => (c.weakenDummy.openJ U j').instantiate (copair S_world (idAssign (emptyFrame S_world)) c.weakenDummy.scopeAssign)) hp1).trans ?_
        rw [c.weakenDummy.inst_openJ_eqJ, c.scopeTerm_weakenDummy,
          c.encExpr_weakenDummy a, c.encExpr_weakenDummy c', c.encExpr_weakenDummy A]
        rfl
  | k + 5, _, hk5, _ => False.elim (by omega)

def leanRealizeRow5to8 (env : VEnv) (U base : Nat) (hs : List Term)
    (hready : ∀ f ∈ hs, WorldHypReady (pubCtx base) f)
    {n : Nat} {Hs : List LJ} {j : LJ} (c : LeanCtx base n Hs) :
    (k : Nat) → (hk : k < leanRows.length) → (hklo : 5 ≤ k) → (hkhi : k < 9) →
    (i : (LeanLogicSource.theory (envCited env hs) U leanRows).Inst (Γ := n) (.inl ⟨k, hk⟩) j) →
    DerivFrom (G_LeanAlpha (hypsJOfFacts base hs hready)) (emptyFrame S_world)
      (fun k' =>
        (s : (LeanLogicSource.theory (envCited env hs) U leanRows).Slot (.inl ⟨k, hk⟩)) ×
          PLift (((leanSlotCtx env U base hs c i s).openJ U
              ((LeanLogicSource.theory (envCited env hs) U leanRows).premise (Γ := n) i s)).instantiate
            (copair S_world (idAssign (emptyFrame S_world))
              (leanSlotCtx env U base hs c i s).scopeAssign) = k'))
      ((c.openJ U j).instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign))
  | 5, _, _, _, i => by
      -- Rule 5: Lam
      let σ := LeanLogicSource.theory (envCited env hs) U leanRows
      have hinfo : (formalE i.assign "A").isSome = true ∧ (formalE i.assign "C").isSome = true ∧
          (formalL i.assign "u").isSome = true ∧ (formal1 i.assign "b").isSome = true ∧
          (formal1 i.assign "d").isSome = true ∧ (formal1 i.assign "B").isSome = true := by
        have hc : readCall model leanDecls [] i.assign
            (LeanHypothetical.eqC (LeanHypothetical.lamP (LeanHypothetical.fv "A") "b")
              (LeanHypothetical.lamP (LeanHypothetical.fv "C") "d")
              (LeanHypothetical.piP (LeanHypothetical.fv "A") "B")) = some j := i.concl
        simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_lam_nil,
          LeanHypothetical.readExpr_pi_nil, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
        obtain ⟨_, ⟨A, hA, b, hb, _⟩, _, ⟨C, hC, d, hd, _⟩, _, ⟨_, _, B, hB, _⟩, _⟩ := hc
        have hr0 := i.premises (slots leanRows[LeanHypothetical.rowOp 5])[mkRowSlot 5 0] (List.getElem_mem _)
        change (readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "A") (LeanHypothetical.fv "C") (LeanHypothetical.sortP (LeanHypothetical.fv "u")))).isSome = true at hr0
        simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
          LeanHypothetical.readExpr_sort, LeanHypothetical.readLevel_fv, hA, hC, Option.bind_some] at hr0
        cases hu : formalL i.assign "u" with
        | none => simp [hu] at hr0
        | some u =>
            exact ⟨formalE_isSome_of_eq hA, formalE_isSome_of_eq hC, rfl,
              formal1_isSome_of_eq hb, formal1_isSome_of_eq hd, formal1_isSome_of_eq hB⟩
      let A := (formalE i.assign "A").get (binderA_isSome_lam i)
      let C := (formalE i.assign "C").get hinfo.2.1
      let u := (formalL i.assign "u").get hinfo.2.2.1
      let b := (formal1 i.assign "b").get hinfo.2.2.2.1
      let d := (formal1 i.assign "d").get hinfo.2.2.2.2.1
      let B := (formal1 i.assign "B").get hinfo.2.2.2.2.2
      have hA : formalE i.assign "A" = some A := (Option.some_get (binderA_isSome_lam i)).symm
      have hC : formalE i.assign "C" = some C := (Option.some_get hinfo.2.1).symm
      have hu : formalL i.assign "u" = some u := (Option.some_get hinfo.2.2.1).symm
      have hb : formal1 i.assign "b" = some b := (Option.some_get hinfo.2.2.2.1).symm
      have hd : formal1 i.assign "d" = some d := (Option.some_get hinfo.2.2.2.2.1).symm
      have hB : formal1 i.assign "B" = some B := (Option.some_get hinfo.2.2.2.2.2).symm
      have hj : j = eqJ (.lam A b) (.lam C d) (.forallE A B) := by
        have hc : readCall model leanDecls [] i.assign
            (LeanHypothetical.eqC (LeanHypothetical.lamP (LeanHypothetical.fv "A") "b")
              (LeanHypothetical.lamP (LeanHypothetical.fv "C") "d")
              (LeanHypothetical.piP (LeanHypothetical.fv "A") "B")) = some j := i.concl
        simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_lam_nil,
          LeanHypothetical.readExpr_pi_nil, hA, hC, hb, hd, hB, Option.bind_some, Option.map_some,
          Option.some.injEq] at hc
        exact hc.symm
      have hp0 : σ.premise (o := .inl (LeanHypothetical.rowOp 5)) (Γ := n) i (mkRowSlot 5 0) = eqJ A C (.sort u) :=
        sig_premise_eq (LeanHypothetical.rowOp 5) i (mkRowSlot 5 0) (by
          show readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "A") (LeanHypothetical.fv "C") (LeanHypothetical.sortP (LeanHypothetical.fv "u"))) = _
          simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
            LeanHypothetical.readExpr_sort, LeanHypothetical.readLevel_fv, hA, hC, hu,
            Option.bind_some, Option.map_some])
      have hp1 : σ.premise (o := .inl (LeanHypothetical.rowOp 5)) (Γ := n) i (mkRowSlot 5 1) = eqJ b d B :=
        sig_premise_eq (LeanHypothetical.rowOp 5) i (mkRowSlot 5 1) (by
          show readCall model leanDecls ["x"] i.assign (LeanHypothetical.eqC (LeanHypothetical.inst "b" (LeanHypothetical.fv "x")) (LeanHypothetical.inst "d" (LeanHypothetical.fv "x")) (LeanHypothetical.inst "B" (LeanHypothetical.fv "x"))) = _
          simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_inst_x, hb, hd, hB,
            Option.bind_some, Option.map_some])
      have hgoal : (c.openJ U j).instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign) =
          mkClaimJ (Γ := c.objCtx) (tEq (tNum U) c.scopeTerm
            (tLam (c.encExpr A) (encExprEnv (pushEnv c.varEnv) b))
            (tLam (c.encExpr C) (encExprEnv (pushEnv c.varEnv) d))
            (tPi (c.encExpr A) (encExprEnv (pushEnv c.varEnv) B))) := by
        rw [hj, c.inst_openJ_eqJ]; rfl
      refine hgoal.symm ▸ fire_lamEq U u (.prem ⟨mkRowSlot 5 0, ⟨?_⟩⟩) (.prem ⟨mkRowSlot 5 1, ⟨?_⟩⟩)
      · refine (congrArg (fun j' => (c.weakenDummy.openJ U j').instantiate (copair S_world (idAssign (emptyFrame S_world)) c.weakenDummy.scopeAssign)) hp0).trans ?_
        rw [c.weakenDummy.inst_openJ_eqJ, c.scopeTerm_weakenDummy,
          c.encExpr_weakenDummy A, c.encExpr_weakenDummy C]
        rfl
      · refine (congrArg (fun j' => ((leanSlotCtx env U base hs c i (mkRowSlot 5 1)).openJ U j').instantiate
            (copair S_world (idAssign (emptyFrame S_world)) (leanSlotCtx env U base hs c i (mkRowSlot 5 1)).scopeAssign)) hp1).trans ?_
        refine (openJ_cast_ctx U
          (binderAssumes_eq (env := envCited env hs) (U := U) (n := n) i (mkRowSlot 5 1) rfl rfl
            (Option.some_get (binderA_isSome_lam i)).symm Hs)
          (c.pushBinder A) (eqJ b d B)).trans ?_
        rw [(c.pushBinder A).inst_openJ_eqJ, c.scopeTerm_pushBinder,
          c.encExpr_pushBinder A b, c.encExpr_pushBinder A d, c.encExpr_pushBinder A B]
        rfl
  | 6, _, _, _, i => by
      -- Rule 6: Pi
      let σ := LeanLogicSource.theory (envCited env hs) U leanRows
      have hinfo : (formalE i.assign "A").isSome = true ∧ (formalE i.assign "C").isSome = true ∧
          (formalL i.assign "u").isSome = true ∧ (formalL i.assign "v").isSome = true ∧
          (formal1 i.assign "b").isSome = true ∧ (formal1 i.assign "d").isSome = true := by
        have hc : readCall model leanDecls [] i.assign
            (LeanHypothetical.eqC (LeanHypothetical.piP (LeanHypothetical.fv "A") "b")
              (LeanHypothetical.piP (LeanHypothetical.fv "C") "d")
              (LeanHypothetical.sortP (LeanHypothetical.ap "lean:imax"
                [LeanHypothetical.fv "u", LeanHypothetical.fv "v"]))) = some j := i.concl
        simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_pi_nil,
          LeanHypothetical.readExpr_sort, LeanHypothetical.readLevel_imax, LeanHypothetical.readLevel_fv,
          Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
        obtain ⟨_, ⟨A, hA, b, hb, _⟩, _, ⟨C, hC, d, hd, _⟩, _, ⟨_, ⟨u, hu, v, hv, _⟩, _⟩, _⟩ := hc
        exact ⟨formalE_isSome_of_eq hA, formalE_isSome_of_eq hC, formalL_isSome_of_eq hu,
          formalL_isSome_of_eq hv, formal1_isSome_of_eq hb, formal1_isSome_of_eq hd⟩
      let A := (formalE i.assign "A").get (binderA_isSome_pi i)
      let C := (formalE i.assign "C").get hinfo.2.1
      let u := (formalL i.assign "u").get hinfo.2.2.1
      let v := (formalL i.assign "v").get hinfo.2.2.2.1
      let b := (formal1 i.assign "b").get hinfo.2.2.2.2.1
      let d := (formal1 i.assign "d").get hinfo.2.2.2.2.2
      have hA : formalE i.assign "A" = some A := (Option.some_get (binderA_isSome_pi i)).symm
      have hC : formalE i.assign "C" = some C := (Option.some_get hinfo.2.1).symm
      have hu : formalL i.assign "u" = some u := (Option.some_get hinfo.2.2.1).symm
      have hv : formalL i.assign "v" = some v := (Option.some_get hinfo.2.2.2.1).symm
      have hb : formal1 i.assign "b" = some b := (Option.some_get hinfo.2.2.2.2.1).symm
      have hd : formal1 i.assign "d" = some d := (Option.some_get hinfo.2.2.2.2.2).symm
      have hj : j = eqJ (.forallE A b) (.forallE C d) (.sort (.imax u v)) := by
        have hc : readCall model leanDecls [] i.assign
            (LeanHypothetical.eqC (LeanHypothetical.piP (LeanHypothetical.fv "A") "b")
              (LeanHypothetical.piP (LeanHypothetical.fv "C") "d")
              (LeanHypothetical.sortP (LeanHypothetical.ap "lean:imax"
                [LeanHypothetical.fv "u", LeanHypothetical.fv "v"]))) = some j := i.concl
        simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_pi_nil,
          LeanHypothetical.readExpr_sort, LeanHypothetical.readLevel_imax, LeanHypothetical.readLevel_fv,
          hA, hC, hu, hv, hb, hd, Option.bind_some, Option.map_some, Option.some.injEq] at hc
        exact hc.symm
      have hp0 : σ.premise (o := .inl (LeanHypothetical.rowOp 6)) (Γ := n) i (mkRowSlot 6 0) = eqJ A C (.sort u) :=
        sig_premise_eq (LeanHypothetical.rowOp 6) i (mkRowSlot 6 0) (by
          show readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "A") (LeanHypothetical.fv "C") (LeanHypothetical.sortP (LeanHypothetical.fv "u"))) = _
          simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
            LeanHypothetical.readExpr_sort, LeanHypothetical.readLevel_fv, hA, hC, hu,
            Option.bind_some, Option.map_some])
      have hp1 : σ.premise (o := .inl (LeanHypothetical.rowOp 6)) (Γ := n) i (mkRowSlot 6 1) = eqJ b d (.sort v) :=
        sig_premise_eq (LeanHypothetical.rowOp 6) i (mkRowSlot 6 1) (by
          show readCall model leanDecls ["x"] i.assign (LeanHypothetical.eqC (LeanHypothetical.inst "b" (LeanHypothetical.fv "x")) (LeanHypothetical.inst "d" (LeanHypothetical.fv "x")) (LeanHypothetical.sortP (LeanHypothetical.fv "v"))) = _
          simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_inst_x,
            LeanHypothetical.readExpr_sort, LeanHypothetical.readLevel_fv, hb, hd, hv,
            Option.bind_some, Option.map_some])
      have hgoal : (c.openJ U j).instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign) =
          mkClaimJ (Γ := c.objCtx) (tEq (tNum U) c.scopeTerm
            (tPi (c.encExpr A) (encExprEnv (pushEnv c.varEnv) b))
            (tPi (c.encExpr C) (encExprEnv (pushEnv c.varEnv) d))
            (tUniv (tImax (tLevel u) (tLevel v)))) := by
        rw [hj, c.inst_openJ_eqJ]; rfl
      refine hgoal.symm ▸ fire_piEq U u v (.prem ⟨mkRowSlot 6 0, ⟨?_⟩⟩) (.prem ⟨mkRowSlot 6 1, ⟨?_⟩⟩)
      · refine (congrArg (fun j' => (c.weakenDummy.openJ U j').instantiate (copair S_world (idAssign (emptyFrame S_world)) c.weakenDummy.scopeAssign)) hp0).trans ?_
        rw [c.weakenDummy.inst_openJ_eqJ, c.scopeTerm_weakenDummy,
          c.encExpr_weakenDummy A, c.encExpr_weakenDummy C]
        rfl
      · refine (congrArg (fun j' => ((leanSlotCtx env U base hs c i (mkRowSlot 6 1)).openJ U j').instantiate
            (copair S_world (idAssign (emptyFrame S_world)) (leanSlotCtx env U base hs c i (mkRowSlot 6 1)).scopeAssign)) hp1).trans ?_
        refine (openJ_cast_ctx U
          (binderAssumes_eq (env := envCited env hs) (U := U) (n := n) i (mkRowSlot 6 1) rfl rfl
            (Option.some_get (binderA_isSome_pi i)).symm Hs)
          (c.pushBinder A) (eqJ b d (.sort v))).trans ?_
        rw [(c.pushBinder A).inst_openJ_eqJ, c.scopeTerm_pushBinder,
          c.encExpr_pushBinder A b, c.encExpr_pushBinder A d]
        rfl
  | 7, _, _, _, i => by
      -- Rule 7: Conv
      let σ := LeanLogicSource.theory (envCited env hs) U leanRows
      have hinfo : (formalE i.assign "A").isSome = true ∧ (formalE i.assign "B").isSome = true ∧
          (formalL i.assign "u").isSome = true ∧ (formalE i.assign "e").isSome = true ∧
          (formalE i.assign "f").isSome = true := by
        have hc : readCall model leanDecls [] i.assign
            (LeanHypothetical.eqC (LeanHypothetical.fv "e") (LeanHypothetical.fv "f") (LeanHypothetical.fv "B")) = some j := i.concl
        simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
          Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
        obtain ⟨e, he, f, hf, B, hB, _⟩ := hc
        have hr1 := i.premises (slots leanRows[LeanHypothetical.rowOp 7])[mkRowSlot 7 1] (List.getElem_mem _)
        change (readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "e") (LeanHypothetical.fv "f") (LeanHypothetical.fv "A"))).isSome = true at hr1
        simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil, he, hf,
          Option.bind_some] at hr1
        cases hA : formalE i.assign "A" with
        | none => simp [hA] at hr1
        | some A =>
            have hr0 := i.premises (slots leanRows[LeanHypothetical.rowOp 7])[mkRowSlot 7 0] (List.getElem_mem _)
            change (readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "A") (LeanHypothetical.fv "B") (LeanHypothetical.sortP (LeanHypothetical.fv "u")))).isSome = true at hr0
            simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
              LeanHypothetical.readExpr_sort, LeanHypothetical.readLevel_fv, hA, hB, Option.bind_some] at hr0
            cases hu : formalL i.assign "u" with
            | none => simp [hu] at hr0
            | some u =>
                exact ⟨rfl, formalE_isSome_of_eq hB, rfl,
                  formalE_isSome_of_eq he, formalE_isSome_of_eq hf⟩
      let A := (formalE i.assign "A").get hinfo.1
      let B := (formalE i.assign "B").get hinfo.2.1
      let u := (formalL i.assign "u").get hinfo.2.2.1
      let e := (formalE i.assign "e").get hinfo.2.2.2.1
      let f := (formalE i.assign "f").get hinfo.2.2.2.2
      have hA : formalE i.assign "A" = some A := (Option.some_get hinfo.1).symm
      have hB : formalE i.assign "B" = some B := (Option.some_get hinfo.2.1).symm
      have hu : formalL i.assign "u" = some u := (Option.some_get hinfo.2.2.1).symm
      have he : formalE i.assign "e" = some e := (Option.some_get hinfo.2.2.2.1).symm
      have hf : formalE i.assign "f" = some f := (Option.some_get hinfo.2.2.2.2).symm
      have hj : j = eqJ e f B := by
        have hc : readCall model leanDecls [] i.assign
            (LeanHypothetical.eqC (LeanHypothetical.fv "e") (LeanHypothetical.fv "f") (LeanHypothetical.fv "B")) = some j := i.concl
        simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
          he, hf, hB, Option.bind_some, Option.map_some, Option.some.injEq] at hc
        exact hc.symm
      have hp0 : σ.premise (o := .inl (LeanHypothetical.rowOp 7)) (Γ := n) i (mkRowSlot 7 0) = eqJ A B (.sort u) :=
        sig_premise_eq (LeanHypothetical.rowOp 7) i (mkRowSlot 7 0) (by
          show readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "A") (LeanHypothetical.fv "B") (LeanHypothetical.sortP (LeanHypothetical.fv "u"))) = _
          simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
            LeanHypothetical.readExpr_sort, LeanHypothetical.readLevel_fv, hA, hB, hu,
            Option.bind_some, Option.map_some])
      have hp1 : σ.premise (o := .inl (LeanHypothetical.rowOp 7)) (Γ := n) i (mkRowSlot 7 1) = eqJ e f A :=
        sig_premise_eq (LeanHypothetical.rowOp 7) i (mkRowSlot 7 1) (by
          show readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "e") (LeanHypothetical.fv "f") (LeanHypothetical.fv "A")) = _
          simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
            he, hf, hA, Option.bind_some, Option.map_some])
      have hgoal : (c.openJ U j).instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign) =
          mkClaimJ (Γ := c.objCtx) (tEq (tNum U) c.scopeTerm (c.encExpr e) (c.encExpr f) (c.encExpr B)) := by
        rw [hj, c.inst_openJ_eqJ]
      refine hgoal.symm ▸ fire_conv (A := c.encExpr A) (u := tLevel u)
        (.prem ⟨mkRowSlot 7 0, ⟨?_⟩⟩) (.prem ⟨mkRowSlot 7 1, ⟨?_⟩⟩)
      · exact (congrArg (fun j' => (c.openJ U j').instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign)) hp0).trans
          (c.inst_openJ_eqJ U A B (.sort u))
      · exact (congrArg (fun j' => (c.openJ U j').instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign)) hp1).trans
          (c.inst_openJ_eqJ U e f A)
  | 8, _, _, _, i => by
      -- Rule 8: Beta
      let σ := LeanLogicSource.theory (envCited env hs) U leanRows
      have hinfo : (formalE i.assign "A").isSome = true ∧ (formal1 i.assign "e").isSome = true ∧
          (formal1 i.assign "B").isSome = true ∧ (formalE i.assign "a").isSome = true := by
        have hc : readCall model leanDecls [] i.assign
            (LeanHypothetical.eqC
              (LeanHypothetical.ap "lean:app" [LeanHypothetical.lamP (LeanHypothetical.fv "A") "e", LeanHypothetical.fv "a"])
              (LeanHypothetical.inst "e" (LeanHypothetical.fv "a"))
              (LeanHypothetical.inst "B" (LeanHypothetical.fv "a"))) = some j := i.concl
        simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_app,
          LeanHypothetical.readExpr_lam_nil, LeanHypothetical.readExpr_inst_nil,
          LeanHypothetical.readExpr_fv_nil, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
        obtain ⟨_, ⟨_, ⟨A, hA, e, he, _⟩, a, ha, _⟩, _, _, _, ⟨B, hB, _, _, _⟩, _⟩ := hc
        exact ⟨formalE_isSome_of_eq hA, formal1_isSome_of_eq he, formal1_isSome_of_eq hB,
          formalE_isSome_of_eq ha⟩
      let A := (formalE i.assign "A").get (binderA_isSome_beta i)
      let e := (formal1 i.assign "e").get hinfo.2.1
      let B := (formal1 i.assign "B").get hinfo.2.2.1
      let a := (formalE i.assign "a").get hinfo.2.2.2
      have hA : formalE i.assign "A" = some A := (Option.some_get (binderA_isSome_beta i)).symm
      have he : formal1 i.assign "e" = some e := (Option.some_get hinfo.2.1).symm
      have hB : formal1 i.assign "B" = some B := (Option.some_get hinfo.2.2.1).symm
      have ha : formalE i.assign "a" = some a := (Option.some_get hinfo.2.2.2).symm
      have hj : j = eqJ (.app (.lam A e) a) (e.inst a) (B.inst a) := by
        have hc : readCall model leanDecls [] i.assign
            (LeanHypothetical.eqC
              (LeanHypothetical.ap "lean:app" [LeanHypothetical.lamP (LeanHypothetical.fv "A") "e", LeanHypothetical.fv "a"])
              (LeanHypothetical.inst "e" (LeanHypothetical.fv "a"))
              (LeanHypothetical.inst "B" (LeanHypothetical.fv "a"))) = some j := i.concl
        simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_app,
          LeanHypothetical.readExpr_lam_nil, LeanHypothetical.readExpr_inst_nil,
          LeanHypothetical.readExpr_fv_nil, hA, he, hB, ha, Option.bind_some, Option.map_some,
          Option.some.injEq] at hc
        exact hc.symm
      have hp0 : σ.premise (o := .inl (LeanHypothetical.rowOp 8)) (Γ := n) i (mkRowSlot 8 0) = eqJ e e B :=
        sig_premise_eq (LeanHypothetical.rowOp 8) i (mkRowSlot 8 0) (by
          show readCall model leanDecls ["x"] i.assign (LeanHypothetical.eqC (LeanHypothetical.inst "e" (LeanHypothetical.fv "x")) (LeanHypothetical.inst "e" (LeanHypothetical.fv "x")) (LeanHypothetical.inst "B" (LeanHypothetical.fv "x"))) = _
          simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_inst_x, he, hB,
            Option.bind_some, Option.map_some])
      have hp1 : σ.premise (o := .inl (LeanHypothetical.rowOp 8)) (Γ := n) i (mkRowSlot 8 1) = eqJ a a A :=
        sig_premise_eq (LeanHypothetical.rowOp 8) i (mkRowSlot 8 1) (by
          show readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "a") (LeanHypothetical.fv "a") (LeanHypothetical.fv "A")) = _
          simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil, ha, hA,
            Option.bind_some, Option.map_some])
      have hgoal : (c.openJ U j).instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign) =
          mkClaimJ (Γ := c.objCtx) (tEq (tNum U) c.scopeTerm
            (tApp (tLam (c.encExpr A) (encExprEnv (pushEnv c.varEnv) e)) (c.encExpr a))
            (c.encExpr (e.inst a)) (c.encExpr (B.inst a))) := by
        rw [hj, c.inst_openJ_eqJ]; rfl
      refine hgoal.symm ▸ fire_beta U (B := encExprEnv (pushEnv c.varEnv) B)
        (.prem ⟨mkRowSlot 8 0, ⟨?_⟩⟩) (.prem ⟨mkRowSlot 8 1, ⟨?_⟩⟩)
        (substInstWeakenDerivFrom c.varEnv e a) (substInstWeakenDerivFrom c.varEnv B a)
      · refine (congrArg (fun j' => ((leanSlotCtx env U base hs c i (mkRowSlot 8 0)).openJ U j').instantiate
            (copair S_world (idAssign (emptyFrame S_world)) (leanSlotCtx env U base hs c i (mkRowSlot 8 0)).scopeAssign)) hp0).trans ?_
        refine (openJ_cast_ctx U
          (binderAssumes_eq (env := envCited env hs) (U := U) (n := n) i (mkRowSlot 8 0) rfl rfl
            (Option.some_get (binderA_isSome_beta i)).symm Hs)
          (c.pushBinder A) (eqJ e e B)).trans ?_
        rw [(c.pushBinder A).inst_openJ_eqJ, c.scopeTerm_pushBinder,
          c.encExpr_pushBinder A e, c.encExpr_pushBinder A B]
        rfl
      · refine (congrArg (fun j' => (c.weakenDummy.openJ U j').instantiate (copair S_world (idAssign (emptyFrame S_world)) c.weakenDummy.scopeAssign)) hp1).trans ?_
        rw [c.weakenDummy.inst_openJ_eqJ, c.scopeTerm_weakenDummy,
          c.encExpr_weakenDummy a, c.encExpr_weakenDummy A]
        rfl
  | 0, _, hklo, _, _ | 1, _, hklo, _, _ | 2, _, hklo, _, _ | 3, _, hklo, _, _ | 4, _, hklo, _, _ =>
      False.elim (by omega)
  | k + 9, _, _, hkhi, _ => False.elim (by omega)

def leanRealizeRow9to10 (env : VEnv) (U base : Nat) (hs : List Term)
    (hready : ∀ f ∈ hs, WorldHypReady (pubCtx base) f)
    {n : Nat} {Hs : List LJ} {j : LJ} (c : LeanCtx base n Hs) :
    (k : Nat) → (hk : k < leanRows.length) → (hklo : 9 ≤ k) →
    (i : (LeanLogicSource.theory (envCited env hs) U leanRows).Inst (Γ := n) (.inl ⟨k, hk⟩) j) →
    DerivFrom (G_LeanAlpha (hypsJOfFacts base hs hready)) (emptyFrame S_world)
      (fun k' =>
        (s : (LeanLogicSource.theory (envCited env hs) U leanRows).Slot (.inl ⟨k, hk⟩)) ×
          PLift (((leanSlotCtx env U base hs c i s).openJ U
              ((LeanLogicSource.theory (envCited env hs) U leanRows).premise (Γ := n) i s)).instantiate
            (copair S_world (idAssign (emptyFrame S_world))
              (leanSlotCtx env U base hs c i s).scopeAssign) = k'))
      ((c.openJ U j).instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign))
  | 9, _, _, i => by
      -- Rule 9: Eta
      let σ := LeanLogicSource.theory (envCited env hs) U leanRows
      have hinfo : (formalE i.assign "e").isSome = true ∧
          (formalE i.assign "A").isSome = true ∧ (formal1 i.assign "B").isSome = true := by
        have hc : readCall model leanDecls [] i.assign
            (LeanHypothetical.eqC
              (LeanHypothetical.ap "lean:lam" [LeanHypothetical.fv "A",
                LeanHypothetical.bind "x" (LeanHypothetical.ap "lean:app" [LeanHypothetical.fv "e", LeanHypothetical.fv "x"])])
              (LeanHypothetical.fv "e")
              (LeanHypothetical.piP (LeanHypothetical.fv "A") "B")) = some j := i.concl
        simp only [LeanHypothetical.readCall_eqC,
          LeanHypothetical.readExpr_eta _ "A" "e" (by decide),
          LeanHypothetical.readExpr_fv_nil, LeanHypothetical.readExpr_pi_nil,
          Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
        obtain ⟨_, ⟨A, hA, e, he, _⟩, _, _, _, ⟨_, _, B, hB, _⟩, _⟩ := hc
        exact ⟨formalE_isSome_of_eq he, formalE_isSome_of_eq hA, formal1_isSome_of_eq hB⟩
      let e := (formalE i.assign "e").get hinfo.1
      let A := (formalE i.assign "A").get hinfo.2.1
      let B := (formal1 i.assign "B").get hinfo.2.2
      have he : formalE i.assign "e" = some e := (Option.some_get hinfo.1).symm
      have hA : formalE i.assign "A" = some A := (Option.some_get hinfo.2.1).symm
      have hB : formal1 i.assign "B" = some B := (Option.some_get hinfo.2.2).symm
      have hj : j = eqJ (.lam A (.app e.lift (.bvar 0))) e (.forallE A B) := by
        have hc : readCall model leanDecls [] i.assign
            (LeanHypothetical.eqC
              (LeanHypothetical.ap "lean:lam" [LeanHypothetical.fv "A",
                LeanHypothetical.bind "x" (LeanHypothetical.ap "lean:app" [LeanHypothetical.fv "e", LeanHypothetical.fv "x"])])
              (LeanHypothetical.fv "e")
              (LeanHypothetical.piP (LeanHypothetical.fv "A") "B")) = some j := i.concl
        simp only [LeanHypothetical.readCall_eqC,
          LeanHypothetical.readExpr_eta _ "A" "e" (by decide),
          LeanHypothetical.readExpr_fv_nil, LeanHypothetical.readExpr_pi_nil,
          he, hA, hB, Option.bind_some, Option.map_some, Option.some.injEq] at hc
        exact hc.symm
      have hp0 : σ.premise (o := .inl (LeanHypothetical.rowOp 9)) (Γ := n) i (mkRowSlot 9 0) = eqJ e e (.forallE A B) :=
        sig_premise_eq (LeanHypothetical.rowOp 9) i (mkRowSlot 9 0) (by
          show readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "e") (LeanHypothetical.fv "e") (LeanHypothetical.piP (LeanHypothetical.fv "A") "B")) = _
          simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
            LeanHypothetical.readExpr_pi_nil, he, hA, hB, Option.bind_some, Option.map_some])
      have heta : c.encExpr (.lam A (.app e.lift (.bvar 0))) =
          tLam (c.encExpr A) (tApp (weaken (S := S_world) (c.encExpr e)) (.var .zero)) := by
        simp only [LeanCtx.encExpr, encExprEnv, pushEnv, encExprEnv_lift]
      have hgoal : (c.openJ U j).instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign) =
          mkClaimJ (Γ := c.objCtx) (tEq (tNum U) c.scopeTerm
            (tLam (c.encExpr A) (tApp (weaken (S := S_world) (c.encExpr e)) (.var .zero)))
            (c.encExpr e) (tPi (c.encExpr A) (encExprEnv (pushEnv c.varEnv) B))) := by
        rw [hj, c.inst_openJ_eqJ, heta]; rfl
      refine hgoal.symm ▸ fire_eta U (.prem ⟨mkRowSlot 9 0, ⟨?_⟩⟩)
      refine (congrArg (fun j' => (c.weakenDummy.openJ U j').instantiate (copair S_world (idAssign (emptyFrame S_world)) c.weakenDummy.scopeAssign)) hp0).trans ?_
      rw [c.weakenDummy.inst_openJ_eqJ, c.scopeTerm_weakenDummy,
        c.encExpr_weakenDummy e, c.encExpr_weakenDummy (.forallE A B)]
      rfl
  | 10, _, _, i => by
      -- Rule 10: ProofIrrel
      let σ := LeanLogicSource.theory (envCited env hs) U leanRows
      have hinfo : (formalE i.assign "p").isSome = true ∧
          (formalE i.assign "h").isSome = true ∧ (formalE i.assign "k").isSome = true := by
        have hc : readCall model leanDecls [] i.assign
            (LeanHypothetical.eqC (LeanHypothetical.fv "h") (LeanHypothetical.fv "k") (LeanHypothetical.fv "p")) = some j := i.concl
        simp only [LeanHypothetical.readCall_eqC,
          LeanHypothetical.readExpr_fv_nil, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
        obtain ⟨h, hh, k, hk, p, hp, _⟩ := hc
        exact ⟨formalE_isSome_of_eq hp, formalE_isSome_of_eq hh, formalE_isSome_of_eq hk⟩
      let p := (formalE i.assign "p").get hinfo.1
      let h := (formalE i.assign "h").get hinfo.2.1
      let k := (formalE i.assign "k").get hinfo.2.2
      have hp : formalE i.assign "p" = some p := (Option.some_get hinfo.1).symm
      have hh : formalE i.assign "h" = some h := (Option.some_get hinfo.2.1).symm
      have hk : formalE i.assign "k" = some k := (Option.some_get hinfo.2.2).symm
      have hj : j = eqJ h k p := by
        have hc : readCall model leanDecls [] i.assign
            (LeanHypothetical.eqC (LeanHypothetical.fv "h") (LeanHypothetical.fv "k") (LeanHypothetical.fv "p")) = some j := i.concl
        simp only [LeanHypothetical.readCall_eqC,
          LeanHypothetical.readExpr_fv_nil, hp, hh, hk, Option.bind_some, Option.map_some,
          Option.some.injEq] at hc
        exact hc.symm
      have hp0 : σ.premise (o := .inl (LeanHypothetical.rowOp 10)) (Γ := n) i (mkRowSlot 10 0) = eqJ p p (.sort .zero) :=
        sig_premise_eq (LeanHypothetical.rowOp 10) i (mkRowSlot 10 0) (by
          show readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "p") (LeanHypothetical.fv "p") (LeanHypothetical.sortP (LeanHypothetical.ap "lean:zero" []))) = _
          simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil,
            LeanHypothetical.readExpr_sort, LeanHypothetical.readLevel_zero, hp,
            Option.bind_some, Option.map_some])
      have hp1 : σ.premise (o := .inl (LeanHypothetical.rowOp 10)) (Γ := n) i (mkRowSlot 10 1) = eqJ h h p :=
        sig_premise_eq (LeanHypothetical.rowOp 10) i (mkRowSlot 10 1) (by
          show readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "h") (LeanHypothetical.fv "h") (LeanHypothetical.fv "p")) = _
          simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil, hh, hp,
            Option.bind_some, Option.map_some])
      have hp2 : σ.premise (o := .inl (LeanHypothetical.rowOp 10)) (Γ := n) i (mkRowSlot 10 2) = eqJ k k p :=
        sig_premise_eq (LeanHypothetical.rowOp 10) i (mkRowSlot 10 2) (by
          show readCall model leanDecls [] i.assign (LeanHypothetical.eqC (LeanHypothetical.fv "k") (LeanHypothetical.fv "k") (LeanHypothetical.fv "p")) = _
          simp only [LeanHypothetical.readCall_eqC, LeanHypothetical.readExpr_fv_nil, hk, hp,
            Option.bind_some, Option.map_some])
      have hgoal : (c.openJ U j).instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign) =
          mkClaimJ (Γ := c.objCtx) (tEq (tNum U) c.scopeTerm (c.encExpr h) (c.encExpr k) (c.encExpr p)) := by
        rw [hj, c.inst_openJ_eqJ]
      refine hgoal.symm ▸ fire_proofIrrel (.prem ⟨mkRowSlot 10 0, ⟨?_⟩⟩)
        (.prem ⟨mkRowSlot 10 1, ⟨?_⟩⟩) (.prem ⟨mkRowSlot 10 2, ⟨?_⟩⟩)
      · exact (congrArg (fun j' => (c.openJ U j').instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign)) hp0).trans
          (c.inst_openJ_eqJ U p p (.sort .zero))
      · exact (congrArg (fun j' => (c.openJ U j').instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign)) hp1).trans
          (c.inst_openJ_eqJ U h h p)
      · exact (congrArg (fun j' => (c.openJ U j').instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign)) hp2).trans
          (c.inst_openJ_eqJ U k k p)
  | 0, _, hklo, _ | 1, _, hklo, _ | 2, _, hklo, _ | 3, _, hklo, _ | 4, _, hklo, _
  | 5, _, hklo, _ | 6, _, hklo, _ | 7, _, hklo, _ | 8, _, hklo, _ => False.elim (by omega)
  | k + 11, hk, _, _ => False.elim (by have : k + 11 < 11 := hk; omega)

def leanRealizeEnv (env : VEnv) (U base : Nat) (hs : List Term)
    (hready : ∀ f ∈ hs, WorldHypReady (pubCtx base) f)
    {n : Nat} {Hs : List LJ} {j : LJ} (c : LeanCtx base n Hs) :
    (eo : LeanHypothetical.EnvOp) →
    (i : (LeanLogicSource.theory (envCited env hs) U leanRows).Inst (Γ := n) (.inr eo) j) →
    DerivFrom (G_LeanAlpha (hypsJOfFacts base hs hready)) (emptyFrame S_world)
      (fun k' =>
        (s : (LeanLogicSource.theory (envCited env hs) U leanRows).Slot (.inr eo)) ×
          PLift (((leanSlotCtx env U base hs c i s).openJ U
              ((LeanLogicSource.theory (envCited env hs) U leanRows).premise (Γ := n) i s)).instantiate
            (copair S_world (idAssign (emptyFrame S_world))
              (leanSlotCtx env U base hs c i s).scopeAssign) = k'))
      ((c.openJ U j).instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign))
  | .const cn k, ⟨(ci, ls, ms), ⟨hconst, hcl, huv, hls, hms, hjeq⟩⟩ => by
      -- Rule 12: EnvOp.const
      have hmem : declarationApart cn ci ∈ hs := by
        simp only [envCited] at hconst
        cases he : env.constants cn with
        | none => simp [he] at hconst
        | some ci' =>
            simp only [he] at hconst
            split at hconst
            · rename_i hm
              cases hconst
              exact hm
            · cases hconst
      have hgoal : (c.openJ U j).instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign) =
          mkClaimJ (Γ := c.objCtx) (tEq (tNum U) c.scopeTerm
            (tConst (tName cn) (tLevels ls)) (tConst (tName cn) (tLevels ms))
            (encExprClosed c.objCtx (ci.type.instL ls))) := by
        rw [hjeq, c.inst_openJ_eqJ, c.encExpr_closed0 hcl.instL]; rfl
      refine hgoal.symm ▸ fire_constEq (citeDeclaration hready c hcl hmem) ?_
        (instExprClosedDerivFrom (hypsJ := hypsJOfFacts base hs hready) c.objCtx ls ci.type)
      have hls' : ls.length = k := hls
      have hms' : ms.length = k := hms
      have hnum : tSameLevels (Γ := c.objCtx) (tNum U) (tNum ls.length) (tLevels ls) (tLevels ms) =
          tSameLevels (tNum U) (tNum ci.uvars) (tLevels ls) (tLevels ms) := by
        rw [hls', huv]
      exact (congrArg (mkClaimJ (Γ := c.objCtx)) hnum) ▸
        sameLevelsDerivFrom U ls ms (by omega) fun idx => .prem ⟨⟨idx.val, by omega⟩, ⟨c.inst_openJ_levelJ U _ _⟩⟩
  | .defeq k, ⟨(df, ls), ⟨hdef, hl, hr, ht, huv, hls, hjeq⟩⟩ => by
      -- Rule 13: EnvOp.defeq
      have hgoal : (c.openJ U j).instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign) =
          mkClaimJ (Γ := c.objCtx) (tEq (tNum U) c.scopeTerm
            (encExprClosed c.objCtx (df.lhs.instL ls))
            (encExprClosed c.objCtx (df.rhs.instL ls))
            (encExprClosed c.objCtx (df.type.instL ls))) := by
        rw [hjeq, c.inst_openJ_eqJ, c.encExpr_closed0 hl.instL,
          c.encExpr_closed0 hr.instL, c.encExpr_closed0 ht.instL]
      refine hgoal.symm ▸ fire_extra (citeEquation hready c hl hr ht hdef.2) ?_
        (instExprClosedDerivFrom c.objCtx ls df.lhs)
        (instExprClosedDerivFrom c.objCtx ls df.rhs)
        (instExprClosedDerivFrom c.objCtx ls df.type)
      have hls' : ls.length = k := hls
      have hnum : tSameLevels (Γ := c.objCtx) (tNum U) (tNum ls.length) (tLevels ls) (tLevels ls) =
          tSameLevels (tNum U) (tNum df.uvars) (tLevels ls) (tLevels ls) := by
        rw [hls', huv]
      exact (congrArg (mkClaimJ (Γ := c.objCtx)) hnum) ▸
        sameLevelsDerivFrom U ls ls rfl fun idx => .prem ⟨⟨idx.val, by omega⟩, ⟨c.inst_openJ_levelJ U _ _⟩⟩
  | .level, ⟨(l, m), ⟨hl, hm, heqv, hjeq⟩⟩ => by
      -- Rule 14: EnvOp.level
      have hgoal : (c.openJ U j).instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign) =
          mkClaimJ (Γ := c.objCtx) (tEquiv (tNum U) (tLevel l) (tLevel m)) := by
        rw [hjeq, c.inst_openJ_levelJ]
      exact hgoal.symm ▸ equivDerivFrom c.objCtx U l m hl hm heqv

/-- **Single `TMap` from `LeanLogicSource.theory (envCited env hs) U leanRows` into `G_LeanAlpha`**:
realizes all 11 authored `LeanLogic.module` rules plus `EnvOp.const`, `EnvOp.defeq`, and
`EnvOp.level` ONCE, without flattening binders or duplicating the rules. -/
def leanToMM0TMap (env : VEnv) (U base : Nat) (hs : List Term)
    (hready : ∀ f ∈ hs, WorldHypReady (pubCtx base) f) :
    TMap (LeanLogicSource.theory (envCited env hs) U leanRows) weakening
      (G_LeanAlpha (hypsJOfFacts base hs hready)) (emptyFrame S_world) where
  Ctx n Hs := LeanCtx base n Hs
  objCtx c := c.objCtx
  ctxFrame c := c.scopeFrame
  ctxAssign c := c.scopeAssign
  openJ c j := c.openJ U j
  slotCtx c i s := leanSlotCtx env U base hs c i s
  realizeHyp {n Hs j} c x :=
    let ⟨k, hk, A, hjeq, d⟩ := realizeHypRen (hypsJ := hypsJOfFacts base hs hready)
      (P := fun _ => PEmpty) c (fun _ v => v) renInj_id x
    have hconcl :
        mkClaimJ (Γ := c.objCtx) (tLookup (rename (S := S_world) (fun _ v => v) c.scopeTerm)
          (.var (c.vars ⟨k, hk⟩)) (rename (S := S_world) (fun _ v => v) (c.encExpr A))) =
        (c.openJ U j).instantiate (copair S_world (idAssign (emptyFrame S_world)) c.scopeAssign) := by
      rw [hjeq, c.inst_openJ_lookupJ_bvar U hk A]
      exact congrArg (mkClaimJ (Γ := c.objCtx))
        (congrArg₂ (fun g a => tLookup g (.var (c.vars ⟨k, hk⟩)) a)
          (OSLF.Binding.rename_id c.scopeTerm) (OSLF.Binding.rename_id (c.encExpr A)))
    hconcl ▸ d
  realizeRule {o n Hs j} c i :=
    match o, i with
    | .inl ⟨k, hk⟩, i =>
        if h5 : k < 5 then leanRealizeRow0to4 env U base hs hready c k hk h5 i
        else if h9 : k < 9 then leanRealizeRow5to8 env U base hs hready c k hk (by omega) h9 i
        else leanRealizeRow9to10 env U base hs hready c k hk (by omega) i
    | .inr eo, i => leanRealizeEnv env U base hs hready c eo i

/-! ## Section 4: Statement Alignment, Total Compiler `compileViaTMap`, and End-to-End Theorems -/

/-- The `TMap` target conclusion of `eqJ d.value d.value d.type` at `LeanCtx.emptyCtx base`
is the exact GSLT reading of `ArenaStatement.statementConclusion d`. -/
theorem leanToMM0TMap_statementConclusion
    (env : VEnv) (base : Nat) (hs : List Term)
    (hready : ∀ f ∈ hs, WorldHypReady (pubCtx base) f) (d : ArenaTheorem) :
    ReadsTerm regMap_world (envPub base) (statementConclusion d) claimHead.val
      (tEq (tNum d.levelParams.length) tEmpty
        (encExprClosed (exprCtx base) d.value)
        (encExprClosed (exprCtx base) d.value)
        (encExprClosed (exprCtx base) d.type)) ∧
    (leanToMM0TMap env d.levelParams.length base hs hready).transJ (LeanCtx.emptyCtx base)
      (eqJ d.value d.value d.type) =
      mkClaimJ (Γ := exprCtx base)
        (tEq (tNum d.levelParams.length) tEmpty
          (encExprClosed (exprCtx base) d.value)
          (encExprClosed (exprCtx base) d.value)
          (encExprClosed (exprCtx base) d.type)) := by
  refine ⟨readsTerm_judgmentApart (env := envPub base) rfl d.valueClosed d.valueClosed d.typeClosed, ?_⟩
  refine ((LeanCtx.emptyCtx base).inst_openJ_eqJ d.levelParams.length d.value d.value d.type).trans ?_
  rw [LeanCtx.scopeTerm_empty, LeanCtx.encExpr_empty, LeanCtx.encExpr_empty]
  rfl

/-- **Total verified Lean→MM0 compiler (`extractEq ∘ leanToMM0TMap.transport`)**:
takes any `LeanHypothetical.Derives` (`LeanLogicSource.theory`) derivation covered by
`AllCitedInFacts hs` and extracts a kernel-checked `ProofWitness` with dummy count for the
exact binder-apart `judgmentApart U l r A` statement. -/
def compileViaTMap
    {env : VEnv} {U base : Nat} {hs : List Term}
    (hready : ∀ f ∈ hs, WorldHypReady (pubCtx base) f)
    {l r A : VExpr}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hbl : binderCount l ≤ base) (hbr : binderCount r ≤ base) (hbA : binderCount A ≤ base)
    (deriv : LeanHypothetical.Derives env U (leanSeq [] (eqJ l r A)))
    (hAll : AllCitedInFacts hs deriv) :
    CheckedW (pubCtx base) hs (judgmentApart U l r A) :=
  let tmap := leanToMM0TMap env U base hs hready
  let dGSLT : DerivFrom (G_LeanAlpha (hypsJOfFacts base hs hready)) (emptyFrame S_world)
      (fun _ => PEmpty) (tmap.transJ (LeanCtx.emptyCtx base) (eqJ l r A)) :=
    tmap.transport (restrictCited deriv hAll) (LeanCtx.emptyCtx base)
  have htr :
      tmap.transJ (LeanCtx.emptyCtx base) (eqJ l r A) =
        freezeJudgment ⟨claimHead, exprCtx base,
          .cons (tEq (tNum U) tEmpty
            (encExprClosed (exprCtx base) l)
            (encExprClosed (exprCtx base) r)
            (encExprClosed (exprCtx base) A)) .nil⟩ := by
    refine ((LeanCtx.emptyCtx base).inst_openJ_eqJ U l r A).trans ?_
    rw [LeanCtx.scopeTerm_empty, LeanCtx.encExpr_empty, LeanCtx.encExpr_empty, LeanCtx.encExpr_empty]
    rfl
  GSLTExtract.extractEq
    (pubCtx_wf base) (pubCtx_ground base) (pubCtxReading base) regBijective_world
    (fun () => rfl) regOf_world (pubCtx_regOf_spec base)
    (varOfPub base) (varOfPub_spec base)
    hready (hypsJOfFacts_forall2 base hs hready)
    (pubCtx_world_typed base) (hasType_num U)
    (exprApart_instReady hl hbl).hasType
    (exprApart_instReady hr hbr).hasType
    (exprApart_instReady hA hbA).hasType
    (hd := claimHead)
    (show ReadsTerm regMap_world (envPub base)
      (mkEq world (num U) mkEmpty (exprApart l) (exprApart r) (exprApart A)) claimHead.val
      (tEq (tNum U) tEmpty (encExprClosed (exprCtx base) l)
        (encExprClosed (exprCtx base) r) (encExprClosed (exprCtx base) A)) from
      readsTerm_judgmentApart (env := envPub base) (U := U) rfl hl hr hA)
    (htr ▸ dGSLT)

/-- Executable entry point returning `(proof, numDummies)` from `compileViaTMap`. -/
def compileViaTMapDummies
    {env : VEnv} {U base : Nat} {hs : List Term}
    (hready : ∀ f ∈ hs, WorldHypReady (pubCtx base) f)
    {l r A : VExpr}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hbl : binderCount l ≤ base) (hbr : binderCount r ≤ base) (hbA : binderCount A ≤ base)
    (deriv : LeanHypothetical.Derives env U (leanSeq [] (eqJ l r A)))
    (hAll : AllCitedInFacts hs deriv) :
    Kernel.ProofWitness × Nat :=
  let res := compileViaTMap hready hl hr hA hbl hbr hbA deriv hAll
  DummyCompaction.compactProofWitness (pubCtx base).length res.2.1

/-- Soundness (`ProofWitness.Checks`) of `compileViaTMapDummies` at `pubCtx (base + numDummies)`. -/
theorem compileViaTMap_checks
    {env : VEnv} {U base : Nat} {hs : List Term}
    (hready : ∀ f ∈ hs, WorldHypReady (pubCtx base) f)
    {l r A : VExpr}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hbl : binderCount l ≤ base) (hbr : binderCount r ≤ base) (hbA : binderCount A ≤ base)
    (deriv : LeanHypothetical.Derives env U (leanSeq [] (eqJ l r A)))
    (hAll : AllCitedInFacts hs deriv) :
    let (pf, numDummies) := compileViaTMapDummies hready hl hr hA hbl hbr hbA deriv hAll
    LChecks (pubCtx (base + numDummies)) hs pf (judgmentApart U l r A) := by
  dsimp only [compileViaTMapDummies]
  set res := compileViaTMap hready hl hr hA hbl hbr hbA deriv hAll
  have hregDeps : ∀ (i sr : Nat) (deps : Finset Nat),
      (pubCtx base)[i]? = some (Binder.regular sr deps) → ∀ d ∈ deps, d < (pubCtx base).length := by
    intro i sr deps hi d hd
    cases i with
    | zero =>
        simp only [pubCtx, List.getElem?_cons_zero, Option.some.injEq] at hi
        cases hi; exact absurd hd (Finset.notMem_empty d)
    | succ j =>
        simp only [pubCtx, List.getElem?_cons_succ, List.getElem?_replicate] at hi
        split at hi <;> cases hi
  have hhypsVB : ∀ h ∈ hs, Preterm.VarsBelow (pubCtx base).length h :=
    fun h hm => (derives_hasType_claim_of_worldHyp (hready h hm)).varsBelow
  have hconclVB : Preterm.VarsBelow (pubCtx base).length (judgmentApart U l r A) :=
    (hasType_applyArgs_of_fits td_eq
      (.cons (.regular (pubCtx_world_typed base))
        (.cons (.regular (hasType_num U))
          (.cons (.regular hasType_mkEmpty)
            (.cons (.regular (exprApart_instReady hl hbl).hasType)
              (.cons (.regular (exprApart_instReady hr hbr).hasType)
                (.cons (.regular (exprApart_instReady hA hbA).hasType) .nil))))))).varsBelow
  have hchk0 : Kernel.ProofWitness.Checks leanAlphaTheory.termSignature (fun _ => none)
      leanAlphaTheory.theoremSignature (DummyCompaction.extCtxS (pubCtx base) exprSortIdx res.1)
      hs res.2.1 (judgmentApart U l r A) := by
    simpa [extCtx, DummyCompaction.extCtxS] using res.2.2.down
  have hcmp := DummyCompaction.compactProofWitness_checks hregDeps hhypsVB hconclVB hchk0
  simpa [LChecks, DummyCompaction.extCtxS, pubCtx_append_dummies] using hcmp

/-- Executable `ProofWitness.check = true` guarantee for `compileViaTMapDummies`. -/
theorem compileViaTMap_check_eq_true
    {env : VEnv} {U base : Nat} {hs : List Term}
    (hready : ∀ f ∈ hs, WorldHypReady (pubCtx base) f)
    {l r A : VExpr}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hbl : binderCount l ≤ base) (hbr : binderCount r ≤ base) (hbA : binderCount A ≤ base)
    (deriv : LeanHypothetical.Derives env U (leanSeq [] (eqJ l r A)))
    (hAll : AllCitedInFacts hs deriv) :
    let (pf, numDummies) := compileViaTMapDummies hready hl hr hA hbl hbr hbA deriv hAll
    Kernel.ProofWitness.check leanAlphaTheory.termSignature (fun _ => none)
      leanAlphaTheory.theoremSignature (pubCtx (base + numDummies)) hs pf
      (judgmentApart U l r A) = true := by
  have h := compileViaTMap_checks hready hl hr hA hbl hbr hbA deriv hAll
  exact (Kernel.ProofWitness.check_iff leanAlphaTheory.termSignature (fun _ => none)
    leanAlphaTheory.theoremSignature _ hs _ (judgmentApart U l r A)).mpr h

/-- Literal derivability in `leanAlphaTheory` (`GSLTQuotient.Literal`). -/
theorem compileViaTMap_derives
    {env : VEnv} {U base : Nat} {hs : List Term}
    (hready : ∀ f ∈ hs, WorldHypReady (pubCtx base) f)
    {l r A : VExpr}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hbl : binderCount l ≤ base) (hbr : binderCount r ≤ base) (hbA : binderCount A ≤ base)
    (deriv : LeanHypothetical.Derives env U (leanSeq [] (eqJ l r A)))
    (hAll : AllCitedInFacts hs deriv) :
    GSLTQuotient.Literal leanAlphaTheory (pubCtx base) hs (judgmentApart U l r A) := by
  set res := compileViaTMap hready hl hr hA hbl hbr hbA deriv hAll
  have hder : LDerives (pubCtx base ++ (List.replicate res.1 exprSortIdx).map Binder.bound) hs
      (judgmentApart U l r A) := by
    simpa [extCtx, List.map_replicate] using res.toDerives
  exact (GSLTQuotient.literal_iff leanAlphaTheory_tableWF (pubCtx_wf base)
    (fun h hm => (derives_hasType_claim_of_worldHyp (hready h hm)).varsBelow)
    (hasType_applyArgs_of_fits td_eq
      (.cons (.regular (pubCtx_world_typed base))
        (.cons (.regular (hasType_num U))
          (.cons (.regular hasType_mkEmpty)
            (.cons (.regular (exprApart_instReady hl hbl).hasType)
              (.cons (.regular (exprApart_instReady hr hbr).hasType)
                (.cons (.regular (exprApart_instReady hA hbA).hasType) .nil))))))).varsBelow).mpr
    ⟨List.replicate res.1 exprSortIdx, fun d hd => by
      rw [(List.mem_replicate.mp hd).2]; exact (leanAlpha_dummyAllowed_iff exprSortIdx).mpr rfl, hder⟩

/-- **End-to-end total compilation theorem for `ArenaReconstruct.reconstructTheorem`**:
any reconstructed `ArenaTheorem` derivation against a closed, well-ordered admitted history
automatically compiles through `leanToMM0TMap` + `GSLTExtract.extractEq` into a kernel-checked
`ProofWitness` for `ArenaStatement.statementConclusion d` under its `citedAdmitted` world facts. -/
theorem reconstructTheorem_total_checks
    {hist : List (Lean.Name × VConstant)}
    (hcl : ∀ p ∈ hist, p.2.type.ClosedN 0)
    (hwo : RevWellOrdered hist.reverse)
    {d : ArenaTheorem} {base fuel : Nat}
    (hbv : binderCount d.value ≤ base) (hbt : binderCount d.type ≤ base)
    (hready : ∀ f ∈ (citedAdmitted hist d).map (fun (c, ci) => worldHas c ci),
      WorldHypReady (pubCtx base) f)
    {deriv : LeanHypothetical.Derives (envOfHistory hist) d.levelParams.length
      (leanSeq [] (eqJ d.value d.value d.type))}
    (hok : reconstructTheorem hist hcl d fuel = .ok deriv) :
    let facts := (citedAdmitted hist d).map (fun (c, ci) => worldHas c ci)
    let (pf, numDummies) := compileViaTMapDummies hready d.valueClosed d.valueClosed d.typeClosed
      hbv hbv hbt deriv (reconstructTheorem_allCited hcl hwo hok)
    LChecks (pubCtx (base + numDummies)) facts pf (statementConclusion d) ∧
    Kernel.ProofWitness.check leanAlphaTheory.termSignature (fun _ => none)
      leanAlphaTheory.theoremSignature (pubCtx (base + numDummies)) facts pf
      (statementConclusion d) = true ∧
    GSLTQuotient.Literal leanAlphaTheory (pubCtx base) facts (statementConclusion d) := by
  exact ⟨compileViaTMap_checks hready d.valueClosed d.valueClosed d.typeClosed
      hbv hbv hbt deriv (reconstructTheorem_allCited hcl hwo hok),
    compileViaTMap_check_eq_true hready d.valueClosed d.valueClosed d.typeClosed
      hbv hbv hbt deriv (reconstructTheorem_allCited hcl hwo hok),
    compileViaTMap_derives hready d.valueClosed d.valueClosed d.typeClosed
      hbv hbv hbt deriv (reconstructTheorem_allCited hcl hwo hok)⟩

#print axioms leanToMM0TMap
#print axioms leanToMM0TMap_statementConclusion
#print axioms compileViaTMap
#print axioms compileViaTMap_checks
#print axioms compileViaTMap_check_eq_true
#print axioms compileViaTMap_derives
#print axioms reconstructTheorem_total_checks

end Mettapedia.Languages.MM0.LeanLogic.LeanToMM0TMap



