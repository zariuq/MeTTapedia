module

public import Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct
public import Mettapedia.Languages.MM0.LeanLogic.ReconBudget

/-!
# Linearly-Budgeted Core-Fragment Derivation Reconstructor over `LeanLogicSource`

Wraps the core-fragment `LeanHypothetical.Derives` reconstruction search in the shared linear,
non-refundable step-budget monad (`ReconBudget.CachedBudgetM`) with pre-allocation AST-size
guards (`vexprSizeCapped`, `vexprInstSizeCapped`).

Search strategy (shared with `ProjReconstruct` via `ReconBudget`):
- Per-declaration memoization of `inferDeclB`, `whnfCoreB`, and `whnfB` derivations keyed by
  `(context, term)` in a type-safe `CoreCache` so shared derivations are reused directly by
  `DAGEmitter`.
- Lean-kernel-style lazy-delta `defEqTermB`: early proof irrelevance before unfolding,
  `whnfCoreB` (O(k) inside-out beta spine, recursor `iota`, K-rule, 0-field eta) without
  top-level delta unfolding, then `ReconBudget.decideLazyDelta` (same-head argument comparison
  before unfolding, then `DefHints` priority: `abbrev` > higher `regular` height > `opaque`),
  then structural / function-eta / structure-eta rules.
- Single-type preservation along `whnfCoreLoopB` and `whnfLoopB` reduction chains (no trailing
  `inferDeclB` or redundant `conv` after reduction steps).
- Every produced `CitedDerives` bundles its `AllCitedInFacts hs` witness directly at construction
  time from the declaration's admitted `cited` slice.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.BoundedReconstruct

open Lean4Lean Kernel
open Mettapedia.TypeTheory.TelescopeJudgment (Sequent Var)
open Mettapedia.Logic.TierZero.Adequacy
open Mettapedia.Logic.TierZero.Adequacy.LeanHypothetical
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.LeanLogic
open Mettapedia.Languages.MM0.LeanLogic.SpecTables
open Mettapedia.Languages.MM0.LeanLogic.ApartEncoding
open Mettapedia.Languages.MM0.LeanLogic.ArenaStatement
open Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct
open Mettapedia.Languages.MM0.LeanLogic.ReconBudget

/-! ## Budgeted search monad and pre-allocation `VExpr` size guards -/

/-- Decline reasons for linearly-budgeted core reconstruction, sharing `ReconBudget.BudgetError`. -/
abbrev BoundedDecline := BudgetError Decline

def BoundedDecline.toString (e : BoundedDecline) : String :=
  BudgetError.toString Decline.toString e

/-- Top-level linearly-budgeted search monad for core reconstruction (`ReconBudget.BudgetM`). -/
abbrev ReconM := BudgetM Decline

/-- Bounded AST node count of a `VExpr`, stopping as soon as it exceeds `limit`. -/
def vexprSizeCapped (limit : Nat) : VExpr → Nat
  | .bvar _ | .sort _ | .const _ _ => 1
  | .app f a | .lam f a | .forallE f a =>
      let sf := vexprSizeCapped limit f
      if sf > limit then limit + 1
      else sf + vexprSizeCapped (limit - sf) a + 1

/-- Bounded AST node count of `b.inst a` computed WITHOUT allocating `b.inst a`. -/
def vexprInstSizeCapped (limit argSize depth : Nat) : VExpr → Nat
  | .bvar i => if i == depth then argSize else 1
  | .sort _ | .const _ _ => 1
  | .app f a =>
      let sf := vexprInstSizeCapped limit argSize depth f
      if sf > limit then limit + 1
      else sf + vexprInstSizeCapped (limit - sf) argSize depth a + 1
  | .lam A b | .forallE A b =>
      let sA := vexprInstSizeCapped limit argSize depth A
      if sA > limit then limit + 1
      else sA + vexprInstSizeCapped (limit - sA) argSize (depth + 1) b + 1

def checkExprSize (where_ : String) (e : VExpr)
    (limit : Nat := defaultMaxExprNodes) : ReconM Unit := do
  if vexprSizeCapped limit e > limit then
    throw (.sizeBudgetExhausted s!"expression exceeds {limit} nodes in {where_}")

def checkInstSize (where_ : String) (b a : VExpr)
    (limit : Nat := defaultMaxExprNodes) : ReconM Unit := do
  let sa := vexprSizeCapped limit a
  if sa > limit || vexprInstSizeCapped limit sa 0 b > limit then
    throw (.sizeBudgetExhausted s!"instantiation exceeds {limit} nodes in {where_}")

/-! ## Citation-carrying derivations and type-safe per-declaration cache -/

/-- A `LeanHypothetical.Derives` derivation bundled with its erased `AllCitedInFacts hs` proof. -/
structure CitedDerives (env : VEnv) (U : Nat) (hs : List Term)
    (p : Sequent (Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.judgments model leanDecls)) where
  deriv : LeanHypothetical.Derives env U p
  cited : AllCitedInFacts hs deriv

abbrev CitedInferred (env : VEnv) (U : Nat) (hs : List Term) (Γ : List VExpr) (e : VExpr) :=
  Σ T : VExpr, CitedDerives env U hs (leanSeq Γ (eqJ e e T))

def CitedDerives.castConcl {env : VEnv} {U : Nat} {hs : List Term}
    {Γ : List VExpr} {e₁ e₂ T₁ T₂ : VExpr} (h : T₁ = T₂)
    (d : CitedDerives env U hs (leanSeq Γ (eqJ e₁ e₂ T₁))) :
    CitedDerives env U hs (leanSeq Γ (eqJ e₁ e₂ T₂)) :=
  ⟨h ▸ d.deriv, (allCited_eq_rec_concl h d.deriv).mpr d.cited⟩

def CitedDerives.castLhs {env : VEnv} {U : Nat} {hs : List Term}
    {Γ : List VExpr} {e₁ e₁' e₂ T : VExpr} (h : e₁ = e₁')
    (d : CitedDerives env U hs (leanSeq Γ (eqJ e₁ e₂ T))) :
    CitedDerives env U hs (leanSeq Γ (eqJ e₁' e₂ T)) :=
  ⟨h ▸ d.deriv, (allCited_eq_rec_lhs h d.deriv).mpr d.cited⟩

def CitedDerives.castRhs {env : VEnv} {U : Nat} {hs : List Term}
    {Γ : List VExpr} {e₁ e₂ e₂' T : VExpr} (h : e₂ = e₂')
    (d : CitedDerives env U hs (leanSeq Γ (eqJ e₁ e₂ T))) :
    CitedDerives env U hs (leanSeq Γ (eqJ e₁ e₂' T)) :=
  ⟨h ▸ d.deriv, (allCited_eq_rec_rhs h d.deriv).mpr d.cited⟩

def CitedDerives.var {env : VEnv} {U : Nat} {hs : List Term} {Γ : List VExpr}
    {i : Nat} {A : VExpr} (x : Var (hyps Γ) (lookupJ (.bvar i) A)) :
    CitedDerives env U hs (leanSeq Γ (eqJ (.bvar i) (.bvar i) A)) :=
  ⟨varD x, allCited_varD x⟩

def CitedDerives.symm {env : VEnv} {U : Nat} {hs : List Term} {Γ : List VExpr}
    {a b T : VExpr} (d : CitedDerives env U hs (leanSeq Γ (eqJ a b T))) :
    CitedDerives env U hs (leanSeq Γ (eqJ b a T)) :=
  ⟨symmD d.deriv, allCited_symmD d.cited⟩

def CitedDerives.trans {env : VEnv} {U : Nat} {hs : List Term} {Γ : List VExpr}
    {a b c T : VExpr}
    (d0 : CitedDerives env U hs (leanSeq Γ (eqJ a b T)))
    (d1 : CitedDerives env U hs (leanSeq Γ (eqJ b c T))) :
    CitedDerives env U hs (leanSeq Γ (eqJ a c T)) :=
  ⟨transD d0.deriv d1.deriv, allCited_transD d0.cited d1.cited⟩

def CitedDerives.sortEq {env : VEnv} {U : Nat} {hs : List Term} {Γ : List VExpr}
    {l m : VLevel} (wl : l.WF U) (wm : m.WF U) (heqv : l ≈ m) :
    CitedDerives env U hs (leanSeq Γ (eqJ (.sort l) (.sort m) (.sort (.succ l)))) :=
  ⟨sortEqD (levelD wl wm heqv), allCited_sortEqD (allCited_levelD wl wm heqv)⟩

def CitedDerives.const {env : VEnv} {U : Nat} {hs : List Term} {Γ : List VExpr}
    (hClosed : LeanCore.EnvClosed env) {c : Lean.Name} {ci : VConstant}
    {ls ls' : List VLevel} (hc : env.constants c = some ci)
    (w : ∀ l ∈ ls, l.WF U) (w' : ∀ l ∈ ls', l.WF U)
    (hl : ls.length = ci.uvars) (e : List.Forall₂ (· ≈ ·) ls ls')
    (hmem : declarationApart c ci ∈ hs) :
    CitedDerives env U hs (leanSeq Γ (eqJ (.const c ls) (.const c ls') (ci.type.instL ls))) :=
  ⟨constD hClosed hc w w' hl e, allCited_constD hClosed hc w w' hl e hmem⟩

def CitedDerives.extra {env : VEnv} {U : Nat} {hs : List Term} {Γ : List VExpr}
    (hClosed : LeanCore.EnvClosed env) {df : VDefEq} {ls : List VLevel}
    (hdf : env.defeqs df) (hw : ∀ l ∈ ls, l.WF U) (hl : ls.length = df.uvars)
    (hmem : equationApart df ∈ hs) :
    CitedDerives env U hs (leanSeq Γ (eqJ (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls))) :=
  ⟨extraD (n := Γ.length) (H := hyps Γ) hClosed hdf hw hl,
   allCited_extraD hClosed hdf hw hl hmem⟩

def CitedDerives.app {env : VEnv} {U : Nat} {hs : List Term} {Γ : List VExpr}
    {f g a c A B : VExpr}
    (d0 : CitedDerives env U hs (leanSeq Γ (eqJ f g (.forallE A B))))
    (d1 : CitedDerives env U hs (leanSeq Γ (eqJ a c A))) :
    CitedDerives env U hs (leanSeq Γ (eqJ (.app f a) (.app g c) (B.inst a))) :=
  ⟨appD d0.deriv d1.deriv, allCited_appD d0.cited d1.cited⟩

def CitedDerives.lam {env : VEnv} {U : Nat} {hs : List Term} {Γ : List VExpr}
    {A C b d B : VExpr} {u : VLevel}
    (d0 : CitedDerives env U hs (leanSeq Γ (eqJ A C (.sort u))))
    (d1 : CitedDerives env U hs (leanSeq (A :: Γ) (eqJ b d B))) :
    CitedDerives env U hs (leanSeq Γ (eqJ (.lam A b) (.lam C d) (.forallE A B))) :=
  ⟨lamD (u := u) d0.deriv d1.deriv, allCited_lamD d0.cited d1.cited⟩

def CitedDerives.pi {env : VEnv} {U : Nat} {hs : List Term} {Γ : List VExpr}
    {A C b d : VExpr} {u v : VLevel}
    (d0 : CitedDerives env U hs (leanSeq Γ (eqJ A C (.sort u))))
    (d1 : CitedDerives env U hs (leanSeq (A :: Γ) (eqJ b d (.sort v)))) :
    CitedDerives env U hs (leanSeq Γ (eqJ (.forallE A b) (.forallE C d) (.sort (.imax u v)))) :=
  ⟨piD (u := u) (v := v) d0.deriv d1.deriv, allCited_piD d0.cited d1.cited⟩

def CitedDerives.conv {env : VEnv} {U : Nat} {hs : List Term} {Γ : List VExpr}
    {A B e f : VExpr} {u : VLevel}
    (d0 : CitedDerives env U hs (leanSeq Γ (eqJ A B (.sort u))))
    (d1 : CitedDerives env U hs (leanSeq Γ (eqJ e f A))) :
    CitedDerives env U hs (leanSeq Γ (eqJ e f B)) :=
  ⟨convD (u := u) d0.deriv d1.deriv, allCited_convD d0.cited d1.cited⟩

def CitedDerives.beta {env : VEnv} {U : Nat} {hs : List Term} {Γ : List VExpr}
    {A e B a : VExpr}
    (d0 : CitedDerives env U hs (leanSeq (A :: Γ) (eqJ e e B)))
    (d1 : CitedDerives env U hs (leanSeq Γ (eqJ a a A))) :
    CitedDerives env U hs (leanSeq Γ (eqJ (.app (.lam A e) a) (e.inst a) (B.inst a))) :=
  ⟨betaD d0.deriv d1.deriv, allCited_betaD d0.cited d1.cited⟩

def CitedDerives.proofIrrel {env : VEnv} {U : Nat} {hs : List Term} {Γ : List VExpr}
    {P a b : VExpr}
    (d0 : CitedDerives env U hs (leanSeq Γ (eqJ P P (.sort .zero))))
    (d1 : CitedDerives env U hs (leanSeq Γ (eqJ a a P)))
    (d2 : CitedDerives env U hs (leanSeq Γ (eqJ b b P))) :
    CitedDerives env U hs (leanSeq Γ (eqJ a b P)) :=
  ⟨proofIrrelD d0.deriv d1.deriv d2.deriv, allCited_proofIrrelD d0.cited d1.cited d2.cited⟩

def CitedDerives.eta {env : VEnv} {U : Nat} {hs : List Term} {Γ : List VExpr}
    {e A B : VExpr}
    (d0 : CitedDerives env U hs (leanSeq Γ (eqJ e e (.forallE A B)))) :
    CitedDerives env U hs (leanSeq Γ (eqJ (.lam A (.app e.lift (.bvar 0))) e (.forallE A B))) :=
  ⟨etaD d0.deriv, allCited_etaD d0.cited⟩

/-! ### Structural hashing and type-safe per-declaration `(Γ, e)` derivation cache -/

def hashVExprFuel : Nat → UInt64 → VExpr → UInt64
  | 0, acc, _ => mixHash acc 31
  | _, acc, .bvar i => mixHash acc (mixHash 1 (hash i))
  | _, acc, .sort l => mixHash acc (mixHash 2 (hashVLevel l))
  | _, acc, .const nm ls => mixHash acc (mixHash 3 (mixHash (hash nm) (hashVLevelList ls)))
  | d + 1, acc, .app f a =>
      let ha := hashVExprFuel (d / 2) 37 a
      hashVExprFuel d (mixHash acc (mixHash 6 ha)) f
  | d + 1, acc, .lam A b =>
      let hA := hashVExprFuel (d / 2) 41 A
      hashVExprFuel d (mixHash acc (mixHash 7 hA)) b
  | d + 1, acc, .forallE A b =>
      let hA := hashVExprFuel (d / 2) 43 A
      hashVExprFuel d (mixHash acc (mixHash 8 hA)) b

def hashVExpr (e : VExpr) : UInt64 :=
  hashVExprFuel 12 59 e

def hashVExprList : List VExpr → UInt64
  | [] => 61
  | e :: rest => mixHash (hashVExpr e) (hashVExprList rest)

structure CoreCacheKey where
  ctx : List VExpr
  term : VExpr
  deriving DecidableEq

instance : BEq CoreCacheKey where
  beq a b := decide (a = b)

instance : Hashable CoreCacheKey where
  hash k := mixHash (hashVExpr k.term) (hashVExprList k.ctx)

abbrev DynCitedInfer (env : VEnv) (U : Nat) (hs : List Term) :=
  Σ (Γ : List VExpr) (e T : VExpr), CitedDerives env U hs (leanSeq Γ (eqJ e e T))

abbrev DynCitedWhnf (env : VEnv) (U : Nat) (hs : List Term) :=
  Σ (Γ : List VExpr) (e eW T : VExpr), CitedDerives env U hs (leanSeq Γ (eqJ e eW T))

structure CoreCache (env : VEnv) (U : Nat) (hs : List Term) where
  infer : Std.HashMap CoreCacheKey (DynCitedInfer env U hs) := {}
  whnfCore : Std.HashMap CoreCacheKey (DynCitedWhnf env U hs) := {}
  whnf : Std.HashMap CoreCacheKey (DynCitedWhnf env U hs) := {}

def CoreCache.lookupInfer? {env : VEnv} {U : Nat} {hs : List Term}
    (c : CoreCache env U hs) (Γ : List VExpr) (e : VExpr) :
    Option (CitedInferred env U hs Γ e) :=
  match c.infer.get? ⟨Γ, e⟩ with
  | some ⟨Γ', e', T, d⟩ =>
      if h : Γ' = Γ ∧ e' = e then
        some ⟨T, h.1 ▸ h.2 ▸ d⟩
      else none
  | none => none

def CoreCache.lookupWhnfCore? {env : VEnv} {U : Nat} {hs : List Term}
    (c : CoreCache env U hs) (Γ : List VExpr) (e : VExpr) :
    Option (Σ (eW T : VExpr), CitedDerives env U hs (leanSeq Γ (eqJ e eW T))) :=
  match c.whnfCore.get? ⟨Γ, e⟩ with
  | some ⟨Γ', e', eW, T, d⟩ =>
      if h : Γ' = Γ ∧ e' = e then
        some ⟨eW, T, h.1 ▸ h.2 ▸ d⟩
      else none
  | none => none

def CoreCache.lookupWhnf? {env : VEnv} {U : Nat} {hs : List Term}
    (c : CoreCache env U hs) (Γ : List VExpr) (e : VExpr) :
    Option (Σ (eW T : VExpr), CitedDerives env U hs (leanSeq Γ (eqJ e eW T))) :=
  match c.whnf.get? ⟨Γ, e⟩ with
  | some ⟨Γ', e', eW, T, d⟩ =>
      if h : Γ' = Γ ∧ e' = e then
        some ⟨eW, T, h.1 ▸ h.2 ▸ d⟩
      else none
  | none => none

/-- Cache-bearing linearly-budgeted search monad for core reconstruction. -/
abbrev CoreReconM (env : VEnv) (U : Nat) (hs : List Term) :=
  CachedBudgetM Decline (CoreCache env U hs)

def checkExprSizeC {env : VEnv} {U : Nat} {hs : List Term} (where_ : String) (e : VExpr)
    (limit : Nat := defaultMaxExprNodes) : CoreReconM env U hs Unit := do
  if vexprSizeCapped limit e > limit then
    throw (.sizeBudgetExhausted s!"expression exceeds {limit} nodes in {where_}")

def checkInstSizeC {env : VEnv} {U : Nat} {hs : List Term} (where_ : String) (b a : VExpr)
    (limit : Nat := defaultMaxExprNodes) : CoreReconM env U hs Unit := do
  let sa := vexprSizeCapped limit a
  if sa > limit || vexprInstSizeCapped limit sa 0 b > limit then
    throw (.sizeBudgetExhausted s!"instantiation exceeds {limit} nodes in {where_}")

/-- Run a cache-bearing core search inside the top-level linear `ReconM` budget. -/
def runWithFreshCache {env : VEnv} {U : Nat} {hs : List Term} {α : Type}
    (m : CoreReconM env U hs α) : ReconM α := do
  let b ← get
  let (res, (b', _)) := m.run (b, {})
  set b'
  match res with
  | .ok v => pure v
  | .error e => throw e

/-! ## Cited lookup tables with `DefHints` -/

structure CitedIotaRule (env : VEnv) (hs : List Term) where
  recName : Lean.Name
  ctorName : Lean.Name
  ctorLs : List VLevel
  numBinders : Nat
  numRecArgs : Nat
  numPrefixArgs : Nat
  numIndices : Nat
  numCtorParams : Nat
  numFields : Nat
  df : VDefEq
  inEnv : env.defeqs df
  inFacts : equationApart df ∈ hs

structure CitedEtaRule (env : VEnv) (hs : List Term) where
  typeName : Lean.Name
  numParams : Nat
  isZeroField : Bool
  df : VDefEq
  inEnv : env.defeqs df
  inFacts : equationApart df ∈ hs

/-- Citation-certified lookup table for constants, δ-rules, ι-rules, structure η-rules, and hints. -/
structure CitedEnv (env : VEnv) (hs : List Term) where
  constLookup : (c : Lean.Name) → Option (Σ ci : VConstant,
    PLift (env.constants c = some ci ∧ declarationApart c ci ∈ hs))
  delta : (c : Lean.Name) → Option (Σ df : VDefEq,
    PLift (env.defeqs df ∧ df.lhs = .const c (VLevel.params df.uvars) ∧ equationApart df ∈ hs))
  iota : (recName : Lean.Name) → List (CitedIotaRule env hs)
  eta : (typeName : Lean.Name) → Option (CitedEtaRule env hs)
  hints : Lean.Name → DefHints := fun _ => .regular 0

def buildCoreHintsMap (decls : List ArenaDecl) : Std.HashMap Lean.Name DefHints :=
  decls.foldl (fun m d =>
    match d with
    | .defn dfn => if dfn.isOpaque then m else m.insert dfn.name dfn.hints
    | _ => m) {}

def extractCitedIotaRule? {env : VEnv} {hs : List Term} (df : VDefEq)
    (hin : env.defeqs df) (hfact : equationApart df ∈ hs) : Option (CitedIotaRule env hs) :=
  let (bs, body) := peelLamV df.lhs
  match InductiveAdmission.unAppV body with
  | (.const recName _, recArgs) =>
    match recArgs.getLast? with
    | some majorExpr =>
      match InductiveAdmission.unAppV majorExpr with
      | (.const ctorName ctorLs, cArgs) =>
        let numFields := countTrailingFieldBvars cArgs
        if recArgs.length ≥ 1 && bs.length ≥ numFields && cArgs.length ≥ numFields then
          let numPrefixArgs := bs.length - numFields
          if recArgs.length ≥ numPrefixArgs + 1 then
            some {
              recName := recName
              ctorName := ctorName
              ctorLs := ctorLs
              numBinders := bs.length
              numRecArgs := recArgs.length
              numPrefixArgs := numPrefixArgs
              numIndices := recArgs.length - 1 - numPrefixArgs
              numCtorParams := cArgs.length - numFields
              numFields := numFields
              df := df
              inEnv := hin
              inFacts := hfact
            }
          else none
        else none
      | _ => none
    | none => none
  | _ => none

def extractCitedEtaRule? {env : VEnv} {hs : List Term} (df : VDefEq)
    (hin : env.defeqs df) (hfact : equationApart df ∈ hs) : Option (CitedEtaRule env hs) :=
  let (bs, body) := peelLamV df.lhs
  match body with
  | .bvar 0 =>
    match bs.getLast? with
    | some tyExpr =>
      match InductiveAdmission.unAppV tyExpr with
      | (.const typeName _, _) =>
        if bs.length ≥ 1 then
          let numParams := bs.length - 1
          let (_, rhsBody) := peelLamV df.rhs
          let isZeroField :=
            match InductiveAdmission.unAppV rhsBody with
            | (.const _ _, rArgs) => rArgs.length == numParams
            | _ => false
          some {
            typeName := typeName
            numParams := numParams
            isZeroField := isZeroField
            df := df
            inEnv := hin
            inFacts := hfact
          }
        else none
      | _ => none
    | none => none
  | _ => none

theorem mem_facts_of_const {cited : List AdmittedEntry} {e : AdmittedEntry}
    {c : Lean.Name} {ci : VConstant} (he : e ∈ cited) (hp : (c, ci) ∈ e.consts) :
    declarationApart c ci ∈ cited.flatMap AdmittedEntry.facts :=
  List.mem_flatMap.mpr ⟨e, he,
    List.mem_append_left _ (List.mem_map.mpr ⟨(c, ci), hp, rfl⟩)⟩

theorem mem_facts_of_defEq {cited : List AdmittedEntry} {e : AdmittedEntry}
    {df : VDefEq} (he : e ∈ cited) (hdf : df ∈ e.defEqs) :
    equationApart df ∈ cited.flatMap AdmittedEntry.facts :=
  List.mem_flatMap.mpr ⟨e, he,
    List.mem_append_right _ (List.mem_map.mpr ⟨df, hdf, rfl⟩)⟩

/-- Construct a `CitedEnv` backed directly by a cited subset `cited ⊆ hist`, certifying every
constant and equation lookup against `envOfDeclHistory hist` and `cited.flatMap AdmittedEntry.facts`. -/
def CitedEnv.ofCited {hist : List AdmittedEntry}
    (hwo : RevDeclWellOrdered hist.reverse)
    (cited : List AdmittedEntry) (hsub : ∀ e ∈ cited, e ∈ hist)
    (hintsMap : Std.HashMap Lean.Name DefHints := {}) :
    CitedEnv (envOfDeclHistory hist) (cited.flatMap AdmittedEntry.facts) where
  constLookup c :=
    let rec goConsts (e : AdmittedEntry) (he : e ∈ cited) :
        (ps : List (Lean.Name × VConstant)) → (∀ p ∈ ps, p ∈ e.consts) →
        Option (Σ ci : VConstant,
          PLift ((envOfDeclHistory hist).constants c = some ci ∧
            declarationApart c ci ∈ cited.flatMap AdmittedEntry.facts))
      | [], _ => none
      | (c', ci) :: rest, hps =>
        if hcEq : c' = c then
          have hp : (c, ci) ∈ e.consts := hcEq ▸ hps (c', ci) (List.mem_cons_self ..)
          some ⟨ci, ⟨(envOfDeclHistory_constants_eq_some_iff hwo).mpr ⟨e, hsub e he, hp⟩,
            mem_facts_of_const he hp⟩⟩
        else
          goConsts e he rest (fun x hx => hps x (List.mem_cons_of_mem _ hx))
    let rec goConstEntries : (xs : List AdmittedEntry) → (∀ e ∈ xs, e ∈ cited) →
        Option (Σ ci : VConstant,
          PLift ((envOfDeclHistory hist).constants c = some ci ∧
            declarationApart c ci ∈ cited.flatMap AdmittedEntry.facts))
      | [], _ => none
      | e :: rest, hxs =>
        match goConsts e (hxs e (List.mem_cons_self ..)) e.consts (fun _ h => h) with
        | some res => some res
        | none => goConstEntries rest (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
    goConstEntries cited (fun _ h => h)
  delta c :=
    let rec goDeltaDfs (e : AdmittedEntry) (he : e ∈ cited) :
        (dfs : List VDefEq) → (∀ df ∈ dfs, df ∈ e.defEqs) →
        Option (Σ df : VDefEq,
          PLift ((envOfDeclHistory hist).defeqs df ∧
            df.lhs = .const c (VLevel.params df.uvars) ∧
            equationApart df ∈ cited.flatMap AdmittedEntry.facts))
      | [], _ => none
      | df :: rest, hdfs =>
        if hlhs : df.lhs = .const c (VLevel.params df.uvars) then
          have hdf : df ∈ e.defEqs := hdfs df (List.mem_cons_self ..)
          some ⟨df, ⟨⟨e, hsub e he, hdf⟩, hlhs, mem_facts_of_defEq he hdf⟩⟩
        else
          goDeltaDfs e he rest (fun x hx => hdfs x (List.mem_cons_of_mem _ hx))
    let rec goDeltaEntries : (xs : List AdmittedEntry) → (∀ e ∈ xs, e ∈ cited) →
        Option (Σ df : VDefEq,
          PLift ((envOfDeclHistory hist).defeqs df ∧
            df.lhs = .const c (VLevel.params df.uvars) ∧
            equationApart df ∈ cited.flatMap AdmittedEntry.facts))
      | [], _ => none
      | e :: rest, hxs =>
        if e.names.contains c then
          match goDeltaDfs e (hxs e (List.mem_cons_self ..)) e.defEqs (fun _ h => h) with
          | some res => some res
          | none => goDeltaEntries rest (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
        else
          goDeltaEntries rest (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
    goDeltaEntries cited (fun _ h => h)
  iota recName :=
    let rec goIotaDfs (e : AdmittedEntry) (he : e ∈ cited) :
        (dfs : List VDefEq) → (∀ df ∈ dfs, df ∈ e.defEqs) →
        List (CitedIotaRule (envOfDeclHistory hist) (cited.flatMap AdmittedEntry.facts))
      | [], _ => []
      | df :: rest, hdfs =>
        let tl := goIotaDfs e he rest (fun x hx => hdfs x (List.mem_cons_of_mem _ hx))
        have hdf : df ∈ e.defEqs := hdfs df (List.mem_cons_self ..)
        match extractCitedIotaRule? (env := envOfDeclHistory hist) df
            ⟨e, hsub e he, hdf⟩ (mem_facts_of_defEq he hdf) with
        | some r => if r.recName == recName then r :: tl else tl
        | none => tl
    let rec goIotaEntries : (xs : List AdmittedEntry) → (∀ e ∈ xs, e ∈ cited) →
        List (CitedIotaRule (envOfDeclHistory hist) (cited.flatMap AdmittedEntry.facts))
      | [], _ => []
      | e :: rest, hxs =>
        let tl := goIotaEntries rest (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
        if e.names.contains recName then
          goIotaDfs e (hxs e (List.mem_cons_self ..)) e.defEqs (fun _ h => h) ++ tl
        else
          tl
    goIotaEntries cited (fun _ h => h)
  eta typeName :=
    let rec goEtaDfs (e : AdmittedEntry) (he : e ∈ cited) :
        (dfs : List VDefEq) → (∀ df ∈ dfs, df ∈ e.defEqs) →
        Option (CitedEtaRule (envOfDeclHistory hist) (cited.flatMap AdmittedEntry.facts))
      | [], _ => none
      | df :: rest, hdfs =>
        have hdf : df ∈ e.defEqs := hdfs df (List.mem_cons_self ..)
        match extractCitedEtaRule? (env := envOfDeclHistory hist) df
            ⟨e, hsub e he, hdf⟩ (mem_facts_of_defEq he hdf) with
        | some r =>
          if r.typeName == typeName then some r
          else goEtaDfs e he rest (fun x hx => hdfs x (List.mem_cons_of_mem _ hx))
        | none => goEtaDfs e he rest (fun x hx => hdfs x (List.mem_cons_of_mem _ hx))
    let rec goEtaEntries : (xs : List AdmittedEntry) → (∀ e ∈ xs, e ∈ cited) →
        Option (CitedEtaRule (envOfDeclHistory hist) (cited.flatMap AdmittedEntry.facts))
      | [], _ => none
      | e :: rest, hxs =>
        if e.names.contains typeName then
          match goEtaDfs e (hxs e (List.mem_cons_self ..)) e.defEqs (fun _ h => h) with
          | some r => some r
          | none => goEtaEntries rest (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
        else
          goEtaEntries rest (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
    goEtaEntries cited (fun _ h => h)
  hints c := hintsMap.getD c (.regular 0)

def CitedEnv.deltaHeadInfo? {env : VEnv} {hs : List Term}
    (cenv : CitedEnv env hs) (U : Nat) (e : VExpr) : Option (Lean.Name × DefHints) :=
  match (InductiveAdmission.unAppV e).1 with
  | .const c ls =>
      match cenv.delta c with
      | some ⟨df, _⟩ =>
          if ls.length == df.uvars && ls.all (levelWF U) then
            some (c, cenv.hints c)
          else none
      | none => none
  | _ => none

def sameConstArityLevelsV (U : Nat) (e₁ e₂ : VExpr) : Bool :=
  let p₁ := InductiveAdmission.unAppV e₁
  let p₂ := InductiveAdmission.unAppV e₂
  match p₁.1, p₂.1 with
  | .const c₁ ls₁, .const c₂ ls₂ =>
      c₁ == c₂ && p₁.2.length == p₂.2.length && (proveLevelsEquiv U ls₁ ls₂).isSome
  | _, _ => false

/-! ## Local list/appN helpers and typed reduction chains -/

theorem appN_append (f : VExpr) (xs ys : List VExpr) :
    VExpr.appN f (xs ++ ys) = VExpr.appN (VExpr.appN f xs) ys := by
  induction xs generalizing f with
  | nil => rfl
  | cons a rest ih => exact ih (.app f a)

theorem unAppV_go_appN (e : VExpr) (acc : List VExpr) :
    VExpr.appN (InductiveAdmission.unAppV.go e acc).1 (InductiveAdmission.unAppV.go e acc).2 =
      VExpr.appN e acc := by
  induction e generalizing acc with
  | app f a ihf _ => exact ihf (a :: acc)
  | bvar _ | sort _ | const _ _ | lam _ _ | forallE _ _ => rfl

theorem unAppV_appN (e : VExpr) :
    VExpr.appN (InductiveAdmission.unAppV e).1 (InductiveAdmission.unAppV e).2 = e :=
  unAppV_go_appN e []

/-- Typed optional reduction chain from `orig` to `cur`, avoiding redundant `trans`/`symm` steps. -/
inductive SideChain (env : VEnv) (U : Nat) (hs : List Term) (Γ : List VExpr) (orig : VExpr) :
    VExpr → Type where
  | refl : SideChain env U hs Γ orig orig
  | step {cur T : VExpr} (d : CitedDerives env U hs (leanSeq Γ (eqJ orig cur T))) :
      SideChain env U hs Γ orig cur

def SideChain.compose {env : VEnv} {U : Nat} {hs : List Term} {Γ : List VExpr}
    (defEqTypeFn : (Δ : List VExpr) → (A B : VExpr) → CoreReconM env U hs (Σ u : VLevel,
      CitedDerives env U hs (leanSeq Δ (eqJ A B (.sort u)))))
    {orig cur next TStep : VExpr}
    (chain : SideChain env U hs Γ orig cur)
    (dStep : CitedDerives env U hs (leanSeq Γ (eqJ cur next TStep))) :
    CoreReconM env U hs (SideChain env U hs Γ orig next) :=
  match chain with
  | .refl => pure (.step dStep)
  | .step (T := TPrev) dPrev =>
      if hT : TPrev = TStep then
        pure (.step (CitedDerives.trans (dPrev.castConcl hT) dStep))
      else do
        let ⟨u, dConv⟩ ← defEqTypeFn Γ TPrev TStep
        pure (.step (CitedDerives.trans (CitedDerives.conv (u := u) dConv dPrev) dStep))

def SideChain.prepend {env : VEnv} {U : Nat} {hs : List Term} {Γ : List VExpr}
    (defEqTypeFn : (Δ : List VExpr) → (A B : VExpr) → CoreReconM env U hs (Σ u : VLevel,
      CitedDerives env U hs (leanSeq Δ (eqJ A B (.sort u)))))
    {e₁ w₁ w₂ TMid : VExpr}
    (c₁ : SideChain env U hs Γ e₁ w₁)
    (dMid : CitedDerives env U hs (leanSeq Γ (eqJ w₁ w₂ TMid))) :
    CoreReconM env U hs (CitedDerives env U hs (leanSeq Γ (eqJ e₁ w₂ TMid))) :=
  match c₁ with
  | .refl => pure dMid
  | .step (T := T₁) d₁ =>
      if hT : T₁ = TMid then
        pure (CitedDerives.trans (d₁.castConcl hT) dMid)
      else do
        let ⟨u, dConv⟩ ← defEqTypeFn Γ T₁ TMid
        pure (CitedDerives.trans (CitedDerives.conv (u := u) dConv d₁) dMid)

def SideChain.appendSymm {env : VEnv} {U : Nat} {hs : List Term} {Γ : List VExpr}
    (defEqTypeFn : (Δ : List VExpr) → (A B : VExpr) → CoreReconM env U hs (Σ u : VLevel,
      CitedDerives env U hs (leanSeq Δ (eqJ A B (.sort u)))))
    {e₁ e₂ w₂ TMid : VExpr}
    (dLeft : CitedDerives env U hs (leanSeq Γ (eqJ e₁ w₂ TMid)))
    (c₂ : SideChain env U hs Γ e₂ w₂) :
    CoreReconM env U hs (CitedDerives env U hs (leanSeq Γ (eqJ e₁ e₂ TMid))) :=
  match c₂ with
  | .refl => pure dLeft
  | .step (T := T₂) d₂ =>
      if hT : T₂ = TMid then
        pure (CitedDerives.trans dLeft (CitedDerives.symm (d₂.castConcl hT)))
      else do
        let ⟨u, dConv⟩ ← defEqTypeFn Γ T₂ TMid
        pure (CitedDerives.trans dLeft (CitedDerives.symm (CitedDerives.conv (u := u) dConv d₂)))

def stitchSidesB {env : VEnv} {U : Nat} {hs : List Term} {Γ : List VExpr}
    (defEqTypeFn : (Δ : List VExpr) → (A B : VExpr) → CoreReconM env U hs (Σ u : VLevel,
      CitedDerives env U hs (leanSeq Δ (eqJ A B (.sort u)))))
    {e₁ w₁ w₂ e₂ TMid : VExpr}
    (c₁ : SideChain env U hs Γ e₁ w₁)
    (dMid : CitedDerives env U hs (leanSeq Γ (eqJ w₁ w₂ TMid)))
    (c₂ : SideChain env U hs Γ e₂ w₂) :
    CoreReconM env U hs (Σ T : VExpr, CitedDerives env U hs (leanSeq Γ (eqJ e₁ e₂ T))) := do
  let dLeft ← c₁.prepend defEqTypeFn dMid
  let dAll ← SideChain.appendSymm defEqTypeFn dLeft c₂
  pure ⟨TMid, dAll⟩

def stitchSyntacticB {env : VEnv} {U : Nat} {hs : List Term} {Γ : List VExpr}
    (inferFn : (Δ : List VExpr) → (e : VExpr) → CoreReconM env U hs (CitedInferred env U hs Δ e))
    (defEqTypeFn : (Δ : List VExpr) → (A B : VExpr) → CoreReconM env U hs (Σ u : VLevel,
      CitedDerives env U hs (leanSeq Δ (eqJ A B (.sort u)))))
    {e₁ w₁ w₂ e₂ : VExpr} (hW : w₁ = w₂)
    (c₁ : SideChain env U hs Γ e₁ w₁) (c₂ : SideChain env U hs Γ e₂ w₂) :
    CoreReconM env U hs (Σ T : VExpr, CitedDerives env U hs (leanSeq Γ (eqJ e₁ e₂ T))) := by
  subst hW
  cases c₁ with
  | refl =>
    cases c₂ with
    | refl => exact inferFn Γ e₁
    | step d₂ => exact pure ⟨_, CitedDerives.symm d₂⟩
  | step d₁ =>
    cases c₂ with
    | refl => exact pure ⟨_, d₁⟩
    | step d₂ =>
      exact
        if hT : _ = _ then
          pure ⟨_, CitedDerives.trans (d₁.castConcl hT) (CitedDerives.symm d₂)⟩
        else do
          let ⟨u, dConv⟩ ← defEqTypeFn Γ _ _
          pure ⟨_, CitedDerives.trans (CitedDerives.conv (u := u) dConv d₁) (CitedDerives.symm d₂)⟩

/-! ## Unified β + δ + ι + η + proofIrrel reconstructor -/

def tryConstEqB {env : VEnv} {hs : List Term} (hClosed : LeanCore.EnvClosed env)
    (cenv : CitedEnv env hs) (U : Nat) (Γ : List VExpr) (e₁ e₂ : VExpr) :
    Option (Σ T : VExpr, CitedDerives env U hs (leanSeq Γ (eqJ e₁ e₂ T))) :=
  match e₁, e₂ with
  | .const c₁ ls₁, .const c₂ ls₂ =>
    if hcEq : c₁ = c₂ then
      match cenv.constLookup c₁ with
      | none => none
      | some ⟨ci, ⟨hc, hfact⟩⟩ =>
        if hlen : ls₁.length = ci.uvars then
          match proveLevelsEquiv U ls₁ ls₂ with
          | some ⟨⟨w₁, w₂, heqv⟩⟩ =>
            some ⟨ci.type.instL ls₁,
              hcEq ▸ CitedDerives.const hClosed hc w₁ w₂ hlen heqv hfact⟩
          | none => none
        else none
    else none
  | _, _ => none

/-- O(k) inside-out application + immediate beta reduction of leading lambdas on `curR`:
applies each argument one at a time and immediately fires `.beta` whenever `curR` is `.lam`,
avoiding O(k²) `app` steps over unreduced multi-binder lambdas. -/
def applyBetaSpineB {env : VEnv} {hs : List Term} (U : Nat) (Γ : List VExpr)
    (inferFn : (Δ : List VExpr) → (e : VExpr) → CoreReconM env U hs (CitedInferred env U hs Δ e))
    (defEqTypeFn : (Δ : List VExpr) → (A B : VExpr) → CoreReconM env U hs (Σ u : VLevel,
      CitedDerives env U hs (leanSeq Δ (eqJ A B (.sort u)))))
    (ensurePiFn : (Δ : List VExpr) → (e₁ e₂ T : VExpr) →
      CitedDerives env U hs (leanSeq Δ (eqJ e₁ e₂ T)) →
      CoreReconM env U hs (Σ A B : VExpr,
        CitedDerives env U hs (leanSeq Δ (eqJ e₁ e₂ (.forallE A B)))))
    (maxNodes : Nat) :
    (curL curR curT : VExpr) →
    CitedDerives env U hs (leanSeq Γ (eqJ curL curR curT)) →
    (args : List VExpr) →
    CoreReconM env U hs (Σ (res T : VExpr),
      CitedDerives env U hs (leanSeq Γ (eqJ (VExpr.appN curL args) res T)))
  | _, curR, curT, dCur, [] => pure ⟨curR, curT, dCur⟩
  | curL, curR, curT, dCur, arg :: rest => do
    chargeCachedStep "applyBetaSpine"
    let ⟨A, B, dfPi⟩ ← ensurePiFn Γ curL curR curT dCur
    let ⟨Ta, daRaw⟩ ← inferFn Γ arg
    let da : CitedDerives env U hs (leanSeq Γ (eqJ arg arg A)) ←
      if hEq : Ta = A then pure (daRaw.castConcl hEq)
      else do
        let ⟨uA, dConv⟩ ← defEqTypeFn Γ Ta A
        pure (CitedDerives.conv (u := uA) dConv daRaw)
    checkInstSizeC "applyBetaSpine.nextT" B arg maxNodes
    let nextT := B.inst arg
    let dApp : CitedDerives env U hs (leanSeq Γ (eqJ (.app curL arg) (.app curR arg) nextT)) :=
      CitedDerives.app dfPi da
    match hR : curR with
    | .lam Ab body =>
      let daB : CitedDerives env U hs (leanSeq Γ (eqJ arg arg Ab)) ←
        if hEq : Ta = Ab then pure (daRaw.castConcl hEq)
        else do
          let ⟨uAb, dConv⟩ ← defEqTypeFn Γ Ta Ab
          pure (CitedDerives.conv (u := uAb) dConv daRaw)
      let ⟨Bb, dBody⟩ ← inferFn (Ab :: Γ) body
      checkInstSizeC "applyBetaSpine.body" body arg maxNodes
      checkInstSizeC "applyBetaSpine.ty" Bb arg maxNodes
      let dBeta0 : CitedDerives env U hs
          (leanSeq Γ (eqJ (.app (.lam Ab body) arg) (body.inst arg) (Bb.inst arg))) :=
        CitedDerives.beta dBody daB
      let dBeta : CitedDerives env U hs
          (leanSeq Γ (eqJ (.app (.lam Ab body) arg) (body.inst arg) nextT)) ←
        if hEqT : Bb.inst arg = nextT then pure (dBeta0.castConcl hEqT)
        else do
          let ⟨uT, dConv⟩ ← defEqTypeFn Γ (Bb.inst arg) nextT
          pure (CitedDerives.conv (u := uT) dConv dBeta0)
      let dApp' := dApp.castRhs (congrArg (fun x => VExpr.app x arg) hR)
      applyBetaSpineB U Γ inferFn defEqTypeFn ensurePiFn maxNodes
        (.app curL arg) (body.inst arg) nextT (CitedDerives.trans dApp' dBeta) rest
    | _ =>
      applyBetaSpineB U Γ inferFn defEqTypeFn ensurePiFn maxNodes
        (.app curL arg) (.app curR arg) nextT dApp rest

/-- O(k) inside-out instantiation of a `VDefEq` equation on `args`, reducing leading lambdas on
both LHS and RHS at each argument step without materializing an unreduced multi-lambda spine. -/
def applyEquationArgsB {env : VEnv} {hs : List Term} (U : Nat) (Γ : List VExpr)
    (inferFn : (Δ : List VExpr) → (e : VExpr) → CoreReconM env U hs (CitedInferred env U hs Δ e))
    (defEqTypeFn : (Δ : List VExpr) → (A B : VExpr) → CoreReconM env U hs (Σ u : VLevel,
      CitedDerives env U hs (leanSeq Δ (eqJ A B (.sort u)))))
    (ensurePiFn : (Δ : List VExpr) → (e₁ e₂ T : VExpr) →
      CitedDerives env U hs (leanSeq Δ (eqJ e₁ e₂ T)) →
      CoreReconM env U hs (Σ A B : VExpr,
        CitedDerives env U hs (leanSeq Δ (eqJ e₁ e₂ (.forallE A B)))))
    (maxNodes : Nat) :
    (curL curR curT : VExpr) →
    CitedDerives env U hs (leanSeq Γ (eqJ curL curR curT)) →
    (args : List VExpr) →
    CoreReconM env U hs (Σ (lOut rOut TOut : VExpr),
      CitedDerives env U hs (leanSeq Γ (eqJ lOut rOut TOut)))
  | curL, curR, curT, dCur, [] => pure ⟨curL, curR, curT, dCur⟩
  | curL, curR, curT, dCur, arg :: rest => do
    chargeCachedStep "applyEquationArgs"
    let ⟨A, B, dfPi⟩ ← ensurePiFn Γ curL curR curT dCur
    let ⟨Ta, daRaw⟩ ← inferFn Γ arg
    let da : CitedDerives env U hs (leanSeq Γ (eqJ arg arg A)) ←
      if hEq : Ta = A then pure (daRaw.castConcl hEq)
      else do
        let ⟨uA, dConv⟩ ← defEqTypeFn Γ Ta A
        pure (CitedDerives.conv (u := uA) dConv daRaw)
    checkInstSizeC "applyEquationArgs.nextT" B arg maxNodes
    let nextT := B.inst arg
    let dApp : CitedDerives env U hs (leanSeq Γ (eqJ (.app curL arg) (.app curR arg) nextT)) :=
      CitedDerives.app dfPi da
    let ⟨nextL, dStep1⟩ : Σ l' : VExpr, CitedDerives env U hs (leanSeq Γ (eqJ l' (.app curR arg) nextT)) ←
      match hL : curL with
      | .lam Al bl =>
        let daL : CitedDerives env U hs (leanSeq Γ (eqJ arg arg Al)) ←
          if hEq : Ta = Al then pure (daRaw.castConcl hEq)
          else do
            let ⟨uAl, dConv⟩ ← defEqTypeFn Γ Ta Al
            pure (CitedDerives.conv (u := uAl) dConv daRaw)
        let ⟨Bl, dbL⟩ ← inferFn (Al :: Γ) bl
        checkInstSizeC "applyEquationArgs.bl" bl arg maxNodes
        checkInstSizeC "applyEquationArgs.Bl" Bl arg maxNodes
        let dBetaL0 := CitedDerives.beta dbL daL
        let dBetaL : CitedDerives env U hs
            (leanSeq Γ (eqJ (.app (.lam Al bl) arg) (bl.inst arg) nextT)) ←
          if hEqT : Bl.inst arg = nextT then pure (dBetaL0.castConcl hEqT)
          else do
            let ⟨uT, dConv⟩ ← defEqTypeFn Γ (Bl.inst arg) nextT
            pure (CitedDerives.conv (u := uT) dConv dBetaL0)
        let dApp' := dApp.castLhs (congrArg (fun x => VExpr.app x arg) hL)
        pure ⟨bl.inst arg, CitedDerives.trans (CitedDerives.symm dBetaL) dApp'⟩
      | _ => pure ⟨.app curL arg, dApp⟩
    let ⟨nextR, dStep2⟩ : Σ r' : VExpr, CitedDerives env U hs (leanSeq Γ (eqJ nextL r' nextT)) ←
      match hR : curR with
      | .lam Ar br =>
        let daR : CitedDerives env U hs (leanSeq Γ (eqJ arg arg Ar)) ←
          if hEq : Ta = Ar then pure (daRaw.castConcl hEq)
          else do
            let ⟨uAr, dConv⟩ ← defEqTypeFn Γ Ta Ar
            pure (CitedDerives.conv (u := uAr) dConv daRaw)
        let ⟨Br, dbR⟩ ← inferFn (Ar :: Γ) br
        checkInstSizeC "applyEquationArgs.br" br arg maxNodes
        checkInstSizeC "applyEquationArgs.Br" Br arg maxNodes
        let dBetaR0 := CitedDerives.beta dbR daR
        let dBetaR : CitedDerives env U hs
            (leanSeq Γ (eqJ (.app (.lam Ar br) arg) (br.inst arg) nextT)) ←
          if hEqT : Br.inst arg = nextT then pure (dBetaR0.castConcl hEqT)
          else do
            let ⟨uT, dConv⟩ ← defEqTypeFn Γ (Br.inst arg) nextT
            pure (CitedDerives.conv (u := uT) dConv dBetaR0)
        let dStep1' := dStep1.castRhs (congrArg (fun x => VExpr.app x arg) hR)
        pure ⟨br.inst arg, CitedDerives.trans dStep1' dBetaR⟩
      | _ => pure ⟨.app curR arg, dStep1⟩
    applyEquationArgsB U Γ inferFn defEqTypeFn ensurePiFn maxNodes nextL nextR nextT dStep2 rest

def defEqAppArgsB {env : VEnv} {hs : List Term} (U : Nat) (Γ : List VExpr)
    (inferFn : (Δ : List VExpr) → (e : VExpr) → CoreReconM env U hs (CitedInferred env U hs Δ e))
    (defEqTermFn : (Δ : List VExpr) → (a b : VExpr) → CoreReconM env U hs (Σ T : VExpr,
      CitedDerives env U hs (leanSeq Δ (eqJ a b T))))
    (defEqTypeFn : (Δ : List VExpr) → (A B : VExpr) → CoreReconM env U hs (Σ u : VLevel,
      CitedDerives env U hs (leanSeq Δ (eqJ A B (.sort u)))))
    (ensurePiFn : (Δ : List VExpr) → (e₁ e₂ T : VExpr) →
      CitedDerives env U hs (leanSeq Δ (eqJ e₁ e₂ T)) →
      CoreReconM env U hs (Σ A B : VExpr,
        CitedDerives env U hs (leanSeq Δ (eqJ e₁ e₂ (.forallE A B)))))
    (maxNodes : Nat) :
    (f₁ f₂ T : VExpr) →
    CitedDerives env U hs (leanSeq Γ (eqJ f₁ f₂ T)) →
    (args₁ args₂ : List VExpr) →
    CoreReconM env U hs (Σ T' : VExpr,
      CitedDerives env U hs (leanSeq Γ (eqJ (VExpr.appN f₁ args₁) (VExpr.appN f₂ args₂) T')))
  | _, _, T, d, [], [] => pure ⟨T, d⟩
  | f₁, f₂, T, d, a₁ :: r₁, a₂ :: r₂ => do
    chargeCachedStep "defEqAppArgs"
    let ⟨A, B, dfPi⟩ ← ensurePiFn Γ f₁ f₂ T d
    let ⟨Ta, da⟩ ←
      if hEq : a₁ = a₂ then do
        let ⟨Ta, d1⟩ ← inferFn Γ a₁
        pure ⟨Ta, d1.castRhs hEq⟩
      else
        defEqTermFn Γ a₁ a₂
    let da' : CitedDerives env U hs (leanSeq Γ (eqJ a₁ a₂ A)) ←
      if hEqT : Ta = A then pure (da.castConcl hEqT)
      else do
        let ⟨uA, dConv⟩ ← defEqTypeFn Γ Ta A
        pure (CitedDerives.conv (u := uA) dConv da)
    checkInstSizeC "defEqAppArgs" B a₁ maxNodes
    defEqAppArgsB U Γ inferFn defEqTermFn defEqTypeFn ensurePiFn maxNodes
      (.app f₁ a₁) (.app f₂ a₂) (B.inst a₁) (CitedDerives.app dfPi da') r₁ r₂
  | _, _, _, _, _, _ => throw (.err (.notConvertible "defEqAppArgs: argument count mismatch"))

/-- Speculatively compare arguments of two applications with the exact same constant head and
equivalent universe levels without unfolding the head. -/
def compareSameHeadArgsB {env : VEnv} {hs : List Term} (hClosed : LeanCore.EnvClosed env)
    (cenv : CitedEnv env hs) (U : Nat) (Γ : List VExpr)
    (inferFn : (Δ : List VExpr) → (e : VExpr) → CoreReconM env U hs (CitedInferred env U hs Δ e))
    (defEqTermFn : (Δ : List VExpr) → (a b : VExpr) → CoreReconM env U hs (Σ T : VExpr,
      CitedDerives env U hs (leanSeq Δ (eqJ a b T))))
    (defEqTypeFn : (Δ : List VExpr) → (A B : VExpr) → CoreReconM env U hs (Σ u : VLevel,
      CitedDerives env U hs (leanSeq Δ (eqJ A B (.sort u)))))
    (ensurePiFn : (Δ : List VExpr) → (e₁ e₂ T : VExpr) →
      CitedDerives env U hs (leanSeq Δ (eqJ e₁ e₂ T)) →
      CoreReconM env U hs (Σ A B : VExpr,
        CitedDerives env U hs (leanSeq Δ (eqJ e₁ e₂ (.forallE A B)))))
    (maxNodes : Nat) (e₁ e₂ : VExpr) :
    CoreReconM env U hs (Σ T : VExpr,
      CitedDerives env U hs (leanSeq Γ (eqJ e₁ e₂ T))) := do
  chargeCachedStep "compareSameHeadArgs"
  let p₁ := InductiveAdmission.unAppV e₁
  let p₂ := InductiveAdmission.unAppV e₂
  if p₁.2.length != p₂.2.length then
    throw (.err (.notConvertible "compareSameHeadArgs: arity mismatch"))
  match tryConstEqB hClosed cenv U Γ p₁.1 p₂.1 with
  | none => throw (.err (.notConvertible "compareSameHeadArgs: head mismatch"))
  | some ⟨Thd, dHd⟩ =>
    let ⟨TOut, dOut⟩ ← defEqAppArgsB U Γ inferFn defEqTermFn defEqTypeFn ensurePiFn maxNodes
      p₁.1 p₂.1 Thd dHd p₁.2 p₂.2
    return ⟨TOut, (dOut.castLhs (unAppV_appN e₁)).castRhs (unAppV_appN e₂)⟩

def applyEtaRuleB {env : VEnv} {hs : List Term} (hClosed : LeanCore.EnvClosed env)
    (U : Nat) (Γ : List VExpr)
    (inferFn : (Δ : List VExpr) → (e : VExpr) → CoreReconM env U hs (CitedInferred env U hs Δ e))
    (defEqTypeFn : (Δ : List VExpr) → (A B : VExpr) → CoreReconM env U hs (Σ u : VLevel,
      CitedDerives env U hs (leanSeq Δ (eqJ A B (.sort u)))))
    (ensurePiFn : (Δ : List VExpr) → (e₁ e₂ T : VExpr) →
      CitedDerives env U hs (leanSeq Δ (eqJ e₁ e₂ T)) →
      CoreReconM env U hs (Σ A B : VExpr,
        CitedDerives env U hs (leanSeq Δ (eqJ e₁ e₂ (.forallE A B)))))
    (maxNodes : Nat)
    (r : CitedEtaRule env hs) (ls : List VLevel) (tArgs : List VExpr) (e : VExpr) :
    CoreReconM env U hs (Σ (rhsRed T : VExpr),
      CitedDerives env U hs (leanSeq Γ (eqJ e rhsRed T))) := do
  chargeCachedStep "applyEtaRule"
  if hlen : ls.length = r.df.uvars then
    if tArgs.length == r.numParams then
      match proveLevelsWF U ls with
      | none => throw (.err (.illTyped s!"universe argument out of scope at eta rule '{r.typeName}'"))
      | some ⟨hwf⟩ => do
        let ruleArgs := tArgs ++ [e]
        let dExtra := CitedDerives.extra (Γ := Γ) hClosed r.inEnv hwf hlen r.inFacts
        let lhsI := r.df.lhs.instL ls
        let rhsI := r.df.rhs.instL ls
        let tyI := r.df.type.instL ls
        let ⟨lhsRed, rhsRed, TApp, dEq⟩ ← applyEquationArgsB U Γ inferFn defEqTypeFn ensurePiFn maxNodes
          lhsI rhsI tyI dExtra ruleArgs
        if hLhs : lhsRed = e then
          return ⟨rhsRed, TApp, dEq.castLhs hLhs⟩
        else
          throw (.err (.notConvertible s!"eta rule LHS mismatch at '{r.typeName}'"))
    else
      throw (.err (.notConvertible s!"eta rule parameter count mismatch at '{r.typeName}'"))
  else
    throw (.err (.levelArityMismatch r.typeName r.df.uvars ls.length))

def tryIotaRuleB {env : VEnv} {hs : List Term} (hClosed : LeanCore.EnvClosed env)
    (U : Nat) (Γ : List VExpr)
    (inferFn : (Δ : List VExpr) → (e : VExpr) → CoreReconM env U hs (CitedInferred env U hs Δ e))
    (defEqTypeFn : (Δ : List VExpr) → (A B : VExpr) → CoreReconM env U hs (Σ u : VLevel,
      CitedDerives env U hs (leanSeq Δ (eqJ A B (.sort u)))))
    (defEqTermFn : (Δ : List VExpr) → (a b : VExpr) → CoreReconM env U hs (Σ T : VExpr,
      CitedDerives env U hs (leanSeq Δ (eqJ a b T))))
    (ensurePiFn : (Δ : List VExpr) → (e₁ e₂ T : VExpr) →
      CitedDerives env U hs (leanSeq Δ (eqJ e₁ e₂ T)) →
      CoreReconM env U hs (Σ A B : VExpr,
        CitedDerives env U hs (leanSeq Δ (eqJ e₁ e₂ (.forallE A B)))))
    (maxNodes : Nat)
    (r : CitedIotaRule env hs) (ls : List VLevel) (ruleArgs : List VExpr) (e : VExpr) :
    CoreReconM env U hs (Σ (e' T : VExpr),
      CitedDerives env U hs (leanSeq Γ (eqJ e e' T))) := do
  chargeCachedStep "tryIotaRule"
  if hlen : ls.length = r.df.uvars then
    match proveLevelsWF U ls with
    | none => throw (.err (.illTyped s!"universe argument out of scope at recursor '{r.recName}'"))
    | some ⟨hwf⟩ => do
      let dExtra := CitedDerives.extra (Γ := Γ) hClosed r.inEnv hwf hlen r.inFacts
      let lhsI := r.df.lhs.instL ls
      let rhsI := r.df.rhs.instL ls
      let tyI := r.df.type.instL ls
      let ⟨lhsRed, rhsFinal, TFinal, dEqRaw⟩ ← applyEquationArgsB U Γ inferFn defEqTypeFn ensurePiFn maxNodes
        lhsI rhsI tyI dExtra ruleArgs
      if hEq : lhsRed = e then
        return ⟨rhsFinal, TFinal, dEqRaw.castLhs hEq⟩
      else
        let p1 := InductiveAdmission.unAppV lhsRed
        let p2 := InductiveAdmission.unAppV e
        if hh : p1.1 = p2.1 then
          if htake : p1.2.take r.numPrefixArgs = p2.2.take r.numPrefixArgs then
            if p1.2.length == p2.2.length then do
              let pfx := VExpr.appN p1.1 (p1.2.take r.numPrefixArgs)
              let ⟨Tpfx, dpfx⟩ ← inferFn Γ pfx
              let ⟨TEq, dMatchRaw⟩ ← defEqAppArgsB U Γ inferFn defEqTermFn defEqTypeFn ensurePiFn maxNodes
                pfx pfx Tpfx dpfx (p1.2.drop r.numPrefixArgs) (p2.2.drop r.numPrefixArgs)
              have hLhsEq : VExpr.appN pfx (p1.2.drop r.numPrefixArgs) = lhsRed := by
                dsimp only [pfx, p1]
                rw [← appN_append, List.take_append_drop]
                exact unAppV_appN lhsRed
              have hEEq : VExpr.appN pfx (p2.2.drop r.numPrefixArgs) = e := by
                have hpfx : pfx = VExpr.appN p2.1 (p2.2.take r.numPrefixArgs) := by
                  dsimp only [pfx]; rw [hh, htake]
                rw [hpfx, ← appN_append, List.take_append_drop]
                exact unAppV_appN e
              let dMatch : CitedDerives env U hs (leanSeq Γ (eqJ lhsRed e TEq)) :=
                (dMatchRaw.castLhs hLhsEq).castRhs hEEq
              let dMatch' : CitedDerives env U hs (leanSeq Γ (eqJ lhsRed e TFinal)) ←
                if hT : TEq = TFinal then pure (dMatch.castConcl hT)
                else do
                  let ⟨u, dConv⟩ ← defEqTypeFn Γ TEq TFinal
                  pure (CitedDerives.conv (u := u) dConv dMatch)
              return ⟨rhsFinal, TFinal, CitedDerives.trans (CitedDerives.symm dMatch') dEqRaw⟩
            else
              throw (.err (.notConvertible s!"iota rule LHS arity mismatch at '{r.recName}'"))
          else
            throw (.err (.notConvertible s!"iota rule LHS prefix mismatch at '{r.recName}'"))
        else
          throw (.err (.notConvertible s!"iota rule LHS head mismatch at '{r.recName}'"))
  else
    throw (.err (.levelArityMismatch r.recName r.df.uvars ls.length))

def liftMajorStepB {env : VEnv} {hs : List Term} (U : Nat) (Γ : List VExpr)
    (inferFn : (Δ : List VExpr) → (e : VExpr) → CoreReconM env U hs (CitedInferred env U hs Δ e))
    (defEqTypeFn : (Δ : List VExpr) → (A B : VExpr) → CoreReconM env U hs (Σ u : VLevel,
      CitedDerives env U hs (leanSeq Δ (eqJ A B (.sort u)))))
    (ensurePiFn : (Δ : List VExpr) → (e₁ e₂ T : VExpr) →
      CitedDerives env U hs (leanSeq Δ (eqJ e₁ e₂ T)) →
      CoreReconM env U hs (Σ A B : VExpr,
        CitedDerives env U hs (leanSeq Δ (eqJ e₁ e₂ (.forallE A B)))))
    (maxNodes : Nat)
    (f a a' Ta : VExpr)
    (da : CitedDerives env U hs (leanSeq Γ (eqJ a a' Ta))) :
    CoreReconM env U hs (Σ (e' T : VExpr),
      CitedDerives env U hs (leanSeq Γ (eqJ (.app f a) e' T))) := do
  chargeCachedStep "liftMajorStep"
  let ⟨Tf, df⟩ ← inferFn Γ f
  let ⟨A, B, dfPi⟩ ← ensurePiFn Γ f f Tf df
  let da' : CitedDerives env U hs (leanSeq Γ (eqJ a a' A)) ←
    if hEq : Ta = A then pure (da.castConcl hEq)
    else do
      let ⟨uA, dConv⟩ ← defEqTypeFn Γ Ta A
      pure (CitedDerives.conv (u := uA) dConv da)
  checkInstSizeC "liftMajorStep" B a maxNodes
  return ⟨.app f a', B.inst a, CitedDerives.app dfPi da'⟩

def tryIotaOrMajorB {env : VEnv} {hs : List Term} (hClosed : LeanCore.EnvClosed env)
    (iota : Lean.Name → List (CitedIotaRule env hs))
    (eta : Lean.Name → Option (CitedEtaRule env hs)) (U : Nat) (Γ : List VExpr)
    (inferFn : (Δ : List VExpr) → (e : VExpr) → CoreReconM env U hs (CitedInferred env U hs Δ e))
    (defEqTypeFn : (Δ : List VExpr) → (A B : VExpr) → CoreReconM env U hs (Σ u : VLevel,
      CitedDerives env U hs (leanSeq Δ (eqJ A B (.sort u)))))
    (defEqTermFn : (Δ : List VExpr) → (a b : VExpr) → CoreReconM env U hs (Σ T : VExpr,
      CitedDerives env U hs (leanSeq Δ (eqJ a b T))))
    (ensureSortFn : (Δ : List VExpr) → (e₁ e₂ T : VExpr) →
      CitedDerives env U hs (leanSeq Δ (eqJ e₁ e₂ T)) →
      CoreReconM env U hs (Σ u : VLevel,
        CitedDerives env U hs (leanSeq Δ (eqJ e₁ e₂ (.sort u)))))
    (ensurePiFn : (Δ : List VExpr) → (e₁ e₂ T : VExpr) →
      CitedDerives env U hs (leanSeq Δ (eqJ e₁ e₂ T)) →
      CoreReconM env U hs (Σ A B : VExpr,
        CitedDerives env U hs (leanSeq Δ (eqJ e₁ e₂ (.forallE A B)))))
    (whnfFn : (e : VExpr) → CoreReconM env U hs (Σ (e' T : VExpr),
      CitedDerives env U hs (leanSeq Γ (eqJ e e' T))))
    (maxNodes : Nat) (f a : VExpr) :
    CoreReconM env U hs (Option (Σ (e' T : VExpr),
      CitedDerives env U hs (leanSeq Γ (eqJ (.app f a) e' T)))) := do
  chargeCachedStep "tryIotaOrMajor"
  let (head, allArgs) := InductiveAdmission.unAppV (.app f a)
  match head with
  | .const recName ls =>
    let rules := iota recName
    if rules.isEmpty then
      pure none
    else
      let (cHead, cArgs) := InductiveAdmission.unAppV a
      let rec tryRules : List (CitedIotaRule env hs) →
          CoreReconM env U hs (Option (Σ (e' T : VExpr),
            CitedDerives env U hs (leanSeq Γ (eqJ (.app f a) e' T))))
        | [] => pure none
        | r :: rest =>
          match cHead with
          | .const ctorName _ =>
            if allArgs.length == r.numRecArgs && ctorName == r.ctorName &&
               cArgs.length == r.numCtorParams + r.numFields then do
              let ruleArgs := allArgs.take r.numPrefixArgs ++ cArgs.drop r.numCtorParams
              match ← tryCachedBranch (tryIotaRuleB hClosed U Γ inferFn defEqTypeFn defEqTermFn ensurePiFn maxNodes r ls ruleArgs (.app f a)) with
              | some res => pure (some res)
              | none => tryRules rest
            else tryRules rest
          | _ => tryRules rest
      match ← tryRules rules with
      | some res => pure (some res)
      | none =>
        if rules.any (fun r => allArgs.length == r.numRecArgs) then
          let ⟨a', Ta, da⟩ ← whnfFn a
          if a' != a then do
            let res ← liftMajorStepB U Γ inferFn defEqTypeFn ensurePiFn maxNodes f a a' Ta da
            pure (some res)
          else
            let tryK : CoreReconM env U hs (Σ (e' T : VExpr),
                CitedDerives env U hs (leanSeq Γ (eqJ (.app f a) e' T))) :=
              match rules with
              | [r] =>
                if r.numFields == 0 && allArgs.length == r.numRecArgs then do
                  let ctorApp := VExpr.appN ((VExpr.const r.ctorName r.ctorLs).instL ls)
                    (allArgs.take r.numCtorParams)
                  if ctorApp == a then
                    throw (.err (.notConvertible "K-rule target already matches constructor"))
                  else do
                    let ⟨Ta0, da0⟩ ← inferFn Γ a
                    let ⟨STa, dSTa⟩ ← inferFn Γ Ta0
                    let ⟨uMaj, dUMaj⟩ ← ensureSortFn Γ Ta0 Ta0 STa dSTa
                    match proveLevelEquiv U uMaj .zero with
                    | none => throw (.err (.notConvertible "K-rule major premise type is not in Prop"))
                    | some ⟨⟨huWF, h0WF, hu0⟩⟩ => do
                      let dProp : CitedDerives env U hs (leanSeq Γ (eqJ Ta0 Ta0 (.sort .zero))) :=
                        if hEq0 : uMaj = .zero then dUMaj.castConcl (congrArg VExpr.sort hEq0)
                        else CitedDerives.conv (u := .succ uMaj) (CitedDerives.sortEq huWF h0WF hu0) dUMaj
                      let ⟨TCtor, dCtor⟩ ← inferFn Γ ctorApp
                      let dCtor' : CitedDerives env U hs (leanSeq Γ (eqJ ctorApp ctorApp Ta0)) ←
                        if hEqT : TCtor = Ta0 then pure (dCtor.castConcl hEqT)
                        else do
                          let ⟨uT, dConvT⟩ ← defEqTypeFn Γ TCtor Ta0
                          pure (CitedDerives.conv (u := uT) dConvT dCtor)
                      liftMajorStepB U Γ inferFn defEqTypeFn ensurePiFn maxNodes f a ctorApp Ta0
                        (CitedDerives.proofIrrel dProp da0 dCtor')
                else throw (.err (.notConvertible "expression is in weak head normal form"))
              | _ => throw (.err (.notConvertible "expression is in weak head normal form"))
            match ← tryCachedBranch tryK with
            | some res => pure (some res)
            | none =>
              let tryZeroEta : CoreReconM env U hs (Σ (e' T : VExpr),
                  CitedDerives env U hs (leanSeq Γ (eqJ (.app f a) e' T))) := do
                let ⟨Ta0, _⟩ ← inferFn Γ a
                let ⟨TaWhnf, _, _⟩ ← whnfFn Ta0
                match InductiveAdmission.unAppV TaWhnf with
                | (.const sName sLs, sArgs) =>
                  match eta sName with
                  | some etaR =>
                    if etaR.isZeroField then do
                      let ⟨rhsRed, TRhs, dEta⟩ ← applyEtaRuleB hClosed U Γ inferFn defEqTypeFn ensurePiFn maxNodes
                        etaR sLs sArgs a
                      if rhsRed == a then
                        throw (.err (.notConvertible "eta target already matches major premise"))
                      else
                        liftMajorStepB U Γ inferFn defEqTypeFn ensurePiFn maxNodes f a rhsRed TRhs dEta
                    else throw (.err (.notConvertible "expression is in weak head normal form"))
                  | none => throw (.err (.notConvertible "expression is in weak head normal form"))
                | _ => throw (.err (.notConvertible "expression is in weak head normal form"))
              tryCachedBranch tryZeroEta
        else
          pure none
  | _ => pure none

def tryFunEtaB {env : VEnv} {hs : List Term} (U : Nat) (Γ : List VExpr)
    (inferFn : (Δ : List VExpr) → (e : VExpr) → CoreReconM env U hs (CitedInferred env U hs Δ e))
    (defEqTypeFn : (Δ : List VExpr) → (A B : VExpr) → CoreReconM env U hs (Σ u : VLevel,
      CitedDerives env U hs (leanSeq Δ (eqJ A B (.sort u)))))
    (defEqTermFn : (Δ : List VExpr) → (a b : VExpr) → CoreReconM env U hs (Σ T : VExpr,
      CitedDerives env U hs (leanSeq Δ (eqJ a b T))))
    (ensurePiFn : (Δ : List VExpr) → (e₁ e₂ T : VExpr) →
      CitedDerives env U hs (leanSeq Δ (eqJ e₁ e₂ T)) →
      CoreReconM env U hs (Σ A B : VExpr,
        CitedDerives env U hs (leanSeq Δ (eqJ e₁ e₂ (.forallE A B)))))
    (e₁ e₂ : VExpr) (fallbackErr : BoundedDecline) :
    CoreReconM env U hs (Σ T : VExpr,
      CitedDerives env U hs (leanSeq Γ (eqJ e₁ e₂ T))) := do
  chargeCachedStep "tryFunEta"
  let attempt : CoreReconM env U hs (Σ T : VExpr, CitedDerives env U hs (leanSeq Γ (eqJ e₁ e₂ T))) :=
    match e₁, e₂ with
    | .lam _ _, .lam _ _ => throw fallbackErr
    | .lam A b, e₂ => do
      let ⟨T₂, d₂⟩ ← inferFn Γ e₂
      let ⟨A₂, B₂, d₂Pi⟩ ← ensurePiFn Γ e₂ e₂ T₂ d₂
      let dEta := CitedDerives.eta d₂Pi
      if hA : A = A₂ then
        if hb : b = .app e₂.lift (.bvar 0) then
          have hLamEq : VExpr.lam A₂ (.app e₂.lift (.bvar 0)) = VExpr.lam A b := by rw [hA, hb]
          return ⟨.forallE A₂ B₂, dEta.castLhs hLamEq⟩
        else
          let ⟨uA, dDom⟩ ← defEqTypeFn Γ A A₂
          let ⟨B', dBody⟩ ← defEqTermFn (A :: Γ) b (.app e₂.lift (.bvar 0))
          let dLam := CitedDerives.lam (u := uA) dDom dBody
          if hTy : VExpr.forallE A B' = .forallE A₂ B₂ then
            return ⟨.forallE A₂ B₂, CitedDerives.trans (dLam.castConcl hTy) dEta⟩
          else
            let ⟨uT, dConv⟩ ← defEqTypeFn Γ (.forallE A B') (.forallE A₂ B₂)
            return ⟨.forallE A₂ B₂, CitedDerives.trans (CitedDerives.conv (u := uT) dConv dLam) dEta⟩
      else
        let ⟨uA, dDom⟩ ← defEqTypeFn Γ A A₂
        let ⟨B', dBody⟩ ← defEqTermFn (A :: Γ) b (.app e₂.lift (.bvar 0))
        let dLam := CitedDerives.lam (u := uA) dDom dBody
        if hTy : VExpr.forallE A B' = .forallE A₂ B₂ then
          return ⟨.forallE A₂ B₂, CitedDerives.trans (dLam.castConcl hTy) dEta⟩
        else
          let ⟨uT, dConv⟩ ← defEqTypeFn Γ (.forallE A B') (.forallE A₂ B₂)
          return ⟨.forallE A₂ B₂, CitedDerives.trans (CitedDerives.conv (u := uT) dConv dLam) dEta⟩
    | e₁, .lam A b => do
      let ⟨T₁, d₁⟩ ← inferFn Γ e₁
      let ⟨A₁, B₁, d₁Pi⟩ ← ensurePiFn Γ e₁ e₁ T₁ d₁
      let dEta := CitedDerives.eta d₁Pi
      if hA : A₁ = A then
        if hb : .app e₁.lift (.bvar 0) = b then
          have hLamEq : VExpr.lam A₁ (.app e₁.lift (.bvar 0)) = VExpr.lam A b := by rw [hA, hb]
          return ⟨.forallE A₁ B₁, (CitedDerives.symm dEta).castRhs hLamEq⟩
        else
          let ⟨uA, dDom⟩ ← defEqTypeFn Γ A₁ A
          let ⟨B', dBody⟩ ← defEqTermFn (A₁ :: Γ) (.app e₁.lift (.bvar 0)) b
          let dLam := CitedDerives.lam (u := uA) dDom dBody
          if hTy : VExpr.forallE A₁ B' = .forallE A₁ B₁ then
            return ⟨.forallE A₁ B₁, CitedDerives.trans (CitedDerives.symm dEta) (dLam.castConcl hTy)⟩
          else
            let ⟨uT, dConv⟩ ← defEqTypeFn Γ (.forallE A₁ B') (.forallE A₁ B₁)
            return ⟨.forallE A₁ B₁, CitedDerives.trans (CitedDerives.symm dEta) (CitedDerives.conv (u := uT) dConv dLam)⟩
      else
        let ⟨uA, dDom⟩ ← defEqTypeFn Γ A₁ A
        let ⟨B', dBody⟩ ← defEqTermFn (A₁ :: Γ) (.app e₁.lift (.bvar 0)) b
        let dLam := CitedDerives.lam (u := uA) dDom dBody
        if hTy : VExpr.forallE A₁ B' = .forallE A₁ B₁ then
          return ⟨.forallE A₁ B₁, CitedDerives.trans (CitedDerives.symm dEta) (dLam.castConcl hTy)⟩
        else
          let ⟨uT, dConv⟩ ← defEqTypeFn Γ (.forallE A₁ B') (.forallE A₁ B₁)
          return ⟨.forallE A₁ B₁, CitedDerives.trans (CitedDerives.symm dEta) (CitedDerives.conv (u := uT) dConv dLam)⟩
    | _, _ => throw fallbackErr
  match ← tryCachedBranch attempt with
  | some res => pure res
  | none => throw fallbackErr

def tryStructEtaB {env : VEnv} {hs : List Term} (hClosed : LeanCore.EnvClosed env)
    (eta : Lean.Name → Option (CitedEtaRule env hs)) (U : Nat) (Γ : List VExpr)
    (inferFn : (Δ : List VExpr) → (e : VExpr) → CoreReconM env U hs (CitedInferred env U hs Δ e))
    (defEqTypeFn : (Δ : List VExpr) → (A B : VExpr) → CoreReconM env U hs (Σ u : VLevel,
      CitedDerives env U hs (leanSeq Δ (eqJ A B (.sort u)))))
    (ensurePiFn : (Δ : List VExpr) → (e₁ e₂ T : VExpr) →
      CitedDerives env U hs (leanSeq Δ (eqJ e₁ e₂ T)) →
      CoreReconM env U hs (Σ A B : VExpr,
        CitedDerives env U hs (leanSeq Δ (eqJ e₁ e₂ (.forallE A B)))))
    (whnfFn : (e : VExpr) → CoreReconM env U hs (Σ (e' T : VExpr),
      CitedDerives env U hs (leanSeq Γ (eqJ e e' T))))
    (maxNodes : Nat) (e₁ e₂ : VExpr) (fallbackErr : BoundedDecline) :
    CoreReconM env U hs (Σ T : VExpr,
      CitedDerives env U hs (leanSeq Γ (eqJ e₁ e₂ T))) := do
  chargeCachedStep "tryStructEta"
  let attempt : CoreReconM env U hs (Σ T : VExpr, CitedDerives env U hs (leanSeq Γ (eqJ e₁ e₂ T))) :=
    match e₁, e₂ with
    | .sort _, _ | .forallE _ _, _ | .lam _ _, _
    | _, .sort _ | _, .forallE _ _ | _, .lam _ _ => throw fallbackErr
    | e₁, e₂ => do
      let ⟨T₁, _⟩ ← inferFn Γ e₁
      let ⟨T₁Whnf, _, _⟩ ← whnfFn T₁
      match InductiveAdmission.unAppV T₁Whnf with
      | (.const sName ls, tArgs) =>
        match eta sName with
        | none => throw fallbackErr
        | some etaR =>
          let ⟨rhs₁, TApp₁, d₁⟩ ← applyEtaRuleB hClosed U Γ inferFn defEqTypeFn ensurePiFn maxNodes etaR ls tArgs e₁
          let ⟨rhs₂, TApp₂, d₂⟩ ← applyEtaRuleB hClosed U Γ inferFn defEqTypeFn ensurePiFn maxNodes etaR ls tArgs e₂
          if hRhs : rhs₂ = rhs₁ then
            if hT : TApp₂ = TApp₁ then
              return ⟨TApp₁, CitedDerives.trans d₁ (CitedDerives.symm ((d₂.castConcl hT).castRhs hRhs))⟩
            else
              let ⟨u, dConv⟩ ← defEqTypeFn Γ TApp₂ TApp₁
              return ⟨TApp₁, CitedDerives.trans d₁ (CitedDerives.symm ((CitedDerives.conv (u := u) dConv d₂).castRhs hRhs))⟩
          else throw fallbackErr
      | _ => throw fallbackErr
  match ← tryCachedBranch attempt with
  | some res => pure res
  | none => throw fallbackErr

/-- O(k) inside-out beta spine helper when the head of `target` is `.lam A0 b0`. -/
def betaAppSpineAuxB {env : VEnv} {hs : List Term} (U : Nat) (Γ : List VExpr)
    (inferFn : (Δ : List VExpr) → (e : VExpr) → CoreReconM env U hs (CitedInferred env U hs Δ e))
    (defEqTypeFn : (Δ : List VExpr) → (A B : VExpr) → CoreReconM env U hs (Σ u : VLevel,
      CitedDerives env U hs (leanSeq Δ (eqJ A B (.sort u)))))
    (ensurePiFn : (Δ : List VExpr) → (e₁ e₂ T : VExpr) →
      CitedDerives env U hs (leanSeq Δ (eqJ e₁ e₂ T)) →
      CoreReconM env U hs (Σ A B : VExpr,
        CitedDerives env U hs (leanSeq Δ (eqJ e₁ e₂ (.forallE A B)))))
    (maxNodes : Nat)
    (target : VExpr) (A0 b0 : VExpr) : (args : List VExpr) → VExpr.appN (.lam A0 b0) args = target →
    CoreReconM env U hs (Option (Σ (e' T : VExpr),
      CitedDerives env U hs (leanSeq Γ (eqJ target e' T))))
  | [], _ => pure none
  | a0 :: rest, hTarget => do
    chargeCachedStep "betaAppSpine"
    let ⟨Ta0, da0Raw⟩ ← inferFn Γ a0
    let da0 : CitedDerives env U hs (leanSeq Γ (eqJ a0 a0 A0)) ←
      if hEq : Ta0 = A0 then pure (da0Raw.castConcl hEq)
      else do
        let ⟨uA, dConv⟩ ← defEqTypeFn Γ Ta0 A0
        pure (CitedDerives.conv (u := uA) dConv da0Raw)
    let ⟨B0, db0⟩ ← inferFn (A0 :: Γ) b0
    checkInstSizeC "betaAppSpine.body" b0 a0 maxNodes
    checkInstSizeC "betaAppSpine.ty" B0 a0 maxNodes
    let dBeta0 : CitedDerives env U hs
        (leanSeq Γ (eqJ (.app (.lam A0 b0) a0) (b0.inst a0) (B0.inst a0))) :=
      CitedDerives.beta db0 da0
    let ⟨res, TOut, dOut⟩ ← applyBetaSpineB U Γ inferFn defEqTypeFn ensurePiFn maxNodes
      (.app (.lam A0 b0) a0) (b0.inst a0) (B0.inst a0) dBeta0 rest
    return some ⟨res, TOut, dOut.castLhs hTarget⟩

/-- O(k) inside-out delta unfolding of ONE top-level definition at the head of `target`,
immediately beta-reducing any leading lambdas as arguments are applied. -/
def unfoldDeltaHeadAuxB {env : VEnv} {hs : List Term} (hClosed : LeanCore.EnvClosed env)
    (cenv : CitedEnv env hs) (U : Nat) (Γ : List VExpr)
    (inferFn : (Δ : List VExpr) → (e : VExpr) → CoreReconM env U hs (CitedInferred env U hs Δ e))
    (defEqTypeFn : (Δ : List VExpr) → (A B : VExpr) → CoreReconM env U hs (Σ u : VLevel,
      CitedDerives env U hs (leanSeq Δ (eqJ A B (.sort u)))))
    (ensurePiFn : (Δ : List VExpr) → (e₁ e₂ T : VExpr) →
      CitedDerives env U hs (leanSeq Δ (eqJ e₁ e₂ T)) →
      CoreReconM env U hs (Σ A B : VExpr,
        CitedDerives env U hs (leanSeq Δ (eqJ e₁ e₂ (.forallE A B)))))
    (maxNodes : Nat)
    (target : VExpr) : (head : VExpr) → (args : List VExpr) → VExpr.appN head args = target →
    CoreReconM env U hs (Option (Σ (e' T : VExpr),
      CitedDerives env U hs (leanSeq Γ (eqJ target e' T))))
  | .const c ls, args, hTarget => do
    chargeCachedStep "unfoldDeltaHead"
    match cenv.delta c with
    | none => pure none
    | some ⟨df, ⟨hdf, hlhs, hfact⟩⟩ =>
      if hlen : ls.length = df.uvars then
        match proveLevelsWF U ls with
        | none => pure none
        | some ⟨hwf⟩ => do
          have hLhsEq : df.lhs.instL ls = .const c ls := by
            rw [hlhs]; exact const_params_instL c ls hlen
          let dExtra : CitedDerives env U hs
              (leanSeq Γ (eqJ (.const c ls) (df.rhs.instL ls) (df.type.instL ls))) :=
            (CitedDerives.extra (Γ := Γ) hClosed hdf hwf hlen hfact).castLhs hLhsEq
          let ⟨res, TOut, dOut⟩ ← applyBetaSpineB U Γ inferFn defEqTypeFn ensurePiFn maxNodes
            (.const c ls) (df.rhs.instL ls) (df.type.instL ls) dExtra args
          return some ⟨res, TOut, dOut.castLhs hTarget⟩
      else pure none
  | _, _, _ => pure none

def isAtomicVExpr : VExpr → Bool
  | .bvar _ | .sort _ => true
  | _ => false

mutual

/-- Single weak-head reduction step WITHOUT top-level delta unfolding (O(k) beta spine,
head reduction of `.app` without delta, recursor `iota`, K-rule, 0-field eta). -/
def whnfCoreStepB {env : VEnv} {hs : List Term} (hClosed : LeanCore.EnvClosed env)
    (cenv : CitedEnv env hs) (U : Nat) (maxNodes : Nat) (Γ : List VExpr) (fuel : Nat) (e : VExpr) :
    CoreReconM env U hs (Option (Σ (e' T : VExpr),
      CitedDerives env U hs (leanSeq Γ (eqJ e e' T)))) :=
  match fuel, e with
  | 0, _ => throw (.err (.fuelExhausted "whnfCoreStep"))
  | fuel + 1, .app f a => do
    chargeCachedStep "whnfCoreStep"
    checkExprSizeC "whnfCoreStep" (.app f a) maxNodes
    let p := InductiveAdmission.unAppV (.app f a)
    match hp : p.1 with
    | .lam A0 b0 =>
      have hTarget : VExpr.appN (.lam A0 b0) p.2 = .app f a := by
        rw [← hp]; exact unAppV_appN (.app f a)
      betaAppSpineAuxB U Γ
        (fun Δ x => inferDeclB hClosed cenv U maxNodes Δ fuel x)
        (fun Δ A B => defEqTypeDB hClosed cenv U maxNodes Δ fuel A B)
        (fun Δ x₁ x₂ T d => ensurePiEqB hClosed cenv U maxNodes Δ fuel x₁ x₂ T d)
        maxNodes (.app f a) A0 b0 p.2 hTarget
    | _ =>
      match ← whnfCoreStepB hClosed cenv U maxNodes Γ fuel f with
      | some ⟨f', Tf, df⟩ => do
        let ⟨A, B, dfPi⟩ ← ensurePiEqB hClosed cenv U maxNodes Γ fuel f f' Tf df
        let ⟨Ta, da⟩ ← inferDeclB hClosed cenv U maxNodes Γ fuel a
        let da' : CitedDerives env U hs (leanSeq Γ (eqJ a a A)) ←
          if hEq : Ta = A then pure (da.castConcl hEq)
          else do
            let ⟨uA, dConv⟩ ← defEqTypeDB hClosed cenv U maxNodes Γ fuel Ta A
            pure (CitedDerives.conv (u := uA) dConv da)
        checkInstSizeC "whnfCoreStep.app" B a maxNodes
        return some ⟨.app f' a, B.inst a, CitedDerives.app dfPi da'⟩
      | none =>
        tryIotaOrMajorB hClosed cenv.iota cenv.eta U Γ
          (fun Δ x => inferDeclB hClosed cenv U maxNodes Δ fuel x)
          (fun Δ A B => defEqTypeDB hClosed cenv U maxNodes Δ fuel A B)
          (fun Δ a b => defEqTermB hClosed cenv U maxNodes Δ fuel true a b)
          (fun Δ x₁ x₂ T d => ensureSortEqB hClosed cenv U maxNodes Δ fuel x₁ x₂ T d)
          (fun Δ x₁ x₂ T d => ensurePiEqB hClosed cenv U maxNodes Δ fuel x₁ x₂ T d)
          (fun x => whnfB hClosed cenv U maxNodes Γ fuel x)
          maxNodes f a
  | _ + 1, _ => pure none
termination_by fuel

/-- Left-associative `whnfCore` loop maintaining a SINGLE fixed type `curT`:
`dAcc : Γ ⊢ orig ≡ cur : curT`. Stops immediately without re-inferring `cur`. -/
def whnfCoreLoopB {env : VEnv} {hs : List Term} (hClosed : LeanCore.EnvClosed env)
    (cenv : CitedEnv env hs) (U : Nat) (maxNodes : Nat) (Γ : List VExpr) (fuel : Nat)
    (orig cur curT : VExpr)
    (dAcc : CitedDerives env U hs (leanSeq Γ (eqJ orig cur curT))) :
    CoreReconM env U hs (Σ (eW T : VExpr),
      CitedDerives env U hs (leanSeq Γ (eqJ orig eW T))) :=
  match fuel with
  | 0 => throw (.err (.fuelExhausted "whnfCoreLoop"))
  | fuel + 1 => do
    chargeCachedStep "whnfCoreLoop"
    let cache ← getReconCache
    match cache.lookupWhnfCore? Γ cur with
    | some ⟨eW, TW, dW⟩ =>
      if eW == cur then
        pure ⟨cur, curT, dAcc⟩
      else
        let dW' : CitedDerives env U hs (leanSeq Γ (eqJ cur eW curT)) ←
          if hT : TW = curT then pure (dW.castConcl hT)
          else do
            let ⟨u, dConv⟩ ← defEqTypeDB hClosed cenv U maxNodes Γ fuel TW curT
            pure (CitedDerives.conv (u := u) dConv dW)
        pure ⟨eW, curT, CitedDerives.trans dAcc dW'⟩
    | none =>
      match ← whnfCoreStepB hClosed cenv U maxNodes Γ fuel cur with
      | none => pure ⟨cur, curT, dAcc⟩
      | some ⟨next, TStep, dStep0⟩ =>
        let dStep : CitedDerives env U hs (leanSeq Γ (eqJ cur next curT)) ←
          if hT : TStep = curT then pure (dStep0.castConcl hT)
          else do
            let ⟨u, dConv⟩ ← defEqTypeDB hClosed cenv U maxNodes Γ fuel TStep curT
            pure (CitedDerives.conv (u := u) dConv dStep0)
        whnfCoreLoopB hClosed cenv U maxNodes Γ fuel orig next curT (CitedDerives.trans dAcc dStep)
termination_by fuel

/-- Weak-head normalization WITHOUT top-level delta unfolding (memoized per `(Γ, e)`). -/
def whnfCoreB {env : VEnv} {hs : List Term} (hClosed : LeanCore.EnvClosed env)
    (cenv : CitedEnv env hs) (U : Nat) (maxNodes : Nat) (Γ : List VExpr) (fuel : Nat) (e : VExpr) :
    CoreReconM env U hs (Σ (eW T : VExpr),
      CitedDerives env U hs (leanSeq Γ (eqJ e eW T))) :=
  match fuel with
  | 0 => throw (.err (.fuelExhausted "whnfCore"))
  | fuel + 1 => do
    if !isAtomicVExpr e then
      let cache ← getReconCache
      if let some hit := cache.lookupWhnfCore? Γ e then
        return hit
    chargeCachedStep "whnfCore"
    let res ← match ← whnfCoreStepB hClosed cenv U maxNodes Γ fuel e with
      | none =>
        let ⟨T, d⟩ ← inferDeclB hClosed cenv U maxNodes Γ fuel e
        pure ⟨e, T, d⟩
      | some ⟨e1, T1, d1⟩ =>
        whnfCoreLoopB hClosed cenv U maxNodes Γ fuel e e1 T1 d1
    if !isAtomicVExpr e then
      modifyReconCache fun c => { c with whnfCore := c.whnfCore.insert ⟨Γ, e⟩ ⟨Γ, e, res.1, res.2.1, res.2.2⟩ }
    return res
termination_by fuel

/-- Unfold ONE top-level delta definition at the head of `e` (with O(k) beta spine). -/
def unfoldDeltaHeadB {env : VEnv} {hs : List Term} (hClosed : LeanCore.EnvClosed env)
    (cenv : CitedEnv env hs) (U : Nat) (maxNodes : Nat) (Γ : List VExpr) (fuel : Nat) (e : VExpr) :
    CoreReconM env U hs (Option (Σ (e' T : VExpr),
      CitedDerives env U hs (leanSeq Γ (eqJ e e' T)))) :=
  match fuel with
  | 0 => throw (.err (.fuelExhausted "unfoldDeltaHead"))
  | fuel + 1 => do
    checkExprSizeC "unfoldDeltaHead" e maxNodes
    let p := InductiveAdmission.unAppV e
    unfoldDeltaHeadAuxB hClosed cenv U Γ
      (fun Δ x => inferDeclB hClosed cenv U maxNodes Δ fuel x)
      (fun Δ A B => defEqTypeDB hClosed cenv U maxNodes Δ fuel A B)
      (fun Δ x₁ x₂ T d => ensurePiEqB hClosed cenv U maxNodes Δ fuel x₁ x₂ T d)
      maxNodes e p.1 p.2 (unAppV_appN e)
termination_by fuel

/-- Left-associative full `whnf` loop maintaining a SINGLE fixed type `curT`. -/
def whnfLoopB {env : VEnv} {hs : List Term} (hClosed : LeanCore.EnvClosed env)
    (cenv : CitedEnv env hs) (U : Nat) (maxNodes : Nat) (Γ : List VExpr) (fuel : Nat)
    (orig cur curT : VExpr)
    (dAcc : CitedDerives env U hs (leanSeq Γ (eqJ orig cur curT))) :
    CoreReconM env U hs (Σ (eW T : VExpr),
      CitedDerives env U hs (leanSeq Γ (eqJ orig eW T))) :=
  match fuel with
  | 0 => throw (.err (.fuelExhausted "whnfLoop"))
  | fuel + 1 => do
    chargeCachedStep "whnfLoop"
    let cache ← getReconCache
    match cache.lookupWhnf? Γ cur with
    | some ⟨eW, TW, dW⟩ =>
      if eW == cur then
        pure ⟨cur, curT, dAcc⟩
      else
        let dW' : CitedDerives env U hs (leanSeq Γ (eqJ cur eW curT)) ←
          if hT : TW = curT then pure (dW.castConcl hT)
          else do
            let ⟨u, dConv⟩ ← defEqTypeDB hClosed cenv U maxNodes Γ fuel TW curT
            pure (CitedDerives.conv (u := u) dConv dW)
        pure ⟨eW, curT, CitedDerives.trans dAcc dW'⟩
    | none =>
      let ⟨w, Tw, dCore0⟩ ← whnfCoreB hClosed cenv U maxNodes Γ fuel cur
      let ⟨cur', dAcc'⟩ : Σ c' : VExpr, CitedDerives env U hs (leanSeq Γ (eqJ orig c' curT)) ←
        if cur == w then pure ⟨cur, dAcc⟩
        else do
          let dCore : CitedDerives env U hs (leanSeq Γ (eqJ cur w curT)) ←
            if hT : Tw = curT then pure (dCore0.castConcl hT)
            else do
              let ⟨u, dConv⟩ ← defEqTypeDB hClosed cenv U maxNodes Γ fuel Tw curT
              pure (CitedDerives.conv (u := u) dConv dCore0)
          pure ⟨w, CitedDerives.trans dAcc dCore⟩
      match ← unfoldDeltaHeadB hClosed cenv U maxNodes Γ fuel cur' with
      | none => pure ⟨cur', curT, dAcc'⟩
      | some ⟨next, TStep, dDelta0⟩ =>
        let dDelta : CitedDerives env U hs (leanSeq Γ (eqJ cur' next curT)) ←
          if hT : TStep = curT then pure (dDelta0.castConcl hT)
          else do
            let ⟨u, dConv⟩ ← defEqTypeDB hClosed cenv U maxNodes Γ fuel TStep curT
            pure (CitedDerives.conv (u := u) dConv dDelta0)
        whnfLoopB hClosed cenv U maxNodes Γ fuel orig next curT (CitedDerives.trans dAcc' dDelta)
termination_by fuel

/-- Full weak-head normalization (memoized per `(Γ, e)`, keeping ONE type along reduction). -/
def whnfB {env : VEnv} {hs : List Term} (hClosed : LeanCore.EnvClosed env)
    (cenv : CitedEnv env hs) (U : Nat) (maxNodes : Nat) (Γ : List VExpr) (fuel : Nat) (e : VExpr) :
    CoreReconM env U hs (Σ (eW T : VExpr),
      CitedDerives env U hs (leanSeq Γ (eqJ e eW T))) :=
  match fuel with
  | 0 => throw (.err (.fuelExhausted "whnf"))
  | fuel + 1 => do
    if !isAtomicVExpr e then
      let cache ← getReconCache
      if let some hit := cache.lookupWhnf? Γ e then
        return hit
    chargeCachedStep "whnf"
    let ⟨w0, T0, d0⟩ ← whnfCoreB hClosed cenv U maxNodes Γ fuel e
    let res ← match ← unfoldDeltaHeadB hClosed cenv U maxNodes Γ fuel w0 with
      | none => pure ⟨w0, T0, d0⟩
      | some ⟨next, TStep, dDelta0⟩ =>
        if hEq : w0 = e then
          whnfLoopB hClosed cenv U maxNodes Γ fuel e next TStep (dDelta0.castLhs hEq)
        else do
          let dDelta : CitedDerives env U hs (leanSeq Γ (eqJ w0 next T0)) ←
            if hT : TStep = T0 then pure (dDelta0.castConcl hT)
            else do
              let ⟨u, dConv⟩ ← defEqTypeDB hClosed cenv U maxNodes Γ fuel TStep T0
              pure (CitedDerives.conv (u := u) dConv dDelta0)
          whnfLoopB hClosed cenv U maxNodes Γ fuel e next T0 (CitedDerives.trans d0 dDelta)
    if !isAtomicVExpr e then
      modifyReconCache fun c => { c with whnf := c.whnf.insert ⟨Γ, e⟩ ⟨Γ, e, res.1, res.2.1, res.2.2⟩ }
    return res
termination_by fuel

def ensureSortEqB {env : VEnv} {hs : List Term} (hClosed : LeanCore.EnvClosed env)
    (cenv : CitedEnv env hs) (U : Nat) (maxNodes : Nat) (Γ : List VExpr) (fuel : Nat)
    (e₁ e₂ T : VExpr) (de : CitedDerives env U hs (leanSeq Γ (eqJ e₁ e₂ T))) :
    CoreReconM env U hs (Σ u : VLevel,
      CitedDerives env U hs (leanSeq Γ (eqJ e₁ e₂ (.sort u)))) :=
  match fuel, T, de with
  | 0, _, _ => throw (.err (.fuelExhausted "ensureSortEq"))
  | _ + 1, .sort u, de => do
    chargeCachedStep "ensureSortEq"
    pure ⟨u, de⟩
  | fuel + 1, T, de => do
    chargeCachedStep "ensureSortEq"
    checkExprSizeC "ensureSortEq" T maxNodes
    let ⟨Tw, STw, dTw⟩ ← whnfB hClosed cenv U maxNodes Γ fuel T
    match Tw, dTw with
    | .sort u, dTw =>
      let ⟨v, dStepSort⟩ ← ensureSortEqB hClosed cenv U maxNodes Γ fuel T (.sort u) STw dTw
      pure ⟨u, CitedDerives.conv (u := v) dStepSort de⟩
    | _, _ => throw (.err (.notConvertible "expected a Sort type"))
termination_by fuel

def ensurePiEqB {env : VEnv} {hs : List Term} (hClosed : LeanCore.EnvClosed env)
    (cenv : CitedEnv env hs) (U : Nat) (maxNodes : Nat) (Γ : List VExpr) (fuel : Nat)
    (e₁ e₂ T : VExpr) (de : CitedDerives env U hs (leanSeq Γ (eqJ e₁ e₂ T))) :
    CoreReconM env U hs (Σ (A B : VExpr),
      CitedDerives env U hs (leanSeq Γ (eqJ e₁ e₂ (.forallE A B)))) :=
  match fuel, T, de with
  | 0, _, _ => throw (.err (.fuelExhausted "ensurePiEq"))
  | _ + 1, .forallE A B, de => do
    chargeCachedStep "ensurePiEq"
    pure ⟨A, B, de⟩
  | fuel + 1, T, de => do
    chargeCachedStep "ensurePiEq"
    checkExprSizeC "ensurePiEq" T maxNodes
    let ⟨Tw, STw, dTw⟩ ← whnfB hClosed cenv U maxNodes Γ fuel T
    match Tw, dTw with
    | .forallE A B, dTw =>
      let ⟨v, dStepSort⟩ ← ensureSortEqB hClosed cenv U maxNodes Γ fuel T (.forallE A B) STw dTw
      pure ⟨A, B, CitedDerives.conv (u := v) dStepSort de⟩
    | _, _ => throw (.err (.notConvertible "expected a Pi type"))
termination_by fuel

/-- Structural comparison + function-eta + structure-eta on already-WHNF terms `w₁, w₂`
(neither delta-headed). -/
def defEqWHNFB {env : VEnv} {hs : List Term} (hClosed : LeanCore.EnvClosed env)
    (cenv : CitedEnv env hs) (U : Nat) (maxNodes : Nat) (Γ : List VExpr) (fuel : Nat)
    (w₁ w₂ : VExpr) :
    CoreReconM env U hs (Σ T : VExpr,
      CitedDerives env U hs (leanSeq Γ (eqJ w₁ w₂ T))) :=
  match fuel with
  | 0 => throw (.err (.fuelExhausted "defEqWHNF"))
  | fuel + 1 => do
    chargeCachedStep "defEqWHNF"
    let structAction : CoreReconM env U hs (Σ T : VExpr,
        CitedDerives env U hs (leanSeq Γ (eqJ w₁ w₂ T))) :=
      match w₁, w₂ with
      | .sort l₁, .sort l₂ =>
        match proveLevelEquiv U l₁ l₂ with
        | some ⟨⟨w₁, w₂, heqv⟩⟩ =>
          pure ⟨.sort (.succ l₁), CitedDerives.sortEq w₁ w₂ heqv⟩
        | none => throw (.err (.notConvertible "unequal universe levels"))
      | .forallE A₁ B₁, .forallE A₂ B₂ => do
        let ⟨u, dA⟩ ← defEqTypeDB hClosed cenv U maxNodes Γ fuel A₁ A₂
        let ⟨v, dB⟩ ← defEqTypeDB hClosed cenv U maxNodes (A₁ :: Γ) fuel B₁ B₂
        return ⟨.sort (.imax u v), CitedDerives.pi (u := u) (v := v) dA dB⟩
      | .lam A₁ b₁, .lam A₂ b₂ => do
        let ⟨u, dA⟩ ← defEqTypeDB hClosed cenv U maxNodes Γ fuel A₁ A₂
        let ⟨B, db⟩ ← defEqTermB hClosed cenv U maxNodes (A₁ :: Γ) fuel true b₁ b₂
        return ⟨.forallE A₁ B, CitedDerives.lam (u := u) dA db⟩
      | .app f₁ a₁, .app f₂ a₂ => do
        if sameConstArityLevelsV U (.app f₁ a₁) (.app f₂ a₂) then
          compareSameHeadArgsB hClosed cenv U Γ
            (fun Δ x => inferDeclB hClosed cenv U maxNodes Δ fuel x)
            (fun Δ a b => defEqTermB hClosed cenv U maxNodes Δ fuel true a b)
            (fun Δ A B => defEqTypeDB hClosed cenv U maxNodes Δ fuel A B)
            (fun Δ x₁ x₂ T d => ensurePiEqB hClosed cenv U maxNodes Δ fuel x₁ x₂ T d)
            maxNodes (.app f₁ a₁) (.app f₂ a₂)
        else
          let ⟨Tf, df⟩ ← defEqTermB hClosed cenv U maxNodes Γ fuel true f₁ f₂
          let ⟨A, B, dfPi⟩ ← ensurePiEqB hClosed cenv U maxNodes Γ fuel f₁ f₂ Tf df
          let ⟨Ta, da⟩ ← defEqTermB hClosed cenv U maxNodes Γ fuel true a₁ a₂
          checkInstSizeC "defEqWHNF.app" B a₁ maxNodes
          if hEqA : Ta = A then
            return ⟨B.inst a₁, CitedDerives.app dfPi (da.castConcl hEqA)⟩
          else do
            let ⟨u, dConv⟩ ← defEqTypeDB hClosed cenv U maxNodes Γ fuel Ta A
            return ⟨B.inst a₁, CitedDerives.app dfPi (CitedDerives.conv (u := u) dConv da)⟩
      | _, _ => throw (.err (.notConvertible "terms are not convertible in core fragment"))
    let stBefore ← get
    let (sRes, stAfter) := structAction.run stBefore
    set stAfter
    match sRes with
    | .ok res => pure res
    | .error err =>
      if err.isBudget then throw err
      else
        match ← tryCachedBranch (tryFunEtaB U Γ
            (fun Δ x => inferDeclB hClosed cenv U maxNodes Δ fuel x)
            (fun Δ A B => defEqTypeDB hClosed cenv U maxNodes Δ fuel A B)
            (fun Δ a b => defEqTermB hClosed cenv U maxNodes Δ fuel true a b)
            (fun Δ x₁ x₂ T d => ensurePiEqB hClosed cenv U maxNodes Δ fuel x₁ x₂ T d)
            w₁ w₂ err) with
        | some res => pure res
        | none =>
          tryStructEtaB hClosed cenv.eta U Γ
            (fun Δ x => inferDeclB hClosed cenv U maxNodes Δ fuel x)
            (fun Δ A B => defEqTypeDB hClosed cenv U maxNodes Δ fuel A B)
            (fun Δ x₁ x₂ T d => ensurePiEqB hClosed cenv U maxNodes Δ fuel x₁ x₂ T d)
            (fun x => whnfB hClosed cenv U maxNodes Γ fuel x)
            maxNodes w₁ w₂ err
termination_by fuel

/-- Unified Lean-kernel lazy-delta comparison loop driven by `ReconBudget.decideLazyDelta`. -/
def defEqLazyDeltaB {env : VEnv} {hs : List Term} (hClosed : LeanCore.EnvClosed env)
    (cenv : CitedEnv env hs) (U : Nat) (maxNodes : Nat) (Γ : List VExpr) (fuel : Nat)
    (e₁ e₂ cur₁ cur₂ : VExpr)
    (c₁ : SideChain env U hs Γ e₁ cur₁) (c₂ : SideChain env U hs Γ e₂ cur₂) :
    CoreReconM env U hs (Σ T : VExpr,
      CitedDerives env U hs (leanSeq Γ (eqJ e₁ e₂ T))) :=
  match fuel with
  | 0 => throw (.err (.fuelExhausted "defEqLazyDelta"))
  | fuel + 1 => do
    chargeCachedStep "defEqLazyDelta"
    let defEqTy := fun Δ A B => defEqTypeDB hClosed cenv U maxNodes Δ fuel A B
    let inferFn := fun Δ x => inferDeclB hClosed cenv U maxNodes Δ fuel x
    -- 1. Reduce both sides by `whnfCoreB` ONLY (no top-level delta unfolding)
    let ⟨w₁, _, dw₁⟩ ← whnfCoreB hClosed cenv U maxNodes Γ fuel cur₁
    let ⟨w₁', c₁'⟩ : Σ x : VExpr, SideChain env U hs Γ e₁ x ←
      if cur₁ == w₁ then pure ⟨cur₁, c₁⟩
      else do
        let cNext ← c₁.compose defEqTy dw₁
        pure ⟨w₁, cNext⟩
    let ⟨w₂, _, dw₂⟩ ← whnfCoreB hClosed cenv U maxNodes Γ fuel cur₂
    let ⟨w₂', c₂'⟩ : Σ x : VExpr, SideChain env U hs Γ e₂ x ←
      if cur₂ == w₂ then pure ⟨cur₂, c₂⟩
      else do
        let cNext ← c₂.compose defEqTy dw₂
        pure ⟨w₂, cNext⟩
    -- 2. Syntactic match after `whnfCoreB`
    if hW : w₁' = w₂' then
      stitchSyntacticB inferFn defEqTy hW c₁' c₂'
    else
      -- 3. Same-constant fast path with equivalent levels
      match tryConstEqB hClosed cenv U Γ w₁' w₂' with
      | some ⟨TMid, dMid⟩ => stitchSidesB defEqTy c₁' dMid c₂'
      | none =>
        -- 4. Unified lazy-delta decision (`ReconBudget.decideLazyDelta`)
        let left? := cenv.deltaHeadInfo? U w₁'
        let right? := cenv.deltaHeadInfo? U w₂'
        let same := sameConstArityLevelsV U w₁' w₂'
        match decideLazyDelta left? right? same with
        | none =>
          let ⟨TMid, dMid⟩ ← defEqWHNFB hClosed cenv U maxNodes Γ fuel w₁' w₂'
          stitchSidesB defEqTy c₁' dMid c₂'
        | some .tryArgsThenUnfoldBoth =>
          match ← tryCachedBranchCapped defaultSpeculativeArgBudget (compareSameHeadArgsB hClosed cenv U Γ
              inferFn
              (fun Δ a b => defEqTermB hClosed cenv U maxNodes Δ fuel true a b)
              defEqTy
              (fun Δ x₁ x₂ T d => ensurePiEqB hClosed cenv U maxNodes Δ fuel x₁ x₂ T d)
              maxNodes w₁' w₂') with
          | some ⟨TMid, dMid⟩ => stitchSidesB defEqTy c₁' dMid c₂'
          | none =>
            let ⟨n₁, c₁Next, ch₁⟩ : Σ x : VExpr, SideChain env U hs Γ e₁ x × Bool ←
              match ← unfoldDeltaHeadB hClosed cenv U maxNodes Γ fuel w₁' with
              | some ⟨x₁, _, dx₁⟩ =>
                let cn ← c₁'.compose defEqTy dx₁
                pure ⟨x₁, cn, x₁ != w₁'⟩
              | none => pure ⟨w₁', c₁', false⟩
            let ⟨n₂, c₂Next, ch₂⟩ : Σ x : VExpr, SideChain env U hs Γ e₂ x × Bool ←
              match ← unfoldDeltaHeadB hClosed cenv U maxNodes Γ fuel w₂' with
              | some ⟨x₂, _, dx₂⟩ =>
                let cn ← c₂'.compose defEqTy dx₂
                pure ⟨x₂, cn, x₂ != w₂'⟩
              | none => pure ⟨w₂', c₂', false⟩
            if !ch₁ && !ch₂ then
              let ⟨TMid, dMid⟩ ← defEqWHNFB hClosed cenv U maxNodes Γ fuel w₁' w₂'
              stitchSidesB defEqTy c₁' dMid c₂'
            else
              defEqLazyDeltaB hClosed cenv U maxNodes Γ fuel e₁ e₂ n₁ n₂ c₁Next c₂Next
        | some .unfoldLeft =>
          match ← unfoldDeltaHeadB hClosed cenv U maxNodes Γ fuel w₁' with
          | some ⟨x₁, _, dx₁⟩ =>
            let cn ← c₁'.compose defEqTy dx₁
            defEqLazyDeltaB hClosed cenv U maxNodes Γ fuel e₁ e₂ x₁ w₂' cn c₂'
          | none =>
            let ⟨TMid, dMid⟩ ← defEqWHNFB hClosed cenv U maxNodes Γ fuel w₁' w₂'
            stitchSidesB defEqTy c₁' dMid c₂'
        | some .unfoldRight =>
          match ← unfoldDeltaHeadB hClosed cenv U maxNodes Γ fuel w₂' with
          | some ⟨x₂, _, dx₂⟩ =>
            let cn ← c₂'.compose defEqTy dx₂
            defEqLazyDeltaB hClosed cenv U maxNodes Γ fuel e₁ e₂ w₁' x₂ c₁' cn
          | none =>
            let ⟨TMid, dMid⟩ ← defEqWHNFB hClosed cenv U maxNodes Γ fuel w₁' w₂'
            stitchSidesB defEqTy c₁' dMid c₂'
        | some .unfoldBoth =>
          let ⟨n₁, c₁Next, ch₁⟩ : Σ x : VExpr, SideChain env U hs Γ e₁ x × Bool ←
            match ← unfoldDeltaHeadB hClosed cenv U maxNodes Γ fuel w₁' with
            | some ⟨x₁, _, dx₁⟩ =>
              let cn ← c₁'.compose defEqTy dx₁
              pure ⟨x₁, cn, x₁ != w₁'⟩
            | none => pure ⟨w₁', c₁', false⟩
          let ⟨n₂, c₂Next, ch₂⟩ : Σ x : VExpr, SideChain env U hs Γ e₂ x × Bool ←
            match ← unfoldDeltaHeadB hClosed cenv U maxNodes Γ fuel w₂' with
            | some ⟨x₂, _, dx₂⟩ =>
              let cn ← c₂'.compose defEqTy dx₂
              pure ⟨x₂, cn, x₂ != w₂'⟩
            | none => pure ⟨w₂', c₂', false⟩
          if !ch₁ && !ch₂ then
            let ⟨TMid, dMid⟩ ← defEqWHNFB hClosed cenv U maxNodes Γ fuel w₁' w₂'
            stitchSidesB defEqTy c₁' dMid c₂'
          else
            defEqLazyDeltaB hClosed cenv U maxNodes Γ fuel e₁ e₂ n₁ n₂ c₁Next c₂Next
termination_by fuel

def defEqTermB {env : VEnv} {hs : List Term} (hClosed : LeanCore.EnvClosed env)
    (cenv : CitedEnv env hs) (U : Nat) (maxNodes : Nat) (Γ : List VExpr) (fuel : Nat)
    (checkPI : Bool) (e₁ e₂ : VExpr) :
    CoreReconM env U hs (Σ T : VExpr,
      CitedDerives env U hs (leanSeq Γ (eqJ e₁ e₂ T))) :=
  match fuel with
  | 0 => throw (.err (.fuelExhausted "defEqTerm"))
  | fuel + 1 => do
    chargeCachedStep "defEqTerm"
    checkExprSizeC "defEqTerm.lhs" e₁ maxNodes
    checkExprSizeC "defEqTerm.rhs" e₂ maxNodes
    if hEq : e₁ = e₂ then do
      let ⟨T, d⟩ ← inferDeclB hClosed cenv U maxNodes Γ fuel e₁
      return ⟨T, d.castRhs hEq⟩
    else
      match h₁ : e₁, h₂ : e₂ with
      | .sort l₁, .sort l₂ =>
        match proveLevelEquiv U l₁ l₂ with
        | some ⟨⟨w₁, w₂, heqv⟩⟩ =>
          pure ⟨.sort (.succ l₁), ((CitedDerives.sortEq w₁ w₂ heqv).castLhs h₁.symm).castRhs h₂.symm⟩
        | none => throw (.err (.notConvertible "unequal universe levels"))
      | _, _ =>
        match tryConstEqB hClosed cenv U Γ e₁ e₂ with
        | some res => pure res
        | none =>
          -- Early proof irrelevance BEFORE delta unfolding (skipped for type-level `defEqTypeDB`
          -- and for `.sort`/`.forallE` terms, which can never inhabit a `Prop`).
          let mayBeProof : Bool :=
            checkPI &&
            (match e₁ with | .sort _ | .forallE _ _ => false | _ => true) &&
            (match e₂ with | .sort _ | .forallE _ _ => false | _ => true)
          if mayBeProof then
            match ← tryCachedBranch (tryProofIrrelB hClosed cenv U maxNodes Γ fuel e₁ e₂
                (.err (.notConvertible "not proof-irrelevant"))) with
            | some res => return res
            | none => pure ()
          defEqLazyDeltaB hClosed cenv U maxNodes Γ fuel e₁ e₂ e₁ e₂ .refl .refl
termination_by fuel

def tryProofIrrelB {env : VEnv} {hs : List Term} (hClosed : LeanCore.EnvClosed env)
    (cenv : CitedEnv env hs) (U : Nat) (maxNodes : Nat) (Γ : List VExpr) (fuel : Nat)
    (e₁ e₂ : VExpr) (fallbackErr : BoundedDecline) :
    CoreReconM env U hs (Σ T : VExpr,
      CitedDerives env U hs (leanSeq Γ (eqJ e₁ e₂ T))) :=
  match fuel with
  | 0 => throw fallbackErr
  | fuel + 1 => do
    chargeCachedStep "tryProofIrrel"
    let attempt : CoreReconM env U hs (Σ T : VExpr, CitedDerives env U hs (leanSeq Γ (eqJ e₁ e₂ T))) := do
      let ⟨T₁, d₁⟩ ← inferDeclB hClosed cenv U maxNodes Γ fuel e₁
      let ⟨ST₁, dST₁⟩ ← inferDeclB hClosed cenv U maxNodes Γ fuel T₁
      let ⟨u₁, dU₁⟩ ← ensureSortEqB hClosed cenv U maxNodes Γ fuel T₁ T₁ ST₁ dST₁
      match proveLevelEquiv U u₁ .zero with
      | none => throw fallbackErr
      | some ⟨⟨huWF, h0WF, hu0⟩⟩ =>
        let dProp : CitedDerives env U hs (leanSeq Γ (eqJ T₁ T₁ (.sort .zero))) :=
          if hEq0 : u₁ = .zero then
            dU₁.castConcl (congrArg VExpr.sort hEq0)
          else
            CitedDerives.conv (u := .succ u₁) (CitedDerives.sortEq huWF h0WF hu0) dU₁
        let ⟨T₂, d₂⟩ ← inferDeclB hClosed cenv U maxNodes Γ fuel e₂
        if hEqT : T₂ = T₁ then
          return ⟨T₁, CitedDerives.proofIrrel dProp d₁ (d₂.castConcl hEqT)⟩
        else
          let ⟨uT, dConvT⟩ ← defEqTypeDB hClosed cenv U maxNodes Γ fuel T₂ T₁
          return ⟨T₁, CitedDerives.proofIrrel dProp d₁ (CitedDerives.conv (u := uT) dConvT d₂)⟩
    match ← tryCachedBranch attempt with
    | some res => pure res
    | none => throw fallbackErr
termination_by fuel

def defEqTypeDB {env : VEnv} {hs : List Term} (hClosed : LeanCore.EnvClosed env)
    (cenv : CitedEnv env hs) (U : Nat) (maxNodes : Nat) (Γ : List VExpr) (fuel : Nat)
    (A B : VExpr) :
    CoreReconM env U hs (Σ u : VLevel,
      CitedDerives env U hs (leanSeq Γ (eqJ A B (.sort u)))) :=
  match fuel with
  | 0 => throw (.err (.fuelExhausted "defEqTypeD"))
  | fuel + 1 => do
    chargeCachedStep "defEqTypeD"
    let ⟨T, d⟩ ← defEqTermB hClosed cenv U maxNodes Γ fuel false A B
    ensureSortEqB hClosed cenv U maxNodes Γ fuel A B T d
termination_by fuel

def inferDeclB {env : VEnv} {hs : List Term} (hClosed : LeanCore.EnvClosed env)
    (cenv : CitedEnv env hs) (U : Nat) (maxNodes : Nat) (Γ : List VExpr) (fuel : Nat)
    (e : VExpr) :
    CoreReconM env U hs (CitedInferred env U hs Γ e) :=
  match fuel, e with
  | 0, _ => throw (.err (.fuelExhausted "inferDecl"))
  | _ + 1, .bvar i => do
    chargeCachedStep "inferDecl"
    match lookupVar Γ i with
    | some ⟨A, x⟩ => pure ⟨A, CitedDerives.var x⟩
    | none => throw (.err (.unboundVariable i Γ.length))
  | _ + 1, .sort l => do
    chargeCachedStep "inferDecl"
    match proveLevelWF U l with
    | some ⟨hw⟩ => pure ⟨.sort (.succ l), CitedDerives.sortEq hw hw rfl⟩
    | none => throw (.err (.illTyped "universe level out of scope"))
  | fuel + 1, e => do
    let cache ← getReconCache
    if let some hit := cache.lookupInfer? Γ e then
      return hit
    chargeCachedStep "inferDecl"
    let inferRaw : (e₀ : VExpr) → CoreReconM env U hs (CitedInferred env U hs Γ e₀)
      | .bvar i =>
        match lookupVar Γ i with
        | some ⟨A, x⟩ => pure ⟨A, CitedDerives.var x⟩
        | none => throw (.err (.unboundVariable i Γ.length))
      | .sort l =>
        match proveLevelWF U l with
        | some ⟨hw⟩ => pure ⟨.sort (.succ l), CitedDerives.sortEq hw hw rfl⟩
        | none => throw (.err (.illTyped "universe level out of scope"))
      | .const c ls =>
        match cenv.constLookup c with
        | none => throw (.err (.unknownConstant c))
        | some ⟨ci, ⟨hc, hfact⟩⟩ =>
          if hlen : ls.length = ci.uvars then
            match proveLevelsWF U ls with
            | some ⟨hwf⟩ =>
              pure ⟨ci.type.instL ls,
                CitedDerives.const hClosed hc hwf hwf hlen (refl_forall2_equiv ls) hfact⟩
            | none => throw (.err (.illTyped s!"universe argument out of scope at constant '{c}'"))
          else
            throw (.err (.levelArityMismatch c ci.uvars ls.length))
      | .lam A b => do
        checkExprSizeC "inferDecl" (.lam A b) maxNodes
        let ⟨TA, dA⟩ ← inferDeclB hClosed cenv U maxNodes Γ fuel A
        let ⟨u, dASort⟩ ← ensureSortEqB hClosed cenv U maxNodes Γ fuel A A TA dA
        let ⟨B, db⟩ ← inferDeclB hClosed cenv U maxNodes (A :: Γ) fuel b
        return ⟨.forallE A B, CitedDerives.lam (u := u) dASort db⟩
      | .forallE A B => do
        checkExprSizeC "inferDecl" (.forallE A B) maxNodes
        let ⟨TA, dA⟩ ← inferDeclB hClosed cenv U maxNodes Γ fuel A
        let ⟨u, dASort⟩ ← ensureSortEqB hClosed cenv U maxNodes Γ fuel A A TA dA
        let ⟨TB, dB⟩ ← inferDeclB hClosed cenv U maxNodes (A :: Γ) fuel B
        let ⟨v, dBSort⟩ ← ensureSortEqB hClosed cenv U maxNodes (A :: Γ) fuel B B TB dB
        return ⟨.sort (.imax u v), CitedDerives.pi (u := u) (v := v) dASort dBSort⟩
      | .app f a => do
        checkExprSizeC "inferDecl" (.app f a) maxNodes
        let ⟨Tf, df⟩ ← inferDeclB hClosed cenv U maxNodes Γ fuel f
        let ⟨A, B, dfPi⟩ ← ensurePiEqB hClosed cenv U maxNodes Γ fuel f f Tf df
        let ⟨Ta, da⟩ ← inferDeclB hClosed cenv U maxNodes Γ fuel a
        checkInstSizeC "inferDecl.app" B a maxNodes
        if hEq : Ta = A then
          return ⟨B.inst a, CitedDerives.app dfPi (da.castConcl hEq)⟩
        else do
          let ⟨u, dConv⟩ ← defEqTypeDB hClosed cenv U maxNodes Γ fuel Ta A
          return ⟨B.inst a, CitedDerives.app dfPi (CitedDerives.conv (u := u) dConv da)⟩
    let res ← inferRaw e
    modifyReconCache fun c => { c with infer := c.infer.insert ⟨Γ, e⟩ ⟨Γ, e, res.1, res.2⟩ }
    return res
termination_by fuel

end

/-! ## Citation-bundled declaration reconstruction and soundness theorems -/

/-- Decidable check that every `depRefs` entry of `AdmittedEntry.ofDecl d` is either declared by `d`
itself or already present in `hist`. -/
def checkDeclDepRefsInHist (hist : List AdmittedEntry) (d : ArenaDecl) : Bool :=
  let entry := AdmittedEntry.ofDecl d
  let histNames := hist.flatMap AdmittedEntry.names
  entry.depRefs.all fun c' => entry.names.contains c' || histNames.contains c'

theorem checkDeclDepRefsInHist_sound {hist : List AdmittedEntry} {d : ArenaDecl}
    (hok : checkDeclDepRefsInHist hist d = true) :
    ∀ c' ∈ (AdmittedEntry.ofDecl d).depRefs,
      c' ∈ (AdmittedEntry.ofDecl d).names ∨ c' ∈ hist.reverse.flatMap AdmittedEntry.names := by
  intro c' hc'
  have hb := (List.all_eq_true.mp hok) c' hc'
  rcases Bool.or_eq_true_iff.mp hb with h1 | h2
  · exact .inl (List.contains_iff_mem.mp h1)
  · obtain ⟨e, he, hce⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp h2)
    exact .inr (List.mem_flatMap.mpr ⟨e, List.mem_reverse.mpr he, hce⟩)

/-- Cited derivation witness for a single `LetObligation`. -/
structure CitedLetObligationDeriv (hist : List AdmittedEntry) (U : Nat) (ob : LetObligation) where
  deriv : LetObligationDeriv (envOfDeclHistory hist) U ob
  allCited : AllCitedInFacts ((citedLetAdmitted hist ob).flatMap AdmittedEntry.facts) deriv.value

/-- Ordered list of cited `LetObligation` derivations. -/
inductive CitedLetDerivList (hist : List AdmittedEntry) (U : Nat) : List LetObligation → Type where
  | nil : CitedLetDerivList hist U []
  | cons {ob : LetObligation} {obs : List LetObligation}
      (head : CitedLetObligationDeriv hist U ob)
      (tail : CitedLetDerivList hist U obs) :
      CitedLetDerivList hist U (ob :: obs)

def CitedLetDerivList.toLetDerivList {hist : List AdmittedEntry} {U : Nat} :
    {obs : List LetObligation} → CitedLetDerivList hist U obs →
    LetDerivList (envOfDeclHistory hist) U obs
  | [], .nil => .nil
  | _ :: _, .cons hd tl => .cons hd.deriv tl.toLetDerivList

theorem CitedLetDerivList.allCited {hist : List AdmittedEntry} {U : Nat} :
    ∀ {obs : List LetObligation} (ds : CitedLetDerivList hist U obs),
      ds.toLetDerivList.AllCited hist
  | [], .nil => trivial
  | _ :: _, .cons hd tl => ⟨hd.allCited, tl.allCited⟩

/-- Citation-bundled `DeclDerivations` produced by `reconstructDeclBounded`. -/
inductive CitedDeclDerivations (hist : List AdmittedEntry) : ArenaDecl → Type where
  | thm (t : ArenaTheorem)
      (letDerivs : CitedLetDerivList hist t.levelParams.length (ArenaDecl.thm t).letObligations)
      (formation : CitedDerives (envOfDeclHistory hist) t.levelParams.length
        ((citedDeclTypeAdmitted hist (.thm t)).flatMap AdmittedEntry.facts)
        (leanSeq [] (eqJ t.type t.type (.sort .zero))))
      (value : CitedDerives (envOfDeclHistory hist) t.levelParams.length
        ((citedDeclAdmitted hist (.thm t)).flatMap AdmittedEntry.facts)
        (leanSeq [] (eqJ t.value t.value t.type))) :
      CitedDeclDerivations hist (.thm t)
  | defn (d : ArenaDef)
      (letDerivs : CitedLetDerivList hist d.levelParams.length (ArenaDecl.defn d).letObligations)
      (typeSort : VLevel)
      (typeFormation : CitedDerives (envOfDeclHistory hist) d.levelParams.length
        ((citedDeclAdmitted hist (.defn d)).flatMap AdmittedEntry.facts)
        (leanSeq [] (eqJ d.type d.type (.sort typeSort))))
      (value : CitedDerives (envOfDeclHistory hist) d.levelParams.length
        ((citedDeclAdmitted hist (.defn d)).flatMap AdmittedEntry.facts)
        (leanSeq [] (eqJ d.value d.value d.type))) :
      CitedDeclDerivations hist (.defn d)
  | axm (a : ArenaAxiom)
      (letDerivs : CitedLetDerivList hist a.levelParams.length (ArenaDecl.axm a).letObligations)
      (typeSort : VLevel)
      (typeSortWF : typeSort.WF a.levelParams.length)
      (typeFormation : CitedDerives (envOfDeclHistory hist) a.levelParams.length
        ((citedDeclAdmitted hist (.axm a)).flatMap AdmittedEntry.facts)
        (leanSeq [] (eqJ a.type a.type (.sort typeSort)))) :
      CitedDeclDerivations hist (.axm a)
  | induct (b : ArenaInductBlock) :
      CitedDeclDerivations hist (.induct b)
  | quot (q : ArenaQuot) :
      CitedDeclDerivations hist (.quot q)

def CitedDeclDerivations.toDeclDerivations {hist : List AdmittedEntry} :
    {d : ArenaDecl} → CitedDeclDerivations hist d → DeclDerivations (envOfDeclHistory hist) d
  | _, .thm t letDs dForm dVal => .thm t letDs.toLetDerivList dForm.deriv dVal.deriv
  | _, .defn d letDs u du dVal => .defn d letDs.toLetDerivList u du.deriv dVal.deriv
  | _, .axm a letDs u huWF du => .axm a letDs.toLetDerivList u huWF du.deriv
  | _, .induct b => .induct b
  | _, .quot q => .quot q

def reconstructLetObligationM
    (hist : List AdmittedEntry)
    (hwf : ∀ e ∈ hist, AdmittedEntryWF e)
    (hwo : RevDeclWellOrdered hist.reverse)
    (U : Nat) (ob : LetObligation) (fuel : Nat) (maxNodes : Nat)
    (hintsMap : Std.HashMap Lean.Name DefHints := {}) :
    ReconM (CitedLetObligationDeriv hist U ob) :=
  let hClosed := envClosed_of_declHistory hwf
  let cenv := CitedEnv.ofCited hwo (citedLetAdmitted hist ob) (fun _ h => citedLetAdmitted_mem h) hintsMap
  runWithFreshCache do
    let ⟨Tty, dTty⟩ ← inferDeclB hClosed cenv U maxNodes ob.ctx fuel ob.type
    let ⟨u, du⟩ ← ensureSortEqB hClosed cenv U maxNodes ob.ctx fuel ob.type ob.type Tty dTty
    let ⟨Tv, dv⟩ ← inferDeclB hClosed cenv U maxNodes ob.ctx fuel ob.val
    let dVal : CitedDerives (envOfDeclHistory hist) U ((citedLetAdmitted hist ob).flatMap AdmittedEntry.facts)
        (leanSeq ob.ctx (eqJ ob.val ob.val ob.type)) ←
      if hEq : Tv = ob.type then
        pure (dv.castConcl hEq)
      else do
        let ⟨uConv, dConv⟩ ← defEqTypeDB hClosed cenv U maxNodes ob.ctx fuel Tv ob.type
        pure (CitedDerives.conv (u := uConv) dConv dv)
    return ⟨⟨u, du.deriv, dVal.deriv⟩, dVal.cited⟩

def reconstructLetObligationsM
    (hist : List AdmittedEntry)
    (hwf : ∀ e ∈ hist, AdmittedEntryWF e)
    (hwo : RevDeclWellOrdered hist.reverse)
    (U : Nat) (fuel : Nat) (maxNodes : Nat)
    (obs : List LetObligation)
    (hintsMap : Std.HashMap Lean.Name DefHints := {}) :
    ReconM (CitedLetDerivList hist U obs) :=
  match obs with
  | [] => pure .nil
  | ob :: obs => do
      let hd ← reconstructLetObligationM hist hwf hwo U ob fuel maxNodes hintsMap
      let tl ← reconstructLetObligationsM hist hwf hwo U fuel maxNodes obs hintsMap
      return .cons hd tl

/-- Reconstruct citation-bundled derivations for `d` inside `ReconM`, charging the linear step
budget and guarding all expression and instantiation AST sizes while memoizing derivations
per-declaration in `CoreCache`. -/
def reconstructDeclBoundedM
    (hist : List AdmittedEntry)
    (hwf : ∀ e ∈ hist, AdmittedEntryWF e)
    (hwo : RevDeclWellOrdered hist.reverse)
    (d : ArenaDecl) (fuel : Nat := 512) (maxNodes : Nat := defaultMaxExprNodes)
    (hintsMap : Std.HashMap Lean.Name DefHints := {}) :
    ReconM (CitedDeclDerivations hist d) :=
  let hClosed := envClosed_of_declHistory hwf
  match d with
  | .thm t => do
    let U := t.levelParams.length
    let letDs ← reconstructLetObligationsM hist hwf hwo U fuel maxNodes (ArenaDecl.thm t).letObligations hintsMap
    let cenvForm := CitedEnv.ofCited hwo (citedDeclTypeAdmitted hist (.thm t))
      (fun _ h => citedDeclTypeAdmitted_mem h) hintsMap
    let dForm : CitedDerives (envOfDeclHistory hist) U
        ((citedDeclTypeAdmitted hist (.thm t)).flatMap AdmittedEntry.facts)
        (leanSeq [] (eqJ t.type t.type (.sort .zero))) ←
      runWithFreshCache do
        let ⟨Tty, dTty⟩ ← inferDeclB hClosed cenvForm U maxNodes [] fuel t.type
        let ⟨u, du⟩ ← ensureSortEqB hClosed cenvForm U maxNodes [] fuel t.type t.type Tty dTty
        match proveLevelEquiv U u .zero with
        | none => throw (.err (.formationNotEstablished (formatLevel u) (findNonZeroValuation U u)))
        | some ⟨⟨huWF, h0WF, hu0⟩⟩ =>
          if hEq0 : u = .zero then
            pure (du.castConcl (congrArg VExpr.sort hEq0))
          else
            pure (CitedDerives.conv (u := .succ u) (CitedDerives.sortEq huWF h0WF hu0) du)
    let cenvVal := CitedEnv.ofCited hwo (citedDeclAdmitted hist (.thm t))
      (fun _ h => citedDeclAdmitted_mem h) hintsMap
    let dVal : CitedDerives (envOfDeclHistory hist) U
        ((citedDeclAdmitted hist (.thm t)).flatMap AdmittedEntry.facts)
        (leanSeq [] (eqJ t.value t.value t.type)) ←
      runWithFreshCache do
        let ⟨Tv, dv⟩ ← inferDeclB hClosed cenvVal U maxNodes [] fuel t.value
        if hEq : Tv = t.type then
          pure (dv.castConcl hEq)
        else do
          let ⟨uConv, dConv⟩ ← defEqTypeDB hClosed cenvVal U maxNodes [] fuel Tv t.type
          pure (CitedDerives.conv (u := uConv) dConv dv)
    return .thm t letDs dForm dVal
  | .defn dfn => do
    let U := dfn.levelParams.length
    let letDs ← reconstructLetObligationsM hist hwf hwo U fuel maxNodes (ArenaDecl.defn dfn).letObligations hintsMap
    let cenv := CitedEnv.ofCited hwo (citedDeclAdmitted hist (.defn dfn))
      (fun _ h => citedDeclAdmitted_mem h) hintsMap
    let ⟨u, du, dVal⟩ : Σ (u : VLevel),
        CitedDerives (envOfDeclHistory hist) U
          ((citedDeclAdmitted hist (.defn dfn)).flatMap AdmittedEntry.facts)
          (leanSeq [] (eqJ dfn.type dfn.type (.sort u))) ×
        CitedDerives (envOfDeclHistory hist) U
          ((citedDeclAdmitted hist (.defn dfn)).flatMap AdmittedEntry.facts)
          (leanSeq [] (eqJ dfn.value dfn.value dfn.type)) ←
      runWithFreshCache do
        let ⟨Tty, dTty⟩ ← inferDeclB hClosed cenv U maxNodes [] fuel dfn.type
        let ⟨u, du⟩ ← ensureSortEqB hClosed cenv U maxNodes [] fuel dfn.type dfn.type Tty dTty
        let ⟨Tv, dv⟩ ← inferDeclB hClosed cenv U maxNodes [] fuel dfn.value
        let dVal : CitedDerives (envOfDeclHistory hist) U
            ((citedDeclAdmitted hist (.defn dfn)).flatMap AdmittedEntry.facts)
            (leanSeq [] (eqJ dfn.value dfn.value dfn.type)) ←
          if hEq : Tv = dfn.type then
            pure (dv.castConcl hEq)
          else do
            let ⟨uConv, dConv⟩ ← defEqTypeDB hClosed cenv U maxNodes [] fuel Tv dfn.type
            pure (CitedDerives.conv (u := uConv) dConv dv)
        pure ⟨u, du, dVal⟩
    return .defn dfn letDs u du dVal
  | .axm a => do
    let U := a.levelParams.length
    let letDs ← reconstructLetObligationsM hist hwf hwo U fuel maxNodes (ArenaDecl.axm a).letObligations hintsMap
    let cenv := CitedEnv.ofCited hwo (citedDeclAdmitted hist (.axm a))
      (fun _ h => citedDeclAdmitted_mem h) hintsMap
    let ⟨u, huWF, du⟩ : Σ (u : VLevel),
        PLift (u.WF U) ×
        CitedDerives (envOfDeclHistory hist) U
          ((citedDeclAdmitted hist (.axm a)).flatMap AdmittedEntry.facts)
          (leanSeq [] (eqJ a.type a.type (.sort u))) ←
      runWithFreshCache do
        let ⟨Tty, dTty⟩ ← inferDeclB hClosed cenv U maxNodes [] fuel a.type
        let ⟨u, du⟩ ← ensureSortEqB hClosed cenv U maxNodes [] fuel a.type a.type Tty dTty
        let ⟨huWF⟩ ← match proveLevelWF U u with
          | some h => pure h
          | none => throw (.err (.illTyped "inferred axiom sort level out of scope"))
        pure ⟨u, ⟨huWF⟩, du⟩
    return .axm a letDs u huWF.down du
  | .induct b => pure (.induct b)
  | .quot q => pure (.quot q)

/-- Top-level linearly-budgeted declaration reconstructor, returning both the citation-bundled
derivations and the exact number of search steps consumed. -/
def reconstructDeclBoundedWithSteps
    (hist : List AdmittedEntry)
    (hwf : ∀ e ∈ hist, AdmittedEntryWF e)
    (hwo : RevDeclWellOrdered hist.reverse)
    (d : ArenaDecl)
    (fuel : Nat := 512)
    (stepBudget : Nat := defaultStepBudget)
    (maxNodes : Nat := defaultMaxExprNodes)
    (hintsMap : Std.HashMap Lean.Name DefHints := {}) :
    Except BoundedDecline (CitedDeclDerivations hist d) × Nat :=
  let (res, rem) := (reconstructDeclBoundedM hist hwf hwo d fuel maxNodes hintsMap).run stepBudget
  (res, stepBudget - rem)

/-- Top-level linearly-budgeted declaration reconstructor. -/
def reconstructDeclBounded
    (hist : List AdmittedEntry)
    (hwf : ∀ e ∈ hist, AdmittedEntryWF e)
    (hwo : RevDeclWellOrdered hist.reverse)
    (d : ArenaDecl)
    (fuel : Nat := 512)
    (stepBudget : Nat := defaultStepBudget)
    (maxNodes : Nat := defaultMaxExprNodes)
    (hintsMap : Std.HashMap Lean.Name DefHints := {}) :
    Except BoundedDecline (CitedDeclDerivations hist d) :=
  (reconstructDeclBoundedWithSteps hist hwf hwo d fuel stepBudget maxNodes hintsMap).1

/-- Soundness of `reconstructDeclBounded`: every returned derivation entails `lean4lean`'s
`VEnv.IsDefEq`. -/
theorem reconstructDeclBounded_sound
    {hist : List AdmittedEntry} {hwf : ∀ e ∈ hist, AdmittedEntryWF e}
    {hwo : RevDeclWellOrdered hist.reverse} {d : ArenaDecl}
    {fuel stepBudget maxNodes : Nat} {hintsMap : Std.HashMap Lean.Name DefHints}
    {res : CitedDeclDerivations hist d}
    (_ : reconstructDeclBounded hist hwf hwo d fuel stepBudget maxNodes hintsMap = .ok res) :
    match res.toDeclDerivations with
    | .thm t letDs _ _ =>
        (envOfDeclHistory hist).IsDefEq t.levelParams.length [] t.type t.type (.sort .zero) ∧
        (envOfDeclHistory hist).IsDefEq t.levelParams.length [] t.value t.value t.type ∧
        letDs.Sound
    | .defn dfn letDs u _ _ =>
        (envOfDeclHistory hist).IsDefEq dfn.levelParams.length [] dfn.type dfn.type (.sort u) ∧
        (envOfDeclHistory hist).IsDefEq dfn.levelParams.length [] dfn.value dfn.value dfn.type ∧
        letDs.Sound
    | .axm a letDs u _ _ =>
        u.WF a.levelParams.length ∧
        (envOfDeclHistory hist).IsDefEq a.levelParams.length [] a.type a.type (.sort u) ∧
        letDs.Sound
    | .induct _ => True
    | .quot _ => True := by
  cases res with
  | thm t letDs dForm dVal =>
    exact ⟨LeanHypothetical.sound dForm.deriv rfl, LeanHypothetical.sound dVal.deriv rfl,
      letDs.toLetDerivList.sound⟩
  | defn dfn letDs u du dVal =>
    exact ⟨LeanHypothetical.sound du.deriv rfl, LeanHypothetical.sound dVal.deriv rfl,
      letDs.toLetDerivList.sound⟩
  | axm a letDs u huWF du =>
    exact ⟨huWF, LeanHypothetical.sound du.deriv rfl, letDs.toLetDerivList.sound⟩
  | induct _ => trivial
  | quot _ => trivial

/-- Authored `.module` adequacy bridge for `reconstructDeclBounded`: every returned derivation
witnesses `LeanLogicSource.derives` over `LeanLogicSource.source`. -/
theorem reconstructDeclBounded_leanLogicSource
    {hist : List AdmittedEntry} {hwf : ∀ e ∈ hist, AdmittedEntryWF e}
    {hwo : RevDeclWellOrdered hist.reverse} {d : ArenaDecl}
    {fuel stepBudget maxNodes : Nat} {hintsMap : Std.HashMap Lean.Name DefHints}
    {res : CitedDeclDerivations hist d}
    (_ : reconstructDeclBounded hist hwf hwo d fuel stepBudget maxNodes hintsMap = .ok res) :
    match res.toDeclDerivations with
    | .thm t letDs _ _ =>
        LeanLogicSource.derives (envOfDeclHistory hist) t.levelParams.length LeanLogicSource.source
          (leanSeq [] (eqJ t.type t.type (.sort .zero))) ∧
        LeanLogicSource.derives (envOfDeclHistory hist) t.levelParams.length LeanLogicSource.source
          (leanSeq [] (eqJ t.value t.value t.type)) ∧
        letDs.LeanLogicSourceDerives
    | .defn dfn letDs u _ _ =>
        LeanLogicSource.derives (envOfDeclHistory hist) dfn.levelParams.length LeanLogicSource.source
          (leanSeq [] (eqJ dfn.type dfn.type (.sort u))) ∧
        LeanLogicSource.derives (envOfDeclHistory hist) dfn.levelParams.length LeanLogicSource.source
          (leanSeq [] (eqJ dfn.value dfn.value dfn.type)) ∧
        letDs.LeanLogicSourceDerives
    | .axm a letDs u _ _ =>
        LeanLogicSource.derives (envOfDeclHistory hist) a.levelParams.length LeanLogicSource.source
          (leanSeq [] (eqJ a.type a.type (.sort u))) ∧
        letDs.LeanLogicSourceDerives
    | .induct _ => True
    | .quot _ => True := by
  cases res with
  | thm t letDs dForm dVal =>
    exact ⟨⟨leanRows, LeanLogicSource.rules_read, ⟨dForm.deriv⟩⟩,
           ⟨leanRows, LeanLogicSource.rules_read, ⟨dVal.deriv⟩⟩,
           letDs.toLetDerivList.leanLogicSource⟩
  | defn dfn letDs u du dVal =>
    exact ⟨⟨leanRows, LeanLogicSource.rules_read, ⟨du.deriv⟩⟩,
           ⟨leanRows, LeanLogicSource.rules_read, ⟨dVal.deriv⟩⟩,
           letDs.toLetDerivList.leanLogicSource⟩
  | axm a letDs u _ du =>
    exact ⟨⟨leanRows, LeanLogicSource.rules_read, ⟨du.deriv⟩⟩,
           letDs.toLetDerivList.leanLogicSource⟩
  | induct _ => trivial
  | quot _ => trivial

end Mettapedia.Languages.MM0.LeanLogic.BoundedReconstruct
