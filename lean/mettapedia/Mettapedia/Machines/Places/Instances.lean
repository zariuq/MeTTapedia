module

public import Mettapedia.Machines.Places.Core
public import Mettapedia.Machines.Places.DirectionalCast
public import Mettapedia.Machines.Places.Whnf
public import Mettapedia.Machines.Places.DefEq
public import Mettapedia.Machines.Places.Match
public import Mettapedia.Machines.Places.LeanHeadService
public import Mettapedia.Machines.Places.SpineCongruence
public import Mettapedia.Languages.Lean.Spec.Versions.HeadMachine
public import Mettapedia.Languages.Lean.Spec.Versions.ObservedHead
public import Mettapedia.Languages.Lean.Spec.Versions.ApplicationImages
public import Mettapedia.Languages.MeTTa.PeTTa.BoundOperands
public import Mettapedia.Languages.MeTTa.PeTTa.OperandMachine
public import Mettapedia.Languages.MeTTa.PeTTa.QuotedEquality
public import Mettapedia.Languages.MeTTa.EvaluationControl.SequencingForms
public import Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.Store
public import Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.Matching
public import Mettapedia.Machines.DelayedBindingTrees
public import Mettapedia.Machines.BindingTreeImages
public import Mettapedia.Machines.SpaceFileTerms

/-!
# Unified Instantiations of Binding-Aware `Places` Across Three Ecosystems

This module instantiates the shared binding-aware `Places` infrastructure
(`Core`, `DirectionalCast`, `Whnf`, `DefEq`, `Match`, `LeanHeadService`,
`SpineCongruence`) across three target ecosystems with zero intermediate AST
materialization at runtime:

1. **Family 1 — Lean `Spec.Expr` + `FlatExprTable` (`LeanInst`):**
   * Depth-safe `leanDepthHeadService` and lazy height-ordered `δ` conversion
     service `leanConvService` (`DefEq.ConvService`) over arbitrary
     `Backing exprSyntax B Node` stores (including `flatTableBacking` on
     `FlatExprTable` and `exprBacking`), explicitly enforcing all three
     typed-conversion safety invariants:
     - `enableLamEta := false` (no domain-annotation erasure on typed λ),
     - `structEta := fun _ _ _ _ => none` (no untyped projection `η` without
       common non-`Prop` structure typing),
     - depth-shifted `bvarZeta` (`d ≥ baseDepth`, offsetting `Check.localVal?`
       by `d - baseDepth` and emitting O(1) `.clos nd [] baseDepth`).
   * `DefEqSpec` (`leanConvDefEqSpec`) giving `defEqPlace_iff_alg`,
     `defEqPlace_sound`, `defEqPlace_lift_judgment`, and `defEqPlace_cast`,
     plus direct `TypedDefEq` / `Check.Lift` soundness for lazy-`δ` + core WHNF
     head conversion (`leanHeadDefEqPlace_checkLift_sound`,
     `leanHeadDefEqPlace_cast_sound`) plugging into `DirectionalCast` and
     `SpineCongruence`.
   * Explicit non-trivial bridges to `HeadMachine`, `Revision.Head`
     (`ObservedHead`), `HeadMachine.Products.Images` (`ApplicationImages`), and
     `SpineCongruence`.

2. **Family 2 — PeTTa `|->` & HE `let*` (`MeTTaInst`):**
   * Shape-disciplined `MeTTaTerm` / `MeTTaHead` binding syntax (`mettaSyntax`),
     `Backing` (`mettaBacking`), and `HeadService` (`mettaHeadService`)
     executing both PeTTa operand abstractions (`β`) and HE `let*` lexical
     bindings (`ζ`) via O(1) closure environment extension.
   * Semantic agreement theorems with `BoundOperands`, `OperandMachine`,
     `QuotedEquality`, and `SequencingForms`.

3. **Family 3 — Transform / `Thinnings.Store` / `DelayedBindingTrees` /
   `SpaceFileTerms` (`TransformInst`):**
   * Exact matching commutation between `Places.matchPlace` over
     `thinningsStoreBacking` and `Thinnings.matchR`, plus canonical pointer
     equality via `eqPlaceAt`.
   * Exact denotation and image-comparison bridges to `Delayed.BindingTrees`
     (`fill`, `ScopedApplication.graft`, `BindingTreeImages.machine`).
   * Serialized flat forward-offset `SpaceFileBuffer` with well-founded offset
     rank `words.size - offset` and `spaceFileBacking` for `SpaceFileTerms.Tm`,
     proving serialization roundtrip, zero-copy slot renaming, alpha-invariant
     file-offset `eqPlaceAt`, and file-backed `matchPlace` agreement.

4. **Positive and Negative Controls (`Controls`):**
   Concrete positive and negative controls across all three families, including
   separate all-fuel negative controls for each of the three typed Lean `DefEq`
   safety boundaries.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.Instances

/-! ============================================================================
# Section 1 — Family 1: Lean `Expr` + `FlatExprTable`
============================================================================ -/

namespace LeanInst

open Lean4Lean
open _root_.Lean (Name DefinitionSafety)
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Expr
open Mettapedia.Languages.Lean.Spec.NatLitArith
open Mettapedia.Languages.Lean.Spec.HeadMachine
open Mettapedia.Languages.Lean.Spec.HeadMachine.Products
open Mettapedia.Machines.Places
open Mettapedia.Machines.Places.LeanExpr
open Mettapedia.Machines.Places.Whnf
open Mettapedia.Machines.Places.DefEq
open Mettapedia.Machines.Places.LeanHeadService
open Mettapedia.Machines.Places.SpineCongruence

/-! ## 1.1 Depth-safe `bvarZeta` algebra under binder descent -/

/-- Configuration obtained from `cfg` at ambient binder depth `d` relative to
the base context depth `baseDepth` (with eager `δ` disabled so `δ` runs lazily
in `ConvService`):
* For `d ≥ baseDepth`, prepends `d - baseDepth` `.cdecl` entries in front of
  `cfg.Γ`, so `bvar 0, …, bvar (d - baseDepth - 1)` are newly entered binders
  that never trigger `bvarZeta`, while `bvar (d - baseDepth + j)` resolves
  `Check.localVal? cfg.Γ j` lifted by `d - baseDepth`.
* For `d < baseDepth`, clears `Γ` so out-of-scope `bvarZeta` never fires. -/
def cfgAtDepth {ext : Bool} (baseDepth : Nat) (cfg : LeanFastCfg ext) (d : Nat) :
    LeanFastCfg ext :=
  if baseDepth ≤ d then
    { cfg with
      useDelta := false
      Γ := List.replicate (d - baseDepth) (.cdecl (.sort .zero)) ++ cfg.Γ }
  else
    { cfg with
      useDelta := false
      Γ := [] }

private theorem liftN_lift_eq (e : Expr) (n : Nat) :
    (e.liftN n 0).lift = e.liftN (n + 1) 0 := by
  simpa [Expr.lift] using
    Expr.liftN_liftN_merge e n 1 0 0 (Nat.le_refl 0) (by omega)

/-- Looking up a local `let`-value past `As.map .cdecl` returns `none` on the
newly entered binders `i < As.length` and lifts `Check.localVal? Γ (i - As.length)`
by `As.length` on outer binders `i ≥ As.length`. -/
theorem localVal?_cdecl_append (As : List Expr) (Γ : List LocalDecl) (i : Nat) :
    Check.localVal? (As.map .cdecl ++ Γ) i =
      if i < As.length then none
      else (Check.localVal? Γ (i - As.length)).map fun p =>
        (p.1.liftN As.length 0, p.2.liftN As.length 0) := by
  induction As generalizing i with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.length_nil, Nat.not_lt_zero, ↓reduceIte,
      Nat.sub_zero]
    cases h : Check.localVal? Γ i with
    | none => rfl
    | some p => simp [Expr.liftN_zero]
  | cons A rest ih =>
    simp only [List.map_cons, List.cons_append, List.length_cons]
    cases i with
    | zero =>
      simp [Check.localVal?]
    | succ j =>
      simp only [Check.localVal?]
      rw [ih j]
      by_cases hj : j < rest.length
      · have hj' : j + 1 < rest.length + 1 := Nat.succ_lt_succ hj
        simp [hj, hj']
      · have hj' : ¬ (j + 1 < rest.length + 1) := fun h => hj (Nat.lt_of_succ_lt_succ h)
        rw [ite_eq_right hj, ite_eq_right hj',
          show j + 1 - (rest.length + 1) = j - rest.length by omega]
        cases Check.localVal? Γ (j - rest.length) with
        | none => rfl
        | some p =>
          simp only [Option.map_some]
          exact congrArg some (Prod.ext (liftN_lift_eq p.1 rest.length) (liftN_lift_eq p.2 rest.length))

theorem localVal?_replicate_cdecl (k : Nat) (Γ : List LocalDecl) (i : Nat) :
    Check.localVal? (List.replicate k (.cdecl (.sort .zero)) ++ Γ) i =
      if i < k then none
      else (Check.localVal? Γ (i - k)).map fun p =>
        (p.1.liftN k 0, p.2.liftN k 0) := by
  have hrep : List.replicate k (LocalDecl.cdecl (.sort .zero)) =
      (List.replicate k (.sort .zero)).map .cdecl := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, List.replicate_succ, List.map_cons, ih]
  rw [hrep]
  simpa using localVal?_cdecl_append (List.replicate k (.sort .zero)) Γ i

/-- `leanFastStep` depends on `cfg.Γ` solely through `(Check.localVal? cfg.Γ ·).map Prod.fst`. -/
theorem leanFastStep_congr_localVal {ext : Bool} {cfg₁ cfg₂ : LeanFastCfg ext}
    (hpg : cfg₁.pg = cfg₂.pg) (hE : cfg₁.E = cfg₂.E) (hU : cfg₁.U = cfg₂.U)
    (hs : cfg₁.safety = cfg₂.safety) (hδ : cfg₁.useDelta = cfg₂.useDelta)
    (ha : cfg₁.arithL = cfg₂.arithL) (hr : cfg₁.recRules = cfg₂.recRules)
    (hlv : ∀ i, (Check.localVal? cfg₁.Γ i).map Prod.fst =
      (Check.localVal? cfg₂.Γ i).map Prod.fst) :
    ∀ e : Expr, leanFastStep cfg₁ e = leanFastStep cfg₂ e := by
  suffices ∀ n (e : Expr), sizeOf e = n → leanFastStep cfg₁ e = leanFastStep cfg₂ e from
    fun e => this (sizeOf e) e rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih_n =>
    intro e hsz
    have ih : ∀ e', sizeOf e' < sizeOf e → leanFastStep cfg₁ e' = leanFastStep cfg₂ e' :=
      fun e' hlt => ih_n (sizeOf e') (hsz ▸ hlt) e' rfl
    have hIA : ∀ c ls, isArithHead cfg₁ c ls = isArithHead cfg₂ c ls := fun c ls => by
      simp [isArithHead, ha]
    have hDC : ∀ c ls, isDemandConst cfg₁ c ls = isDemandConst cfg₂ c ls := fun c ls => by
      simp [isDemandConst, hIA, hr]
    have hAF : ∀ c x y, arithFast cfg₁ c x y = arithFast cfg₂ c x y := fun c x y => by
      simp [arithFast, ha]
    have hRF : ∀ c ls pa mj, recFast cfg₁ c ls pa mj = recFast cfg₂ c ls pa mj := fun c ls pa mj => by
      simp [recFast, hr]
    have hPB : ∀ r i s, projBetaFast cfg₁ r i s = projBetaFast cfg₂ r i s := fun r i s => by
      simp [projBetaFast, hU, hpg]
    cases e with
    | bvar i => simp [leanFastStep, hlv]
    | const c ls => simp [leanFastStep, hδ, hDC, hE, hU, hs]
    | sort _ | lam _ _ | forallE _ _ | lit _ => rfl
    | letE _ _ _ => rfl
    | proj tn i s =>
      have ihs : leanFastStep cfg₁ s = leanFastStep cfg₂ s := ih s (by simp)
      simp [leanFastStep, hE, ihs, hPB]
    | app f a =>
      by_cases hlam : ∃ A b, f = .lam A b
      · rcases hlam with ⟨A, b, rfl⟩; rfl
      · have hnl : ∀ A b, f ≠ Expr.lam A b := fun A b h => hlam ⟨A, b, h⟩
        rw [leanFastStep_app_ne_lam cfg₁ hnl, leanFastStep_app_ne_lam cfg₂ hnl]
        have ihf : leanFastStep cfg₁ f = leanFastStep cfg₂ f := ih f (by simp; omega)
        have iha : leanFastStep cfg₁ a = leanFastStep cfg₂ a := ih a (by simp)
        cases f with
        | app g x =>
          have ihx : leanFastStep cfg₁ x = leanFastStep cfg₂ x := ih x (by simp; omega)
          cases g with
          | const c ls =>
            cases ls with
            | nil => simp [hIA, ihx, iha, ihf, hr, hAF, hRF]
            | cons _ _ => simp [ihf, iha, hIA, hr, hRF]
          | _ => simp [ihf, iha, hIA, hr, hRF]
        | _ => simp [ihf, iha, hIA, hr, hRF]

/-- Entering `As.length` `.cdecl` binders on `cfg.Γ` matches `cfgAtDepth`
at `baseDepth + As.length` identically on every expression. -/
theorem leanFastStep_cdecl_append {ext : Bool} (cfg : LeanFastCfg ext)
    (hnd : cfg.useDelta = false) (As : List Expr) (baseDepth : Nat) (e : Expr) :
    leanFastStep ({ cfg with Γ := As.map .cdecl ++ cfg.Γ } : LeanFastCfg ext) e =
      leanFastStep (cfgAtDepth baseDepth cfg (baseDepth + As.length)) e := by
  apply leanFastStep_congr_localVal
  · simp [cfgAtDepth]
  · simp [cfgAtDepth]
  · simp [cfgAtDepth]
  · simp [cfgAtDepth]
  · simp [cfgAtDepth, hnd]
  · simp [cfgAtDepth]
  · simp [cfgAtDepth]
  · intro i
    simp only [cfgAtDepth, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [localVal?_cdecl_append, localVal?_replicate_cdecl]

theorem leanFastStep_cfgAtDepth_base {ext : Bool} (cfg : LeanFastCfg ext)
    (hnd : cfg.useDelta = false) (baseDepth : Nat) (e : Expr) :
    leanFastStep (cfgAtDepth baseDepth cfg baseDepth) e = leanFastStep cfg e := by
  have h := leanFastStep_cdecl_append cfg hnd [] baseDepth e
  simpa using h.symm

/-- Depth-safe `bvarZeta` refuses to reduce any newly bound variable `i < k`
when `k` binders have been entered past `baseDepth`. -/
theorem leanFastStep_cfgAtDepth_inner_bvar {ext : Bool} (cfg : LeanFastCfg ext)
    (baseDepth k i : Nat) (hlt : i < k) :
    leanFastStep (cfgAtDepth baseDepth cfg (baseDepth + k)) (.bvar i) = none := by
  simp only [leanFastStep, cfgAtDepth, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [localVal?_replicate_cdecl, ite_eq_left hlt]
  simp

/-- Depth-safe `bvarZeta` resolves outer `.ldecl` local `#j` at `bvar (k + j)`
lifted by `k` when `k` binders have been entered past `baseDepth`. -/
theorem leanFastStep_cfgAtDepth_outer_bvar {ext : Bool} (cfg : LeanFastCfg ext)
    (baseDepth k j : Nat) :
    leanFastStep (cfgAtDepth baseDepth cfg (baseDepth + k)) (.bvar (k + j)) =
      if ext then
        (Check.localVal? cfg.Γ j).map fun p => p.1.liftN k 0
      else none := by
  simp only [leanFastStep, cfgAtDepth, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [localVal?_replicate_cdecl, ite_eq_right (by omega : ¬ k + j < k), Nat.add_sub_cancel_left]
  cases ext with
  | false => rfl
  | true =>
    cases Check.localVal? cfg.Γ j <;> rfl

/-! ## 1.2 Pinned store for depth-safe Lean conversion with lazy height-ordered `δ` -/

/-- Pinned store pairing a `LeanFastCfg ext` (with `useDelta = false` for the
core WHNF engine) with any `Backing exprSyntax B Node` (including
`flatTableBacking` on `FlatExprTable` and `exprBacking`), base context depth
`baseDepth`, local-definition nodes, lazy-`δ` nodes, constant unfolding heights,
and recursor RHS nodes. -/
structure LeanConvStore {B Node : Type} (V : Backing exprSyntax B Node) (ext : Bool) where
  cfg : LeanFastCfg ext
  baseDepth : Nat
  store : B
  localValNode : Nat → Option Node
  lazyDeltaNode : Name → List VLevel → Option Node
  constHeight : Name → Nat
  recRhsNode : Nat → Option Node
  core_no_delta : cfg.useDelta = false
  localValNode_sound : ∀ i,
    (localValNode i).map (V.denoteNode store) =
      if ext then (Check.localVal? cfg.Γ i).map Prod.fst else none
  lazyDeltaNode_sound : ∀ c ls,
    (lazyDeltaNode c ls).map (V.denoteNode store) =
      if !isDemandConst cfg c ls then
        (Check.deltaJ cfg.E cfg.U cfg.safety c ls).map Prod.fst
      else none
  recRhsNode_sound : ∀ idx r,
    cfg.recRules[idx]? = some r →
      ∃ nd, recRhsNode idx = some nd ∧ V.denoteNode store nd = r.rhsBody ∧
        r.rhsBody.ClosedN (r.preArity + r.ctorFields)

/-- Lift any `Backing exprSyntax B Node` to `Backing exprSyntax (LeanConvStore V ext) Node`. -/
def leanConvBacking {B Node : Type} (V : Backing exprSyntax B Node) (ext : Bool) :
    Backing exprSyntax (LeanConvStore V ext) Node where
  denoteNode s nd := V.denoteNode s.store nd
  inspect s nd := V.inspect s.store nd
  inspect_sound s nd := V.inspect_sound s.store nd

/-- Project a `LeanConvStore` to its underlying core `LeanStore` (with `useDelta = false`)
so `leanDemand` and `leanFireStrict` are reused directly with zero duplication. -/
def LeanConvStore.toCoreLeanStore {B Node : Type} {V : Backing exprSyntax B Node} {ext : Bool}
    (s : LeanConvStore V ext) : LeanStore V ext where
  cfg := s.cfg
  store := s.store
  localValNode := s.localValNode
  deltaNode _ _ := none
  recRhsNode := s.recRhsNode
  localValNode_sound := s.localValNode_sound
  deltaNode_sound c ls := by simp [s.core_no_delta]
  recRhsNode_sound := s.recRhsNode_sound

/-- Direct in-memory `LeanConvStore` over `exprBacking` (`Node = Expr`). -/
def mkExprConvStore {ext : Bool} (cfg : LeanFastCfg ext) (hnd : cfg.useDelta = false)
    (baseDepth : Nat) (constHeight : Name → Nat)
    (hrecClosed : ∀ r ∈ cfg.recRules, r.rhsBody.ClosedN (r.preArity + r.ctorFields)) :
    LeanConvStore exprBacking ext where
  cfg := cfg
  baseDepth := baseDepth
  store := ()
  localValNode i := if ext then (Check.localVal? cfg.Γ i).map Prod.fst else none
  lazyDeltaNode c ls :=
    if !isDemandConst cfg c ls then
      (Check.deltaJ cfg.E cfg.U cfg.safety c ls).map Prod.fst
    else none
  constHeight := constHeight
  recRhsNode idx := (cfg.recRules[idx]?).map (·.rhsBody)
  core_no_delta := hnd
  localValNode_sound i := by simp [exprBacking, Backing.identity]
  lazyDeltaNode_sound c ls := by simp [exprBacking, Backing.identity]
  recRhsNode_sound idx r hget :=
    ⟨r.rhsBody, by simp [hget], rfl, hrecClosed r (List.mem_of_getElem? hget)⟩

section DepthSafeService

variable {B Node : Type} (V : Backing exprSyntax B Node) (ext : Bool)

/-- Depth-safe zero-materialization head redex firing for core WHNF:
* `bvarZeta` fires ONLY when `s.baseDepth ≤ d` AND `d - s.baseDepth ≤ i`,
  referencing `s.localValNode (i - (d - s.baseDepth))` and emitting
  `.clos nd [] s.baseDepth` (O(1) lift by `d - s.baseDepth`, zero AST copying);
* constants stay unexpanded in core WHNF (`useDelta = false`) so lazy-`δ`
  controls unfolding order inside `leanConvService`. -/
def leanDepthFireHead (s : LeanConvStore V ext) (d : Nat) :
    NodeForm ExprHead (Place Node ExprHead) → Option (Place Node ExprHead)
  | .bvar i =>
    if s.baseDepth ≤ d && d - s.baseDepth ≤ i then
      (s.localValNode (i - (d - s.baseDepth))).map fun nd => .clos nd [] s.baseDepth
    else none
  | _ => none

/-- Reuse `leanDemand` over `s.toCoreLeanStore` directly (zero duplication). -/
def leanDepthDemand (s : LeanConvStore V ext) (d : Nat) (p : Place Node ExprHead)
    (frames : List (Frame Node ExprHead)) :
    Option (Place Node ExprHead × Frame Node ExprHead × List (Frame Node ExprHead)) :=
  leanDemand V ext s.toCoreLeanStore d p frames

/-- Reuse `leanFireStrict` over `s.toCoreLeanStore` directly (zero duplication). -/
def leanDepthFireStrict (s : LeanConvStore V ext) (d : Nat)
    (op : ExprHead) (args : List (Place Node ExprHead)) : Option (Place Node ExprHead) :=
  leanFireStrict V ext s.toCoreLeanStore d op args

private theorem denoteAt_conv_eq_core (s : LeanConvStore V ext) (d : Nat)
    (p : Place Node ExprHead) :
    Places.denoteAt (leanConvBacking V ext) s d p =
      Places.denoteAt (leanBacking V ext) s.toCoreLeanStore d p := by
  induction hn : sizeOf p using Nat.strongRecOn generalizing p with
  | ind n ih =>
    cases p with
    | rigid lvl => rw [denoteAt_rigid, denoteAt_rigid]
    | app hd args =>
      rw [denoteAt_app, denoteAt_app]
      congr 1
      apply List.map_congr_left
      intro a ha
      have hlt : sizeOf a < n := by
        have := List.sizeOf_lt_of_mem ha
        simp only [Place.app.sizeOf_spec] at hn; omega
      exact congrArg (0, ·) (ih _ hlt a rfl)
    | clos nd env orig =>
      rw [denoteAt_clos, denoteAt_clos]
      refine congrArg (fun σ => exprSyntax.subst σ (V.denoteNode s.store nd)) ?_
      funext i
      cases hi : env[i]? with
      | none => rfl
      | some q =>
        have hlt : sizeOf q < n := by
          have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hi)
          simp only [Place.clos.sizeOf_spec] at hn; omega
        exact ih _ hlt q rfl

private theorem toCoreLeanStore_cfg (s : LeanConvStore V ext) :
    s.toCoreLeanStore.cfg = s.cfg := rfl

private theorem toCoreLeanStore_recRhsNode (s : LeanConvStore V ext) :
    s.toCoreLeanStore.recRhsNode = s.recRhsNode := rfl

private theorem openLayer_conv_eq_core (s : LeanConvStore V ext) (d : Nat)
    (p : Place Node ExprHead) :
    openLayer (leanConvBacking V ext) s d p =
      openLayer (leanBacking V ext) s.toCoreLeanStore d p := by
  induction hn : sizeOf p using Nat.strongRecOn generalizing p with
  | ind n ih =>
    cases p with
    | rigid _ => rw [openLayer, openLayer]
    | app _ _ => rw [openLayer, openLayer]
    | clos nd env orig =>
      rw [openLayer, openLayer]
      have hins : (leanConvBacking V ext).inspect s nd =
          (leanBacking V ext).inspect s.toCoreLeanStore nd := rfl
      rw [hins]
      cases (leanBacking V ext).inspect s.toCoreLeanStore nd with
      | op _ _ => rfl
      | bvar i =>
        dsimp only
        split
        · rename_i hi
          have hlt : sizeOf env[i] < n := by
            have := List.sizeOf_lt_of_mem (List.getElem_mem hi)
            simp only [Place.clos.sizeOf_spec] at hn; omega
          exact ih _ hlt env[i] rfl
        · rfl

private theorem cfgAtDepth_fields (s : LeanConvStore V ext) (d : Nat) :
    (cfgAtDepth s.baseDepth s.cfg d).pg = s.cfg.pg ∧
    (cfgAtDepth s.baseDepth s.cfg d).E = s.cfg.E ∧
    (cfgAtDepth s.baseDepth s.cfg d).U = s.cfg.U ∧
    (cfgAtDepth s.baseDepth s.cfg d).safety = s.cfg.safety ∧
    (cfgAtDepth s.baseDepth s.cfg d).useDelta = false ∧
    (cfgAtDepth s.baseDepth s.cfg d).arithL = s.cfg.arithL ∧
    (cfgAtDepth s.baseDepth s.cfg d).recRules = s.cfg.recRules := by
  unfold cfgAtDepth
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem isArithHead_cfgAtDepth (s : LeanConvStore V ext) (d : Nat)
    (c : Name) (ls : List VLevel) :
    isArithHead (cfgAtDepth s.baseDepth s.cfg d) c ls = isArithHead s.cfg c ls := by
  unfold isArithHead
  rw [(cfgAtDepth_fields V ext s d).2.2.2.2.2.1]

private theorem recPreArity?_cfgAtDepth (s : LeanConvStore V ext) (d : Nat)
    (c : Name) (ls : List VLevel) :
    recPreArity? (cfgAtDepth s.baseDepth s.cfg d).recRules c ls =
      recPreArity? s.cfg.recRules c ls := by
  rw [(cfgAtDepth_fields V ext s d).2.2.2.2.2.2]

private theorem isDemandConst_cfgAtDepth (s : LeanConvStore V ext) (d : Nat)
    (c : Name) (ls : List VLevel) :
    isDemandConst (cfgAtDepth s.baseDepth s.cfg d) c ls = isDemandConst s.cfg c ls := by
  simp only [isDemandConst, isArithHead_cfgAtDepth, recPreArity?_cfgAtDepth]

private theorem projBetaFast_cfgAtDepth (s : LeanConvStore V ext) (d : Nat)
    (r : Check.StructRec) (i : Nat) (e : Expr) :
    projBetaFast (cfgAtDepth s.baseDepth s.cfg d) r i e = projBetaFast s.cfg r i e := by
  unfold projBetaFast
  rw [(cfgAtDepth_fields V ext s d).1, (cfgAtDepth_fields V ext s d).2.2.1]

private theorem arithFast_cfgAtDepth (s : LeanConvStore V ext) (d : Nat)
    (c : Name) (x y : Expr) :
    arithFast (cfgAtDepth s.baseDepth s.cfg d) c x y = arithFast s.cfg c x y := by
  unfold arithFast
  rw [(cfgAtDepth_fields V ext s d).2.2.2.2.2.1]

private theorem recFast_cfgAtDepth (s : LeanConvStore V ext) (d : Nat)
    (c : Name) (ls : List VLevel) (preArgs : List Expr) (major : Expr) :
    recFast (cfgAtDepth s.baseDepth s.cfg d) c ls preArgs major =
      recFast s.cfg c ls preArgs major := by
  unfold recFast
  rw [(cfgAtDepth_fields V ext s d).2.2.2.2.2.2]

/-- Transfer `StrictFrameReady` from `s.toCoreLeanStore` (at `s.cfg`) to
`cfgAtDepth s.baseDepth s.cfg d` whenever `op` is a strict operator whose
`fireStrict` and `sourceStep` depend only on `(E, pg, U, arithL, recRules)`. -/
private theorem strictFrameReady_of_depth_proj (s : LeanConvStore V ext) (d : Nat)
    {tn : Name} {i : Nat} {r : Check.StructRec}
    (hext : ext = true) (hr : Check.structRec? s.cfg.E tn = some r) (hi : i < r.nF) :
    StrictFrameReady (leanConvBacking V ext) .app leanIsCurried
      (fun st d' => leanFastStep (cfgAtDepth st.baseDepth st.cfg d'))
      (leanDepthFireStrict V ext) s d (.proj tn i) [] [] := by
  have hf := cfgAtDepth_fields V ext s d
  refine ⟨?_, ?_⟩
  · intro t t' hstep
    dsimp only at hstep
    simp only [rebuildStrictTerm, leanIsCurried, Bool.false_eq_true, ↓reduceIte,
      List.reverse_nil, List.map_nil, List.nil_append, List.map_cons]
    change leanFastStep (cfgAtDepth s.baseDepth s.cfg d) (.proj tn i t) =
      some (.proj tn i t')
    rw [leanFastStep, ite_eq_left hext, hf.2.1, hr]
    dsimp only
    rw [ite_eq_left hi, hstep]
  · intro w hw hwhnf
    dsimp only at hwhnf
    have hproj_step : ∀ (cfg' : LeanFastCfg ext),
        cfg'.E = s.cfg.E → cfg'.pg = s.cfg.pg → cfg'.U = s.cfg.U →
        leanFastStep cfg' (Places.denoteAt (leanConvBacking V ext) s d w) = none →
        leanFastStep cfg' (.proj tn i (Places.denoteAt (leanConvBacking V ext) s d w)) =
          projBetaFast s.cfg r i (Places.denoteAt (leanConvBacking V ext) s d w) := by
      intro cfg' hE' hpg' hU' hnf'
      rw [leanFastStep, ite_eq_left hext, hE', hr]
      dsimp only
      rw [ite_eq_left hi, hnf']
      unfold projBetaFast
      rw [hpg', hU']
    have hmatch :
        match leanFireStrict V ext s.toCoreLeanStore d (.proj tn i) [w] with
        | some res =>
          res.Valid exprSyntax d ∧
          projBetaFast s.toCoreLeanStore.cfg r i (Places.denoteAt (leanBacking V ext) s.toCoreLeanStore d w) =
            some (Places.denoteAt (leanBacking V ext) s.toCoreLeanStore d res)
        | none =>
          projBetaFast s.toCoreLeanStore.cfg r i (Places.denoteAt (leanBacking V ext) s.toCoreLeanStore d w) = none := by
      have hr' : Check.structRec? s.toCoreLeanStore.cfg.E tn = some r := hr
      simp only [leanFireStrict, hext, ↓reduceIte, hr', hi]
      cases hpeel : peelExactArgsPlace V ext s.toCoreLeanStore d (r.nP + r.nF) w [] with
      | none =>
        unfold projBetaFast
        rw [ite_eq_left hext]
        cases hsp : Check.spine (Places.denoteAt (leanBacking V ext) s.toCoreLeanStore d w) [] with
        | mk hd args =>
          cases hd with
          | const c ls =>
            dsimp only
            split
            · rename_i hc
              have hw_eq : Places.denoteAt (leanBacking V ext) s.toCoreLeanStore d w =
                  (Expr.const c ls).appN args := (Check.spine_eq hsp).symm
              obtain ⟨_, _, hp', _, _⟩ :=
                peelExactArgsPlace_of_appN V ext s.toCoreLeanStore d hw hc.2.2.1 hw_eq
              rw [hpeel] at hp'; cases hp'
            · rfl
          | _ => rfl
      | some res =>
        rcases res with ⟨hd, argPlaces⟩
        dsimp only
        obtain ⟨hhd, hargs, hlen, hden⟩ :=
          peelExactArgsPlace_sound V ext s.toCoreLeanStore d hw
            (fun _ h => (List.not_mem_nil h).elim) hpeel
        simp only [List.length_nil, Nat.add_zero, List.map_nil, Expr.appN_nil] at hlen hden
        have hnot_const :
            (∀ c ls, openLayer (leanBacking V ext) s.toCoreLeanStore d hd ≠ .op (.const c ls) []) →
            projBetaFast s.toCoreLeanStore.cfg r i
              (Places.denoteAt (leanBacking V ext) s.toCoreLeanStore d w) = none := by
          intro hno
          unfold projBetaFast
          rw [ite_eq_left hext]
          cases hsp : Check.spine (Places.denoteAt (leanBacking V ext) s.toCoreLeanStore d w) [] with
          | mk hd' args' =>
            cases hd' with
            | const c' ls' =>
              dsimp only
              split
              · rename_i hc
                have hw_eq := (Check.spine_eq hsp).symm
                obtain ⟨hd₂, _, hp', hhd₂, _⟩ :=
                  peelExactArgsPlace_of_appN V ext s.toCoreLeanStore d hw hc.2.2.1 hw_eq
                rw [hpeel] at hp'
                have : hd = hd₂ := (Prod.mk.inj (Option.some.inj hp')).1
                subst this
                have hs := openLayer_denoteAt (leanBacking V ext) s.toCoreLeanStore d hhd.1 hhd.2
                rw [hhd₂] at hs
                cases ho : openLayer (leanBacking V ext) s.toCoreLeanStore d hd with
                | bvar _ => rw [ho] at hs; simp [NodeForm.mapWithBinders, exprSyntax, exprSplit] at hs
                | op op' fs' =>
                  rw [ho, NodeForm.mapWithBinders] at hs
                  simp only [exprSyntax, exprSplit, NodeForm.op.injEq, List.map_eq_nil_iff] at hs
                  obtain ⟨rfl, rfl⟩ := hs
                  exact absurd ho (hno c' ls')
              · rfl
            | _ => rfl
        cases hopen : openLayer (leanBacking V ext) s.toCoreLeanStore d hd with
        | bvar _ => exact hnot_const fun _ _ h => by rw [hopen] at h; cases h
        | op op' fs' =>
          cases op' with
          | const c ls =>
            cases fs' with
            | cons _ _ => exact hnot_const fun _ _ h => by rw [hopen] at h; cases h
            | nil =>
              dsimp only
              have hhd_eq : Places.denoteAt (leanBacking V ext) s.toCoreLeanStore d hd = .const c ls := by
                apply exprSyntax.split_injective
                have hs := openLayer_denoteAt (leanBacking V ext) s.toCoreLeanStore d hhd.1 hhd.2
                rw [hopen] at hs; exact hs.symm
              have hsp : Check.spine (Places.denoteAt (leanBacking V ext) s.toCoreLeanStore d w) [] =
                  (.const c ls, argPlaces.map (Places.denoteAt (leanBacking V ext) s.toCoreLeanStore d)) := by
                rw [← hden, hhd_eq, spine_const_appN]
              split
              · rename_i res hc
                split_ifs at hc with hcond
                · have hlt : r.nP + i < argPlaces.length := by omega
                  rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hc
                  subst hc
                  refine ⟨hargs _ (List.getElem_mem hlt), ?_⟩
                  unfold projBetaFast
                  rw [ite_eq_left hext, hsp]
                  dsimp only
                  have hc' : nameEqB c r.ctorNm ∧ i < r.nF ∧
                      (argPlaces.map (Places.denoteAt (leanBacking V ext) s.toCoreLeanStore d)).length = r.nP + r.nF ∧
                      ls.length = r.indU ∧ ls.length = r.ctorU ∧ (∀ l ∈ ls, l.WF s.toCoreLeanStore.cfg.U) ∧
                      Check.neverPropB s.toCoreLeanStore.cfg.pg (r.lT.inst ls) = true :=
                    ⟨hcond.1, hi, by simpa using hlen, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2⟩
                  rw [ite_eq_left hc', List.getElem?_map, List.getElem?_eq_getElem hlt]; rfl
              · rename_i hc
                split_ifs at hc with hcond
                · have hlt : r.nP + i < argPlaces.length := by omega
                  rw [List.getElem?_eq_getElem hlt] at hc; cases hc
                · unfold projBetaFast
                  rw [ite_eq_left hext, hsp]
                  dsimp only
                  have hc' : ¬ (nameEqB c r.ctorNm ∧ i < r.nF ∧
                      (argPlaces.map (Places.denoteAt (leanBacking V ext) s.toCoreLeanStore d)).length = r.nP + r.nF ∧
                      ls.length = r.indU ∧ ls.length = r.ctorU ∧ (∀ l ∈ ls, l.WF s.toCoreLeanStore.cfg.U) ∧
                      Check.neverPropB s.toCoreLeanStore.cfg.pg (r.lT.inst ls) = true) :=
                    fun h => hcond ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
                  rw [ite_eq_right hc']
          | _ => exact hnot_const fun _ _ h => by rw [hopen] at h; cases h
    simp only [List.reverse_nil, List.nil_append, leanDepthFireStrict]
    cases hfs : leanFireStrict V ext s.toCoreLeanStore d (.proj tn i) [w] with
    | some res =>
      rw [hfs] at hmatch
      refine ⟨hmatch.1, ?_⟩
      simp only [rebuildStrictTerm, leanIsCurried, Bool.false_eq_true, ↓reduceIte,
        List.map_singleton]
      change leanFastStep (cfgAtDepth s.baseDepth s.cfg d)
        (.proj tn i (Places.denoteAt (leanConvBacking V ext) s d w)) =
        some (Places.denoteAt (leanConvBacking V ext) s d res)
      rw [hproj_step _ hf.2.1 hf.1 hf.2.2.1 hwhnf, denoteAt_conv_eq_core, denoteAt_conv_eq_core]
      exact hmatch.2
    | none =>
      rw [hfs] at hmatch
      intro extra
      rw [applySpineTerm_eq_appN]
      simp only [rebuildStrictTerm, leanIsCurried, Bool.false_eq_true, ↓reduceIte,
        List.map_singleton]
      apply leanFastStep_stuck_extra (cfgAtDepth s.baseDepth s.cfg d)
      · change leanFastStep (cfgAtDepth s.baseDepth s.cfg d)
          (.proj tn i (Places.denoteAt (leanConvBacking V ext) s d w)) = none
        rw [hproj_step _ hf.2.1 hf.1 hf.2.2.1 hwhnf, denoteAt_conv_eq_core]
        exact hmatch
      · intro _ _ h; cases h
      · intro _ _ _ hsp; cases hsp

private theorem strictFrameReady_of_depth_arith (s : LeanConvStore V ext) (d : Nat)
    {c : Name} (ha : isArithHead s.cfg c [] = true) (bPlace : Place Node ExprHead) :
    StrictFrameReady (leanConvBacking V ext) .app leanIsCurried
      (fun st d' => leanFastStep (cfgAtDepth st.baseDepth st.cfg d'))
      (leanDepthFireStrict V ext) s d (.const c []) [] [bPlace] := by
  have ha_d : isArithHead (cfgAtDepth s.baseDepth s.cfg d) c [] = true := by
    rw [isArithHead_cfgAtDepth]; exact ha
  have hext : ext = true := by
    unfold isArithHead at ha; simp only [Bool.and_eq_true] at ha; exact ha.1.1
  obtain ⟨op, hop⟩ := Option.isSome_iff_exists.mp (by
    unfold isArithHead at ha; simp only [Bool.and_eq_true] at ha; exact ha.2)
  refine ⟨?_, ?_⟩
  · intro t t' hstep
    dsimp only at hstep
    simp only [rebuildStrictTerm, leanIsCurried, ↓reduceIte, List.reverse_nil, List.map_nil,
      List.nil_append, List.singleton_append, List.map_cons, applySpineTerm_eq_appN]
    change leanFastStep (cfgAtDepth s.baseDepth s.cfg d)
      (.app (.app (.const c []) t) (Places.denoteAt (leanConvBacking V ext) s d bPlace)) =
      some (.app (.app (.const c []) t') (Places.denoteAt (leanConvBacking V ext) s d bPlace))
    rw [leanFastStep_arith2 _ ha_d, hstep]
  · intro w₁ hw₁ hwhnf₁
    dsimp only at hwhnf₁
    refine ⟨?_, ?_⟩
    · intro t t' hstep
      dsimp only at hstep
      simp only [rebuildStrictTerm, leanIsCurried, ↓reduceIte, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append, List.map_cons, List.map_nil,
        applySpineTerm_eq_appN]
      change leanFastStep (cfgAtDepth s.baseDepth s.cfg d)
        (.app (.app (.const c []) (Places.denoteAt (leanConvBacking V ext) s d w₁)) t) =
        some (.app (.app (.const c []) (Places.denoteAt (leanConvBacking V ext) s d w₁)) t')
      rw [leanFastStep_arith2 _ ha_d, hwhnf₁, hstep]
    · intro w₂ hw₂ hwhnf₂
      dsimp only at hwhnf₂
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
        leanDepthFireStrict, leanFireStrict, toCoreLeanStore_cfg, ha, ↓reduceIte, hop]
      have hstuck :
          arithFast s.cfg c (Places.denoteAt (leanConvBacking V ext) s d w₁)
            (Places.denoteAt (leanConvBacking V ext) s d w₂) = none →
          ∀ extra : List Expr,
            leanFastStep (cfgAtDepth s.baseDepth s.cfg d)
              (applySpineTerm exprSyntax .app
                (rebuildStrictTerm exprSyntax .app leanIsCurried (.const c [])
                  [Places.denoteAt (leanConvBacking V ext) s d w₁,
                   Places.denoteAt (leanConvBacking V ext) s d w₂]) extra) = none := by
        intro hanone extra
        simp only [rebuildStrictTerm, leanIsCurried, ↓reduceIte, applySpineTerm_eq_appN]
        change leanFastStep (cfgAtDepth s.baseDepth s.cfg d)
          (((Expr.const c []).app (Places.denoteAt (leanConvBacking V ext) s d w₁)).app
            (Places.denoteAt (leanConvBacking V ext) s d w₂) |>.appN extra) = none
        apply leanFastStep_stuck_extra (cfgAtDepth s.baseDepth s.cfg d)
        · rw [leanFastStep_arith2 _ ha_d, hwhnf₁, hwhnf₂, arithFast_cfgAtDepth, hanone]
        · intro _ _ h; cases h
        · intro c' ls' args' hsp
          have hsp0 : Check.spine
              (((Expr.const c []).app (Places.denoteAt (leanConvBacking V ext) s d w₁)).app
                (Places.denoteAt (leanConvBacking V ext) s d w₂)) [] =
              (.const c [], [Places.denoteAt (leanConvBacking V ext) s d w₁,
                Places.denoteAt (leanConvBacking V ext) s d w₂]) := rfl
          rw [hsp0] at hsp
          simp only [Prod.mk.injEq, Expr.const.injEq] at hsp
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hsp
          exact ⟨fun _ => by simp, fun hna => absurd ha_d (by simp [hna])⟩
      have hlit_iff : ∀ (w : Place Node ExprHead) (hw : w.Valid exprSyntax d) (n : Nat),
          openLayer (leanBacking V ext) s.toCoreLeanStore d w = .op (.lit (.natVal n)) [] ↔
            Places.denoteAt (leanConvBacking V ext) s d w = .lit (.natVal n) := by
        intro w hw n
        rw [denoteAt_conv_eq_core]
        have hs := openLayer_denoteAt (leanBacking V ext) s.toCoreLeanStore d hw.1 hw.2
        constructor
        · intro ho
          apply exprSyntax.split_injective
          rw [ho] at hs; exact hs.symm
        · intro hden
          rw [hden] at hs
          cases ho : openLayer (leanBacking V ext) s.toCoreLeanStore d w with
          | bvar _ => rw [ho] at hs; simp [NodeForm.mapWithBinders, exprSyntax, exprSplit] at hs
          | op hd fs =>
            rw [ho, NodeForm.mapWithBinders] at hs
            simp only [exprSyntax, exprSplit, NodeForm.op.injEq, List.map_eq_nil_iff] at hs
            obtain ⟨rfl, rfl⟩ := hs; rfl
      cases ho₁ : openLayer (leanBacking V ext) s.toCoreLeanStore d w₁ with
      | op h₁ fs₁ =>
        cases h₁ with
        | lit l₁ =>
          cases l₁ with
          | natVal m =>
            cases fs₁ with
            | nil =>
              have hw₁_eq := (hlit_iff w₁ hw₁ m).mp ho₁
              cases ho₂ : openLayer (leanBacking V ext) s.toCoreLeanStore d w₂ with
              | op h₂ fs₂ =>
                cases h₂ with
                | lit l₂ =>
                  cases l₂ with
                  | natVal n =>
                    cases fs₂ with
                    | nil =>
                      have hw₂_eq := (hlit_iff w₂ hw₂ n).mp ho₂
                      refine ⟨⟨(by rw [Place.wf_app]; intro _ h; cases h),
                        (by rw [Place.wellShaped_app]; exact ⟨exprValidShape_natOpEvalHead op m n,
                          fun _ h => nomatch h⟩)⟩, ?_⟩
                      simp only [rebuildStrictTerm, leanIsCurried, ↓reduceIte,
                        applySpineTerm_eq_appN, List.map_cons, List.map_nil]
                      change leanFastStep (cfgAtDepth s.baseDepth s.cfg d)
                        (((Expr.const c []).app (Places.denoteAt (leanConvBacking V ext) s d w₁)).app
                          (Places.denoteAt (leanConvBacking V ext) s d w₂)) =
                        some (Places.denoteAt (leanConvBacking V ext) s d (.app (natOpEvalHead op m n) []))
                      rw [leanFastStep_arith2 _ ha_d, hwhnf₁, hwhnf₂, arithFast_cfgAtDepth,
                        hw₁_eq, hw₂_eq, denoteAt_app]
                      simp [arithFast, hext, hop, exprSyntax, exprMkNode_natOpEvalHead]
                    | cons _ _ =>
                      apply hstuck; unfold arithFast; rw [ite_eq_left hext, hop, hw₁_eq]
                      cases hw₂_eq : Places.denoteAt (leanConvBacking V ext) s d w₂ with
                      | lit l =>
                        cases l with
                        | natVal n => have := (hlit_iff w₂ hw₂ n).mpr hw₂_eq; rw [ho₂] at this; cases this
                        | strVal _ => rfl
                      | _ => rfl
                  | strVal _ =>
                    apply hstuck; unfold arithFast; rw [ite_eq_left hext, hop, hw₁_eq]
                    cases hw₂_eq : Places.denoteAt (leanConvBacking V ext) s d w₂ with
                    | lit l =>
                      cases l with
                      | natVal n => have := (hlit_iff w₂ hw₂ n).mpr hw₂_eq; rw [ho₂] at this; cases this
                      | strVal _ => rfl
                    | _ => rfl
                | _ =>
                  apply hstuck; unfold arithFast; rw [ite_eq_left hext, hop, hw₁_eq]
                  cases hw₂_eq : Places.denoteAt (leanConvBacking V ext) s d w₂ with
                  | lit l =>
                    cases l with
                    | natVal n => have := (hlit_iff w₂ hw₂ n).mpr hw₂_eq; rw [ho₂] at this; cases this
                    | strVal _ => rfl
                  | _ => rfl
              | bvar _ =>
                apply hstuck; unfold arithFast; rw [ite_eq_left hext, hop, hw₁_eq]
                cases hw₂_eq : Places.denoteAt (leanConvBacking V ext) s d w₂ with
                | lit l =>
                  cases l with
                  | natVal n => have := (hlit_iff w₂ hw₂ n).mpr hw₂_eq; rw [ho₂] at this; cases this
                  | strVal _ => rfl
                | _ => rfl
            | cons _ _ =>
              apply hstuck; unfold arithFast; rw [ite_eq_left hext, hop]
              cases hw₁_eq : Places.denoteAt (leanConvBacking V ext) s d w₁ with
              | lit l =>
                cases l with
                | natVal m => have := (hlit_iff w₁ hw₁ m).mpr hw₁_eq; rw [ho₁] at this; cases this
                | strVal _ => rfl
              | _ => rfl
          | strVal _ =>
            apply hstuck; unfold arithFast; rw [ite_eq_left hext, hop]
            cases hw₁_eq : Places.denoteAt (leanConvBacking V ext) s d w₁ with
            | lit l =>
              cases l with
              | natVal m => have := (hlit_iff w₁ hw₁ m).mpr hw₁_eq; rw [ho₁] at this; cases this
              | strVal _ => rfl
            | _ => rfl
        | _ =>
          apply hstuck; unfold arithFast; rw [ite_eq_left hext, hop]
          cases hw₁_eq : Places.denoteAt (leanConvBacking V ext) s d w₁ with
          | lit l =>
            cases l with
            | natVal m => have := (hlit_iff w₁ hw₁ m).mpr hw₁_eq; rw [ho₁] at this; cases this
            | strVal _ => rfl
          | _ => rfl
      | bvar _ =>
        apply hstuck; unfold arithFast; rw [ite_eq_left hext, hop]
        cases hw₁_eq : Places.denoteAt (leanConvBacking V ext) s d w₁ with
        | lit l =>
          cases l with
          | natVal m => have := (hlit_iff w₁ hw₁ m).mpr hw₁_eq; rw [ho₁] at this; cases this
          | strVal _ => rfl
        | _ => rfl

private theorem findRecRulePlace_go_corr (s : LeanConvStore V ext) (d : Nat)
    (c : Name) (ls : List VLevel)
    {preArgs : List (Place Node ExprHead)} (hpre : ∀ q ∈ preArgs, q.Valid exprSyntax d)
    {major : Place Node ExprHead} (hmajor : major.Valid exprSyntax d)
    (rules : List RecFastRule) (offset : Nat) :
    (match findRecRulePlace.go V ext s.toCoreLeanStore d c ls preArgs major offset rules with
     | some (idx, r, ctorArgs) =>
       (∀ q ∈ ctorArgs, q.Valid exprSyntax d) ∧
       ∃ ctorNm ctorLs,
         Check.spine (Places.denoteAt (leanBacking V ext) s.toCoreLeanStore d major) [] =
           (.const ctorNm ctorLs, ctorArgs.map (Places.denoteAt (leanBacking V ext) s.toCoreLeanStore d)) ∧
         findRecRuleIdx.go c ls preArgs.length ctorNm ctorLs ctorArgs.length
           (fun nP => exprListEqB
             ((ctorArgs.map (Places.denoteAt (leanBacking V ext) s.toCoreLeanStore d)).take nP)
             ((preArgs.map (Places.denoteAt (leanBacking V ext) s.toCoreLeanStore d)).take nP))
           offset rules = some (idx, r)
     | none =>
       ∀ ctorNm ctorLs ctorArgs,
         Check.spine (Places.denoteAt (leanBacking V ext) s.toCoreLeanStore d major) [] =
           (.const ctorNm ctorLs, ctorArgs) →
         findRecRuleIdx.go c ls preArgs.length ctorNm ctorLs ctorArgs.length
           (fun nP => exprListEqB (ctorArgs.take nP)
             ((preArgs.map (Places.denoteAt (leanBacking V ext) s.toCoreLeanStore d)).take nP))
           offset rules = none) := by
  let st := s.toCoreLeanStore
  induction rules generalizing offset with
  | nil => simp [findRecRulePlace.go, findRecRuleIdx.go]
  | cons r rest ih =>
    have hskip :
        (∀ cn cls ca,
          Check.spine (Places.denoteAt (leanBacking V ext) st d major) [] = (.const cn cls, ca) →
          ¬ (nameEqB r.recName c && decide (r.recLevels = ls) &&
             decide (r.preArity = preArgs.length) &&
             nameEqB r.ctorName cn && decide (r.ctorLevels = cls) &&
             decide (r.ctorParams + r.ctorFields = ca.length) &&
             exprListEqB (ca.take r.ctorParams)
               ((preArgs.map (Places.denoteAt (leanBacking V ext) st d)).take r.ctorParams)) = true) →
        (match findRecRulePlace.go V ext st d c ls preArgs major (offset + 1) rest with
         | some (idx, r', ctorArgs) =>
           (∀ q ∈ ctorArgs, q.Valid exprSyntax d) ∧
           ∃ ctorNm ctorLs,
             Check.spine (Places.denoteAt (leanBacking V ext) st d major) [] =
               (.const ctorNm ctorLs, ctorArgs.map (Places.denoteAt (leanBacking V ext) st d)) ∧
             findRecRuleIdx.go c ls preArgs.length ctorNm ctorLs ctorArgs.length
               (fun nP => exprListEqB
                 ((ctorArgs.map (Places.denoteAt (leanBacking V ext) st d)).take nP)
                 ((preArgs.map (Places.denoteAt (leanBacking V ext) st d)).take nP))
               offset (r :: rest) = some (idx, r')
         | none =>
           ∀ ctorNm ctorLs ctorArgs,
             Check.spine (Places.denoteAt (leanBacking V ext) st d major) [] =
               (.const ctorNm ctorLs, ctorArgs) →
             findRecRuleIdx.go c ls preArgs.length ctorNm ctorLs ctorArgs.length
               (fun nP => exprListEqB (ctorArgs.take nP)
                 ((preArgs.map (Places.denoteAt (leanBacking V ext) st d)).take nP))
               offset (r :: rest) = none) := by
      intro hno
      have hih := ih (offset + 1)
      cases hrec : findRecRulePlace.go V ext st d c ls preArgs major (offset + 1) rest with
      | some res2 =>
        rw [hrec] at hih
        rcases res2 with ⟨idx2, r2, ctorArgs2⟩
        obtain ⟨hca2, ctorNm2, ctorLs2, hsp2, hgo2⟩ := hih
        refine ⟨hca2, ctorNm2, ctorLs2, hsp2, ?_⟩
        unfold findRecRuleIdx.go
        have hnf := hno ctorNm2 ctorLs2 _ hsp2
        simp only [List.length_map] at hnf
        rw [ite_eq_right hnf]
        exact hgo2
      | none =>
        rw [hrec] at hih
        intro cn cls ca hsp'
        unfold findRecRuleIdx.go
        rw [ite_eq_right (hno cn cls ca hsp')]
        exact hih cn cls ca hsp'
    unfold findRecRulePlace.go
    by_cases hhead :
        (nameEqB r.recName c && decide (r.recLevels = ls) &&
          decide (r.preArity = preArgs.length)) = true
    · rw [ite_eq_left hhead]
      cases hpeel : peelExactArgsPlace V ext st d (r.ctorParams + r.ctorFields) major [] with
      | none =>
        dsimp only
        apply hskip
        intro cn cls ca hsp' hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        have hm := (Check.spine_eq hsp').symm
        obtain ⟨_, _, hp', _, _⟩ :=
          peelExactArgsPlace_of_appN V ext st d hmajor hc.1.2.symm hm
        rw [hpeel] at hp'; cases hp'
      | some res =>
        rcases res with ⟨hd, ctorArgs⟩
        dsimp only
        obtain ⟨hhd, hca, hlen, hden⟩ := peelExactArgsPlace_sound V ext st d hmajor
          (fun _ h => (List.not_mem_nil h).elim) hpeel
        simp only [List.length_nil, Nat.add_zero, List.map_nil, Expr.appN_nil] at hlen hden
        have hnot_open_const :
            (∀ cn cls, openLayer (leanBacking V ext) st d hd ≠ .op (.const cn cls) []) →
            ∀ cn cls ca,
              Check.spine (Places.denoteAt (leanBacking V ext) st d major) [] = (.const cn cls, ca) →
              ¬ (nameEqB r.recName c && decide (r.recLevels = ls) &&
                 decide (r.preArity = preArgs.length) &&
                 nameEqB r.ctorName cn && decide (r.ctorLevels = cls) &&
                 decide (r.ctorParams + r.ctorFields = ca.length) &&
                 exprListEqB (ca.take r.ctorParams)
                   ((preArgs.map (Places.denoteAt (leanBacking V ext) st d)).take r.ctorParams)) = true := by
          intro hno cn cls ca hsp' hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          have hm := (Check.spine_eq hsp').symm
          obtain ⟨hd', _, hp', hhd', _⟩ :=
            peelExactArgsPlace_of_appN V ext st d hmajor hc.1.2.symm hm
          rw [hpeel] at hp'
          have hhd_eq : hd = hd' := (Prod.mk.inj (Option.some.inj hp')).1
          subst hhd_eq
          have hs := openLayer_denoteAt (leanBacking V ext) st d hhd.1 hhd.2
          rw [hhd'] at hs
          cases ho : openLayer (leanBacking V ext) st d hd with
          | bvar _ => rw [ho] at hs; simp [NodeForm.mapWithBinders, exprSyntax, exprSplit] at hs
          | op op' fs' =>
            rw [ho, NodeForm.mapWithBinders] at hs
            simp only [exprSyntax, exprSplit, NodeForm.op.injEq, List.map_eq_nil_iff] at hs
            obtain ⟨rfl, rfl⟩ := hs
            exact hno cn cls ho
        cases hopen : openLayer (leanBacking V ext) st d hd with
        | bvar _ =>
          dsimp only
          exact hskip (hnot_open_const fun _ _ h => by rw [hopen] at h; cases h)
        | op hdOp hdFs =>
          cases hdOp with
          | const ctorNm ctorLs =>
            cases hdFs with
            | cons _ _ =>
              dsimp only
              exact hskip (hnot_open_const fun _ _ h => by rw [hopen] at h; cases h)
            | nil =>
              dsimp only
              have hhd_eq : Places.denoteAt (leanBacking V ext) st d hd = .const ctorNm ctorLs := by
                apply exprSyntax.split_injective
                have hs := openLayer_denoteAt (leanBacking V ext) st d hhd.1 hhd.2
                rw [hopen] at hs; exact hs.symm
              have hsp : Check.spine (Places.denoteAt (leanBacking V ext) st d major) [] =
                  (.const ctorNm ctorLs, ctorArgs.map (Places.denoteAt (leanBacking V ext) st d)) := by
                rw [← hden, hhd_eq, spine_const_appN]
              have htake_ca : ∀ q ∈ ctorArgs.take r.ctorParams, q.Valid exprSyntax d :=
                fun q hq => hca q (List.mem_of_mem_take hq)
              have htake_pre : ∀ q ∈ preArgs.take r.ctorParams, q.Valid exprSyntax d :=
                fun q hq => hpre q (List.mem_of_mem_take hq)
              have hpeq : placeListEqAt V ext st d (ctorArgs.take r.ctorParams)
                  (preArgs.take r.ctorParams) =
                  exprListEqB ((ctorArgs.map (Places.denoteAt (leanBacking V ext) st d)).take r.ctorParams)
                    ((preArgs.map (Places.denoteAt (leanBacking V ext) st d)).take r.ctorParams) := by
                apply Bool.eq_iff_iff.mpr
                rw [placeListEqAt_iff V ext st d htake_ca htake_pre, exprListEqB_iff,
                  List.map_take, List.map_take]
              by_cases hmatch :
                  (nameEqB r.ctorName ctorNm && decide (r.ctorLevels = ctorLs) &&
                    placeListEqAt V ext st d (ctorArgs.take r.ctorParams)
                      (preArgs.take r.ctorParams)) = true
              · rw [ite_eq_left hmatch]
                refine ⟨hca, ctorNm, ctorLs, hsp, ?_⟩
                unfold findRecRuleIdx.go
                have hcond : (nameEqB r.recName c && decide (r.recLevels = ls) &&
                    decide (r.preArity = preArgs.length) &&
                    nameEqB r.ctorName ctorNm && decide (r.ctorLevels = ctorLs) &&
                    decide (r.ctorParams + r.ctorFields = ctorArgs.length) &&
                    exprListEqB ((ctorArgs.map (Places.denoteAt (leanBacking V ext) st d)).take r.ctorParams)
                      ((preArgs.map (Places.denoteAt (leanBacking V ext) st d)).take r.ctorParams)) = true := by
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hhead hmatch ⊢
                  rw [← hpeq]
                  exact ⟨⟨⟨⟨⟨⟨hhead.1.1, hhead.1.2⟩, hhead.2⟩, hmatch.1.1⟩, hmatch.1.2⟩,
                    hlen.symm⟩, hmatch.2⟩
                rw [ite_eq_left hcond]
              · rw [ite_eq_right hmatch]
                apply hskip
                intro cn cls ca hsp' hc
                rw [hsp] at hsp'
                simp only [Prod.mk.injEq, Expr.const.injEq] at hsp'
                obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hsp'
                simp only [Bool.and_eq_true] at hc
                rw [← hpeq] at hc
                exact hmatch (by simp [hc.1.1.1.2, hc.1.1.2, hc.2])
          | _ =>
            dsimp only
            exact hskip (hnot_open_const fun _ _ h => by rw [hopen] at h; cases h)
    · rw [ite_eq_right hhead]
      apply hskip
      intro cn cls ca _ hc
      simp only [Bool.and_eq_true] at hc
      exact hhead (by simp [hc.1.1.1.1.1.1, hc.1.1.1.1.1.2, hc.1.1.1.1.2])

private theorem strictFrameReady_of_depth_rec (s : LeanConvStore V ext) (d : Nat)
    {c : Name} {ls : List VLevel} {pre : Nat}
    (hna : isArithHead s.cfg c ls = false)
    (hpre : recPreArity? s.cfg.recRules c ls = some pre)
    {revPre : List (Place Node ExprHead)} (hlen : revPre.length = pre)
    (hrev : ∀ q ∈ revPre, q.Valid exprSyntax d) :
    StrictFrameReady (leanConvBacking V ext) .app leanIsCurried
      (fun st d' => leanFastStep (cfgAtDepth st.baseDepth st.cfg d'))
      (leanDepthFireStrict V ext) s d (.const c ls) revPre [] := by
  have hna_d : isArithHead (cfgAtDepth s.baseDepth s.cfg d) c ls = false := by
    rw [isArithHead_cfgAtDepth]; exact hna
  have hpre_d : recPreArity? (cfgAtDepth s.baseDepth s.cfg d).recRules c ls = some pre := by
    rw [recPreArity?_cfgAtDepth]; exact hpre
  refine ⟨?_, ?_⟩
  · intro t t' hstep
    dsimp only at hstep
    simp only [rebuildStrictTerm, leanIsCurried, ↓reduceIte, applySpineTerm_eq_appN]
    change leanFastStep (cfgAtDepth s.baseDepth s.cfg d)
      ((Expr.const c ls).appN (revPre.reverse.map (Places.denoteAt (leanConvBacking V ext) s d) ++ [t])) =
      some ((Expr.const c ls).appN (revPre.reverse.map (Places.denoteAt (leanConvBacking V ext) s d) ++ [t']))
    rw [Expr.appN_append, Expr.appN_cons, Expr.appN_nil,
      Expr.appN_append, Expr.appN_cons, Expr.appN_nil]
    rw [leanFastStep_recSat _ hna_d hpre_d (by simp [hlen]), hstep]
  · intro w hw hwhnf
    dsimp only at hwhnf
    have hpre_val : ∀ q ∈ revPre.reverse, q.Valid exprSyntax d :=
      fun q hq => hrev q (List.mem_reverse.mp hq)
    have hcorr := findRecRulePlace_go_corr V ext s d c ls hpre_val hw s.cfg.recRules 0
    simp only [leanDepthFireStrict, leanFireStrict, toCoreLeanStore_cfg, hna,
      Bool.false_eq_true, ↓reduceIte, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.reverse_reverse]
    cases hfind : findRecRulePlace V ext s.toCoreLeanStore d c ls revPre.reverse w with
    | some res =>
      unfold findRecRulePlace at hfind
      rw [toCoreLeanStore_cfg] at hfind
      rw [hfind] at hcorr
      rcases res with ⟨idx, r, ctorArgs⟩
      obtain ⟨hca, ctorNm, ctorLs, hsp, hidx⟩ := hcorr
      have hidx' : findRecRuleIdx s.cfg.recRules c ls
          (revPre.reverse.map (Places.denoteAt (leanBacking V ext) s.toCoreLeanStore d)).length
          ctorNm ctorLs (ctorArgs.map (Places.denoteAt (leanBacking V ext) s.toCoreLeanStore d)).length
          (fun nP => exprListEqB
            ((ctorArgs.map (Places.denoteAt (leanBacking V ext) s.toCoreLeanStore d)).take nP)
            ((revPre.reverse.map (Places.denoteAt (leanBacking V ext) s.toCoreLeanStore d)).take nP)) =
          some (idx, r) := by
        unfold findRecRuleIdx; simpa [List.length_map] using hidx
      obtain ⟨hget, _, _, hr_pre, _, _, hr_arity, _⟩ := findRecRuleIdx_sound hidx'
      obtain ⟨rhsNd, hrhs, hrhsDen, hrhsClosed⟩ := s.recRhsNode_sound idx r hget
      dsimp only
      rw [toCoreLeanStore_recRhsNode, hrhs, Option.map_some]
      have henv_val : ∀ q ∈ (ctorArgs.drop r.ctorParams).reverse ++ revPre, q.Valid exprSyntax d := by
        intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact hca q (List.mem_of_mem_drop (List.mem_reverse.mp hq))
        · exact hrev q hq
      refine ⟨⟨by rw [Place.wf_clos]; exact ⟨Nat.zero_le d, fun q hq => (henv_val q hq).1⟩,
        by rw [Place.wellShaped_clos]; exact fun q hq => (henv_val q hq).2⟩, ?_⟩
      simp only [rebuildStrictTerm, leanIsCurried, ↓reduceIte, applySpineTerm_eq_appN,
        List.map_append, List.map_singleton]
      change leanFastStep (cfgAtDepth s.baseDepth s.cfg d)
        ((Expr.const c ls).appN
          (revPre.reverse.map (Places.denoteAt (leanConvBacking V ext) s d) ++
            [Places.denoteAt (leanConvBacking V ext) s d w])) =
        some (Places.denoteAt (leanConvBacking V ext) s d
          (.clos rhsNd ((ctorArgs.drop r.ctorParams).reverse ++ revPre) 0))
      rw [Expr.appN_append, Expr.appN_cons, Expr.appN_nil,
        leanFastStep_recSat _ hna_d hpre_d (by simp [hlen]), hwhnf, recFast_cfgAtDepth]
      have hmap_eq : ∀ ps : List (Place Node ExprHead),
          ps.map (Places.denoteAt (leanConvBacking V ext) s d) =
            ps.map (Places.denoteAt (leanBacking V ext) s.toCoreLeanStore d) :=
        fun ps => List.map_congr_left (fun q _ => denoteAt_conv_eq_core V ext s d q)
      rw [denoteAt_conv_eq_core, denoteAt_conv_eq_core, hmap_eq]
      unfold recFast
      rw [hsp]
      dsimp only
      rw [hidx']
      dsimp only
      have hden_len : ((ctorArgs.drop r.ctorParams).reverse ++ revPre).length =
          r.preArity + r.ctorFields := by
        simp only [List.length_append, List.length_reverse, List.length_drop, hlen]
        have hlen_ca : ctorArgs.length = r.ctorParams + r.ctorFields := by
          simpa [List.length_map] using hr_arity.symm
        have hr_pre' : r.preArity = pre := by simpa [hlen] using hr_pre
        omega
      rw [TelescopeFormation.denoteAt_clos_eq_substAll_zero (V := leanBacking V ext)
        (b := s.toCoreLeanStore) hrhsClosed hden_len hrhsDen]
      simp [List.map_append, List.map_reverse, List.map_drop]
    | none =>
      unfold findRecRulePlace at hfind
      rw [toCoreLeanStore_cfg] at hfind
      rw [hfind] at hcorr
      intro extra
      simp only [rebuildStrictTerm, leanIsCurried, ↓reduceIte, applySpineTerm_eq_appN,
        List.map_append, List.map_singleton]
      change leanFastStep (cfgAtDepth s.baseDepth s.cfg d)
        (((Expr.const c ls).appN
          (revPre.reverse.map (Places.denoteAt (leanConvBacking V ext) s d) ++
            [Places.denoteAt (leanConvBacking V ext) s d w])).appN extra) = none
      rw [Expr.appN_append, Expr.appN_cons, Expr.appN_nil]
      apply leanFastStep_stuck_extra (cfgAtDepth s.baseDepth s.cfg d)
      · rw [leanFastStep_recSat _ hna_d hpre_d (by simp [hlen]), hwhnf, recFast_cfgAtDepth]
        have hmap_eq : revPre.reverse.map (Places.denoteAt (leanConvBacking V ext) s d) =
            revPre.reverse.map (Places.denoteAt (leanBacking V ext) s.toCoreLeanStore d) :=
          List.map_congr_left (fun q _ => denoteAt_conv_eq_core V ext s d q)
        rw [hmap_eq, denoteAt_conv_eq_core]
        unfold recFast
        cases hsp : Check.spine (Places.denoteAt (leanBacking V ext) s.toCoreLeanStore d w) [] with
        | mk hd ca =>
          cases hd with
          | const ctorNm ctorLs =>
            have hnone := hcorr ctorNm ctorLs ca hsp
            have hnone' : findRecRuleIdx s.cfg.recRules c ls
                (revPre.reverse.map (Places.denoteAt (leanBacking V ext) s.toCoreLeanStore d)).length
                ctorNm ctorLs ca.length
                (fun nP => exprListEqB (ca.take nP)
                  ((revPre.reverse.map (Places.denoteAt (leanBacking V ext) s.toCoreLeanStore d)).take nP)) =
                none := by unfold findRecRuleIdx; simpa [List.length_map] using hnone
            dsimp only; rw [hnone']
          | _ => rfl
      · intro _ _ h; cases h
      · intro c' ls' args' hsp
        have hsp0 : Check.spine (((Expr.const c ls).appN
            (revPre.reverse.map (Places.denoteAt (leanConvBacking V ext) s d))).app
            (Places.denoteAt (leanConvBacking V ext) s d w)) [] =
            (.const c ls, revPre.reverse.map (Places.denoteAt (leanConvBacking V ext) s d) ++
              [Places.denoteAt (leanConvBacking V ext) s d w]) := by
          have : (((Expr.const c ls).appN
              (revPre.reverse.map (Places.denoteAt (leanConvBacking V ext) s d))).app
              (Places.denoteAt (leanConvBacking V ext) s d w)) =
              (Expr.const c ls).appN (revPre.reverse.map (Places.denoteAt (leanConvBacking V ext) s d) ++
                [Places.denoteAt (leanConvBacking V ext) s d w]) := by
            rw [Expr.appN_append]; rfl
          rw [this, spine_const_appN]
        rw [hsp0] at hsp
        simp only [Prod.mk.injEq, Expr.const.injEq] at hsp
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hsp
        exact ⟨fun ha => absurd ha (by simp [hna_d]), fun _ pre' hpre' => by
          rw [hpre_d] at hpre'; cases Option.some.inj hpre'; simp [hlen]⟩

private theorem leanDepthDemand_proj (s : LeanConvStore V ext) (d : Nat)
    {p target : Place Node ExprHead} {tn : Name} {i : Nat} {frames : List (Frame Node ExprHead)}
    (ho : openLayer (leanBacking V ext) s.toCoreLeanStore d p = .op (.proj tn i) [(0, target)]) :
    leanDepthDemand V ext s d p frames =
      if ext then
        match Check.structRec? s.cfg.E tn with
        | some r => if i < r.nF then some (target, .strictF (.proj tn i) [] [], frames) else none
        | none => none
      else none := by
  unfold leanDepthDemand leanDemand; rw [ho]; rfl

private theorem leanDepthDemand_const (s : LeanConvStore V ext) (d : Nat)
    {p : Place Node ExprHead} {c : Name} {ls : List VLevel} {frames : List (Frame Node ExprHead)}
    (ho : openLayer (leanBacking V ext) s.toCoreLeanStore d p = .op (.const c ls) []) :
    leanDepthDemand V ext s d p frames =
      if isArithHead s.cfg c ls then
        match frames with
        | .arg a :: .arg b :: rest => some (a, .strictF (.const c []) [] [b], rest)
        | _ => none
      else
        match recPreArity? s.cfg.recRules c ls with
        | some pre =>
          match popArgFrames (pre + 1) frames with
          | some (args, rest) =>
            match args.reverse with
            | major :: revPre => some (major, .strictF (.const c ls) revPre [], rest)
            | [] => none
          | none => none
        | none => none := by
  unfold leanDepthDemand leanDemand; rw [ho]; rfl

private theorem exprSyntax_mkNode' (h : ExprHead) (fs : List (Nat × Expr)) :
    exprSyntax.mkNode h fs = exprMkNode h fs := rfl

private theorem exprSyntax_nodes' (e : Expr) :
    exprSyntax.nodes e = Extent.count e := rfl

/-- **Depth-safe Lean core `HeadService`:** identical to `leanHeadService` on
`β`, `ζ`, non-`Prop` `projBeta`, 2-arg strict `NatOp`, and `RecFastRule` (`ι`),
with `useDelta = false` (leaving `δ` lazy in `leanConvService`) and
**depth-shifted `bvarZeta`** that never confuses newly entered binder variables
`0 .. (d - baseDepth - 1)` with outer `.ldecl` entries in `s.cfg.Γ`. -/
def leanDepthHeadService :
    HeadService (leanConvBacking V ext) (leanHeadRoleOf ext) where
  appHead := .app
  isCurried := leanIsCurried
  sourceStep s d := leanFastStep (cfgAtDepth s.baseDepth s.cfg d)
  fireHead := leanDepthFireHead V ext
  demand := leanDepthDemand V ext
  fireStrict := leanDepthFireStrict V ext
  role_app := (leanHeadService V ext).role_app
  app_shape := (leanHeadService V ext).app_shape
  lam_shape := (leanHeadService V ext).lam_shape
  letE_shape := (leanHeadService V ext).letE_shape
  sourceStep_beta := by
    intro s d f a h fs bodyIdx body hsp hr hget
    cases h <;> cases ext <;> simp [leanHeadRoleOf] at hr
    all_goals
      subst hr
      cases f <;> simp [exprSyntax, exprSplit] at hsp
      obtain ⟨rfl⟩ := hsp
      simp at hget; subst hget
      rw [exprSyntax_inst0_eq_inst]; rfl
  sourceStep_lam_whnf := by
    intro s d t h fs bodyIdx hsp hr
    cases h <;> cases ext <;> simp [leanHeadRoleOf] at hr
    all_goals
      cases t <;> simp [exprSyntax, exprSplit] at hsp
      rfl
  sourceStep_zeta := by
    intro s d t h fs valIdx bodyIdx val body hsp hr hgv hgb
    cases h <;> cases ext <;> simp [leanHeadRoleOf] at hr
    obtain ⟨rfl, rfl⟩ := hr
    cases t <;> simp [exprSyntax, exprSplit] at hsp
    obtain ⟨rfl⟩ := hsp
    simp at hgv hgb; subst hgv; subst hgb
    rw [exprSyntax_inst0_eq_inst]; rfl
  sourceStep_app_cong := by
    intro s d f f' a hf
    exact leanFastStep_app_cong _ hf
  fireHead_bvar_sound := by
    intro s d i p' hfh
    dsimp only [leanDepthFireHead] at hfh
    split at hfh
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hle, hge⟩ := hcond
      obtain ⟨nd, hnd, rfl⟩ := Option.map_eq_some_iff.mp hfh
      refine ⟨⟨by rw [Place.wf_clos]; exact ⟨hle, fun _ h => nomatch h⟩,
        by rw [Place.wellShaped_clos]; intro _ h; cases h⟩, ?_⟩
      have hsound := s.localValNode_sound (i - (d - s.baseDepth))
      rw [hnd, Option.map_some] at hsound
      rw [denoteAt_clos_eq_substAll]
      simp only [leanConvBacking, List.map_nil, Expr.substAll_nil]
      change leanFastStep (cfgAtDepth s.baseDepth s.cfg d) (.bvar i) =
        some ((V.denoteNode s.store nd).liftN (d - s.baseDepth) 0)
      simp only [leanFastStep, cfgAtDepth, hle, ↓reduceIte]
      rw [localVal?_replicate_cdecl, ite_eq_right (by omega : ¬ i < d - s.baseDepth)]
      cases ext with
      | false => cases hsound
      | true =>
        simp only [↓reduceIte] at hsound ⊢
        cases hlv : Check.localVal? s.cfg.Γ (i - (d - s.baseDepth)) with
        | none => rw [hlv] at hsound; cases hsound
        | some vp =>
          rw [hlv] at hsound
          simp only [Option.map_some, Option.some.injEq] at hsound
          simp [hsound]
    · cases hfh
  fireHead_bvar_none := by
    intro s d i hfh args
    rw [applySpineTerm_eq_appN]
    apply leanFastStep_stuck_extra (cfgAtDepth s.baseDepth s.cfg d)
    · dsimp only [leanDepthFireHead] at hfh
      by_cases hle : s.baseDepth ≤ d
      · by_cases hge : d - s.baseDepth ≤ i
        · have hcond : (decide (s.baseDepth ≤ d) && decide (d - s.baseDepth ≤ i)) = true := by
            simp [hle, hge]
          rw [ite_eq_left hcond, Option.map_eq_none_iff] at hfh
          have hsound := s.localValNode_sound (i - (d - s.baseDepth))
          rw [hfh, Option.map_none] at hsound
          change leanFastStep (cfgAtDepth s.baseDepth s.cfg d) (.bvar i) = none
          simp only [leanFastStep, cfgAtDepth, hle, ↓reduceIte]
          rw [localVal?_replicate_cdecl, ite_eq_right (by omega : ¬ i < d - s.baseDepth)]
          cases ext with
          | false => rfl
          | true =>
            simp only [↓reduceIte] at hsound ⊢
            cases hlv : Check.localVal? s.cfg.Γ (i - (d - s.baseDepth)) with
            | none => rfl
            | some vp => rw [hlv] at hsound; cases hsound
        · change leanFastStep (cfgAtDepth s.baseDepth s.cfg d) (.bvar i) = none
          simp only [leanFastStep, cfgAtDepth, hle, ↓reduceIte]
          rw [localVal?_replicate_cdecl, ite_eq_left (by omega : i < d - s.baseDepth)]
          simp
      · change leanFastStep (cfgAtDepth s.baseDepth s.cfg d) (.bvar i) = none
        simp [leanFastStep, cfgAtDepth, hle, Check.localVal?]
    · intro _ _ h; cases h
    · intro _ _ _ hsp; cases hsp
  fireHead_op_sound := by
    intro s d p h fs p' _ _ _ hfh
    cases hfh
  demand_some := by
    intro s d p h fs frames focus frame rest hp hopen hrole hfh hframes hdem
    have hopen_core : openLayer (leanBacking V ext) s.toCoreLeanStore d p = .op h fs := by
      rw [← openLayer_conv_eq_core]; exact hopen
    have hsp := openLayer_denoteAt (leanConvBacking V ext) s d hp.1 hp.2
    rw [hopen, NodeForm.mapWithBinders] at hsp
    cases h with
    | proj tn i =>
      rcases fs with _ | ⟨⟨k₁, target⟩, _ | _⟩
      · unfold leanDepthDemand leanDemand at hdem; rw [hopen_core] at hdem; exact absurd hdem (by simp)
      · cases k₁ with
        | succ _ => unfold leanDepthDemand leanDemand at hdem; rw [hopen_core] at hdem; exact absurd hdem (by simp)
        | zero =>
          rw [leanDepthDemand_proj V ext s d hopen_core] at hdem
          split at hdem
          · rename_i hext
            cases hr : Check.structRec? s.cfg.E tn with
            | none => rw [hr] at hdem; cases hdem
            | some r =>
              rw [hr] at hdem; dsimp only at hdem
              split at hdem
              · rename_i hi
                have ht_mem : (0, target) ∈ (openLayer (leanConvBacking V ext) s d p).fields := by
                  rw [hopen]; exact List.mem_cons_self
                have htarget : target.Valid exprSyntax d :=
                  ⟨by simpa using openLayer_wf (leanConvBacking V ext) s d hp.1 _ ht_mem,
                   openLayer_wellShaped (leanConvBacking V ext) s d hp.2 _ ht_mem⟩
                have hp_eq : Places.denoteAt (leanConvBacking V ext) s d p =
                    .proj tn i (Places.denoteAt (leanConvBacking V ext) s d target) :=
                  exprSyntax.split_injective hsp.symm
                simp only [Option.some.injEq, Prod.mk.injEq] at hdem
                obtain ⟨rfl, rfl, rfl⟩ := hdem
                refine ⟨htarget, ?_, hframes, ?_, ?_⟩
                · exact ⟨fun _ h => (List.not_mem_nil h).elim,
                    fun _ h => (List.not_mem_nil h).elim, rfl,
                    strictFrameReady_of_depth_proj V ext s d hext hr hi⟩
                · simp [WhnfState.denoteAt, wrapFrames_cons, wrapFrame, rebuildStrictTerm,
                    leanIsCurried, exprSyntax_mkNode', exprMkNode, hp_eq]
                · apply demand_budget_lt_direct
                  simp only [List.map_nil, List.sum_nil, Nat.add_zero, hp_eq,
                    exprSyntax_nodes', Extent.count]
                  omega
              · cases hdem
          · cases hdem
      · unfold leanDepthDemand leanDemand at hdem; rw [hopen_core] at hdem; exact absurd hdem (by simp)
    | const c ls =>
      cases fs with
      | cons _ _ => unfold leanDepthDemand leanDemand at hdem; rw [hopen_core] at hdem; exact absurd hdem (by simp)
      | nil =>
        have hp_eq : Places.denoteAt (leanConvBacking V ext) s d p = .const c ls :=
          exprSyntax.split_injective hsp.symm
        rw [leanDepthDemand_const V ext s d hopen_core] at hdem
        by_cases ha : isArithHead s.cfg c ls = true
        · rw [ite_eq_left ha] at hdem
          have hls : ls = [] := by
            unfold isArithHead at ha; simp only [Bool.and_eq_true, List.isEmpty_iff] at ha; exact ha.1.2
          subst hls
          rcases frames with _ | ⟨f₁, _ | ⟨f₂, rest'⟩⟩
          · cases hdem
          · cases f₁ <;> cases hdem
          · cases f₁ with
            | strictF _ _ _ => cases hdem
            | arg aArg =>
              cases f₂ with
              | strictF _ _ _ => cases hdem
              | arg bArg =>
                have ha_val : aArg.Valid exprSyntax d := hframes (.arg aArg) List.mem_cons_self
                have hb_val : bArg.Valid exprSyntax d :=
                  hframes (.arg bArg) (List.mem_cons_of_mem _ List.mem_cons_self)
                have hrest' : ∀ g ∈ rest',
                    FrameValid (leanConvBacking V ext) .app leanIsCurried
                      (fun st d' => leanFastStep (cfgAtDepth st.baseDepth st.cfg d'))
                      (leanDepthFireStrict V ext) s d g :=
                  fun g hg => hframes g (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg))
                simp only [Option.some.injEq, Prod.mk.injEq] at hdem
                obtain ⟨rfl, rfl, rfl⟩ := hdem
                refine ⟨ha_val, ?_, hrest', ?_, ?_⟩
                · refine ⟨fun _ h => (List.not_mem_nil h).elim, ?_, rfl,
                    strictFrameReady_of_depth_arith V ext s d ha bArg⟩
                  intro q hq; simp only [List.mem_singleton] at hq; subst hq; exact hb_val
                · simp [WhnfState.denoteAt, wrapFrames_cons, wrapFrame, rebuildStrictTerm,
                    leanIsCurried, applySpineTerm_eq_appN, exprSyntax_mkNode', exprMkNode, hp_eq, Expr.appN]
                · simpa using
                    demand_budget_lt_curried (leanConvBacking V ext) s d (p := p) (focus := aArg)
                      (op := .const c []) (done := []) (todo := [bArg]) (args := [aArg, bArg])
                      (rest := rest') (by simp)
        · have hnaf : isArithHead s.cfg c ls = false := Bool.eq_false_iff.mpr ha
          rw [ite_eq_right ha] at hdem
          cases hpre : recPreArity? s.cfg.recRules c ls with
          | none => rw [hpre] at hdem; cases hdem
          | some pre =>
            rw [hpre] at hdem; dsimp only at hdem
            cases hpop : popArgFrames (pre + 1) frames with
            | none => rw [hpop] at hdem; cases hdem
            | some res =>
              rw [hpop] at hdem; rcases res with ⟨argPlaces, rest'⟩; dsimp only at hdem
              obtain ⟨hlen, hfr_eq⟩ := popArgFrames_some hpop
              cases hrev : argPlaces.reverse with
              | nil => have := congrArg List.length hrev; simp [hlen] at this
              | cons major revPre =>
                rw [hrev] at hdem
                have hargs_eq : argPlaces = revPre.reverse ++ [major] := by
                  have := congrArg List.reverse hrev; simpa using this
                have hrevPre_len : revPre.length = pre := by
                  have := congrArg List.length hrev; simp [hlen] at this; exact this.symm
                have hargs_val : ∀ q ∈ argPlaces, q.Valid exprSyntax d := fun q hq =>
                  hframes (.arg q) (by rw [hfr_eq]; exact List.mem_append_left _ (List.mem_map_of_mem hq))
                have hmajor_val : major.Valid exprSyntax d := hargs_val _ (by rw [hargs_eq]; simp)
                have hrevPre_val : ∀ q ∈ revPre, q.Valid exprSyntax d := fun q hq =>
                  hargs_val _ (by rw [hargs_eq]; exact List.mem_append_left _ (List.mem_reverse.mpr hq))
                have hrest' : ∀ g ∈ rest',
                    FrameValid (leanConvBacking V ext) .app leanIsCurried
                      (fun st d' => leanFastStep (cfgAtDepth st.baseDepth st.cfg d'))
                      (leanDepthFireStrict V ext) s d g :=
                  fun g hg => hframes g (by rw [hfr_eq]; exact List.mem_append_right _ hg)
                simp only [Option.some.injEq, Prod.mk.injEq] at hdem
                obtain ⟨rfl, rfl, rfl⟩ := hdem
                refine ⟨hmajor_val, ?_, hrest', ?_, ?_⟩
                · exact ⟨hrevPre_val, fun _ h => (List.not_mem_nil h).elim, rfl,
                    strictFrameReady_of_depth_rec V ext s d hnaf hpre hrevPre_len hrevPre_val⟩
                · rw [hfr_eq]
                  simp only [WhnfState.denoteAt, wrapFrames_append, wrapFrames_map_arg,
                    wrapFrames_cons, wrapFrames_nil, wrapFrame, rebuildStrictTerm, leanIsCurried,
                    ↓reduceIte, List.map_nil, List.append_nil, hp_eq, hargs_eq, List.map_append,
                    List.map_singleton, exprSyntax_mkNode', exprMkNode]
                  rw [applySpineTerm_eq_appN, applySpineTerm_eq_appN, Expr.appN_append,
                    Expr.appN_cons, Expr.appN_nil]
                · rw [hfr_eq]
                  apply demand_budget_lt_curried (leanConvBacking V ext) s d (p := p)
                    (focus := major) (op := .const c ls) (done := revPre) (todo := [])
                    (args := argPlaces) (rest := rest')
                  rw [hargs_eq]
                  simp only [List.map_nil, List.sum_nil, Nat.add_zero, List.map_append,
                    List.map_singleton, List.sum_append, List.sum_singleton]
                  omega
    | _ => unfold leanDepthDemand leanDemand at hdem; rw [hopen_core] at hdem; cases hdem
  demand_none := by
    intro s d p h fs frames hp hopen hrole hfh hframes hdem
    rw [applySpineTerm_eq_appN]
    have hopen_core : openLayer (leanBacking V ext) s.toCoreLeanStore d p = .op h fs := by
      rw [← openLayer_conv_eq_core]; exact hopen
    have hsp := openLayer_denoteAt (leanConvBacking V ext) s d hp.1 hp.2
    rw [hopen, NodeForm.mapWithBinders] at hsp
    have hf := cfgAtDepth_fields V ext s d
    cases h with
    | const c ls =>
      cases fs with
      | cons _ _ =>
        have hv := exprSyntax.split_valid _ _ _ hsp.symm
        simp [exprSyntax, exprValidShape] at hv
      | nil =>
        have hp_eq : Places.denoteAt (leanConvBacking V ext) s d p = .const c ls :=
          exprSyntax.split_injective hsp.symm
        rw [hp_eq]
        rw [leanDepthDemand_const V ext s d hopen_core] at hdem
        by_cases ha : isArithHead s.cfg c ls = true
        · rw [ite_eq_left ha] at hdem
          have ha_d : isArithHead (cfgAtDepth s.baseDepth s.cfg d) c ls = true := by
            rw [isArithHead_cfgAtDepth]; exact ha
          have hdemC : isDemandConst (cfgAtDepth s.baseDepth s.cfg d) c ls = true := by
            simp [isDemandConst, ha_d]
          apply leanFastStep_demandConst_prefix_none _ hdemC
          refine ⟨fun _ => ?_, fun hna => absurd ha_d (by simp [hna])⟩
          rcases frames with _ | ⟨f₁, _ | ⟨f₂, _⟩⟩
          · simp [leadingArgTerms]
          · cases f₁ <;> simp [leadingArgTerms]
          · cases f₁ with
            | strictF _ _ _ => simp [leadingArgTerms]
            | arg _ => cases f₂ with | strictF _ _ _ => simp [leadingArgTerms] | arg _ => cases hdem
        · have hnaf : isArithHead s.cfg c ls = false := Bool.eq_false_iff.mpr ha
          have hnaf_d : isArithHead (cfgAtDepth s.baseDepth s.cfg d) c ls = false := by
            rw [isArithHead_cfgAtDepth]; exact hnaf
          rw [ite_eq_right ha] at hdem
          cases hpre : recPreArity? s.cfg.recRules c ls with
          | some pre =>
            rw [hpre] at hdem; dsimp only at hdem
            have hpre_d : recPreArity? (cfgAtDepth s.baseDepth s.cfg d).recRules c ls = some pre := by
              rw [recPreArity?_cfgAtDepth]; exact hpre
            have hdemC : isDemandConst (cfgAtDepth s.baseDepth s.cfg d) c ls = true := by
              simp [isDemandConst, hpre_d]
            apply leanFastStep_demandConst_prefix_none _ hdemC
            refine ⟨fun ha' => absurd ha' (by simp [hnaf_d]), fun _ pre' hpre' => ?_⟩
            rw [hpre_d] at hpre'; cases Option.some.inj hpre'
            cases hpop : popArgFrames (pre + 1) frames with
            | none =>
              have hlen_core := popArgFrames_none V ext s.toCoreLeanStore d hpop
              have hlt_eq : (leadingArgTerms (leanConvBacking V ext) s d frames).length =
                  (leadingArgTerms (leanBacking V ext) s.toCoreLeanStore d frames).length := by
                clear hlen_core hdem hframes hpop
                induction frames with
                | nil => rfl
                | cons f rest ih =>
                  cases f with
                  | arg _ => simp only [leadingArgTerms, List.length_cons]; exact congrArg Nat.succ ih
                  | strictF _ _ _ => rfl
              omega
            | some res =>
              rw [hpop] at hdem; rcases res with ⟨argPlaces, _⟩; dsimp only at hdem
              obtain ⟨hlen, _⟩ := popArgFrames_some hpop
              cases hrev : argPlaces.reverse with
              | nil => have := congrArg List.length hrev; simp [hlen] at this
              | cons _ _ => rw [hrev] at hdem; cases hdem
          | none =>
            have hpre_d : recPreArity? (cfgAtDepth s.baseDepth s.cfg d).recRules c ls = none := by
              rw [recPreArity?_cfgAtDepth]; exact hpre
            apply leanFastStep_stuck_extra (cfgAtDepth s.baseDepth s.cfg d)
            · simp [leanFastStep, hf.2.2.2.2.1]
            · intro _ _ h'; cases h'
            · intro c' ls' args' hsp'
              simp only [Check.spine, Prod.mk.injEq, Expr.const.injEq] at hsp'
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hsp'
              exact ⟨fun ha' => absurd ha' (by simp [hnaf_d]),
                fun _ pre' hpre' => by rw [hpre_d] at hpre'; cases hpre'⟩
    | proj tn i =>
      have hv := exprSyntax.split_valid _ _ _ hsp.symm
      simp only [exprSyntax, exprValidShape, List.map_map, Function.comp_def] at hv
      rcases fs with _ | ⟨⟨k₁, target⟩, _ | _⟩ <;> simp at hv
      subst hv
      have hp_eq : Places.denoteAt (leanConvBacking V ext) s d p =
          .proj tn i (Places.denoteAt (leanConvBacking V ext) s d target) :=
        exprSyntax.split_injective hsp.symm
      rw [hp_eq]
      rw [leanDepthDemand_proj V ext s d hopen_core] at hdem
      apply leanFastStep_stuck_extra (cfgAtDepth s.baseDepth s.cfg d)
      · rw [leanFastStep, hf.2.1]
        split
        · rename_i hext
          rw [ite_eq_left hext] at hdem
          cases hr : Check.structRec? s.cfg.E tn with
          | none => rfl
          | some r =>
            rw [hr] at hdem; dsimp only at hdem ⊢
            split
            · rename_i hi; rw [ite_eq_left hi] at hdem; cases hdem
            · rfl
        · rfl
      · intro _ _ h'; cases h'
      · intro _ _ _ hsp'; cases hsp'
    | sort u =>
      have hv := exprSyntax.split_valid _ _ _ hsp.symm
      cases fs with
      | cons _ _ => simp [exprSyntax, exprValidShape] at hv
      | nil =>
        have hp_eq : Places.denoteAt (leanConvBacking V ext) s d p = .sort u :=
          exprSyntax.split_injective hsp.symm
        rw [hp_eq]
        apply leanFastStep_stuck_extra _ rfl (fun _ _ h => by cases h)
          (fun _ _ _ hsp' => by simp [Check.spine] at hsp')
    | lit l =>
      have hv := exprSyntax.split_valid _ _ _ hsp.symm
      cases fs with
      | cons _ _ => simp [exprSyntax, exprValidShape] at hv
      | nil =>
        have hp_eq : Places.denoteAt (leanConvBacking V ext) s d p = .lit l :=
          exprSyntax.split_injective hsp.symm
        rw [hp_eq]
        apply leanFastStep_stuck_extra _ rfl (fun _ _ h => by cases h)
          (fun _ _ _ hsp' => by simp [Check.spine] at hsp')
    | forallE =>
      have hv := exprSyntax.split_valid _ _ _ hsp.symm
      simp only [exprSyntax, exprValidShape, List.map_map, Function.comp_def] at hv
      rcases fs with _ | ⟨⟨k₁, A⟩, _ | ⟨⟨k₂, B⟩, _ | _⟩⟩ <;> simp at hv
      obtain ⟨rfl, rfl⟩ := hv
      have hp_eq : Places.denoteAt (leanConvBacking V ext) s d p =
          .forallE (Places.denoteAt (leanConvBacking V ext) s d A)
            (Places.denoteAt (leanConvBacking V ext) s (d + 1) B) :=
        exprSyntax.split_injective hsp.symm
      rw [hp_eq]
      apply leanFastStep_stuck_extra _ rfl (fun _ _ h => by cases h)
        (fun _ _ _ hsp' => by simp [Check.spine] at hsp')
    | letE =>
      have hext : ext = false := by cases ext <;> simp [leanHeadRoleOf] at hrole ⊢
      have hv := exprSyntax.split_valid _ _ _ hsp.symm
      simp only [exprSyntax, exprValidShape, List.map_map, Function.comp_def] at hv
      rcases fs with _ | ⟨⟨k₁, A⟩, _ | ⟨⟨k₂, v⟩, _ | ⟨⟨k₃, b⟩, _ | _⟩⟩⟩ <;> simp at hv
      obtain ⟨rfl, rfl, rfl⟩ := hv
      have hp_eq : Places.denoteAt (leanConvBacking V ext) s d p =
          .letE (Places.denoteAt (leanConvBacking V ext) s d A)
            (Places.denoteAt (leanConvBacking V ext) s d v)
            (Places.denoteAt (leanConvBacking V ext) s (d + 1) b) :=
        exprSyntax.split_injective hsp.symm
      rw [hp_eq]
      apply leanFastStep_stuck_extra _ (by simp [leanFastStep, hext])
        (fun _ _ h => by cases h)
        (fun _ _ _ hsp' => by simp [Check.spine] at hsp')
    | app => simp [leanHeadRoleOf] at hrole
    | lam => simp [leanHeadRoleOf] at hrole

/-! ## 1.3 Lazy height-ordered `δ` and safe `ConvService` (`leanConvService`) -/

/-- O(1) sound syntactic shortcut for `leanConvService`: equal rigid levels or
identical closed-env handles at identical origin. -/
def leanShared [DecidableEq Node] (_s : LeanConvStore V ext) (_d : Nat) :
    Place Node ExprHead → Place Node ExprHead → Bool
  | .rigid l₁, .rigid l₂ => l₁ == l₂
  | .clos n₁ [] o₁, .clos n₂ [] o₂ => decide (n₁ = n₂) && (o₁ == o₂)
  | _, _ => false

/-- Zero-materialization lazy `δ` unfolding step on a core-WHNF `Place`:
peels its `.app` spine via `peelAppSpine`, checks if the head is a lazy-`δ`
constant via `openLayer`, and replaces the head with `.clos nd [] d`. -/
def leanDeltaStep (s : LeanConvStore V ext) (d : Nat) (w : Place Node ExprHead) :
    Option (Place Node ExprHead) :=
  let res := peelAppSpine (leanConvBacking V ext) .app s d w
  match openLayer (leanConvBacking V ext) s d res.1 with
  | .op (.const c ls) [] =>
    (s.lazyDeltaNode c ls).map fun nd => applySpinePlace .app (.clos nd [] d) res.2
  | _ => none

/-- Pure-syntax counterpart of `leanDeltaStep` on `Spec.Expr`. -/
def leanDeltaSourceStep (s : LeanConvStore V ext) (_d : Nat) (t : Expr) : Option Expr :=
  let res := peelAppSpineTerm exprSyntax .app t
  match res.1 with
  | .const c ls =>
    if !isDemandConst s.cfg c ls then
      (Check.deltaJ s.cfg.E s.cfg.U s.cfg.safety c ls).map fun p => p.1.appN res.2
    else none
  | _ => none

/-- Extract the constant name at the head of `w` if it is lazy-`δ` unfoldable. -/
def deltaHeadNamePlace (s : LeanConvStore V ext) (d : Nat) (w : Place Node ExprHead) :
    Option Name :=
  let res := peelAppSpine (leanConvBacking V ext) .app s d w
  match openLayer (leanConvBacking V ext) s d res.1 with
  | .op (.const c ls) [] =>
    if (s.lazyDeltaNode c ls).isSome then some c else none
  | _ => none

/-- Pure-syntax counterpart of `deltaHeadNamePlace` on `Spec.Expr`. -/
def deltaHeadNameTerm (s : LeanConvStore V ext) (t : Expr) : Option Name :=
  let res := peelAppSpineTerm exprSyntax .app t
  match res.1 with
  | .const c ls =>
    if !isDemandConst s.cfg c ls && (Check.deltaJ s.cfg.E s.cfg.U s.cfg.safety c ls).isSome then
      some c
    else none
  | _ => none

/-- Height-ordered unfolding priority on constant-name options. -/
def chooseByHeight (height : Name → Nat) : Option Name → Option Name → UnfoldChoice
  | some c₁, some c₂ =>
    if height c₁ > height c₂ then .left
    else if height c₂ > height c₁ then .right
    else .both
  | some _, none => .left
  | none, some _ => .right
  | none, none => .none

/-- Zero-materialization lazy-`δ` unfolding order for `leanConvService`. -/
def leanUnfoldOrder (s : LeanConvStore V ext) (d : Nat) (w₁ w₂ : Place Node ExprHead) :
    UnfoldChoice :=
  chooseByHeight s.constHeight (deltaHeadNamePlace V ext s d w₁) (deltaHeadNamePlace V ext s d w₂)

/-- Pure-syntax lazy-`δ` unfolding order for `leanConvService`. -/
def leanSourceUnfoldOrder (s : LeanConvStore V ext) (_d : Nat) (t₁ t₂ : Expr) :
    UnfoldChoice :=
  chooseByHeight s.constHeight (deltaHeadNameTerm V ext s t₁) (deltaHeadNameTerm V ext s t₂)

private theorem openLayer_const_iff (s : LeanConvStore V ext) {d : Nat}
    {p : Place Node ExprHead} (hp : p.Valid exprSyntax d) {c : Name} {ls : List VLevel} :
    openLayer (leanConvBacking V ext) s d p = .op (.const c ls) [] ↔
      Places.denoteAt (leanConvBacking V ext) s d p = .const c ls := by
  have hs := openLayer_denoteAt (leanConvBacking V ext) s d hp.1 hp.2
  constructor
  · intro ho
    apply exprSyntax.split_injective
    rw [ho] at hs; exact hs.symm
  · intro hden
    rw [hden] at hs
    cases ho : openLayer (leanConvBacking V ext) s d p with
    | bvar _ => rw [ho] at hs; simp [NodeForm.mapWithBinders, exprSyntax, exprSplit] at hs
    | op hd fs =>
      rw [ho, NodeForm.mapWithBinders] at hs
      simp only [exprSyntax, exprSplit, NodeForm.op.injEq, List.map_eq_nil_iff] at hs
      obtain ⟨rfl, rfl⟩ := hs; rfl

private theorem deltaHeadNamePlace_eq (s : LeanConvStore V ext) (d : Nat)
    {w : Place Node ExprHead} (hw : w.Valid exprSyntax d) :
    deltaHeadNamePlace V ext s d w =
      deltaHeadNameTerm V ext s (Places.denoteAt (leanConvBacking V ext) s d w) := by
  unfold deltaHeadNamePlace deltaHeadNameTerm
  dsimp only
  have hpeel_eq := peelAppSpine_eq_term (leanConvBacking V ext) .app s d hw
  have hpeel_val := peelAppSpine_valid (leanConvBacking V ext) .app s d hw
  have hhd_eq : Places.denoteAt (leanConvBacking V ext) s d
      (peelAppSpine (leanConvBacking V ext) .app s d w).1 =
      (peelAppSpineTerm exprSyntax .app (Places.denoteAt (leanConvBacking V ext) s d w)).1 :=
    congrArg Prod.fst hpeel_eq
  rw [← hhd_eq]
  cases ho : openLayer (leanConvBacking V ext) s d
      (peelAppSpine (leanConvBacking V ext) .app s d w).1 with
  | bvar i =>
    have hs := openLayer_denoteAt (leanConvBacking V ext) s d hpeel_val.1.1 hpeel_val.1.2
    rw [ho, NodeForm.mapWithBinders] at hs
    have hden : Places.denoteAt (leanConvBacking V ext) s d
        (peelAppSpine (leanConvBacking V ext) .app s d w).1 = .bvar i :=
      exprSyntax.split_injective hs.symm
    rw [hden]
  | op hd fs =>
    cases hd with
    | const c ls =>
      cases fs with
      | nil =>
        have hden := (openLayer_const_iff V ext s hpeel_val.1).mp ho
        rw [hden]
        dsimp only
        have hsound := s.lazyDeltaNode_sound c ls
        have his : (s.lazyDeltaNode c ls).isSome =
            (!isDemandConst s.cfg c ls && (Check.deltaJ s.cfg.E s.cfg.U s.cfg.safety c ls).isSome) := by
          have := congrArg Option.isSome hsound
          simp only [Option.isSome_map] at this
          rw [this]
          cases isDemandConst s.cfg c ls <;> simp
        rw [his]
      | cons _ _ =>
        have hs := openLayer_denoteAt (leanConvBacking V ext) s d hpeel_val.1.1 hpeel_val.1.2
        rw [ho, NodeForm.mapWithBinders] at hs
        have hv := exprSyntax.split_valid _ _ _ hs.symm
        simp [exprSyntax, exprValidShape] at hv
    | _ =>
      have hs := openLayer_denoteAt (leanConvBacking V ext) s d hpeel_val.1.1 hpeel_val.1.2
      rw [ho, NodeForm.mapWithBinders] at hs
      cases hden : Places.denoteAt (leanConvBacking V ext) s d
          (peelAppSpine (leanConvBacking V ext) .app s d w).1 with
      | const c ls =>
        rw [hden] at hs; simp [exprSyntax, exprSplit] at hs
      | _ => rfl

/-- **Safe typed Lean `ConvService` over any `Backing exprSyntax B Node`**
(specialized below to `FlatExprTable` and `Expr`):
* `coreSvc := leanDepthHeadService V ext` (depth-safe `bvarZeta` under binder descent);
* lazy height-ordered `δ` (`leanDeltaStep`, `leanUnfoldOrder`);
* `enableLamEta := false` (preserves typed λ domain annotations);
* `structEta := fun _ _ _ _ => none` (never applies untyped projection `η`). -/
def leanConvService [DecidableEq Node] :
    ConvService (leanConvBacking V ext) (leanHeadRoleOf ext) where
  coreSvc := leanDepthHeadService V ext
  shared := leanShared V ext
  deltaStep := leanDeltaStep V ext
  deltaSourceStep := leanDeltaSourceStep V ext
  unfoldOrder := leanUnfoldOrder V ext
  sourceUnfoldOrder := leanSourceUnfoldOrder V ext
  enableLamEta := false
  structEta _ _ _ _ := none
  structEtaSource _ _ _ _ := none
  shared_sound := by
    intro s d p q _ _ h
    cases p with
    | rigid l₁ =>
      cases q with
      | rigid l₂ =>
        simp only [leanShared, beq_iff_eq] at h
        subst h; rfl
      | clos _ _ _ => cases h
      | app _ _ => cases h
    | clos n₁ env₁ o₁ =>
      cases q with
      | rigid _ => simp [leanShared] at h
      | app _ _ => simp [leanShared] at h
      | clos n₂ env₂ o₂ =>
        cases env₁ with
        | cons _ _ => cases h
        | nil =>
          cases env₂ with
          | cons _ _ => cases h
          | nil =>
            simp only [leanShared, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
            obtain ⟨rfl, rfl⟩ := h; rfl
    | app _ _ =>
      cases q <;> cases h
  deltaStep_iff := by
    intro s d p hp _
    unfold leanDeltaStep leanDeltaSourceStep
    dsimp only
    have hpeel_eq := peelAppSpine_eq_term (leanConvBacking V ext) .app s d hp
    have hpeel_val := peelAppSpine_valid (leanConvBacking V ext) .app s d hp
    have hhd_eq : Places.denoteAt (leanConvBacking V ext) s d
        (peelAppSpine (leanConvBacking V ext) .app s d p).1 =
        (peelAppSpineTerm exprSyntax .app (Places.denoteAt (leanConvBacking V ext) s d p)).1 :=
      congrArg Prod.fst hpeel_eq
    have hargs_eq : (peelAppSpine (leanConvBacking V ext) .app s d p).2.map
        (Places.denoteAt (leanConvBacking V ext) s d) =
        (peelAppSpineTerm exprSyntax .app (Places.denoteAt (leanConvBacking V ext) s d p)).2 :=
      congrArg Prod.snd hpeel_eq
    rw [← hhd_eq, ← hargs_eq]
    cases ho : openLayer (leanConvBacking V ext) s d
        (peelAppSpine (leanConvBacking V ext) .app s d p).1 with
    | bvar i =>
      have hs := openLayer_denoteAt (leanConvBacking V ext) s d hpeel_val.1.1 hpeel_val.1.2
      rw [ho, NodeForm.mapWithBinders] at hs
      have hden : Places.denoteAt (leanConvBacking V ext) s d
          (peelAppSpine (leanConvBacking V ext) .app s d p).1 = .bvar i :=
        exprSyntax.split_injective hs.symm
      rw [hden]
    | op hd fs =>
      cases hd with
      | const c ls =>
        cases fs with
        | nil =>
          have hden := (openLayer_const_iff V ext s hpeel_val.1).mp ho
          rw [hden]
          dsimp only
          have hsound := s.lazyDeltaNode_sound c ls
          cases hnd : s.lazyDeltaNode c ls with
          | none =>
            rw [hnd, Option.map_none] at hsound
            cases hdc : isDemandConst s.cfg c ls with
            | true => simp
            | false =>
              simp only [hdc, Bool.not_false, ↓reduceIte] at hsound ⊢
              cases hdj : Check.deltaJ s.cfg.E s.cfg.U s.cfg.safety c ls with
              | none => rfl
              | some v => rw [hdj] at hsound; cases hsound
          | some nd =>
            rw [hnd, Option.map_some] at hsound
            refine ⟨?_, ?_⟩
            · apply applySpinePlace_valid (S := exprSyntax) (appHead := .app) rfl _ hpeel_val.2
              exact ⟨by rw [Place.wf_clos]; exact ⟨Nat.le_refl d, fun _ h => nomatch h⟩,
                by rw [Place.wellShaped_clos]; intro _ h; cases h⟩
            · rw [denoteAt_applySpinePlace, applySpineTerm_eq_appN, denoteAt_clos_eq_substAll]
              simp only [leanConvBacking, List.map_nil, Expr.substAll_nil, Nat.sub_self,
                Expr.liftN_zero]
              cases hdc : isDemandConst s.cfg c ls with
              | true => simp [hdc] at hsound
              | false =>
                simp only [hdc, Bool.not_false, ↓reduceIte] at hsound ⊢
                cases hdj : Check.deltaJ s.cfg.E s.cfg.U s.cfg.safety c ls with
                | none => rw [hdj] at hsound; cases hsound
                | some vp =>
                  rw [hdj] at hsound
                  simp only [Option.map_some, Option.some.injEq] at hsound
                  simp [hsound]
        | cons _ _ =>
          have hs := openLayer_denoteAt (leanConvBacking V ext) s d hpeel_val.1.1 hpeel_val.1.2
          rw [ho, NodeForm.mapWithBinders] at hs
          have hv := exprSyntax.split_valid _ _ _ hs.symm
          simp [exprSyntax, exprValidShape] at hv
      | _ =>
        have hs := openLayer_denoteAt (leanConvBacking V ext) s d hpeel_val.1.1 hpeel_val.1.2
        rw [ho, NodeForm.mapWithBinders] at hs
        cases hden : Places.denoteAt (leanConvBacking V ext) s d
            (peelAppSpine (leanConvBacking V ext) .app s d p).1 with
        | const c ls => rw [hden] at hs; simp [exprSyntax, exprSplit] at hs
        | _ => rfl
  unfoldOrder_eq := by
    intro s d w₁ w₂ hw₁ hw₂ _ _
    simp only [leanUnfoldOrder, leanSourceUnfoldOrder,
      deltaHeadNamePlace_eq V ext s d hw₁, deltaHeadNamePlace_eq V ext s d hw₂]
  structEta_iff := by
    intro _ _ _ _ _ _ _ _; rfl

/-- Specialization of `leanConvService` to `FlatExprTable` (`Node = Nat`). -/
abbrev leanFlatConvService (ext : Bool) :
    ConvService (leanConvBacking flatTableBacking ext) (leanHeadRoleOf ext) :=
  leanConvService flatTableBacking ext

/-- Specialization of `leanConvService` to direct in-memory `Expr`. -/
abbrev leanExprConvService (ext : Bool) :
    ConvService (leanConvBacking exprBacking ext) (leanHeadRoleOf ext) :=
  leanConvService exprBacking ext

/-! ## 1.4 `DefEqSpec` (`LeanConvRel`) and direct `TypedDefEq` / `Check.Lift` soundness -/

/-- Syntactic/equational depth-safe Lean conversion relation: the smallest
equivalence and congruence closure of `leanDepthHeadService` (`β`, `ζ`,
depth-safe `bvarZeta`, non-`Prop` `projBeta`, `ι`, `NatOp`) and lazy `δ`
(`leanDeltaSourceStep`), with NO untyped `λ`-`η` and NO untyped `struct`-`η`. -/
inductive LeanConvRel (s : LeanConvStore V ext) : Nat → Expr → Expr → Prop where
  | refl (d : Nat) (t : Expr) : LeanConvRel s d t t
  | symm {d : Nat} {t₁ t₂ : Expr} : LeanConvRel s d t₁ t₂ → LeanConvRel s d t₂ t₁
  | trans {d : Nat} {t₁ t₂ t₃ : Expr} :
      LeanConvRel s d t₁ t₂ → LeanConvRel s d t₂ t₃ → LeanConvRel s d t₁ t₃
  | coreStep {d : Nat} {t t' : Expr} :
      leanFastStep (cfgAtDepth s.baseDepth s.cfg d) t = some t' →
      LeanConvRel s d t t'
  | deltaStep {d : Nat} {t t' : Expr} :
      leanDeltaSourceStep V ext s d t = some t' →
      LeanConvRel s d t t'
  | congr {d : Nat} {h : ExprHead} {t₁ t₂ : Expr} {fs₁ fs₂ : List (Nat × Expr)} :
      exprSplit t₁ = .op h fs₁ →
      exprSplit t₂ = .op h fs₂ →
      fs₁.length = fs₂.length →
      (∀ (i : Nat) (x y : Nat × Expr), fs₁[i]? = some x → fs₂[i]? = some y → x.1 = y.1) →
      (∀ (i : Nat) (x y : Nat × Expr), fs₁[i]? = some x → fs₂[i]? = some y →
        LeanConvRel s (d + x.1) x.2 y.2) →
      LeanConvRel s d t₁ t₂

/-- `DefEqSpec` instance for `leanConvService`, connecting `defEqPlace` to
`LeanConvRel` via `DefEq.defEqPlace_sound`, `defEqPlace_lift_judgment`, and
`defEqPlace_cast`. -/
def leanConvDefEqSpec [DecidableEq Node] (s : LeanConvStore V ext) :
    DefEqSpec (leanConvService V ext) s where
  Rel := LeanConvRel V ext s
  refl := LeanConvRel.refl
  symm := LeanConvRel.symm
  trans := LeanConvRel.trans
  congr hs₁ hs₂ hlen hall :=
    LeanConvRel.congr hs₁ hs₂ hlen
      (fun i x y hx hy => (hall i x y hx hy).1)
      (fun i x y hx hy => (hall i x y hx hy).2)
  coreStep_sound h := LeanConvRel.coreStep h
  deltaStep_sound h := LeanConvRel.deltaStep h
  lamEta_sound h := by cases h
  structEta_sound h := by cases h

/-- Extending `cfg.Γ` by any list of `.cdecl` binders preserves `CfgAdmitted`. -/
theorem cfgAdmitted_extend_cdecl {pg : ProjGuardPolicy} {cfg : LeanFastCfg ext}
    {eqs : Equation → Prop} (hadm : CfgAdmitted ext pg cfg eqs) (As : List Expr) :
    CfgAdmitted ext pg ({ cfg with Γ := As.map .cdecl ++ cfg.Γ } : LeanFastCfg ext) eqs where
  pg_eq := hadm.pg_eq
  closed := hadm.closed
  ctx_typed := by
    induction As with
    | nil => exact hadm.ctx_typed
    | cons _ rest ih => exact ih
  delta_admitted := hadm.delta_admitted
  struct_ctor_ret := hadm.struct_ctor_ret
  arith_admitted := hadm.arith_admitted
  rec_admitted := hadm.rec_admitted

/-- Depth-safe core WHNF preserves `FastTyped` and produces `TypedDefEq` in
any `.cdecl`-extended context `As.map .cdecl ++ s.cfg.Γ` at depth
`s.baseDepth + As.length`. -/
theorem leanDepthSafe_typed_sound {pg : ProjGuardPolicy} {eqs : Equation → Prop}
    (s : LeanConvStore V ext) (hadm : CfgAdmitted ext pg s.cfg eqs)
    (As : List Expr) {e w A : Expr}
    (ht : FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety (As.map .cdecl ++ s.cfg.Γ) e A)
    (hred : SourceReduces (leanDepthHeadService V ext) s (s.baseDepth + As.length) e w) :
    TypedDefEq ext pg s.cfg.E eqs s.cfg.U s.cfg.safety (As.map .cdecl ++ s.cfg.Γ) e w A ∧
    FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety (As.map .cdecl ++ s.cfg.Γ) w A := by
  have hred' : Relation.ReflTransGen
      (fun x y => leanFastStep ({ s.cfg with Γ := As.map .cdecl ++ s.cfg.Γ } : LeanFastCfg ext) x = some y) e w := by
    induction hred with
    | refl => exact .refl
    | tail _ hstep ih =>
      refine .tail ih ?_
      rw [leanFastStep_cdecl_append s.cfg s.core_no_delta As s.baseDepth]
      exact hstep
  exact leanFastSteps_typed_sound (cfgAdmitted_extend_cdecl (ext := ext) hadm As) ht hred'

private theorem list_snoc_ind_local {α : Type} {P : List α → Prop}
    (hnil : P []) (hsnoc : ∀ xs x, P xs → P (xs ++ [x])) : ∀ xs, P xs := by
  intro xs
  suffices ∀ ys : List α, P ys.reverse by simpa using this xs.reverse
  intro ys
  induction ys with
  | nil => exact hnil
  | cons y ys ih => simpa [List.reverse_cons] using hsnoc ys.reverse y ih

/-- **Typed soundness of a single lazy-`δ` spine unfolding step**
(`leanDeltaSourceStep`), with zero unique-typing assumption: preserves
`FastTyped` and yields `TypedDefEq` in any context `Γ'`. -/
theorem leanDeltaSourceStep_typed_sound {pg : ProjGuardPolicy} {eqs : Equation → Prop}
    (s : LeanConvStore V ext) (hadm : CfgAdmitted ext pg s.cfg eqs)
    (Γ' : List LocalDecl) {d : Nat} {e e' A : Expr}
    (ht : FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety Γ' e A)
    (hδ : leanDeltaSourceStep V ext s d e = some e') :
    TypedDefEq ext pg s.cfg.E eqs s.cfg.U s.cfg.safety Γ' e e' A ∧
    FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety Γ' e' A := by
  unfold leanDeltaSourceStep at hδ
  dsimp only at hδ
  have hreb := peelAppSpineTerm_rebuild exprSyntax .app rfl e
  dsimp only at hreb
  rw [applySpineTerm_eq_appN] at hreb
  cases hhd : (peelAppSpineTerm exprSyntax .app e).1 with
  | const c ls =>
    generalize hargs : (peelAppSpineTerm exprSyntax .app e).2 = args at hreb hδ
    rw [hhd] at hδ hreb
    dsimp only at hδ
    split at hδ
    · obtain ⟨⟨rhs, T⟩, hdj, rfl⟩ := Option.map_eq_some_iff.mp hδ
      rw [← hreb] at ht ⊢
      have hconst_step : ∀ {R : Expr},
          FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety Γ' (.const c ls) R →
          TypedDefEq ext pg s.cfg.E eqs s.cfg.U s.cfg.safety Γ' (.const c ls) rhs R ∧
          FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety Γ' rhs R := by
        intro R htc
        have hδ_eq : TypedDefEq ext pg s.cfg.E eqs s.cfg.U s.cfg.safety Γ' (.const c ls) rhs T :=
          Check.deltaJ_sound hdj
        unfold Check.deltaJ at hdj
        cases hlk : s.cfg.E.lookup c with
        | none => rw [hlk] at hdj; cases hdj
        | some ci =>
          rw [hlk] at hdj; dsimp only at hdj
          cases hdv : ci.deltaValue? with
          | none => rw [hdv] at hdj; cases hdj
          | some val =>
            rw [hdv] at hdj; dsimp only at hdj
            split at hdj
            · rename_i hcond
              cases hdj
              obtain ⟨ci', hlk', _, _, _, _, hconvR⟩ := htc.const_inv
              rw [hlk] at hlk'; cases Option.some.inj hlk'
              have hval_fast := hadm.delta_admitted c ci val ls hlk
                hcond.1 hdv hcond.2.1 hcond.2.2.1 hcond.2.2.2.1 hcond.2.2.2.2
              exact ⟨hconvR.toLift _ _ hδ_eq,
                (hval_fast.weak0 hadm.closed Γ').conv_chain hconvR⟩
            · cases hdj
      clear hhd hargs hreb hδ
      induction args using list_snoc_ind_local generalizing A with
      | hnil => exact hconst_step ht
      | hsnoc xs a ih =>
        simp only [Expr.appN_append, Expr.appN_cons, Expr.appN_nil] at ht ⊢
        obtain ⟨A₁, B₁, hf, ha, hconvR⟩ := ht.app_inv
        obtain ⟨hf_eq, hf'⟩ := ih hf
        exact ⟨hconvR.toLift _ _ (.appDF hf_eq (ha.toTyped hadm.closed)),
          (FastTyped.app hf' ha).conv_chain hconvR⟩
    · cases hδ
  | _ => rw [hhd] at hδ; cases hδ

/-- Computable zero-materialization **head-and-lazy-`δ`** conversion checker
over `leanConvService`: checks `shared`, reduces both sides with `leanDepthHeadService`,
checks `shared` / `eqPlaceAt`, and recurses along height-ordered `leanDeltaStep`
(a strict fragment of `defEqPlace (leanConvService V ext)` that carries
unconditional `Check.Lift` soundness for sort-typed `FastTyped` terms without
unique typing). -/
def leanHeadDefEqPlace [DecidableEq Node] (s : LeanConvStore V ext)
    (whnfFuel : Nat) : Nat → Nat → Place Node ExprHead → Place Node ExprHead → Bool
  | 0, d, p, q => leanShared V ext s d p q
  | fuel' + 1, d, p, q =>
    leanShared V ext s d p q ||
    (match runWhnf (leanDepthHeadService V ext) s d whnfFuel p,
           runWhnf (leanDepthHeadService V ext) s d whnfFuel q with
     | some w₁, some w₂ =>
       leanShared V ext s d w₁ w₂ ||
       eqPlaceAt (leanConvBacking V ext) s d w₁ d w₂ ||
       defEqLazyDelta (leanConvService V ext) s (leanHeadDefEqPlace s whnfFuel fuel') d w₁ w₂
     | _, _ => false) ||
    eqPlaceAt (leanConvBacking V ext) s d p d q

/-- Every acceptance of `leanHeadDefEqPlace` is also an `AlgDefEq` (hence
accepted by `defEqPlace (leanConvService V ext)` at some finite fuel). -/
theorem leanHeadDefEqPlace_to_alg [DecidableEq Node] (s : LeanConvStore V ext)
    (whnfFuel fuel d : Nat) {p q : Place Node ExprHead}
    (hp : p.Valid exprSyntax d) (hq : q.Valid exprSyntax d)
    (h : leanHeadDefEqPlace V ext s whnfFuel fuel d p q = true) :
    AlgDefEq (leanConvService V ext) s d
      (Places.denoteAt (leanConvBacking V ext) s d p)
      (Places.denoteAt (leanConvBacking V ext) s d q) := by
  induction fuel generalizing d p q with
  | zero =>
    simp only [leanHeadDefEqPlace] at h
    rw [(leanConvService V ext).shared_sound s d p q hp hq h]
    exact .refl d _
  | succ fuel' ih =>
    simp only [leanHeadDefEqPlace, Bool.or_eq_true] at h
    rcases h with (hsh | hwhnf) | heq
    · rw [(leanConvService V ext).shared_sound s d p q hp hq hsh]; exact .refl d _
    · cases hr₁ : runWhnf (leanDepthHeadService V ext) s d whnfFuel p with
      | none => simp [hr₁] at hwhnf
      | some w₁ =>
        cases hr₂ : runWhnf (leanDepthHeadService V ext) s d whnfFuel q with
        | none => simp [hr₁, hr₂] at hwhnf
        | some w₂ =>
          simp only [hr₁, hr₂, Bool.or_eq_true] at hwhnf
          obtain ⟨hw₁, hred₁, hnf₁⟩ := whnfPlace_sound (leanDepthHeadService V ext) s d whnfFuel hp hr₁
          obtain ⟨hw₂, hred₂, hnf₂⟩ := whnfPlace_sound (leanDepthHeadService V ext) s d whnfFuel hq hr₂
          rcases hwhnf with (hshw | heqw) | hdelta
          · have heq := (leanConvService V ext).shared_sound s d w₁ w₂ hw₁ hw₂ hshw
            rw [heq] at hred₁ hnf₁
            exact algDefEq_of_whnf_eq (leanConvService V ext) s hred₁ hnf₁ hred₂ hnf₂
          · have heq := (eqPlaceAt_iff (leanConvBacking V ext) s hw₁.1 hw₁.2 hw₂.1 hw₂.2).mp heqw
            rw [heq] at hred₁ hnf₁
            exact algDefEq_of_whnf_eq (leanConvService V ext) s hred₁ hnf₁ hred₂ hnf₂
          · unfold defEqLazyDelta at hdelta
            have hord := (leanConvService V ext).unfoldOrder_eq s d w₁ w₂ hw₁ hw₂ hnf₁ hnf₂
            have hδ₁ := (leanConvService V ext).deltaStep_iff s d w₁ hw₁ hnf₁
            have hδ₂ := (leanConvService V ext).deltaStep_iff s d w₂ hw₂ hnf₂
            cases hu : (leanConvService V ext).unfoldOrder s d w₁ w₂ <;>
              rw [hu] at hdelta hord
            · dsimp only at hdelta
              cases hs₁ : (leanConvService V ext).deltaStep s d w₁ with
              | none => rw [hs₁] at hdelta; cases hdelta
              | some w₁' =>
                rw [hs₁] at hdelta hδ₁
                exact .deltaLeft hred₁ hnf₁ hred₂ hnf₂ hord.symm hδ₁.2 (ih d hδ₁.1 hw₂ hdelta)
            · dsimp only at hdelta
              cases hs₂ : (leanConvService V ext).deltaStep s d w₂ with
              | none => rw [hs₂] at hdelta; cases hdelta
              | some w₂' =>
                rw [hs₂] at hdelta hδ₂
                exact .deltaRight hred₁ hnf₁ hred₂ hnf₂ hord.symm hδ₂.2 (ih d hw₁ hδ₂.1 hdelta)
            · dsimp only at hdelta
              cases hs₁ : (leanConvService V ext).deltaStep s d w₁ with
              | none => rw [hs₁] at hdelta; cases hdelta
              | some w₁' =>
                cases hs₂ : (leanConvService V ext).deltaStep s d w₂ with
                | none => rw [hs₁, hs₂] at hdelta; cases hdelta
                | some w₂' =>
                  rw [hs₁] at hδ₁; rw [hs₂] at hδ₂; rw [hs₁, hs₂] at hdelta
                  exact .deltaBoth hred₁ hnf₁ hred₂ hnf₂ hord.symm hδ₁.2 hδ₂.2
                    (ih d hδ₁.1 hδ₂.1 hdelta)
            · cases hdelta
    · have heq' := (eqPlaceAt_iff (leanConvBacking V ext) s hp.1 hp.2 hq.1 hq.2).mp heq
      rw [heq']; exact .refl d _

/-- **Unconditional `Check.Lift` soundness of `leanHeadDefEqPlace` across
possibly distinct sorts `u, v` and arbitrary `.cdecl` binder depth
`s.baseDepth + As.length` (ZERO unique-typing assumption!):**
combines depth-safe core WHNF (`β`, `ζ`, depth-shifted `bvarZeta`, `projBeta`,
`ι`, `NatOp`), height-ordered lazy `δ`, `shared`, and `eqPlaceAt`. -/
theorem leanHeadDefEqPlace_checkLift_sound [DecidableEq Node]
    {pg : ProjGuardPolicy} {eqs : Equation → Prop}
    (s : LeanConvStore V ext) (hadm : CfgAdmitted ext pg s.cfg eqs)
    (As : List Expr) (whnfFuel fuel : Nat)
    {p q : Place Node ExprHead} {u v : VLevel}
    (hp : p.Valid exprSyntax (s.baseDepth + As.length))
    (hq : q.Valid exprSyntax (s.baseDepth + As.length))
    (htp : FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety (As.map .cdecl ++ s.cfg.Γ)
      (Places.denoteAt (leanConvBacking V ext) s (s.baseDepth + As.length) p) (.sort u))
    (htq : FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety (As.map .cdecl ++ s.cfg.Γ)
      (Places.denoteAt (leanConvBacking V ext) s (s.baseDepth + As.length) q) (.sort v))
    (h : leanHeadDefEqPlace V ext s whnfFuel fuel (s.baseDepth + As.length) p q = true) :
    Check.Lift ext pg s.cfg.E eqs s.cfg.U s.cfg.safety (As.map .cdecl ++ s.cfg.Γ)
      (Places.denoteAt (leanConvBacking V ext) s (s.baseDepth + As.length) p)
      (Places.denoteAt (leanConvBacking V ext) s (s.baseDepth + As.length) q) := by
  set d := s.baseDepth + As.length
  set Γ' := As.map .cdecl ++ s.cfg.Γ
  induction fuel generalizing p q with
  | zero =>
    simp only [leanHeadDefEqPlace] at h
    rw [(leanConvService V ext).shared_sound s d p q hp hq h]
    exact Check.Lift.refl _
  | succ fuel' ih =>
    simp only [leanHeadDefEqPlace, Bool.or_eq_true] at h
    rcases h with (hsh | hwhnf) | heq
    · rw [(leanConvService V ext).shared_sound s d p q hp hq hsh]
      exact Check.Lift.refl _
    · cases hr₁ : runWhnf (leanDepthHeadService V ext) s d whnfFuel p with
      | none => simp [hr₁] at hwhnf
      | some w₁ =>
        cases hr₂ : runWhnf (leanDepthHeadService V ext) s d whnfFuel q with
        | none => simp [hr₁, hr₂] at hwhnf
        | some w₂ =>
          simp only [hr₁, hr₂, Bool.or_eq_true] at hwhnf
          obtain ⟨hw₁, hred₁, hnf₁⟩ := whnfPlace_sound (leanDepthHeadService V ext) s d whnfFuel hp hr₁
          obtain ⟨hw₂, hred₂, hnf₂⟩ := whnfPlace_sound (leanDepthHeadService V ext) s d whnfFuel hq hr₂
          obtain ⟨hdeq₁, hfast₁⟩ := leanDepthSafe_typed_sound V ext s hadm As htp hred₁
          obtain ⟨hdeq₂, hfast₂⟩ := leanDepthSafe_typed_sound V ext s hadm As htq hred₂
          have hL₁ : Check.Lift ext pg s.cfg.E eqs s.cfg.U s.cfg.safety Γ'
              (Places.denoteAt (leanConvBacking V ext) s d p)
              (Places.denoteAt (leanConvBacking V ext) s d w₁) := Check.Lift.of_sort hdeq₁
          have hL₂ : Check.Lift ext pg s.cfg.E eqs s.cfg.U s.cfg.safety Γ'
              (Places.denoteAt (leanConvBacking V ext) s d w₂)
              (Places.denoteAt (leanConvBacking V ext) s d q) := Check.Lift.of_sort (.symm hdeq₂)
          rcases hwhnf with (hshw | heqw) | hdelta
          · have heq := (leanConvService V ext).shared_sound s d w₁ w₂ hw₁ hw₂ hshw
            rw [heq] at hL₁
            exact Check.Lift.trans hL₁ hL₂
          · have heq := (eqPlaceAt_iff (leanConvBacking V ext) s hw₁.1 hw₁.2 hw₂.1 hw₂.2).mp heqw
            rw [heq] at hL₁
            exact Check.Lift.trans hL₁ hL₂
          · unfold defEqLazyDelta at hdelta
            have hδ₁ := (leanConvService V ext).deltaStep_iff s d w₁ hw₁ hnf₁
            have hδ₂ := (leanConvService V ext).deltaStep_iff s d w₂ hw₂ hnf₂
            cases hu : (leanConvService V ext).unfoldOrder s d w₁ w₂ <;>
              rw [hu] at hdelta
            · dsimp only at hdelta
              cases hs₁ : (leanConvService V ext).deltaStep s d w₁ with
              | none => rw [hs₁] at hdelta; cases hdelta
              | some w₁' =>
                rw [hs₁] at hdelta hδ₁
                obtain ⟨hdeqδ₁, hfastδ₁⟩ :=
                  leanDeltaSourceStep_typed_sound V ext s hadm Γ' (d := d) hfast₁ hδ₁.2
                have hmid := ih hδ₁.1 hw₂ hdelta hfastδ₁ hfast₂
                exact Check.Lift.trans hL₁ (Check.Lift.trans (Check.Lift.of_sort hdeqδ₁)
                  (Check.Lift.trans hmid hL₂))
            · dsimp only at hdelta
              cases hs₂ : (leanConvService V ext).deltaStep s d w₂ with
              | none => rw [hs₂] at hdelta; cases hdelta
              | some w₂' =>
                rw [hs₂] at hdelta hδ₂
                obtain ⟨hdeqδ₂, hfastδ₂⟩ :=
                  leanDeltaSourceStep_typed_sound V ext s hadm Γ' (d := d) hfast₂ hδ₂.2
                have hmid := ih hw₁ hδ₂.1 hdelta hfast₁ hfastδ₂
                exact Check.Lift.trans hL₁ (Check.Lift.trans hmid
                  (Check.Lift.trans (Check.Lift.of_sort (.symm hdeqδ₂)) hL₂))
            · dsimp only at hdelta
              cases hs₁ : (leanConvService V ext).deltaStep s d w₁ with
              | none => rw [hs₁] at hdelta; cases hdelta
              | some w₁' =>
                cases hs₂ : (leanConvService V ext).deltaStep s d w₂ with
                | none => rw [hs₁, hs₂] at hdelta; cases hdelta
                | some w₂' =>
                  rw [hs₁] at hδ₁; rw [hs₂] at hδ₂; rw [hs₁, hs₂] at hdelta
                  obtain ⟨hdeqδ₁, hfastδ₁⟩ :=
                    leanDeltaSourceStep_typed_sound V ext s hadm Γ' (d := d) hfast₁ hδ₁.2
                  obtain ⟨hdeqδ₂, hfastδ₂⟩ :=
                    leanDeltaSourceStep_typed_sound V ext s hadm Γ' (d := d) hfast₂ hδ₂.2
                  have hmid := ih hδ₁.1 hδ₂.1 hdelta hfastδ₁ hfastδ₂
                  exact Check.Lift.trans hL₁ (Check.Lift.trans (Check.Lift.of_sort hdeqδ₁)
                    (Check.Lift.trans hmid (Check.Lift.trans (Check.Lift.of_sort (.symm hdeqδ₂)) hL₂)))
            · cases hdelta
    · have heq' := (eqPlaceAt_iff (leanConvBacking V ext) s hp.1 hp.2 hq.1 hq.2).mp heq
      rw [heq']; exact Check.Lift.refl _

/-- Direct directional cast driven by `leanHeadDefEqPlace` (plugging into
`DirectionalCast.place_cast_sound` with zero intermediate `Expr` construction). -/
theorem leanHeadDefEqPlace_cast_sound [DecidableEq Node]
    {pg : ProjGuardPolicy} {eqs : Equation → Prop}
    (s : LeanConvStore V ext) (hadm : CfgAdmitted ext pg s.cfg eqs)
    (As : List Expr) {whnfFuel fuel : Nat} {x : Expr}
    {inferredPlace expectedPlace : Place Node ExprHead} {u v : VLevel}
    (hinf : inferredPlace.Valid exprSyntax (s.baseDepth + As.length))
    (hexp : expectedPlace.Valid exprSyntax (s.baseDepth + As.length))
    (htInf : FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety (As.map .cdecl ++ s.cfg.Γ)
      (Places.denoteAt (leanConvBacking V ext) s (s.baseDepth + As.length) inferredPlace) (.sort u))
    (htExp : FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety (As.map .cdecl ++ s.cfg.Γ)
      (Places.denoteAt (leanConvBacking V ext) s (s.baseDepth + As.length) expectedPlace) (.sort v))
    (child : TypedHasType ext pg s.cfg.E eqs s.cfg.U s.cfg.safety (As.map .cdecl ++ s.cfg.Γ)
      x (Places.denoteAt (leanConvBacking V ext) s (s.baseDepth + As.length) inferredPlace))
    (hchk : leanHeadDefEqPlace V ext s whnfFuel fuel (s.baseDepth + As.length)
      inferredPlace expectedPlace = true) :
    TypedHasType ext pg s.cfg.E eqs s.cfg.U s.cfg.safety (As.map .cdecl ++ s.cfg.Γ)
      x (Places.denoteAt (leanConvBacking V ext) s (s.baseDepth + As.length) expectedPlace) :=
  leanHeadDefEqPlace_checkLift_sound V ext s hadm As whnfFuel fuel hinf hexp htInf htExp hchk
    x x child

/-- Direct bridge into `SpineCongruence.PlaceComparedLeftSpine`: advance a
left-aligned constant spine by casting an argument's inferred type into the
left-opened Π-domain via lazy-`δ` + core-WHNF `leanHeadDefEqPlace`. -/
theorem placeLeftSpine_enter_leanHeadConv [DecidableEq Node]
    {pg : ProjGuardPolicy} {eqs : Equation → Prop}
    (s : LeanConvStore V ext) (hadm : CfgAdmitted ext pg s.cfg eqs)
    (As : List Expr) {whnfFuel fuel : Nat}
    {piPlace domPlace codPlace inferredPlace xPlace yPlace resPlace : Place Node ExprHead}
    {xsPlaces ysPlaces : List (Place Node ExprHead)} {u v : VLevel}
    (hpiValid : piPlace.Valid exprSyntax (s.baseDepth + As.length))
    (hopen : openLayer (leanConvBacking V ext) s (s.baseDepth + As.length) piPlace =
      .op .forallE [(0, domPlace), (1, codPlace)])
    (hinfValid : inferredPlace.Valid exprSyntax (s.baseDepth + As.length))
    (hxValid : xPlace.Valid exprSyntax (s.baseDepth + As.length))
    (htInf : FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety (As.map .cdecl ++ s.cfg.Γ)
      (Places.denoteAt (leanConvBacking V ext) s (s.baseDepth + As.length) inferredPlace) (.sort u))
    (htDom : FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety (As.map .cdecl ++ s.cfg.Γ)
      (Places.denoteAt (leanConvBacking V ext) s (s.baseDepth + As.length) domPlace) (.sort v))
    (hconv : leanHeadDefEqPlace V ext s whnfFuel fuel (s.baseDepth + As.length)
      inferredPlace domPlace = true)
    (hxy : TypedDefEq ext pg s.cfg.E eqs s.cfg.U s.cfg.safety (As.map .cdecl ++ s.cfg.Γ)
      (Places.denoteAt (leanConvBacking V ext) s (s.baseDepth + As.length) xPlace)
      (Places.denoteAt (leanConvBacking V ext) s (s.baseDepth + As.length) yPlace)
      (Places.denoteAt (leanConvBacking V ext) s (s.baseDepth + As.length) inferredPlace))
    (htail : PlaceComparedLeftSpine (leanConvBacking V ext) s ext pg s.cfg.E eqs
      s.cfg.U s.cfg.safety (As.map .cdecl ++ s.cfg.Γ) (s.baseDepth + As.length)
      (substBinder0 xPlace codPlace) xsPlaces ysPlaces resPlace) :
    PlaceComparedLeftSpine (leanConvBacking V ext) s ext pg s.cfg.E eqs
      s.cfg.U s.cfg.safety (As.map .cdecl ++ s.cfg.Γ) (s.baseDepth + As.length)
      piPlace (xPlace :: xsPlaces) (yPlace :: ysPlaces) resPlace := by
  have hdomValid : domPlace.Valid exprSyntax (s.baseDepth + As.length) :=
    ⟨by simpa using openLayer_wf (leanConvBacking V ext) s (s.baseDepth + As.length)
          hpiValid.1 (0, domPlace) (by rw [hopen, NodeForm.fields]; simp),
      openLayer_wellShaped (leanConvBacking V ext) s (s.baseDepth + As.length)
        hpiValid.2 (0, domPlace) (by rw [hopen, NodeForm.fields]; simp)⟩
  exact .enter hpiValid hopen hxValid
    (leanHeadDefEqPlace_checkLift_sound V ext s hadm As whnfFuel fuel
      hinfValid hdomValid htInf htDom hconv) hxy htail

end DepthSafeService

/-! ## 1.5 Bridges to `HeadMachine`, `ObservedHead`, and `ApplicationImages` -/

/-! ### 1.5.1 Bridge to `HeadMachine` (pure `β` + `ζ` region) -/

/-- Pure `β`+`ζ` Lean configuration matching the single-step reducer of `HeadMachine`. -/
def betaZetaCfg : LeanFastCfg true where
  pg := .strictNeverZero
  E := Env.empty
  U := 0
  safety := .safe
  Γ := []
  useDelta := false
  arithL := []
  recRules := []

/-- Lift any `Backing exprSyntax B Node` into a pure `β`+`ζ` `LeanStore`. -/
def mkBetaZetaStore {B Node : Type} (V : Backing exprSyntax B Node) (b : B) :
    LeanStore V true where
  cfg := betaZetaCfg
  store := b
  localValNode _ := none
  deltaNode _ _ := none
  recRhsNode _ := none
  localValNode_sound _ := rfl
  deltaNode_sound _ _ := rfl
  recRhsNode_sound _ _ h := by cases h

/-- When both `arithL` and `recRules` are empty, `leanFastStep` on an application
reduces solely by `β` or function-head congruence. -/
private theorem leanFastStep_app_of_empty_rules {ext : Bool} (cfg : LeanFastCfg ext)
    (ha : cfg.arithL = []) (hr : cfg.recRules = []) (f a : Expr) :
    leanFastStep cfg (.app f a) =
      match f with
      | .lam _ b => some (b.inst a)
      | _ => (leanFastStep cfg f).map fun f' => .app f' a := by
  have hna : ∀ c ls, isArithHead cfg c ls = false := fun c ls => by
    simp [isArithHead, findArithOp, ha]
  have hnr : ∀ c ls, recPreArity? cfg.recRules c ls = none := fun c ls => by
    simp [recPreArity?, hr]
  by_cases hlam : ∃ A b, f = .lam A b
  · rcases hlam with ⟨A, b, rfl⟩; rfl
  · have hnl : ∀ A b, f ≠ Expr.lam A b := fun A b h => hlam ⟨A, b, h⟩
    rw [leanFastStep_app_ne_lam cfg hnl]
    cases f with
    | lam A b => exact absurd rfl (hnl A b)
    | app g x =>
      cases g with
      | const c ls =>
        cases ls with
        | nil =>
          dsimp only
          rw [ite_eq_right (by simp [hna])]
          cases leanFastStep cfg (.app (.const c []) x) with
          | some f' => rfl
          | none => simp [hnr]
        | cons _ _ =>
          dsimp only
          cases leanFastStep cfg (.app (.const c _) x) with
          | some f' => rfl
          | none =>
            dsimp only
            cases Check.spine (.app (.app (.const c _) x) a) [] with
            | mk hd _ => cases hd <;> simp [hna, hnr]
      | _ =>
        dsimp only
        cases leanFastStep cfg (.app _ x) with
        | some f' => rfl
        | none =>
          dsimp only
          cases Check.spine (.app (.app _ x) a) [] with
          | mk hd _ => cases hd <;> simp [hna, hnr]
    | _ =>
      dsimp only
      cases leanFastStep cfg _ with
      | some f' => rfl
      | none =>
        dsimp only
        cases Check.spine (.app _ a) [] with
        | mk hd _ => cases hd <;> simp [hna, hnr]

/-- `leanFastStep betaZetaCfg` is pointwise identical to the single-step head reducer of `HeadMachine`. -/
theorem leanFastStep_betaZeta_eq_headStep (e : Expr) :
    leanFastStep betaZetaCfg e = HeadMachine.contract e := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ | lam _ _ | forallE _ _ | letE _ _ _ => rfl
  | proj tn i s _ =>
    simp [leanFastStep, betaZetaCfg, Check.structRec?, Env.empty, HeadMachine.contract]
  | app f a ihf _ =>
    rw [leanFastStep_app_of_empty_rules betaZetaCfg rfl rfl f a]
    cases f <;> simp only [HeadMachine.contract, ihf]

/-- **Exact bridge `Places.Whnf` ↔ `HeadMachine`:** over ANY `Backing exprSyntax B Node`
(including `FlatExprTable`!), zero-materialization `runWhnf (leanHeadService V true)`
terminates with denotation `y` if and only if `HeadMachine`'s delayed machine
`Delayed.run HeadMachine.inspect` terminates with readback `y`. -/
theorem places_whnf_iff_headMachine_run {B Node : Type} (V : Backing exprSyntax B Node)
    (b : B) (d : Nat) {p : Place Node ExprHead} {y : Expr} (hp : p.Valid exprSyntax d) :
    (∃ n w, runWhnf (leanHeadService V true) (mkBetaZetaStore V b) d n p = some w ∧
      Places.denoteAt (leanBacking V true) (mkBetaZetaStore V b) d w = y) ↔
    (∃ m t, Mettapedia.Machines.Delayed.run HeadMachine.inspect m
        (Mettapedia.Machines.Delayed.load
          (Places.denoteAt (leanBacking V true) (mkBetaZetaStore V b) d p)) = some t ∧
      HeadMachine.language.readback t = y) := by
  rw [leanHeadWhnf_iff V true (mkBetaZetaStore V b) d hp, HeadMachine.run_exact]
  have hstep : (fun t u => leanFastStep betaZetaCfg t = some u) =
      (fun t u => HeadMachine.contract t = some u) := by
    funext t u; rw [leanFastStep_betaZeta_eq_headStep]
  change (Relation.ReflTransGen (fun t u => leanFastStep betaZetaCfg t = some u) _ y ∧
      leanFastStep betaZetaCfg y = none) ↔ _
  rw [hstep, leanFastStep_betaZeta_eq_headStep]

/-! ### 1.5.2 Bridge to `ObservedHead` (`Revision.Head`) -/

private theorem levelsEqvB_refl : ∀ ls : List VLevel, Check.levelsEqvB ls ls = true
  | [] => rfl
  | l :: ls => by
    simp only [Check.levelsEqvB, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨(List.forall₂_cons.mp (forall₂_equiv_refl [l])).1, levelsEqvB_refl ls⟩

private theorem symbol_body_of_deltaJ (t : Revision.Theory) (U : Nat) (s : DefinitionSafety)
    {c : Name} {ls : List VLevel} {b T : Expr}
    (h : Check.deltaJ t.visible U s c ls = some (b, T)) :
    Revision.Head.symbol t U s (c, ls) = .body b := by
  unfold Revision.Head.symbol
  unfold Check.deltaJ at h
  cases hlk : t.visible.lookup c with
  | none => rw [hlk] at h; cases h
  | some ci =>
    rw [hlk] at h; dsimp only at h
    cases hdv : ci.deltaValue? with
    | none => rw [hdv] at h; cases h
    | some val =>
      rw [hdv] at h; dsimp only at h
      split at h
      · rename_i hc
        cases h
        have hcj : Check.constJ t.visible U s c ls ls = some (ci.type.instL ls) := by
          unfold Check.constJ
          rw [hlk]; dsimp only
          have hc' : constAllowed s ci ∧ ci.type.LevelWF ci.uvars ∧ (∀ l ∈ ls, l.WF U) ∧
              (∀ l ∈ ls, l.WF U) ∧ ls.length = ci.uvars ∧ Check.levelsEqvB ls ls = true :=
            ⟨hc.1, hc.2.1, hc.2.2.2.1, hc.2.2.2.1, hc.2.2.2.2, levelsEqvB_refl ls⟩
          rw [ite_eq_left hc']
        rw [hcj]; dsimp only
        have hdj : Check.deltaJ t.visible U s c ls = some (val.instL ls, ci.type.instL ls) := by
          unfold Check.deltaJ; rw [hlk]; dsimp only; rw [hdv]; dsimp only; rw [ite_eq_left hc]
        rw [hdj]
      · cases h

private theorem deltaJ_of_symbol_body (t : Revision.Theory) (U : Nat) (s : DefinitionSafety)
    {c : Name} {ls : List VLevel} {b : Expr}
    (h : Revision.Head.symbol t U s (c, ls) = .body b) :
    ∃ T, Check.deltaJ t.visible U s c ls = some (b, T) := by
  unfold Revision.Head.symbol at h
  cases hcj : Check.constJ t.visible U s c ls ls with
  | none => rw [hcj] at h; cases h
  | some _ =>
    rw [hcj] at h; dsimp only at h
    cases hdj : Check.deltaJ t.visible U s c ls with
    | none => rw [hdj] at h; cases h
    | some p =>
      rw [hdj] at h; cases h
      exact ⟨p.2, rfl⟩

/-- Lean fast-path configuration matching `Revision.Head` (`β`, `ζ`, and
permitted `δ` over `t.visible`, with empty `Γ`, `arithL`, `recRules`). -/
def observedHeadCfg (t : Revision.Theory) (U : Nat) (s : DefinitionSafety) : LeanFastCfg true where
  pg := .strictNeverZero
  E := t.visible
  U := U
  safety := s
  Γ := []
  useDelta := true
  arithL := []
  recRules := []

private theorem observedHead_head_app (e a : Expr) (xs : List Expr) :
    Revision.Head.service.head (.app e a) xs = Revision.Head.service.head e (a :: xs) := by
  rw [Mettapedia.Machines.Delayed.Service.head]
  rfl

private theorem observedHead_head_none {e : Expr} {i : Nat} {b : Expr}
    (h : HeadMachine.inspect e = .var i ∨ HeadMachine.inspect e = .lam b ∨
      (HeadMachine.inspect e = .other ∧ Revision.Head.key e = none)) :
    Revision.Head.service.head e [] = none := by
  rw [Mettapedia.Machines.Delayed.Service.head]
  have hview : HeadMachine.language.view e = HeadMachine.inspect e := rfl
  rcases h with h | h | ⟨h1, h2⟩
  · rw [hview, h]
  · rw [hview, h]
  · rw [hview, h1]; simp [Revision.Head.service, h2]

/-- Exact 1-step correspondence between `leanFastStep (observedHeadCfg t U s)`
and `Revision.Head.service.sourceStep (Revision.Head.symbol t U s)` on
projection-free expressions (`e.noProj = true`):
* Every `some e'` transition of `leanFastStep` equals `some (some e')` in
  `Revision.Head.service.sourceStep`, and vice versa.
* On a `leanFastStep`-WHNF `e`, `Revision.Head` either halts (`none`, when the
  head is sealed or non-constant) or refuses operationally (`some none`, when
  the head is an `.absent` constant). -/
theorem leanFastStep_observedHead_step (t : Revision.Theory) (U : Nat) (s : DefinitionSafety) :
    ∀ e : Expr, e.noProj = true →
      (∀ e', leanFastStep (observedHeadCfg t U s) e = some e' ↔
        Revision.Head.service.sourceStep (Revision.Head.symbol t U s) (some e) = some (some e')) ∧
      (Revision.Head.service.sourceStep (Revision.Head.symbol t U s) (some e) = none →
        leanFastStep (observedHeadCfg t U s) e = none) := by
  intro e hnp
  induction e with
  | bvar i =>
    refine ⟨fun e' => ?_, fun _ => rfl⟩
    rw [Mettapedia.Machines.Delayed.Service.sourceStep, HeadMachine.next_eq]
    have hct : HeadMachine.contract (.bvar i) = none := rfl
    have hh : Revision.Head.service.head (.bvar i) [] = none :=
      observedHead_head_none (i := i) (b := .bvar 0) (.inl rfl)
    rw [hct, hh]; simp [leanFastStep, observedHeadCfg, Check.localVal?]
  | sort u =>
    refine ⟨fun e' => ?_, fun _ => rfl⟩
    rw [Mettapedia.Machines.Delayed.Service.sourceStep, HeadMachine.next_eq]
    have hct : HeadMachine.contract (.sort u) = none := rfl
    have hh : Revision.Head.service.head (.sort u) [] = none :=
      observedHead_head_none (i := 0) (b := .bvar 0) (.inr (.inr ⟨rfl, rfl⟩))
    rw [hct, hh]; simp [leanFastStep]
  | lam A b =>
    refine ⟨fun e' => ?_, fun _ => rfl⟩
    rw [Mettapedia.Machines.Delayed.Service.sourceStep, HeadMachine.next_eq]
    have hct : HeadMachine.contract (.lam A b) = none := rfl
    have hh : Revision.Head.service.head (.lam A b) [] = none :=
      observedHead_head_none (i := 0) (b := b) (.inr (.inl rfl))
    rw [hct, hh]; simp [leanFastStep]
  | forallE A B _ _ =>
    refine ⟨fun e' => ?_, fun _ => rfl⟩
    rw [Mettapedia.Machines.Delayed.Service.sourceStep, HeadMachine.next_eq]
    have hct : HeadMachine.contract (.forallE A B) = none := rfl
    have hh : Revision.Head.service.head (.forallE A B) [] = none :=
      observedHead_head_none (i := 0) (b := .bvar 0) (.inr (.inr ⟨rfl, rfl⟩))
    rw [hct, hh]; simp [leanFastStep]
  | lit l =>
    refine ⟨fun e' => ?_, fun _ => rfl⟩
    rw [Mettapedia.Machines.Delayed.Service.sourceStep, HeadMachine.next_eq]
    have hct : HeadMachine.contract (.lit l) = none := rfl
    have hh : Revision.Head.service.head (.lit l) [] = none :=
      observedHead_head_none (i := 0) (b := .bvar 0) (.inr (.inr ⟨rfl, rfl⟩))
    rw [hct, hh]; simp [leanFastStep]
  | letE _ v b _ _ _ =>
    refine ⟨fun e' => ?_, fun h => by
      rw [Mettapedia.Machines.Delayed.Service.sourceStep, HeadMachine.next_eq] at h
      simp [HeadMachine.contract] at h⟩
    rw [Mettapedia.Machines.Delayed.Service.sourceStep, HeadMachine.next_eq]
    simp [leanFastStep, HeadMachine.contract]
  | proj _ _ _ _ => simp [Expr.noProj] at hnp
  | const c ls =>
    have hnd : isDemandConst (observedHeadCfg t U s) c ls = false := by
      simp [isDemandConst, isArithHead, findArithOp, recPreArity?, observedHeadCfg]
    have hsrc : Revision.Head.service.sourceStep (Revision.Head.symbol t U s) (some (.const c ls)) =
        match Revision.Head.symbol t U s (c, ls) with
        | .absent => some none
        | .sealed => none
        | .body b => some (some b) := by
      rw [Mettapedia.Machines.Delayed.Service.sourceStep, HeadMachine.next_eq]
      have hct : HeadMachine.contract (.const c ls) = none := rfl
      have hhd : Revision.Head.service.head (.const c ls) [] = some ((c, ls), []) := by
        rw [Mettapedia.Machines.Delayed.Service.head]; rfl
      rw [hct, hhd]
      cases hsym : Revision.Head.symbol t U s (c, ls) <;> simp [hsym, HeadMachine.spine_eq]
    have hstep_c : leanFastStep (observedHeadCfg t U s) (.const c ls) =
        (Check.deltaJ t.visible U s c ls).map Prod.fst := by
      rw [leanFastStep, hnd]; rfl
    refine ⟨fun e' => ?_, fun hnone => ?_⟩
    · rw [hsrc, hstep_c]
      constructor
      · intro h
        obtain ⟨⟨b, T⟩, hdj, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [symbol_body_of_deltaJ t U s hdj]
      · intro h
        cases hsym : Revision.Head.symbol t U s (c, ls) with
        | absent => rw [hsym] at h; cases h
        | sealed => rw [hsym] at h; cases h
        | body b =>
          rw [hsym] at h; cases h
          obtain ⟨T, hdj⟩ := deltaJ_of_symbol_body t U s hsym
          simp [hdj]
    · rw [hsrc] at hnone
      rw [hstep_c]
      cases hdj : Check.deltaJ t.visible U s c ls with
      | none => rfl
      | some p => rw [symbol_body_of_deltaJ t U s hdj] at hnone; cases hnone
  | app f a ihf _ =>
    simp only [Expr.noProj, Bool.and_eq_true] at hnp
    obtain ⟨ihf_iff, _⟩ := ihf hnp.1
    have hnot_app_other : ∀ e' : Expr,
        leanFastStep (observedHeadCfg t U s) (.app f a) = some e' ↔
        match f with
        | .lam _ b => e' = b.inst a
        | _ => ∃ f', leanFastStep (observedHeadCfg t U s) f = some f' ∧ e' = .app f' a := by
      intro e'
      rw [leanFastStep_app_of_empty_rules (observedHeadCfg t U s) rfl rfl f a]
      cases f <;> simp [eq_comm]
    have hsrc_app_not_lam : (¬ ∃ A b, f = .lam A b) → ∀ e',
        Revision.Head.service.sourceStep (Revision.Head.symbol t U s) (some (.app f a)) = some (some e') ↔
        ∃ f', Revision.Head.service.sourceStep (Revision.Head.symbol t U s) (some f) =
          some (some f') ∧ e' = .app f' a := by
      intro hlam e'
      rw [Mettapedia.Machines.Delayed.Service.sourceStep, HeadMachine.next_eq]
      have hsrc_f : ∀ f',
          Revision.Head.service.sourceStep (Revision.Head.symbol t U s) (some f) = some (some f') ↔
          match HeadMachine.contract f with
          | some g => f' = g
          | none =>
            match Revision.Head.service.head f [] with
            | none => False
            | some (k, spine) =>
              match Revision.Head.symbol t U s k with
              | .body b => f' = b.appN spine
              | _ => False := by
        intro f'
        rw [Mettapedia.Machines.Delayed.Service.sourceStep, HeadMachine.next_eq]
        cases HeadMachine.contract f with
        | some g => simp [eq_comm]
        | none =>
          cases Revision.Head.service.head f [] with
          | none => simp
          | some kp =>
            rcases kp with ⟨k, spine⟩
            cases hsym : Revision.Head.symbol t U s k <;>
              simp [hsym, HeadMachine.spine_eq, eq_comm]
      have hct_app : HeadMachine.contract (.app f a) = (HeadMachine.contract f).map (·.app a) := by
        cases f with
        | lam A b => exact absurd ⟨A, b, rfl⟩ hlam
        | _ => rfl
      rw [hct_app]
      cases hcf : HeadMachine.contract f with
      | some f' =>
        simp only [Option.map_some, Option.some.injEq]
        constructor
        · intro h; exact ⟨f', (hsrc_f f').mpr (by rw [hcf]), h.symm⟩
        · rintro ⟨f'', hf'', rfl⟩
          have := (hsrc_f f'').mp hf''; rw [hcf] at this; subst this; rfl
      | none =>
        simp only [Option.map_none]
        rw [observedHead_head_app]
        have hhd_shift : ∀ (e₀ : Expr) (xs : List Expr),
            Revision.Head.service.head e₀ (xs ++ [a]) =
              (Revision.Head.service.head e₀ xs).map fun p => (p.1, p.2 ++ [a]) := by
          intro e₀
          induction e₀ with
          | app u v ihu _ =>
            intro xs
            rw [observedHead_head_app, observedHead_head_app,
              show v :: (xs ++ [a]) = (v :: xs) ++ [a] from rfl, ihu]
          | const _ _ =>
            intro xs
            rw [Mettapedia.Machines.Delayed.Service.head, Mettapedia.Machines.Delayed.Service.head]
            rfl
          | bvar _ | sort _ | forallE _ _ | lam _ _ | letE _ _ _ | lit _ | proj _ _ _ =>
            intro xs
            rw [Mettapedia.Machines.Delayed.Service.head, Mettapedia.Machines.Delayed.Service.head]
            rfl
        have hsh := hhd_shift f []
        simp only [List.nil_append] at hsh
        rw [hsh]
        cases hh : Revision.Head.service.head f [] with
        | none =>
          simp only [Option.map_none, reduceCtorEq, false_iff, not_exists, not_and]
          intro f' hf'
          have := (hsrc_f f').mp hf'; simp only [hcf, hh] at this
        | some kp =>
          rcases kp with ⟨k, spine⟩
          simp only [Option.map_some]
          cases hsym : Revision.Head.symbol t U s k with
          | absent =>
            simp only [Option.some.injEq, reduceCtorEq, false_iff, not_exists, not_and]
            intro f' hf'
            have := (hsrc_f f').mp hf'; simp only [hcf, hh, hsym] at this
          | sealed =>
            simp only [reduceCtorEq, false_iff, not_exists, not_and]
            intro f' hf'
            have := (hsrc_f f').mp hf'; simp only [hcf, hh, hsym] at this
          | body b =>
            simp only [Option.some.injEq, HeadMachine.spine_eq, Expr.appN_append,
              Expr.appN_cons, Expr.appN_nil]
            constructor
            · intro h
              exact ⟨b.appN spine, (hsrc_f _).mpr (by simp only [hcf, hh, hsym]), h.symm⟩
            · rintro ⟨f', hf', rfl⟩
              have := (hsrc_f f').mp hf'; simp only [hcf, hh, hsym] at this; subst this; rfl
    have hsrc_app : ∀ e',
        Revision.Head.service.sourceStep (Revision.Head.symbol t U s) (some (.app f a)) = some (some e') ↔
        match f with
        | .lam _ b => e' = b.inst a
        | _ => ∃ f', Revision.Head.service.sourceStep (Revision.Head.symbol t U s) (some f) =
            some (some f') ∧ e' = .app f' a := by
      intro e'
      cases f with
      | lam _ b =>
        rw [Mettapedia.Machines.Delayed.Service.sourceStep, HeadMachine.next_eq]
        simp [HeadMachine.contract, eq_comm]
      | bvar _ | sort _ | const _ _ | app _ _ | forallE _ _ | letE _ _ _ | lit _ | proj _ _ _ =>
        exact hsrc_app_not_lam (by rintro ⟨_, _, h⟩; cases h) e'
    refine ⟨fun e' => ?_, fun hnone => ?_⟩
    · rw [hnot_app_other e', hsrc_app e']
      cases f <;> simp [ihf_iff]
    · cases hstep : leanFastStep (observedHeadCfg t U s) (.app f a) with
      | none => rfl
      | some e' =>
        have hstep' := (hnot_app_other e').mp hstep
        have hsrc' : Revision.Head.service.sourceStep (Revision.Head.symbol t U s) (some (.app f a)) =
            some (some e') := (hsrc_app e').mpr (by cases f <;> simp_all)
        rw [hsrc'] at hnone; cases hnone

/-- **Forward bridge `ObservedHead` → `Places.Whnf`:** if every constant value
in `t.visible` is projection-free and `Revision.Head.answer` returns `.ok y` on
a projection-free `Place` denotation, then zero-materialization `runWhnf` over
any `Backing exprSyntax B Node` (including `FlatExprTable`) terminates with a
`Place` denoting the exact same `y`. -/
theorem places_whnf_of_observedHead_ok {B Node : Type} (V : Backing exprSyntax B Node)
    {t : Revision.Theory} {U : Nat} {s : DefinitionSafety}
    (st : LeanStore V true) (hcfg : st.cfg = observedHeadCfg t U s)
    (hEnvNoProj : ∀ c ci val, t.visible.lookup c = some ci → ci.deltaValue? = some val →
      val.noProj = true)
    (d budget : Nat) {p : Place Node ExprHead} {y : Expr}
    (hp : p.Valid exprSyntax d)
    (hnp : (Places.denoteAt (leanBacking V true) st d p).noProj = true)
    (hok : Revision.Head.answer t U s budget
      (Revision.Head.begin (Places.denoteAt (leanBacking V true) st d p)) = .ok y) :
    ∃ n w, runWhnf (leanHeadService V true) st d n p = some w ∧
      Places.denoteAt (leanBacking V true) st d w = y := by
  have hex : ∃ b', Revision.Head.answer t U s b'
      (Revision.Head.begin (Places.denoteAt (leanBacking V true) st d p)) =
        Revision.Head.finalResult (some y) := ⟨budget, hok⟩
  obtain ⟨⟨steps, hrun⟩, hterm⟩ := (Revision.Head.exact_result t U s _ (some y)).mp hex
  have hnoProj_step : ∀ {e e' : Expr}, e.noProj = true →
      Revision.Head.service.sourceStep (Revision.Head.symbol t U s) (some e) = some (some e') →
      e'.noProj = true := by
    intro e e' he hst
    have hfs := ((leanFastStep_observedHead_step t U s e he).1 e').mpr hst
    -- `leanFastStep` on `observedHeadCfg` preserves `noProj`:
    clear hst
    induction e generalizing e' with
    | bvar _ | sort _ | lam _ _ | forallE _ _ | lit _ => cases hfs
    | proj _ _ _ _ => simp [Expr.noProj] at he
    | letE _ v b _ _ _ =>
      cases hfs
      simp only [Expr.noProj, Bool.and_eq_true] at he
      exact Expr.noProj_inst he.1.2 b 0 he.2
    | const c ls =>
      have hnd : isDemandConst (observedHeadCfg t U s) c ls = false := by
        simp [isDemandConst, isArithHead, findArithOp, recPreArity?, observedHeadCfg]
      rw [leanFastStep, hnd] at hfs
      change (Check.deltaJ t.visible U s c ls).map Prod.fst = some e' at hfs
      obtain ⟨⟨rhs, _⟩, hdj, rfl⟩ := Option.map_eq_some_iff.mp hfs
      unfold Check.deltaJ at hdj
      cases hlk : t.visible.lookup c with
      | none => rw [hlk] at hdj; cases hdj
      | some ci =>
        rw [hlk] at hdj; dsimp only at hdj
        cases hdv : ci.deltaValue? with
        | none => rw [hdv] at hdj; cases hdj
        | some val =>
          rw [hdv] at hdj; dsimp only at hdj
          split at hdj
          · cases hdj
            have hnpv := hEnvNoProj c ci val hlk hdv
            have hinstL : ∀ (e₀ : Expr) (ls : List VLevel), (e₀.instL ls).noProj = e₀.noProj := by
              intro e₀ ls
              induction e₀ with
              | app f a ihf iha => simp [Expr.instL, Expr.noProj, ihf, iha]
              | lam A b ihA ihb | forallE A b ihA ihb => simp [Expr.instL, Expr.noProj, ihA, ihb]
              | letE A v b ihA ihv ihb => simp [Expr.instL, Expr.noProj, ihA, ihv, ihb]
              | _ => rfl
            rw [hinstL]; exact hnpv
          · cases hdj
    | app f a ihf _ =>
      simp only [Expr.noProj, Bool.and_eq_true] at he
      rw [leanFastStep_app_of_empty_rules (observedHeadCfg t U s) rfl rfl f a] at hfs
      cases f with
      | lam _ b =>
        cases hfs
        simp only [Expr.noProj, Bool.and_eq_true] at he
        exact Expr.noProj_inst he.2 b 0 he.1.2
      | _ =>
        obtain ⟨f', hf', rfl⟩ := Option.map_eq_some_iff.mp hfs
        simp [Expr.noProj, ihf he.1 hf', he.2]
  have hchain : ∀ (k : Nat) (x : Expr), x.noProj = true →
      ((Revision.Head.service.source (Revision.Head.symbol t U s)).runSlice k (some x)).1 = some y →
      Relation.ReflTransGen (fun u v => leanFastStep (observedHeadCfg t U s) u = some v) x y ∧
        y.noProj = true := by
    intro k
    induction k with
    | zero =>
      intro x hx h
      simp [Mettapedia.Machines.MachineCore.runSlice] at h
      subst h; exact ⟨.refl, hx⟩
    | succ k ih =>
      intro x hx h
      simp only [Mettapedia.Machines.MachineCore.runSlice] at h
      cases hstep : Revision.Head.service.sourceStep (Revision.Head.symbol t U s) (some x) with
      | none =>
        rw [hstep] at h
        cases h; exact ⟨.refl, hx⟩
      | some next =>
        rw [hstep] at h
        cases next with
        | none =>
          have hnone : ∀ m,
              ((Revision.Head.service.source (Revision.Head.symbol t U s)).runSlice m none).1 = none := by
            intro m; cases m <;> rfl
          rw [hnone] at h; cases h
        | some x' =>
          have hx' := hnoProj_step hx hstep
          have hfs := ((leanFastStep_observedHead_step t U s x hx).1 x').mpr hstep
          obtain ⟨hrest, hy⟩ := ih x' hx' h
          exact ⟨.head hfs hrest, hy⟩
  obtain ⟨hred, hnpy⟩ := hchain steps _ hnp hrun
  have hwhnf : leanFastStep (observedHeadCfg t U s) y = none :=
    (leanFastStep_observedHead_step t U s y hnpy).2 hterm
  refine (leanHeadWhnf_iff V true st d hp).mpr ⟨?_, by rw [hcfg]; exact hwhnf⟩
  change Relation.ReflTransGen (fun u v => leanFastStep st.cfg u = some v) _ y
  rw [hcfg]; exact hred

/-! ### 1.5.3 Bridge to `ApplicationImages` (`HeadMachine.Products.Images`) -/

/-- Embed a `Suspended.Image` as a bundled `WFPlace` over `exprBacking`. -/
def wfPlaceOfImage (img : Suspended.Image) (d : Nat) : WFPlace exprSyntax Expr :=
  ⟨d, placeOfImage img d, placeOfImage_wf img d, placeOfImage_wellShaped img d⟩

/-- **Exact bridge `Places.eqPlaceAt` ↔ `ApplicationImages.machine.compareWith`:**
comparing two `placeOfImage` closures via zero-materialization `eqPlaceAt`
decides the exact same equality as `HeadMachine.Products.Images.decision`. -/
theorem eqPlaceAt_iff_applicationImages_decision (x y : Expr) (σ τ : Array Expr)
    (d limit : Nat) :
    eqPlaceAt exprBacking () d (placeOfImage ⟨x, σ⟩ d) d (placeOfImage ⟨y, τ⟩ d) = true ↔
      HeadMachine.Products.Images.machine.compareWith Expr.eqB limit
        (Mettapedia.Machines.ImageAgreement.Binders.start x σ)
        (Mettapedia.Machines.ImageAgreement.Binders.start y τ) = true := by
  rw [eqPlaceAt_iff exprBacking () (placeOfImage_wf ⟨x, σ⟩ d) (placeOfImage_wellShaped ⟨x, σ⟩ d)
      (placeOfImage_wf ⟨y, τ⟩ d) (placeOfImage_wellShaped ⟨y, τ⟩ d),
    denoteAt_placeOfImage, denoteAt_placeOfImage,
    HeadMachine.Products.Images.decision]
  rfl

/-- **Exact bridge `placeImageMachine` ↔ `ApplicationImages.machine`:**
within any budget `limit ≥ Extent.count (Demand.instantiate x σ)`,
`placeImageMachine exprBacking ()` agrees on `wfPlaceOfImage` iff
`ApplicationImages.machine.compareWith` accepts. -/
theorem placeImageMachine_agrees_iff_applicationImages (x y : Expr) (σ τ : Array Expr)
    (d limit : Nat) (henough : Extent.count (Demand.instantiate x σ) ≤ limit) :
    (placeImageMachine exprBacking ()).agrees limit
        (wfPlaceOfImage ⟨x, σ⟩ d) (wfPlaceOfImage ⟨y, τ⟩ d) = true ↔
      HeadMachine.Products.Images.machine.compareWith Expr.eqB limit
        (Mettapedia.Machines.ImageAgreement.Binders.start x σ)
        (Mettapedia.Machines.ImageAgreement.Binders.start y τ) = true := by
  have hen : exprSyntax.nodes (Places.denoteAt exprBacking () d (placeOfImage ⟨x, σ⟩ d)) ≤ limit := by
    rw [denoteAt_placeOfImage]; exact henough
  rw [placeImageMachine_bounded exprBacking () (x := wfPlaceOfImage ⟨x, σ⟩ d)
      (y := wfPlaceOfImage ⟨y, τ⟩ d) hen]
  simp only [wfPlaceOfImage, denoteAt_placeOfImage, HeadMachine.Products.Images.decision]
  rfl

/-- **`FlatExprTable` bridge to `ApplicationImages`:** any two valid flat-table
places whose denotations equal `Demand.instantiate x σ` and
`Demand.instantiate y τ` agree under zero-materialization `eqPlaceAt` iff
`ApplicationImages.machine.compareWith` accepts. -/
theorem flatPlace_eq_iff_applicationImages (tbl : FlatExprTable) (d limit : Nat)
    {p q : Place Nat ExprHead} {x y : Expr} {σ τ : Array Expr}
    (hp : p.Valid exprSyntax d) (hq : q.Valid exprSyntax d)
    (hdp : Places.denoteAt flatTableBacking tbl d p = Demand.instantiate x σ)
    (hdq : Places.denoteAt flatTableBacking tbl d q = Demand.instantiate y τ) :
    eqPlaceAt flatTableBacking tbl d p d q = true ↔
      HeadMachine.Products.Images.machine.compareWith Expr.eqB limit
        (Mettapedia.Machines.ImageAgreement.Binders.start x σ)
        (Mettapedia.Machines.ImageAgreement.Binders.start y τ) = true := by
  rw [eqPlaceAt_iff flatTableBacking tbl hp.1 hp.2 hq.1 hq.2, hdp, hdq,
    HeadMachine.Products.Images.decision]

end LeanInst

/-! ## Shared Bridge: `SignatureIndexedABT.Term` Closures ↔ `Delayed.BindingTrees`

Both Family 2 (PeTTa `BoundOperands.SyntaxTree = Term BoundOperands.Head`) and
Family 3 (`Thinnings` / `DelayedBindingTrees` / `BindingTreeImages`) operate
over `SignatureIndexedABT.Term H`. We prove the general equivalence between
zero-copy `Place` closures over `termBacking H` and `Delayed.BindingTrees.fill`
/ `BindingTreeImages.read` once here and reuse it in both ecosystems. -/

namespace TermBridge

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns
open Mettapedia.Machines.Delayed.BindingTrees
open Mettapedia.Machines.ImageAgreement

variable {H : Type}

/-- `Places.Core.upN` for `Term.lift`/`Term.idx` coincides pointwise with
`ContextualPatterns.underBinders`. -/
theorem upN_term_eq_underBinders (k : Nat) (σ : Nat → Term H) :
    upN Term.lift Term.idx k σ = underBinders k σ := by
  cases k with
  | zero => exact (underBinders_zero σ).symm
  | succ k =>
    funext i
    simp only [upN, underBinders_eq]

mutual
  /-- Parallel substitution in `Places/Match.lean` (`termSubst`) coincides
  identically with `SignatureIndexedABT.Term.substituteMany`. -/
  theorem termSubst_eq_substituteMany (σ : Nat → Term H) :
      ∀ t : Term H, termSubst σ t = Term.substituteMany σ t
    | .idx i => (Term.substituteMany_idx σ i).symm
    | .node h fs => by
      rw [termSubst, substitute_node, fieldsSubst_eq_substituteFields]

  theorem fieldsSubst_eq_substituteFields (σ : Nat → Term H) :
      ∀ fs : Fields H, fieldsSubst σ fs = substituteFields σ fs
    | .nil => rfl
    | .cons k t rest => by
      rw [fieldsSubst, substitute_fields_cons, upN_term_eq_underBinders,
        termSubst_eq_substituteMany, fieldsSubst_eq_substituteFields]
end

/-- Zero-copy `Place` closure realizing `Delayed.BindingTrees.fill ρ d t` at
ambient binder depth `d`: enters `d` fresh rigid binders above the `ρ` payload
slots without shifting or copying `ρ` or `t`. -/
def termClosPlace (t : Term H) (ρ : List (Term H)) (d : Nat) : Place (Term H) H :=
  Place.enterBinders 0 d t (ρ.map fun a => .clos a [] 0) 0

theorem termClosPlace_wf (t : Term H) (ρ : List (Term H)) (d : Nat) :
    (termClosPlace t ρ d).WF d := by
  have h := Place.enterBinders_wf (Node := Term H) (H := H) (d := 0) (k := d) (orig := 0)
    (c := t) (env := ρ.map fun a => .clos a [] 0) (Nat.le_refl 0)
    (fun q hq => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hq
      rw [Place.wf_clos]; exact ⟨Nat.le_refl 0, fun _ h => nomatch h⟩)
  simpa [termClosPlace] using h

theorem termClosPlace_valid (t : Term H) (ρ : List (Term H)) (d : Nat) :
    (termClosPlace t ρ d).Valid (termBindingSyntax H) d :=
  ⟨termClosPlace_wf t ρ d, place_wellShaped_term _⟩

/-- **Exact denotation of `termClosPlace` at ANY binder depth `d`:** equals
`Delayed.BindingTrees.fill ρ d t` with zero intermediate AST allocation. -/
theorem denoteAt_termClosPlace (t : Term H) (ρ : List (Term H)) (d : Nat) :
    Places.denoteAt (termBacking H) () d (termClosPlace t ρ d) = fill ρ d t := by
  rw [termClosPlace, Place.enterBinders, denoteAt_clos]
  change termSubst _ t = Term.substituteMany (underBinders d (slots ρ)) t
  rw [termSubst_eq_substituteMany]
  congr 1
  funext i
  rw [underBinders_eq]
  by_cases hi : i < d
  · have hlen : (freshRigids (Node := Term H) (H := H) 0 d).length = d := freshRigids_length 0 d
    rw [ite_eq_left hi, List.getElem?_append_left (by omega), freshRigids_getElem? 0 d i hi]
    dsimp only
    rw [denoteAt_rigid]
    change Term.idx (d - 1 - (0 + d - 1 - i)) = Term.idx i
    congr 1; omega
  · have hlen : (freshRigids (Node := Term H) (H := H) 0 d).length = d := freshRigids_length 0 d
    rw [ite_eq_right hi, List.getElem?_append_right (by omega), hlen, List.getElem?_map, slots]
    cases hget : ρ[i - d]? with
    | some a =>
      simp only [Option.map_some, Option.getD_some]
      have hwf0 : (Place.clos (Node := Term H) (H := H) a [] 0).WF 0 := by
        rw [Place.wf_clos]; exact ⟨Nat.le_refl 0, fun _ h => nomatch h⟩
      rw [denoteAt_weaken (termBacking H) () (Nat.zero_le d) hwf0 (place_wellShaped_term _)]
      have hd0 : Places.denoteAt (termBacking H) () 0 (.clos a [] 0) = a := by
        rw [denoteAt_clos]
        change termSubst (fun j => .idx (j - 0 + (0 - 0))) a = a
        rw [termSubst_eq_substituteMany]
        have hid : (fun j : Nat => (Term.idx (Head := H) (j - 0 + (0 - 0)))) = Term.idx := by
          funext j; simp
        rw [hid, Term.substituteMany_ids]
      rw [hd0, Nat.sub_zero]
      rfl
    | none =>
      have hge : ρ.length ≤ i - d := List.getElem?_eq_none_iff.mp hget
      simp only [Option.map_none, Option.getD_none, List.length_append, hlen, List.length_map,
        Term.lift, termBindingSyntax]
      rw [ite_eq_right (Nat.not_lt_zero _)]
      congr 1; omega

/-- At any depth `d`, an unentered root closure `.clos t (ρ.map (.clos · [] d)) d`
denotes `Delayed.BindingTrees.fill ρ 0 t`. -/
theorem denoteAt_clos_term_eq_fill_zero (t : Term H) (ρ : List (Term H)) (d : Nat) :
    Places.denoteAt (termBacking H) () d (.clos t (ρ.map fun a => .clos a [] d) d) =
      fill ρ 0 t := by
  rw [denoteAt_clos]
  change termSubst _ t = Term.substituteMany (underBinders 0 (slots ρ)) t
  rw [underBinders_zero, termSubst_eq_substituteMany]
  congr 1
  funext i
  rw [List.getElem?_map, slots]
  cases hget : ρ[i]? with
  | some a =>
    simp only [Option.map_some, Option.getD_some]
    rw [denoteAt_clos]
    change termSubst (fun j => .idx (j - 0 + (d - d))) a = a
    rw [termSubst_eq_substituteMany]
    have hid : (fun j : Nat => (Term.idx (Head := H) (j - 0 + (d - d)))) = Term.idx := by
      funext j; simp
    rw [hid, Term.substituteMany_ids]
  | none =>
    simp only [Option.map_none, Option.getD_none, List.length_map, Nat.sub_self, Nat.add_zero]
    rfl

private theorem upN_term_lift_shift (c k b : Nat) :
    upN Term.lift (Term.idx (Head := H)) b (fun i => .idx (if i < c then i else i + k)) =
      fun i => .idx (if i < c + b then i else i + k) := by
  cases b with
  | zero => simp [upN]
  | succ b =>
    funext i
    simp only [upN]
    by_cases h1 : i < b + 1
    · have h2 : i < c + (b + 1) := by omega
      simp [h1, h2]
    · by_cases h3 : i - (b + 1) < c
      · have h2 : i < c + (b + 1) := by omega
        simp only [ite_eq_right h1, ite_eq_left h3, ite_eq_left h2, Term.lift,
          Nat.not_lt_zero, ↓reduceIte]
        congr 1; omega
      · have h2 : ¬ i < c + (b + 1) := by omega
        simp only [ite_eq_right h1, ite_eq_right h3, ite_eq_right h2, Term.lift,
          Nat.not_lt_zero, ↓reduceIte]
        congr 1; omega

mutual
  private theorem termLift_eq_termSubst (c k : Nat) : ∀ t : Term H,
      Term.lift c k t = termSubst (fun i => .idx (if i < c then i else i + k)) t
    | .idx i => by by_cases h : i < c <;> simp [Term.lift, termSubst, h]
    | .node h fs => by
      simp only [Term.lift, termSubst, fieldsLift_eq_fieldsSubst c k fs]

  private theorem fieldsLift_eq_fieldsSubst (c k : Nat) : ∀ fs : Fields H,
      Term.Fields.lift c k fs = fieldsSubst (fun i => .idx (if i < c then i else i + k)) fs
    | .nil => rfl
    | .cons b t rest => by
      simp only [Term.Fields.lift, fieldsSubst, upN_term_lift_shift,
        termLift_eq_termSubst (c + b) k t, fieldsLift_eq_fieldsSubst c k rest]
end

/-- Faithfully embed ANY `BinderImages.View (Term H)` (both `.apply args` and
`.lift k`) into a `(depth, Place (Term H) H)` handle with O(1) environment
sharing. -/
def placeOfBindersView : Binders.View (Term H) → Nat × Place (Term H) H
  | ⟨.apply args, d, t⟩ => (d, termClosPlace t args d)
  | ⟨.lift k, d, t⟩ => (k + d, Place.enterBinders k d t [] 0)

theorem placeOfBindersView_wf (v : Binders.View (Term H)) :
    (placeOfBindersView v).2.WF (placeOfBindersView v).1 := by
  rcases v with ⟨how, d, t⟩
  cases how with
  | apply args => exact termClosPlace_wf t args d
  | lift k =>
    exact Place.enterBinders_wf (Node := Term H) (H := H) (d := k) (k := d) (orig := 0)
      (c := t) (env := []) (Nat.zero_le k) (fun _ h => nomatch h)

/-- **Exact denotation of `placeOfBindersView`:** recovers `Images.read v` for
both `.apply` and `.lift` views. -/
theorem denoteAt_placeOfBindersView (v : Binders.View (Term H)) :
    Places.denoteAt (termBacking H) () (placeOfBindersView v).1 (placeOfBindersView v).2 =
      Images.read v := by
  rcases v with ⟨how, d, t⟩
  cases how with
  | apply args => exact denoteAt_termClosPlace t args d
  | lift k =>
    simp only [placeOfBindersView, Place.enterBinders, List.append_nil, Images.read]
    rw [denoteAt_clos]
    change termSubst _ t = Term.lift d k t
    rw [termLift_eq_termSubst d k t]
    apply (termBindingSyntax H).subst_congr
    intro i
    have hlen : (freshRigids (Node := Term H) (H := H) k d).length = d := freshRigids_length k d
    by_cases hi : i < d
    · rw [ite_eq_left hi, freshRigids_getElem? k d i hi]
      dsimp only
      rw [denoteAt_rigid]
      change Term.idx (k + d - 1 - (k + d - 1 - i)) = Term.idx i
      congr 1; omega
    · rw [ite_eq_right hi, List.getElem?_eq_none (by omega), hlen]
      simp only [termBindingSyntax]
      congr 1; omega

end TermBridge

/-! ## Section 2: Family 2 — PeTTa `|->` & HE `let*` (`MeTTaInst`)

Instantiates `Places` across BOTH MeTTa dialects modeled in `Mettapedia`:
1. **Direct PeTTa `BoundOperands.SyntaxTree` zero-copy closures** (`boundQuotedPlace`,
   `boundQuotedSupportPlace`): connects `Places.eqPlaceAt` and `Places.matchPlace`
   directly to `BoundOperands.equalQuoted`, `OperandMachine.enter`/`run`, and
   `ScopedApplication.graft` without ever allocating substituted trees.
2. **Shape-disciplined `MeTTaTerm` (`mettaSyntax`, `mettaBacking`, `mettaHeadService`)**:
   instantiates `Places.Whnf.HeadService` with native `β` for PeTTa `|->`
   (`MeTTaHead.bind`) and native `ζ` for HE `let*`/`do` (`MeTTaHead.letBind`),
   proving exact semantic agreement with `BoundOperands` / `OperandMachine` AND
   `EvaluationControl.SequencingForms` (`runDo`, `letStar`, `runDoCommitted`,
   `letLex` vs `letUnify`), while explicitly separating quoted structural
   equality from evaluated equality. -/

namespace MeTTaInst

open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.MeTTa.EvaluationControl
open Mettapedia.Machines.Delayed.BindingTrees
open Mettapedia.Machines.Places.Whnf
open TermBridge

/-! ### 2.1 Direct Zero-Copy `Place` Bridge for PeTTa `BoundOperands` & `QuotedEquality` -/

/-- Zero-copy `Place` closure for a PeTTa operand `a` in caller environment `σ`
at ambient binder depth `d` (over `termBacking BoundOperands.Head`). -/
def boundQuotedPlace (σ : Subst) (a : Atom) (d : Nat) :
    Place BoundOperands.SyntaxTree BoundOperands.Head :=
  .clos (BoundOperands.abstractOver (BoundOperands.names σ) a)
    ((BoundOperands.values σ).map fun v => .clos v [] d) d

/-- Minimal-support zero-copy `Place` closure mirroring `BoundOperands.quoted`:
captures only the variables occurring in `BoundOperands.support a`. -/
def boundQuotedSupportPlace (σ : Subst) (a : Atom) (d : Nat) :
    Place BoundOperands.SyntaxTree BoundOperands.Head :=
  let sup := BoundOperands.support a
  .clos (BoundOperands.abstractOver sup a)
    ((BoundOperands.values (BoundOperands.capture σ sup)).map fun v => .clos v [] d) d

theorem boundQuotedPlace_wf (σ : Subst) (a : Atom) (d : Nat) :
    (boundQuotedPlace σ a d).WF d := by
  rw [boundQuotedPlace, Place.wf_clos]
  refine ⟨Nat.le_refl d, fun q hq => ?_⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
  rw [Place.wf_clos]; exact ⟨Nat.le_refl d, fun _ h => nomatch h⟩

theorem boundQuotedSupportPlace_wf (σ : Subst) (a : Atom) (d : Nat) :
    (boundQuotedSupportPlace σ a d).WF d := by
  rw [boundQuotedSupportPlace, Place.wf_clos]
  refine ⟨Nat.le_refl d, fun q hq => ?_⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
  rw [Place.wf_clos]; exact ⟨Nat.le_refl d, fun _ h => nomatch h⟩

/-- **Zero-copy denotation of `boundQuotedPlace`:** decodes directly to
`BoundOperands.datum (applySubst σ a)` at any ambient depth `d`. -/
theorem denoteAt_boundQuotedPlace (σ : Subst) (a : Atom) (d : Nat) :
    Places.denoteAt (termBacking BoundOperands.Head) () d (boundQuotedPlace σ a d) =
      BoundOperands.datum (applySubst σ a) := by
  rw [boundQuotedPlace, denoteAt_clos_term_eq_fill_zero, fill, underBinders_zero,
    BoundOperands.applied]

/-- **Zero-copy denotation of `boundQuotedSupportPlace`:** matches both
`BoundOperands.datum (applySubst σ a)` and `Images.read (BoundOperands.quoted σ a)`. -/
theorem denoteAt_boundQuotedSupportPlace (σ : Subst) (a : Atom) (d : Nat) :
    Places.denoteAt (termBacking BoundOperands.Head) () d (boundQuotedSupportPlace σ a d) =
      BoundOperands.datum (applySubst σ a) := by
  rw [boundQuotedSupportPlace, denoteAt_clos_term_eq_fill_zero, fill, underBinders_zero]
  have h := BoundOperands.applied (BoundOperands.capture σ (BoundOperands.support a)) a
  rw [BoundOperands.capture_names, BoundOperands.projected] at h
  exact h

theorem denoteAt_boundQuotedSupportPlace_eq_quoted_read (σ : Subst) (a : Atom) (d : Nat) :
    Places.denoteAt (termBacking BoundOperands.Head) () d (boundQuotedSupportPlace σ a d) =
      Images.read (BoundOperands.quoted σ a) := by
  rw [denoteAt_boundQuotedSupportPlace, BoundOperands.content]

/-- **Exact bridge `Places.eqPlaceAt` ↔ `QuotedEquality.equalQuoted`:**
comparing two zero-copy `boundQuotedPlace` closures decides the exact same
quoted equality as `BoundOperands.equalQuoted` (for any budget `limit` and
ambient depths `d₁, d₂`) without materializing either substituted atom. -/
theorem eqPlaceAt_boundQuoted_iff_equalQuoted (limit d₁ d₂ : Nat) (σ τ : Subst) (a b : Atom) :
    eqPlaceAt (termBacking BoundOperands.Head) () d₁ (boundQuotedPlace σ a d₁)
      d₂ (boundQuotedPlace τ b d₂) = true ↔
      BoundOperands.equalQuoted limit σ τ a b = true := by
  rw [eqPlaceAt_iff (termBacking BoundOperands.Head) ()
      (boundQuotedPlace_wf σ a d₁) (place_wellShaped_term _)
      (boundQuotedPlace_wf τ b d₂) (place_wellShaped_term _),
    denoteAt_boundQuotedPlace, denoteAt_boundQuotedPlace,
    BoundOperands.equalQuoted_eq, beq_iff_eq]
  exact ⟨fun h => BoundOperands.datum_injective h, congrArg BoundOperands.datum⟩

/-- Minimal-support variant of `eqPlaceAt_boundQuoted_iff_equalQuoted`. -/
theorem eqPlaceAt_boundQuotedSupport_iff_equalQuoted (limit d₁ d₂ : Nat) (σ τ : Subst)
    (a b : Atom) :
    eqPlaceAt (termBacking BoundOperands.Head) () d₁ (boundQuotedSupportPlace σ a d₁)
      d₂ (boundQuotedSupportPlace τ b d₂) = true ↔
      BoundOperands.equalQuoted limit σ τ a b = true := by
  rw [eqPlaceAt_iff (termBacking BoundOperands.Head) ()
      (boundQuotedSupportPlace_wf σ a d₁) (place_wellShaped_term _)
      (boundQuotedSupportPlace_wf τ b d₂) (place_wellShaped_term _),
    denoteAt_boundQuotedSupportPlace, denoteAt_boundQuotedSupportPlace,
    BoundOperands.equalQuoted_eq, beq_iff_eq]
  exact ⟨fun h => BoundOperands.datum_injective h, congrArg BoundOperands.datum⟩

/-- **Exact bridge `boundQuotedPlace` ↔ `OperandMachine.enter` / `run` / `graft_eq`:**
the zero-copy `Place` closure agrees with `OperandMachine`'s native binder
opening, readback, and contextual graft. -/
theorem boundQuotedPlace_agrees_operandMachine (σ : Subst) (a : Atom) (d : Nat) :
    (BoundOperands.enter σ a).map BoundOperands.signature.language.readback =
      some (Places.denoteAt (termBacking BoundOperands.Head) () d (boundQuotedPlace σ a d)) ∧
    BoundOperands.read
        (Places.denoteAt (termBacking BoundOperands.Head) () d (boundQuotedPlace σ a d)) =
      BoundOperands.run σ a ∧
    ScopedApplication.graft (BoundOperands.names σ).length (BoundOperands.values σ)
        (BoundOperands.abstractOver (BoundOperands.names σ) a) =
      some (Places.denoteAt (termBacking BoundOperands.Head) () d (boundQuotedPlace σ a d)) := by
  rw [denoteAt_boundQuotedPlace]
  exact ⟨BoundOperands.correct σ a,
    by rw [BoundOperands.read_datum, BoundOperands.run_eq],
    BoundOperands.graft_eq σ a⟩

/-- **Zero-copy pattern matching on PeTTa bound operands:** `Places.matchPlace`
on `boundQuotedPlace` commutes identically with `Thinnings.matchT` on
`BoundOperands.datum (applySubst σ a)`. -/
theorem matchPlace_boundQuoted_commutes {Var : Type} [DecidableEq Var]
    (d : Nat) (pat : TreePat BoundOperands.Head Var)
    (σ_p : Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources.Subst Var
      (Nat × Place BoundOperands.SyntaxTree BoundOperands.Head))
    (hσ_p : SubstWF σ_p) (σ : Subst) (a : Atom) :
    (matchPlace (termBacking BoundOperands.Head) () d pat σ_p (boundQuotedPlace σ a d)).map
        (denoteSubst (termBacking BoundOperands.Head) ()) =
      matchT pat (denoteSubst (termBacking BoundOperands.Head) () σ_p)
        (BoundOperands.datum (applySubst σ a)) := by
  rw [← denoteAt_boundQuotedPlace σ a d]
  exact matchPlace_commutes (termBacking BoundOperands.Head) () d pat σ_p
    (boundQuotedPlace σ a d) hσ_p (boundQuotedPlace_wf σ a d)

/-! ### 2.2 Shape-Disciplined `MeTTaTerm` (`BindingSyntax` + `Backing` + `HeadService`) -/

/-- Shape-disciplined operator heads for the shared PeTTa `|->` / HE `let*`
binding calculus. -/
inductive MeTTaHead where
  | free (name : String)
  | sym (name : String)
  | grounded (val : GroundedValue)
  | expr (arity : Nat)
  | bind (name : String)
  | letBind (name : String)
  | call
  deriving DecidableEq, Repr

/-- Terms of the shared PeTTa `|->` / HE `let*` binding calculus with native
de Bruijn binders (`bind` for PeTTa `|->`, `letBind` for HE `let*`/`do`). -/
inductive MeTTaTerm where
  | bvar (i : Nat)
  | free (name : String)
  | sym (name : String)
  | grounded (val : GroundedValue)
  | expr (args : List MeTTaTerm)
  | bind (name : String) (body : MeTTaTerm)
  | letBind (name : String) (val body : MeTTaTerm)
  | call (fn arg : MeTTaTerm)

/-- Strict binder-arity shape discipline for `MeTTaHead`. -/
def mettaValidShape : MeTTaHead → List Nat → Prop
  | .free _, bs => bs = []
  | .sym _, bs => bs = []
  | .grounded _, bs => bs = []
  | .expr n, bs => bs = List.replicate n 0
  | .bind _, bs => bs = [1]
  | .letBind _, bs => bs = [0, 1]
  | .call, bs => bs = [0, 0]

def mettaSplit : MeTTaTerm → NodeForm MeTTaHead MeTTaTerm
  | .bvar i => .bvar i
  | .free x => .op (.free x) []
  | .sym s => .op (.sym s) []
  | .grounded v => .op (.grounded v) []
  | .expr xs => .op (.expr xs.length) (xs.map fun t => (0, t))
  | .bind x b => .op (.bind x) [(1, b)]
  | .letBind x v b => .op (.letBind x) [(0, v), (1, b)]
  | .call f a => .op .call [(0, f), (0, a)]

def mettaMkNode : MeTTaHead → List (Nat × MeTTaTerm) → MeTTaTerm
  | .free x, _ => .free x
  | .sym s, _ => .sym s
  | .grounded v, _ => .grounded v
  | .expr _, fs => .expr (fs.map Prod.snd)
  | .bind x, [(_, b)] => .bind x b
  | .bind x, _ => .bind x (.bvar 0)
  | .letBind x, [(_, v), (_, b)] => .letBind x v b
  | .letBind x, _ => .letBind x (.bvar 0) (.bvar 0)
  | .call, [(_, f), (_, a)] => .call f a
  | .call, _ => .call (.bvar 0) (.bvar 0)

mutual
  def mettaNodes : MeTTaTerm → Nat
    | .bvar _ | .free _ | .sym _ | .grounded _ => 1
    | .expr xs => mettaNodesList xs + 1
    | .bind _ b => mettaNodes b + 1
    | .letBind _ v b => mettaNodes v + mettaNodes b + 1
    | .call f a => mettaNodes f + mettaNodes a + 1

  def mettaNodesList : List MeTTaTerm → Nat
    | [] => 0
    | x :: xs => mettaNodes x + mettaNodesList xs
end

private theorem mettaNodesList_eq_sum : ∀ xs : List MeTTaTerm,
    (xs.map mettaNodes).sum = mettaNodesList xs
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, mettaNodesList, mettaNodesList_eq_sum xs]

mutual
  def mettaLift (c n : Nat) : MeTTaTerm → MeTTaTerm
    | .bvar i => .bvar (if i < c then i else i + n)
    | .free x => .free x
    | .sym s => .sym s
    | .grounded v => .grounded v
    | .expr xs => .expr (mettaLiftList c n xs)
    | .bind x b => .bind x (mettaLift (c + 1) n b)
    | .letBind x v b => .letBind x (mettaLift c n v) (mettaLift (c + 1) n b)
    | .call f a => .call (mettaLift c n f) (mettaLift c n a)

  def mettaLiftList (c n : Nat) : List MeTTaTerm → List MeTTaTerm
    | [] => []
    | t :: ts => mettaLift c n t :: mettaLiftList c n ts
end

private theorem mettaLiftList_eq_map (c n : Nat) : ∀ xs : List MeTTaTerm,
    mettaLiftList c n xs = xs.map (mettaLift c n)
  | [] => rfl
  | _ :: ts => by simp [mettaLiftList, mettaLiftList_eq_map c n ts]

mutual
  def mettaSubst (σ : Nat → MeTTaTerm) : MeTTaTerm → MeTTaTerm
    | .bvar i => σ i
    | .free x => .free x
    | .sym s => .sym s
    | .grounded v => .grounded v
    | .expr xs => .expr (mettaSubstList σ xs)
    | .bind x b => .bind x (mettaSubst (upN mettaLift MeTTaTerm.bvar 1 σ) b)
    | .letBind x v b =>
      .letBind x (mettaSubst σ v) (mettaSubst (upN mettaLift MeTTaTerm.bvar 1 σ) b)
    | .call f a => .call (mettaSubst σ f) (mettaSubst σ a)

  def mettaSubstList (σ : Nat → MeTTaTerm) : List MeTTaTerm → List MeTTaTerm
    | [] => []
    | t :: ts => mettaSubst σ t :: mettaSubstList σ ts
end

private theorem mettaSubstList_eq_map (σ : Nat → MeTTaTerm) : ∀ xs : List MeTTaTerm,
    mettaSubstList σ xs = xs.map (mettaSubst σ)
  | [] => rfl
  | _ :: ts => by simp [mettaSubstList, mettaSubstList_eq_map σ ts]

private theorem map_zero_snd_injective {α : Type} :
    Function.Injective (fun xs : List α => xs.map fun t => (0, t)) := by
  intro xs ys h
  have := congrArg (List.map Prod.snd) h
  simpa [List.map_map, Function.comp_def] using this

private theorem map_zero_eq_of_fst_replicate {α : Type} :
    ∀ {fs : List (Nat × α)} {n : Nat},
      fs.map Prod.fst = List.replicate n 0 →
      (fs.map Prod.snd).map (fun t => (0, t)) = fs
  | [], 0, _ => rfl
  | [], _ + 1, h => by cases h
  | _ :: _, 0, h => by cases h
  | (k, t) :: rest, n + 1, h => by
    simp only [List.map_cons, List.replicate_succ, List.cons.injEq] at h
    obtain ⟨rfl, hrest⟩ := h
    simp only [List.map_cons, map_zero_eq_of_fst_replicate hrest]

/-- Authentic shape-disciplined `BindingSyntax` for `MeTTaTerm`. -/
def mettaSyntax : BindingSyntax MeTTaHead MeTTaTerm where
  validShape := mettaValidShape
  mkVar := MeTTaTerm.bvar
  mkNode := mettaMkNode
  split := mettaSplit
  split_injective := by
    intro a b h
    cases a <;> cases b <;> simp only [mettaSplit] at h
    · cases h; rfl
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · simp only [NodeForm.op.injEq, MeTTaHead.free.injEq] at h; rw [h.1]
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · simp only [NodeForm.op.injEq, MeTTaHead.sym.injEq] at h; rw [h.1]
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · simp only [NodeForm.op.injEq, MeTTaHead.grounded.injEq] at h; rw [h.1]
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · simp only [NodeForm.op.injEq, MeTTaHead.expr.injEq] at h
      exact congrArg MeTTaTerm.expr (map_zero_snd_injective h.2)
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · simp only [NodeForm.op.injEq, MeTTaHead.bind.injEq, List.cons.injEq, Prod.mk.injEq] at h
      exact congrArg₂ MeTTaTerm.bind h.1 h.2.1.2
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · simp only [NodeForm.op.injEq, MeTTaHead.letBind.injEq, List.cons.injEq, Prod.mk.injEq] at h
      rw [h.1, h.2.1.2, h.2.2.1.2]
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · simp only [NodeForm.op.injEq, List.cons.injEq, Prod.mk.injEq] at h
      exact congrArg₂ MeTTaTerm.call h.2.1.2 h.2.2.1.2
  split_valid := by
    intro t h fs hs
    cases t <;> simp only [mettaSplit] at hs <;> cases hs
    all_goals simp [mettaValidShape, List.map_map, Function.comp_def]
  split_mkVar _ := rfl
  split_mkNode := by
    intro h fs hv
    cases h with
    | free x =>
      simp only [mettaValidShape, List.map_eq_nil_iff] at hv
      subst hv; rfl
    | sym s =>
      simp only [mettaValidShape, List.map_eq_nil_iff] at hv
      subst hv; rfl
    | grounded v =>
      simp only [mettaValidShape, List.map_eq_nil_iff] at hv
      subst hv; rfl
    | expr n =>
      simp only [mettaValidShape] at hv
      have hlen : fs.length = n := by
        have := congrArg List.length hv; simp at this; exact this
      simp only [mettaMkNode, mettaSplit, List.length_map, hlen,
        map_zero_eq_of_fst_replicate hv]
    | bind x =>
      simp only [mettaValidShape] at hv
      rcases fs with _ | ⟨⟨k₁, b⟩, _ | _⟩ <;> simp at hv
      subst hv; rfl
    | letBind x =>
      simp only [mettaValidShape] at hv
      rcases fs with _ | ⟨⟨k₁, v⟩, _ | ⟨⟨k₂, b⟩, _ | _⟩⟩ <;> simp at hv
      obtain ⟨rfl, rfl⟩ := hv; rfl
    | call =>
      simp only [mettaValidShape] at hv
      rcases fs with _ | ⟨⟨k₁, f⟩, _ | ⟨⟨k₂, a⟩, _ | _⟩⟩ <;> simp at hv
      obtain ⟨rfl, rfl⟩ := hv; rfl
  nodes := mettaNodes
  nodes_lt := by
    intro t
    cases t with
    | bvar _ | free _ | sym _ | grounded _ =>
      simp [mettaSplit, NodeForm.fields, mettaNodes]
    | expr xs =>
      simp only [mettaSplit, NodeForm.fields, mettaNodes, List.map_map, Function.comp_def]
      rw [mettaNodesList_eq_sum xs]
      omega
    | bind _ b =>
      simp [mettaSplit, NodeForm.fields, mettaNodes]
    | letBind _ v b =>
      simp [mettaSplit, NodeForm.fields, mettaNodes]
    | call f a =>
      simp [mettaSplit, NodeForm.fields, mettaNodes]
  lift := mettaLift
  subst := mettaSubst
  split_lift := by
    intro c n t
    cases t with
    | bvar i => rfl
    | free _ | sym _ | grounded _ => rfl
    | expr xs =>
      simp only [mettaLift, mettaSplit, mettaLiftList_eq_map, List.length_map, List.map_map,
        Function.comp_def, Nat.add_zero]
    | bind _ _ | letBind _ _ _ | call _ _ =>
      simp [mettaLift, mettaSplit]
  split_subst := by
    intro σ t
    cases t with
    | bvar i => rfl
    | free _ | sym _ | grounded _ => rfl
    | expr xs =>
      simp only [mettaSubst, mettaSplit, mettaSubstList_eq_map, List.length_map, List.map_map,
        Function.comp_def, upN]
    | bind _ _ | letBind _ _ _ | call _ _ =>
      simp [mettaSubst, mettaSplit, upN]

/-- Direct `Backing` for `MeTTaTerm`. -/
def mettaBacking : Backing mettaSyntax Unit MeTTaTerm :=
  Backing.identity mettaSyntax

/-- Head role classification: `.call` is application, `.bind` is PeTTa `|->`
abstraction (`β`), `.letBind` is HE `let*`/`do` lexical binding (`ζ`). -/
def mettaHeadRole : MeTTaHead → HeadRole
  | .call => .app
  | .bind _ => .lam 0
  | .letBind _ => .letE 0 1
  | _ => .other

/-- Deterministic 1-step weak-head operational semantics for PeTTa `|->` (`β`)
and HE `let*` (`ζ`). -/
def mettaSourceStep (_ : Unit) (d : Nat) : MeTTaTerm → Option MeTTaTerm
  | .call (.bind _ body) arg => some (mettaSyntax.inst0 body arg)
  | .call f a => (mettaSourceStep () d f).map (·.call a)
  | .letBind _ val body => some (mettaSyntax.inst0 body val)
  | _ => none

theorem mettaSourceStep_app_ne_bind (d : Nat) {f : MeTTaTerm} (hnb : ∀ x b, f ≠ .bind x b)
    (a : MeTTaTerm) :
    mettaSourceStep () d (.call f a) = (mettaSourceStep () d f).map (·.call a) := by
  cases f with
  | bind x b => exact absurd rfl (hnb x b)
  | _ => rfl

theorem mettaSourceStep_stuck_spine (d : Nat) {t : MeTTaTerm}
    (ht : mettaSourceStep () d t = none)
    (hnb : ∀ x b, t ≠ .bind x b) :
    ∀ args : List MeTTaTerm,
      mettaSourceStep () d (applySpineTerm mettaSyntax .call t args) = none
  | [] => ht
  | a :: rest => by
    rw [applySpineTerm_cons]
    have hstep : mettaSourceStep () d (.call t a) = none := by
      rw [mettaSourceStep_app_ne_bind d hnb a, ht]; rfl
    exact mettaSourceStep_stuck_spine d hstep (fun _ _ h => by cases h) rest

/-- **Genuine `Places.Whnf.HeadService` for PeTTa `|->` and HE `let*`:**
executes PeTTa operand application (`β`) and HE `let*` sequencing (`ζ`) via
zero-materialization `Place.clos` environments. -/
def mettaHeadService : HeadService mettaBacking mettaHeadRole where
  appHead := .call
  isCurried _ := false
  sourceStep := mettaSourceStep
  fireHead _ _ _ := none
  demand _ _ _ _ := none
  fireStrict _ _ _ _ := none
  role_app h := by cases h <;> simp [mettaHeadRole]
  app_shape _ := Iff.rfl
  lam_shape h bodyIdx bs hr hv := by
    cases h <;> simp [mettaHeadRole] at hr
    subst hr; simp only [mettaSyntax, mettaValidShape] at hv; rw [hv]; rfl
  letE_shape h valIdx bodyIdx bs hr hv := by
    cases h <;> simp [mettaHeadRole] at hr
    obtain ⟨rfl, rfl⟩ := hr
    simp only [mettaSyntax, mettaValidShape] at hv; rw [hv]; exact ⟨rfl, rfl⟩
  sourceStep_beta _ _ f a h fs bodyIdx body hsp hr hget := by
    cases h <;> simp [mettaHeadRole] at hr
    subst hr
    cases f <;> simp [mettaSyntax, mettaSplit] at hsp
    obtain ⟨rfl, rfl⟩ := hsp
    simp at hget; subst hget; rfl
  sourceStep_lam_whnf _ _ t h fs bodyIdx hsp hr := by
    cases h <;> simp [mettaHeadRole] at hr
    cases t <;> simp [mettaSyntax, mettaSplit] at hsp
    rfl
  sourceStep_zeta _ _ t h fs valIdx bodyIdx val body hsp hr hv hb := by
    cases h <;> simp [mettaHeadRole] at hr
    obtain ⟨rfl, rfl⟩ := hr
    cases t <;> simp [mettaSyntax, mettaSplit] at hsp
    obtain ⟨rfl, rfl⟩ := hsp
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      Prod.mk.injEq, true_and] at hv hb
    subst hv; subst hb; rfl
  sourceStep_app_cong b d f f' a hstep := by
    cases b
    have hnb : ∀ x b, f ≠ .bind x b := by
      intro x b heq; subst heq; simp [mettaSourceStep] at hstep
    change mettaSourceStep () d (.call f a) = some (.call f' a)
    rw [mettaSourceStep_app_ne_bind d hnb a, hstep]; rfl
  fireHead_bvar_sound _ _ _ _ h := by cases h
  fireHead_bvar_none b d i _ args := by
    cases b
    exact mettaSourceStep_stuck_spine d rfl (fun _ _ h => by cases h) args
  fireHead_op_sound _ _ _ _ _ _ _ _ _ h := by cases h
  demand_some _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := by cases h
  demand_none := by
    intro b d p h fs frames hp ho hr _ _ _
    cases b
    have hsp := openLayer_denoteAt mettaBacking () d hp.1 hp.2
    rw [ho, NodeForm.mapWithBinders] at hsp
    have hnb : ∀ x b, Places.denoteAt mettaBacking () d p ≠ .bind x b := by
      intro x b heq
      rw [heq] at hsp
      simp only [mettaSyntax, mettaSplit, NodeForm.op.injEq] at hsp
      rw [hsp.1] at hr; simp [mettaHeadRole] at hr
    have hwhnf : mettaSourceStep () d (Places.denoteAt mettaBacking () d p) = none := by
      cases ht : Places.denoteAt mettaBacking () d p with
      | bvar _ | free _ | sym _ | grounded _ | expr _ | bind _ _ => rfl
      | letBind _ _ _ =>
        rw [ht] at hsp; simp only [mettaSyntax, mettaSplit, NodeForm.op.injEq] at hsp
        rw [hsp.1] at hr; simp [mettaHeadRole] at hr
      | call _ _ =>
        rw [ht] at hsp; simp only [mettaSyntax, mettaSplit, NodeForm.op.injEq] at hsp
        rw [hsp.1] at hr; simp [mettaHeadRole] at hr
    exact mettaSourceStep_stuck_spine d hwhnf hnb (leadingArgTerms mettaBacking () d frames)

/-! ### 2.3 PeTTa `|->` Bridge: `runWhnf mettaHeadService` ↔ `OperandMachine` -/

mutual
  /-- Faithful embedding from shape-disciplined `MeTTaTerm` into
  `BoundOperands.SyntaxTree` (desugaring `.letBind x v b` to `call (bind x b) v`). -/
  def toBoundTree : MeTTaTerm → BoundOperands.SyntaxTree
    | .bvar i => .idx i
    | .free x => .node (.free x) .nil
    | .sym s => .node (.symbol s) .nil
    | .grounded v => .node (.grounded v) .nil
    | .expr xs => .node .expression (toBoundFields xs)
    | .bind x b => .node (.bind x) (.cons 1 (toBoundTree b) .nil)
    | .letBind x v b =>
      .node .call (.cons 0 (.node (.bind x) (.cons 1 (toBoundTree b) .nil))
        (.cons 0 (toBoundTree v) .nil))
    | .call f a => .node .call (.cons 0 (toBoundTree f) (.cons 0 (toBoundTree a) .nil))

  def toBoundFields : List MeTTaTerm → Fields BoundOperands.Head
    | [] => .nil
    | t :: ts => .cons 0 (toBoundTree t) (toBoundFields ts)
end

mutual
  theorem toBoundTree_lift (c n : Nat) : ∀ t : MeTTaTerm,
      toBoundTree (mettaLift c n t) = Term.lift c n (toBoundTree t)
    | .bvar i => by by_cases h : i < c <;> simp [mettaLift, toBoundTree, Term.lift, h]
    | .free _ | .sym _ | .grounded _ => rfl
    | .expr xs => by
      simp only [mettaLift, toBoundTree, Term.lift, toBoundFields_lift c n xs]
    | .bind _ b => by
      simp only [mettaLift, toBoundTree, Term.lift, Term.Fields.lift, toBoundTree_lift (c + 1) n b]
    | .letBind _ v b => by
      simp only [mettaLift, toBoundTree, Term.lift, Term.Fields.lift, Nat.add_zero,
        toBoundTree_lift c n v, toBoundTree_lift (c + 1) n b]
    | .call f a => by
      simp only [mettaLift, toBoundTree, Term.lift, Term.Fields.lift, Nat.add_zero,
        toBoundTree_lift c n f, toBoundTree_lift c n a]

  theorem toBoundFields_lift (c n : Nat) : ∀ xs : List MeTTaTerm,
      toBoundFields (mettaLiftList c n xs) = Term.Fields.lift c n (toBoundFields xs)
    | [] => rfl
    | t :: ts => by
      simp only [mettaLiftList, toBoundFields, Term.Fields.lift, Nat.add_zero,
        toBoundTree_lift c n t, toBoundFields_lift c n ts]
end

private theorem toBoundTree_upN1 (σ : Nat → MeTTaTerm) :
    (fun i => toBoundTree (upN mettaLift MeTTaTerm.bvar 1 σ i)) =
      underBinders 1 (fun i => toBoundTree (σ i)) := by
  funext i
  rw [underBinders_eq]
  cases i with
  | zero => rfl
  | succ j =>
    simp only [upN, Nat.not_lt_zero, Nat.succ_lt_succ_iff, ↓reduceIte, Nat.add_sub_cancel]
    exact toBoundTree_lift 0 1 (σ j)

mutual
  theorem toBoundTree_subst (σ : Nat → MeTTaTerm) : ∀ t : MeTTaTerm,
      toBoundTree (mettaSubst σ t) = Term.substituteMany (fun i => toBoundTree (σ i)) (toBoundTree t)
    | .bvar i => by simp [mettaSubst, toBoundTree, Term.substituteMany_idx]
    | .free _ | .sym _ | .grounded _ => by
      simp [mettaSubst, toBoundTree, substitute_node, substitute_fields_nil]
    | .expr xs => by
      simp only [mettaSubst, toBoundTree, substitute_node, toBoundFields_subst σ xs]
    | .bind x b => by
      simp only [mettaSubst, toBoundTree, substitute_node, substitute_fields_cons,
        substitute_fields_nil, toBoundTree_subst, toBoundTree_upN1]
    | .letBind x v b => by
      simp only [mettaSubst, toBoundTree, substitute_node, substitute_fields_cons,
        substitute_fields_nil, underBinders_zero, toBoundTree_subst, toBoundTree_upN1]
    | .call f a => by
      simp only [mettaSubst, toBoundTree, substitute_node, substitute_fields_cons,
        substitute_fields_nil, underBinders_zero, toBoundTree_subst]

  theorem toBoundFields_subst (σ : Nat → MeTTaTerm) : ∀ xs : List MeTTaTerm,
      toBoundFields (mettaSubstList σ xs) =
        substituteFields (fun i => toBoundTree (σ i)) (toBoundFields xs)
    | [] => rfl
    | t :: ts => by
      simp only [mettaSubstList, toBoundFields, substitute_fields_cons, underBinders_zero,
        toBoundTree_subst σ t, toBoundFields_subst σ ts]
end

/-- Reference a named PeTTa variable in `scope` inside `MeTTaTerm`. -/
def mettaReference (scope : List String) (x : String) : MeTTaTerm :=
  match BoundOperands.locate x scope with
  | none => .free x
  | some i => .bvar i

mutual
  /-- Abstract an `Atom` over `scope` directly into shape-disciplined `MeTTaTerm`. -/
  def mettaAbstractOver (scope : List String) : Atom → MeTTaTerm
    | .var x => mettaReference scope x
    | .symbol s => .sym s
    | .grounded v => .grounded v
    | .expression xs => .expr (mettaAbstractList scope xs)

  def mettaAbstractList (scope : List String) : List Atom → List MeTTaTerm
    | [] => []
    | a :: as => mettaAbstractOver scope a :: mettaAbstractList scope as
end

def mettaDatum (a : Atom) : MeTTaTerm := mettaAbstractOver [] a

mutual
  theorem toBoundTree_mettaAbstractOver (scope : List String) : ∀ a : Atom,
      toBoundTree (mettaAbstractOver scope a) = BoundOperands.abstractOver scope a
    | .var x => by
      simp only [mettaAbstractOver, mettaReference, BoundOperands.abstractOver,
        BoundOperands.reference]
      cases BoundOperands.locate x scope <;> rfl
    | .symbol _ | .grounded _ => rfl
    | .expression xs => by
      simp only [mettaAbstractOver, toBoundTree, BoundOperands.abstractOver,
        toBoundFields_mettaAbstractList scope xs]

  theorem toBoundFields_mettaAbstractList (scope : List String) : ∀ xs : List Atom,
      toBoundFields (mettaAbstractList scope xs) = BoundOperands.abstractFields scope xs
    | [] => rfl
    | a :: as => by
      simp only [mettaAbstractList, toBoundFields, BoundOperands.abstractFields,
        toBoundTree_mettaAbstractOver scope a, toBoundFields_mettaAbstractList scope as]
end

theorem toBoundTree_mettaDatum (a : Atom) :
    toBoundTree (mettaDatum a) = BoundOperands.datum a :=
  toBoundTree_mettaAbstractOver [] a

theorem toBoundTree_injective_on_datum : ∀ a b : Atom,
    toBoundTree (mettaDatum a) = toBoundTree (mettaDatum b) → a = b := by
  intro a b h
  rw [toBoundTree_mettaDatum, toBoundTree_mettaDatum] at h
  exact BoundOperands.datum_injective h

theorem mettaDatum_whnf (d : Nat) (a : Atom) :
    mettaSourceStep () d (mettaDatum a) = none := by
  cases a with
  | var x => simp [mettaDatum, mettaAbstractOver, mettaReference, BoundOperands.locate, mettaSourceStep]
  | symbol _ | grounded _ | expression _ => rfl

/-- Wrap a `MeTTaTerm` body in a telescope of PeTTa `|->` binders (`bind`). -/
def mettaEnclose : List String → MeTTaTerm → MeTTaTerm
  | [], body => body
  | x :: xs, body => .bind x (mettaEnclose xs body)

/-- Compile an `Atom` body over `locals` into a closed PeTTa `|->` telescope. -/
def mettaCompile (locals : List String) (body : Atom) : MeTTaTerm :=
  mettaEnclose locals.reverse (mettaAbstractOver locals body)

/-- Curried PeTTa application spine of `f` to `args` (outermost argument first). -/
def mettaAppSpine (f : MeTTaTerm) (args : List MeTTaTerm) : MeTTaTerm :=
  applySpineTerm mettaSyntax .call f args

mutual
  private theorem mettaLift_closed_datum_aux (c n : Nat) : ∀ a : Atom,
      mettaLift c n (mettaAbstractOver [] a) = mettaAbstractOver [] a
    | .var x => by simp [mettaAbstractOver, mettaReference, BoundOperands.locate, mettaLift]
    | .symbol _ | .grounded _ => rfl
    | .expression xs => by
      simp only [mettaAbstractOver, mettaLift, mettaLift_closed_datum_list c n xs]

  private theorem mettaLift_closed_datum_list (c n : Nat) : ∀ xs : List Atom,
      mettaLiftList c n (mettaAbstractList [] xs) = mettaAbstractList [] xs
    | [] => rfl
    | a :: as => by
      simp only [mettaAbstractList, mettaLiftList, mettaLift_closed_datum_aux c n a,
        mettaLift_closed_datum_list c n as]
end

private theorem mettaLift_closed_datum (c n : Nat) (a : Atom) :
    mettaLift c n (mettaDatum a) = mettaDatum a :=
  mettaLift_closed_datum_aux c n a

mutual
  private theorem mettaSubst_closed_datum_aux (σ : Nat → MeTTaTerm) : ∀ a : Atom,
      mettaSubst σ (mettaAbstractOver [] a) = mettaAbstractOver [] a
    | .var x => by simp [mettaAbstractOver, mettaReference, BoundOperands.locate, mettaSubst]
    | .symbol _ | .grounded _ => rfl
    | .expression xs => by
      simp only [mettaAbstractOver, mettaSubst, mettaSubst_closed_datum_list σ xs]

  private theorem mettaSubst_closed_datum_list (σ : Nat → MeTTaTerm) : ∀ xs : List Atom,
      mettaSubstList σ (mettaAbstractList [] xs) = mettaAbstractList [] xs
    | [] => rfl
    | a :: as => by
      simp only [mettaAbstractList, mettaSubstList, mettaSubst_closed_datum_aux σ a,
        mettaSubst_closed_datum_list σ as]
end

private theorem mettaSubst_closed_datum (σ : Nat → MeTTaTerm) (a : Atom) :
    mettaSubst σ (mettaDatum a) = mettaDatum a :=
  mettaSubst_closed_datum_aux σ a

mutual
  private theorem mettaSubst_applied (σ : Subst) : ∀ a : Atom,
      mettaSubst (fun i => (σ.map fun b => mettaDatum b.2)[i]?.getD (.bvar (i - σ.length)))
        (mettaAbstractOver (BoundOperands.names σ) a) =
        mettaDatum (applySubst σ a)
    | .var x => by
      simp only [mettaAbstractOver, mettaReference, applySubst]
      have hlu := BoundOperands.lookup σ x
      cases hloc : BoundOperands.locate x (BoundOperands.names σ) with
      | none =>
        have habs : σ.lookup x = none := by
          rw [hloc] at hlu
          cases h : σ.lookup x <;> simp_all
        simp [habs, mettaSubst, mettaDatum, mettaAbstractOver, mettaReference, BoundOperands.locate]
      | some i =>
        have hi : i < σ.length := by simpa [BoundOperands.names] using BoundOperands.in_range hloc
        rw [hloc, Option.bind_some, BoundOperands.values, List.getElem?_map,
          List.getElem?_eq_getElem hi] at hlu
        obtain ⟨v, hv, heq⟩ := Option.map_eq_some_iff.mp hlu.symm
        have hv_eq : v = σ[i].2 := BoundOperands.datum_injective heq
        subst hv_eq
        simp only [mettaSubst, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
          Option.getD_some, hv]
    | .symbol _ | .grounded _ => rfl
    | .expression xs => by
      change MeTTaTerm.expr (mettaSubstList _ (mettaAbstractList (BoundOperands.names σ) xs)) =
        MeTTaTerm.expr (mettaAbstractList [] (applySubst.applySubstList σ xs))
      exact congrArg MeTTaTerm.expr (mettaSubst_applied_list σ xs)

  private theorem mettaSubst_applied_list (σ : Subst) : ∀ xs : List Atom,
      mettaSubstList (fun i => (σ.map fun b => mettaDatum b.2)[i]?.getD (.bvar (i - σ.length)))
        (mettaAbstractList (BoundOperands.names σ) xs) =
        mettaAbstractList [] (applySubst.applySubstList σ xs)
    | [] => rfl
    | a :: as => by
      simp only [mettaAbstractList, mettaSubstList, applySubst.applySubstList,
        mettaSubst_applied σ a, mettaSubst_applied_list σ as]
      rfl
end

private theorem mettaSourceReduces_call_left {d : Nat} {f g : MeTTaTerm} (a : MeTTaTerm)
    (h : SourceReduces mettaHeadService () d f g) :
    SourceReduces mettaHeadService () d (.call f a) (.call g a) := by
  induction h with
  | refl => exact .refl
  | @tail y z _ hyz ih =>
    exact .tail ih (mettaHeadService.sourceStep_app_cong () d y z a hyz)

private theorem mettaSourceReduces_enclose_spine {d : Nat} :
    ∀ (xs : List String) (vals : List Atom) (body : MeTTaTerm),
      xs.length = vals.length →
      SourceReduces mettaHeadService () d
        (mettaAppSpine (mettaEnclose xs.reverse body) (vals.map mettaDatum).reverse)
        (mettaSubst (fun i => (vals.map mettaDatum)[i]?.getD (.bvar (i - vals.length))) body)
  | [], [], body, _ => by
    simp only [List.reverse_nil, mettaEnclose, List.map_nil, mettaAppSpine, applySpineTerm_nil,
      List.length_nil]
    have hid : mettaSubst (fun i => ([] : List MeTTaTerm)[i]?.getD (.bvar (i - 0))) body = body := by
      have : (fun i => ([] : List MeTTaTerm)[i]?.getD (.bvar (i - 0))) = MeTTaTerm.bvar := by
        funext i; simp
      rw [this]
      exact mettaSyntax.subst_id body
    rw [hid]
  | x :: xs, v :: vals, body, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have hrev_x : (x :: xs).reverse = xs.reverse ++ [x] := List.reverse_cons
    have hrev_v : ((v :: vals).map mettaDatum).reverse =
        (vals.map mettaDatum).reverse ++ [mettaDatum v] := by
      simp [List.map_cons, List.reverse_cons]
    have hEncl : ∀ (ys : List String) (y : String) (b : MeTTaTerm),
        mettaEnclose (ys ++ [y]) b = mettaEnclose ys (.bind y b) := by
      intro ys y b
      induction ys with
      | nil => rfl
      | cons z zs ih => simp [mettaEnclose, ih]
    rw [hrev_x, hrev_v, hEncl]
    have hsp : mettaAppSpine (mettaEnclose xs.reverse (.bind x body))
        ((vals.map mettaDatum).reverse ++ [mettaDatum v]) =
        .call (mettaAppSpine (mettaEnclose xs.reverse (.bind x body)) (vals.map mettaDatum).reverse)
          (mettaDatum v) := by
      simp only [mettaAppSpine, applySpineTerm_append, applySpineTerm_cons, applySpineTerm_nil]
      rfl
    rw [hsp]
    have hlhs := mettaSourceReduces_call_left (mettaDatum v)
      (mettaSourceReduces_enclose_spine (d := d) xs vals (.bind x body) hlen)
    have hbeta : mettaHeadService.sourceStep () d
        (.call (mettaSubst (fun i => (vals.map mettaDatum)[i]?.getD (.bvar (i - vals.length)))
          (.bind x body)) (mettaDatum v)) =
        some (mettaSubst (fun i => ((v :: vals).map mettaDatum)[i]?.getD (.bvar (i - (v :: vals).length)))
          body) := by
      change mettaSourceStep () d (.call (.bind x _) (mettaDatum v)) = _
      simp only [mettaSourceStep, BindingSyntax.inst0]
      congr 1
      change mettaSyntax.subst _ (mettaSyntax.subst _ body) = _
      rw [mettaSyntax.subst_comp]
      apply mettaSyntax.subst_congr
      intro i
      cases i with
      | zero => rfl
      | succ j =>
        simp only [upN, Nat.not_lt_zero, Nat.succ_lt_succ_iff, ↓reduceIte, Nat.add_sub_cancel,
          List.map_cons, List.getElem?_cons_succ, List.length_cons]
        cases hget : (vals.map mettaDatum)[j]? with
        | none =>
          have hge : vals.length ≤ j := by
            rw [List.getElem?_eq_none_iff, List.length_map] at hget; exact hget
          simp only [Option.getD_none, mettaLift, Nat.not_lt_zero, ↓reduceIte,
            mettaSyntax, mettaSubst, BindingSyntax.singleSubst, Nat.zero_add]
          congr 1; omega
        | some a =>
          simp only [Option.getD_some]
          obtain ⟨a₀, _, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hget)
          change mettaSubst _ (mettaLift 0 1 (mettaDatum a₀)) = mettaDatum a₀
          rw [mettaLift_closed_datum 0 1 a₀, mettaSubst_closed_datum]
    exact Relation.ReflTransGen.trans hlhs (.single hbeta)

/-- **Full PeTTa `|->` bridge (`Places.Whnf` ↔ `OperandMachine`):**
evaluating a compiled PeTTa operand telescope applied to caller payloads via
zero-materialization `runWhnf mettaHeadService` terminates with a WHNF `Place`
whose `toBoundTree` denotation equals `BoundOperands.datum (applySubst σ a)`,
agreeing identically with `OperandMachine.enter` (`correct`), `run` (`run_eq`),
and `ScopedApplication.graft` (`graft_eq`). -/
theorem mettaRunWhnf_operand_agrees_operandMachine (σ : Subst) (a : Atom) (d : Nat) :
    let p : Place MeTTaTerm MeTTaHead :=
      .clos (mettaAppSpine (mettaCompile (BoundOperands.names σ) a)
        ((σ.map fun b => mettaDatum b.2).reverse)) [] d
    ∃ fuel w,
      runWhnf mettaHeadService () d fuel p = some w ∧
      Places.denoteAt mettaBacking () d w = mettaDatum (applySubst σ a) ∧
      toBoundTree (Places.denoteAt mettaBacking () d w) = BoundOperands.datum (applySubst σ a) ∧
      (BoundOperands.enter σ a).map BoundOperands.signature.language.readback =
        some (toBoundTree (Places.denoteAt mettaBacking () d w)) ∧
      BoundOperands.read (toBoundTree (Places.denoteAt mettaBacking () d w)) =
        BoundOperands.run σ a := by
  intro p
  have hp : p.Valid mettaSyntax d :=
    ⟨by rw [Place.wf_clos]; exact ⟨Nat.le_refl d, fun _ h => nomatch h⟩,
     by rw [Place.wellShaped_clos]; intro _ h; exact nomatch h⟩
  have hden : Places.denoteAt mettaBacking () d p =
      mettaAppSpine (mettaCompile (BoundOperands.names σ) a)
        ((σ.map fun b => mettaDatum b.2).reverse) := by
    rw [denoteAt_clos]
    exact (mettaSyntax.subst_congr (fun i => by simp) _).trans (mettaSyntax.subst_id _)
  have hred : SourceReduces mettaHeadService () d (Places.denoteAt mettaBacking () d p)
      (mettaDatum (applySubst σ a)) := by
    rw [hden, mettaCompile]
    have hlen : (BoundOperands.names σ).length = (σ.map Prod.snd).length := by
      simp [BoundOperands.names]
    have hmap : ((σ.map Prod.snd).map mettaDatum) = σ.map (fun b => mettaDatum b.2) := by
      simp [List.map_map, Function.comp_def]
    have hr := mettaSourceReduces_enclose_spine (d := d) (BoundOperands.names σ)
      (σ.map Prod.snd) (mettaAbstractOver (BoundOperands.names σ) a) hlen
    rw [hmap, List.length_map, mettaSubst_applied] at hr
    exact hr
  obtain ⟨fuel, w, hrun, _, hdw⟩ :=
    whnfPlace_complete mettaHeadService () d hp hred (mettaDatum_whnf d (applySubst σ a))
  refine ⟨fuel, w, hrun, hdw, ?_, ?_, ?_⟩
  · rw [hdw, toBoundTree_mettaDatum]
  · rw [hdw, toBoundTree_mettaDatum]; exact BoundOperands.correct σ a
  · rw [hdw, toBoundTree_mettaDatum, BoundOperands.read_datum, BoundOperands.run_eq]

/-! ### 2.4 HE `let*` / `do` / Lexical Scope Bridge (`SequencingForms`) -/

/-- Compile a sequential HE `let*` binding chain `[(x₁, e₁), …, (xₙ, eₙ)]` with
final body `body` into nested `.letBind` terms (`ζ`-redexes) with lexical
shadowing. -/
def compileLetStar (scope : List String) : List (String × Atom) → Atom → MeTTaTerm
  | [], body => mettaAbstractOver scope body
  | (x, rhs) :: rest, body => .letBind x (mettaAbstractOver scope rhs) (compileLetStar (x :: scope) rest body)

/-- Reference deterministic evaluation of a lexical `let*` chain on `Atom`s. -/
def evalLetStarAtom (σ : Subst) : List (String × Atom) → Atom → Atom
  | [], body => applySubst σ body
  | (x, rhs) :: rest, body => evalLetStarAtom ((x, applySubst σ rhs) :: σ) rest body

/-- Corresponding deterministic `SequencingForms.Stmt List Atom` block (every
binding is a single-answer `.bind` statement). -/
def letStarStmts (scope : List String) :
    List (String × Atom) → List (SequencingForms.Stmt List Atom)
  | [] => []
  | (x, rhs) :: rest =>
    .bind (fun env => [applySubst (scope.zip env) rhs]) :: letStarStmts (x :: scope) rest

theorem letStarStmts_deterministic (scope : List String) (bs : List (String × Atom)) :
    ∀ s ∈ letStarStmts scope bs, s.Deterministic := by
  induction bs generalizing scope with
  | nil => intro _ h; cases h
  | cons b rest ih =>
    rcases b with ⟨x, rhs⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hmem
    · intro env; simp
    · exact ih (x :: scope) s hmem

private theorem names_zip_snd (σ : Subst) :
    (BoundOperands.names σ).zip (σ.map Prod.snd) = σ := by
  induction σ with
  | nil => rfl
  | cons p ps ih =>
    cases p
    simp only [BoundOperands.names, List.map_cons, List.zip_cons_cons]
    exact congrArg _ ih

theorem runDo_letStarStmts_eq (σ : Subst) (bs : List (String × Atom)) (body : Atom) :
    SequencingForms.runDo (letStarStmts (BoundOperands.names σ) bs)
      (fun env => [applySubst (((bs.map Prod.fst).reverse ++ BoundOperands.names σ).zip env) body])
      (σ.map Prod.snd) =
      [evalLetStarAtom σ bs body] := by
  induction bs generalizing σ with
  | nil =>
    simp [letStarStmts, SequencingForms.runDo, evalLetStarAtom, names_zip_snd]
  | cons b rest ih =>
    rcases b with ⟨x, rhs⟩
    simp only [letStarStmts, SequencingForms.runDo, List.bind_eq_flatMap,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, names_zip_snd, evalLetStarAtom]
    have hih := ih ((x, applySubst σ rhs) :: σ)
    simpa [BoundOperands.names, List.reverse_cons, List.append_assoc] using hih

private theorem mettaSubst_compileLetStar (σ : Subst) (bs : List (String × Atom)) (body : Atom) :
    SourceReduces mettaHeadService () 0
      (mettaSubst (fun i => (σ.map fun b => mettaDatum b.2)[i]?.getD (.bvar (i - σ.length)))
        (compileLetStar (BoundOperands.names σ) bs body))
      (mettaDatum (evalLetStarAtom σ bs body)) := by
  induction bs generalizing σ with
  | nil =>
    simp only [compileLetStar, evalLetStarAtom]
    rw [mettaSubst_applied]
  | cons b rest ih =>
    rcases b with ⟨x, rhs⟩
    simp only [compileLetStar, mettaSubst, mettaSubst_applied, evalLetStarAtom]
    have hzeta : mettaHeadService.sourceStep () 0
        (.letBind x (mettaDatum (applySubst σ rhs))
          (mettaSubst (upN mettaLift MeTTaTerm.bvar 1
            (fun i => (σ.map fun b => mettaDatum b.2)[i]?.getD (.bvar (i - σ.length))))
            (compileLetStar (x :: BoundOperands.names σ) rest body))) =
        some (mettaSubst (fun i => (((x, applySubst σ rhs) :: σ).map fun b => mettaDatum b.2)[i]?.getD
          (.bvar (i - ((x, applySubst σ rhs) :: σ).length)))
          (compileLetStar (BoundOperands.names ((x, applySubst σ rhs) :: σ)) rest body)) := by
      change mettaSourceStep () 0 (.letBind x _ _) = _
      simp only [mettaSourceStep, BindingSyntax.inst0]
      congr 1
      change mettaSyntax.subst _ (mettaSyntax.subst _ _) = _
      rw [mettaSyntax.subst_comp]
      apply mettaSyntax.subst_congr
      intro i
      cases i with
      | zero => rfl
      | succ j =>
        simp only [upN, Nat.not_lt_zero, Nat.succ_lt_succ_iff, ↓reduceIte, Nat.add_sub_cancel,
          List.map_cons, List.getElem?_cons_succ, List.length_cons]
        cases hget : (σ.map fun b => mettaDatum b.2)[j]? with
        | none =>
          have hge : σ.length ≤ j := by
            rw [List.getElem?_eq_none_iff, List.length_map] at hget; exact hget
          simp only [Option.getD_none, mettaLift, Nat.not_lt_zero, ↓reduceIte,
            mettaSyntax, mettaSubst, BindingSyntax.singleSubst, Nat.zero_add]
          congr 1; omega
        | some a =>
          simp only [Option.getD_some]
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hget)
          change mettaSubst _ (mettaLift 0 1 (mettaDatum p.2)) = mettaDatum p.2
          rw [mettaLift_closed_datum 0 1 p.2, mettaSubst_closed_datum]
    exact .head hzeta (ih ((x, applySubst σ rhs) :: σ))

/-- **Full HE `let*` / `do` bridge (`Places.Whnf` ↔ `SequencingForms`):**
running zero-materialization `runWhnf mettaHeadService` on a compiled `let*`
chain produces a WHNF `Place` whose denoted `Atom` agrees identically with:
* `SequencingForms.runDo` (monadic `do` block),
* `SequencingForms.letStar` (via `do_is_letStar`), and
* `SequencingForms.runDoCommitted` (via `committed_eq_bag_of_deterministic`). -/
theorem mettaRunWhnf_letStar_agrees_sequencingForms (bs : List (String × Atom)) (body : Atom) :
    let p : Place MeTTaTerm MeTTaHead := .clos (compileLetStar [] bs body) [] 0
    let stmts := letStarStmts [] bs
    let ret : List Atom → List Atom := fun env => [applySubst ((bs.map Prod.fst).reverse.zip env) body]
    ∃ fuel w,
      runWhnf mettaHeadService () 0 fuel p = some w ∧
      Places.denoteAt mettaBacking () 0 w = mettaDatum (evalLetStarAtom [] bs body) ∧
      SequencingForms.runDo stmts ret [] = [evalLetStarAtom [] bs body] ∧
      SequencingForms.letStar (stmts.map SequencingForms.Stmt.toBinding) ret [] =
        [evalLetStarAtom [] bs body] ∧
      SequencingForms.runDoCommitted stmts ret [] = [evalLetStarAtom [] bs body] := by
  intro p stmts ret
  have hp : p.Valid mettaSyntax 0 :=
    ⟨by rw [Place.wf_clos]; exact ⟨Nat.le_refl 0, fun _ h => nomatch h⟩,
     by rw [Place.wellShaped_clos]; intro _ h; exact nomatch h⟩
  have hden : Places.denoteAt mettaBacking () 0 p = compileLetStar [] bs body := by
    rw [denoteAt_clos]
    exact (mettaSyntax.subst_congr (fun i => by simp) _).trans (mettaSyntax.subst_id _)
  have hred : SourceReduces mettaHeadService () 0 (Places.denoteAt mettaBacking () 0 p)
      (mettaDatum (evalLetStarAtom [] bs body)) := by
    rw [hden]
    have h0 := mettaSubst_compileLetStar [] bs body
    have hid : mettaSubst (fun i => (([] : Subst).map fun b => mettaDatum b.2)[i]?.getD
        (.bvar (i - ([] : Subst).length))) (compileLetStar (BoundOperands.names []) bs body) =
        compileLetStar [] bs body := by
      have : (fun i => (([] : Subst).map fun b => mettaDatum b.2)[i]?.getD
          (.bvar (i - ([] : Subst).length))) = MeTTaTerm.bvar := by funext i; simp
      rw [this]
      exact mettaSyntax.subst_id _
    rwa [hid] at h0
  obtain ⟨fuel, w, hrun, _, hdw⟩ :=
    whnfPlace_complete mettaHeadService () 0 hp hred (mettaDatum_whnf 0 _)
  have hdo : SequencingForms.runDo stmts ret [] = [evalLetStarAtom [] bs body] := by
    simpa [stmts, ret, BoundOperands.names] using runDo_letStarStmts_eq [] bs body
  refine ⟨fuel, w, hrun, hdw, hdo, ?_, ?_⟩
  · rw [← SequencingForms.do_is_letStar]; exact hdo
  · rw [SequencingForms.committed_eq_bag_of_deterministic stmts (letStarStmts_deterministic [] bs)]
    exact hdo

/-- **Lexical scope agreement (`let*` ↔ `SequencingForms.letLex`):**
on an integer binding chain `[(x₁, n₁), …, (xₖ, nₖ)]`, evaluating
`compileLetStar` via `runWhnf mettaHeadService` shadows rebindings identically
to `SequencingForms.letLex` (agreeing with `SequencingForms.letUnify` on fresh
names via `lexical_eq_unify_of_fresh`, and differing when a name is rebound). -/
def runLetLexChain (xs : List (String × Int)) (q : String) (env : SequencingForms.Env) : List Int :=
  match xs with
  | [] => SequencingForms.get q env
  | (x, n) :: rest => SequencingForms.letLex x n (runLetLexChain rest q) env

theorem runLetLexChain_eq_lookup (xs : List (String × Int)) (q : String)
    (env : SequencingForms.Env) :
    runLetLexChain xs q env = ((xs.reverse ++ env).lookup q).toList := by
  induction xs generalizing env with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨x, n⟩
    simp only [runLetLexChain, SequencingForms.letLex, ih, List.reverse_cons, List.append_assoc,
      List.singleton_append]

theorem evalLetStarAtom_ints_eq_letLex (xs : List (String × Int)) (q : String) :
    evalLetStarAtom [] (xs.map fun p => (p.1, SequencingForms.num p.2)) (.var q) =
      match (xs.reverse.lookup q) with
      | some n => SequencingForms.num n
      | none => .var q := by
  have hgen : ∀ (σ : Subst),
      evalLetStarAtom σ (xs.map fun p => (p.1, SequencingForms.num p.2)) (.var q) =
        applySubst ((xs.map fun p => (p.1, SequencingForms.num p.2)).reverse ++ σ) (.var q) := by
    induction xs with
    | nil => intro σ; rfl
    | cons p rest ih =>
      intro σ
      rcases p with ⟨x, n⟩
      simp only [List.map_cons, evalLetStarAtom, applySubst, SequencingForms.num,
        List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ih ((x, SequencingForms.num n) :: σ)
  rw [hgen [], List.append_nil, applySubst]
  have hlu : ∀ (ys : List (String × Int)),
      Mettapedia.Languages.ProcessCalculi.MORK.Subst.lookup
          (ys.map fun p => (p.1, SequencingForms.num p.2)) q =
        (ys.lookup q).map SequencingForms.num := by
    intro ys
    induction ys with
    | nil => rfl
    | cons p ps ih =>
      rcases p with ⟨x, n⟩
      by_cases h : x = q
      · subst h
        simp [Mettapedia.Languages.ProcessCalculi.MORK.Subst.lookup, List.lookup]
      · have hne1 : (x == q) = false := beq_false_of_ne h
        have hne2 : (q == x) = false := beq_false_of_ne (Ne.symm h)
        simp only [Mettapedia.Languages.ProcessCalculi.MORK.Subst.lookup, List.map_cons,
          List.find?_cons, hne1, List.lookup, hne2] at ih ⊢
        exact ih
  rw [← List.map_reverse, hlu]
  cases xs.reverse.lookup q <;> rfl

/-- **Quoted vs Evaluated Separation Theorem:** zero-copy `eqPlaceAt` separates
an unevaluated PeTTa `|->` redex from its evaluated value (respecting quotation),
while `runWhnf mettaHeadService` reduces the redex to a WHNF `Place` equal to
the value under `eqPlaceAt`. -/
theorem metta_quoted_vs_evaluated_separated :
    let pRedex : Place MeTTaTerm MeTTaHead :=
      .clos (.call (.bind "x" (.bvar 0)) (.sym "alpha")) [] 0
    let pVal : Place MeTTaTerm MeTTaHead := .clos (.sym "alpha") [] 0
    eqPlaceAt mettaBacking () 0 pRedex 0 pVal = false ∧
    ∃ fuel w, runWhnf mettaHeadService () 0 fuel pRedex = some w ∧
      eqPlaceAt mettaBacking () 0 w 0 pVal = true := by
  intro pRedex pVal
  have hpr : pRedex.Valid mettaSyntax 0 :=
    ⟨by rw [Place.wf_clos]; exact ⟨Nat.le_refl 0, fun _ h => nomatch h⟩,
     by rw [Place.wellShaped_clos]; intro _ h; exact nomatch h⟩
  have hpv : pVal.Valid mettaSyntax 0 :=
    ⟨by rw [Place.wf_clos]; exact ⟨Nat.le_refl 0, fun _ h => nomatch h⟩,
     by rw [Place.wellShaped_clos]; intro _ h; exact nomatch h⟩
  have hdr : Places.denoteAt mettaBacking () 0 pRedex =
      .call (.bind "x" (.bvar 0)) (.sym "alpha") := by
    rw [denoteAt_clos]; rfl
  have hdv : Places.denoteAt mettaBacking () 0 pVal = .sym "alpha" := by
    rw [denoteAt_clos]; rfl
  have hneq : eqPlaceAt mettaBacking () 0 pRedex 0 pVal = false := by
    cases h : eqPlaceAt mettaBacking () 0 pRedex 0 pVal with
    | false => rfl
    | true =>
      have heq := (eqPlaceAt_iff mettaBacking () hpr.1 hpr.2 hpv.1 hpv.2).mp h
      rw [hdr, hdv] at heq; cases heq
  have hstep : mettaHeadService.sourceStep () 0
      (.call (.bind "x" (.bvar 0)) (.sym "alpha")) = some (.sym "alpha") := rfl
  have hred : SourceReduces mettaHeadService () 0
      (Places.denoteAt mettaBacking () 0 pRedex) (.sym "alpha") := by
    rw [hdr]; exact .single hstep
  have hwhnf : mettaHeadService.sourceStep () 0 (.sym "alpha") = none := rfl
  obtain ⟨fuel, w, hrun, hw, hdw⟩ := whnfPlace_complete mettaHeadService () 0 hpr hred hwhnf
  have heq : eqPlaceAt mettaBacking () 0 w 0 pVal = true :=
    (eqPlaceAt_iff mettaBacking () hw.1 hw.2 hpv.1 hpv.2).mpr (by rw [hdw, hdv])
  exact ⟨hneq, fuel, w, hrun, heq⟩

end MeTTaInst

/-! ## Section 3: Family 3 — Transform / `Thinnings.Store` / `DelayedBindingTrees` / `SpaceFileTerms` (`TransformInst`)

Instantiates the shared `Places` layer across all three Transform-ecosystem
representations in `Mettapedia`:
1. **Canonical co-de-Bruijn `Thinnings.Store`** (`thinningsStoreBacking` from
   `Places/Match.lean`): proves exact agreement of `Places.matchPlace` with
   `Thinnings.matchR` (including arbitrarily nested binders) and exact
   pointer-equality correspondence `eqPlaceAt = true ↔ r₁ = r₂`.
2. **`DelayedBindingTrees` & `BindingTreeImages`**: bridges `Place.clos` over
   `termBacking H` to `Delayed.BindingTrees.fill`, `ScopedApplication.graft`,
   and `BindingTreeImages.machine.compareWith` (and `placeImageMachine`).
3. **Serialized flat offset-backed `SpaceFileBuffer` (`spaceFileSyntax` +
   `spaceFileBacking`)**: flat 3-word-stride `Array Nat` file buffer with
   strictly forward offsets and well-founded rank `words.size - 3 * idx`,
   proving lossless serialization roundtrip, zero-copy slot readback of
   `SpaceFileTerms.encode`, alpha-invariant `eqPlaceAt` via
   `SpaceFileTerms.encode_alpha_invariant`, and file-backed `matchPlace`. -/

namespace TransformInst

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources
open Mettapedia.Machines.Delayed.BindingTrees
open Mettapedia.Machines.ImageAgreement
open TermBridge

/-! ### 3.1 `Thinnings.Store` Bridge (`thinningsStoreBacking` ↔ `Thinnings.Matching`) -/

section ThinningsBridge

variable {H V : Type}

/-- Wrap a `Thinnings.Ref` as a root `Place` over `thinningsStoreBacking H`. -/
def placeOfRef (r : Ref) : Place Ref H := .clos r [] 0

theorem placeOfRef_wf (r : Ref) : (placeOfRef (H := H) r).WF 0 := by
  rw [placeOfRef, Place.wf_clos]
  exact ⟨Nat.le_refl 0, fun _ h => nomatch h⟩

/-- Denoting `placeOfRef r` through `thinningsStoreBacking H` recovers
`Thinnings.unfold St.1 r` exactly. -/
theorem denoteAt_thinnings_placeOfRef (St : { St : Store H // Canonical St }) (r : Ref) :
    Places.denoteAt (thinningsStoreBacking H) St 0 (placeOfRef r) = unfold St.1 r := by
  rw [placeOfRef, denoteAt_clos]
  exact ((termBindingSyntax H).subst_congr (fun i => by simp) _).trans
    ((termBindingSyntax H).subst_id _)

/-- Lift a reference substitution `Subst V Ref` into a `Place` substitution. -/
def placeSubstOfRefs (σ : Subst V Ref) : Subst V (Nat × Place Ref H) :=
  fun v => (σ v).map fun r => (0, placeOfRef r)

theorem substWF_placeSubstOfRefs (σ : Subst V Ref) : SubstWF (placeSubstOfRefs (H := H) σ) := by
  intro v d p hp
  simp only [placeSubstOfRefs, Option.map_eq_some_iff] at hp
  obtain ⟨r, _, hpair⟩ := hp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  exact placeOfRef_wf r

theorem denoteSubst_thinnings_placeSubstOfRefs (St : { St : Store H // Canonical St })
    (σ : Subst V Ref) :
    denoteSubst (thinningsStoreBacking H) St (placeSubstOfRefs σ) = unfoldSubst St.1 σ := by
  funext v
  simp only [denoteSubst, placeSubstOfRefs, unfoldSubst, Option.map_map, Function.comp_def,
    denoteAt_thinnings_placeOfRef]

/-- **Pointer-equality bridge on canonical `Thinnings.Store`:** zero-copy
`eqPlaceAt` on `placeOfRef` agrees iff the canonical references are identical. -/
theorem eqPlaceAt_thinnings_iff_ref_eq [DecidableEq H]
    (St : { St : Store H // Canonical St }) {r₁ r₂ : Ref}
    (hr₁ : CanonRef St.1 r₁) (hr₂ : CanonRef St.1 r₂) :
    eqPlaceAt (thinningsStoreBacking H) St 0 (placeOfRef r₁) 0 (placeOfRef r₂) = true ↔
      r₁ = r₂ := by
  rw [eqPlaceAt_iff (thinningsStoreBacking H) St
      (placeOfRef_wf r₁) (place_wellShaped_term _)
      (placeOfRef_wf r₂) (place_wellShaped_term _),
    denoteAt_thinnings_placeOfRef, denoteAt_thinnings_placeOfRef,
    unfold_eq_iff St.2 hr₁ hr₂]

/-- **Full matcher agreement (`Places.matchPlace` ↔ `Thinnings.matchR`):**
running zero-materialization `Places.matchPlace` over `thinningsStoreBacking H`
agrees identically with `Thinnings.matchR` for every pattern `pat : TreePat H V`
(including binders and non-linear repeated variables). -/
theorem matchPlace_thinnings_agrees_matchR [DecidableEq H] [DecidableEq V]
    (St : { St : Store H // Canonical St }) (pat : TreePat H V)
    (σ : Subst V Ref) (r : Ref) (hσ : CanonSubst St.1 σ) (hr : CanonRef St.1 r) :
    (matchPlace (thinningsStoreBacking H) St 0 pat (placeSubstOfRefs σ) (placeOfRef r)).map
        (denoteSubst (thinningsStoreBacking H) St) =
      (matchR pat St.1 σ r).map (unfoldSubst St.1) := by
  rw [matchPlace_commutes (thinningsStoreBacking H) St 0 pat (placeSubstOfRefs σ) (placeOfRef r)
      (substWF_placeSubstOfRefs σ) (placeOfRef_wf r),
    denoteSubst_thinnings_placeSubstOfRefs, denoteAt_thinnings_placeOfRef,
    (matchR_spec pat St.1 σ r St.2 hσ hr).2]

end ThinningsBridge

/-! ### 3.2 `DelayedBindingTrees` & `BindingTreeImages` Bridge -/

section DelayedTreesBridge

variable {H : Type}

/-- **Bridge `termClosPlace` ↔ `ScopedApplication.graft`:** on any body
supported by `ρ.length` slots, contextual graft equals `denoteAt` of the
zero-copy `Place` closure `termClosPlace t ρ 0`. -/
theorem denoteAt_termClosPlace_eq_scopedGraft (ρ : List (Term H)) (t : Term H)
    (hsupp : Term.supportedAt ρ.length t = true) :
    ScopedApplication.graft ρ.length ρ t =
      some (Places.denoteAt (termBacking H) () 0 (termClosPlace t ρ 0)) := by
  rw [denoteAt_termClosPlace, fill_graft ρ t hsupp]

/-- **Bridge `Places.eqPlaceAt` ↔ `BindingTreeImages.machine.compareWith`:**
zero-copy `eqPlaceAt` over `termBacking H` decides the exact same closure
equality as `Delayed.BindingTrees.Images.decision`. -/
theorem eqPlaceAt_iff_bindingTreeImages_decision [DecidableEq H]
    (x y : Term H) (σ τ : Array (Term H)) (limit : Nat) :
    eqPlaceAt (termBacking H) () 0 (termClosPlace x σ.toList.reverse 0)
      0 (termClosPlace y τ.toList.reverse 0) = true ↔
      Images.machine.compareWith Images.same limit (Binders.start x σ) (Binders.start y τ) = true := by
  rw [eqPlaceAt_iff (termBacking H) ()
      (termClosPlace_wf x _ 0) (place_wellShaped_term _)
      (termClosPlace_wf y _ 0) (place_wellShaped_term _),
    denoteAt_termClosPlace, denoteAt_termClosPlace, Images.decision]

/-- **General `BinderImages.View` bridge:** zero-copy `eqPlaceAt` on
`placeOfBindersView` decides `Images.read v₁ = Images.read v₂` for arbitrary
`.apply` and `.lift` views at arbitrary depths. -/
theorem eqPlaceAt_placeOfBindersView_iff_read_eq [DecidableEq H]
    (v₁ v₂ : Binders.View (Term H)) :
    let p₁ := placeOfBindersView v₁
    let p₂ := placeOfBindersView v₂
    eqPlaceAt (termBacking H) () p₁.1 p₁.2 p₂.1 p₂.2 = true ↔
      Images.read v₁ = Images.read v₂ := by
  dsimp only
  rw [eqPlaceAt_iff (termBacking H) ()
      (placeOfBindersView_wf v₁) (place_wellShaped_term _)
      (placeOfBindersView_wf v₂) (place_wellShaped_term _),
    denoteAt_placeOfBindersView, denoteAt_placeOfBindersView]

/-- Embed a `Delayed.BindingTrees` closure as a bundled `WFPlace`. -/
def wfPlaceOfTermClos (x : Term H) (σ : Array (Term H)) : WFPlace (termBindingSyntax H) (Term H) :=
  ⟨0, termClosPlace x σ.toList.reverse 0, termClosPlace_wf x _ 0, place_wellShaped_term _⟩

/-- **Bridge `placeImageMachine` ↔ `BindingTreeImages.machine`:** within any
budget `limit ≥ termNodes (fill σ.toList.reverse 0 x)`, `placeImageMachine`
agrees iff `BindingTreeImages.machine.compareWith` accepts. -/
theorem placeImageMachine_agrees_iff_bindingTreeImages [DecidableEq H]
    (x y : Term H) (σ τ : Array (Term H)) (limit : Nat)
    (henough : termNodes (fill σ.toList.reverse 0 x) ≤ limit) :
    (placeImageMachine (termBacking H) ()).agrees limit
        (wfPlaceOfTermClos x σ) (wfPlaceOfTermClos y τ) = true ↔
      Images.machine.compareWith Images.same limit (Binders.start x σ) (Binders.start y τ) = true := by
  have hen : (termBindingSyntax H).nodes
      (Places.denoteAt (termBacking H) () 0 (termClosPlace x σ.toList.reverse 0)) ≤ limit := by
    rw [denoteAt_termClosPlace]; exact henough
  rw [placeImageMachine_bounded (termBacking H) () (x := wfPlaceOfTermClos x σ)
      (y := wfPlaceOfTermClos y τ) hen]
  simp only [wfPlaceOfTermClos, denoteAt_termClosPlace, Images.decision]

end DelayedTreesBridge

/-! ### 3.3 Serialized Flat Offset-Backed `SpaceFileBuffer` (`spaceFileBacking` over `SpaceFileTerms`) -/

/-- Alias for `Mettapedia.Machines.SpaceFileTerms.Tm` (disambiguating from
`Mettapedia.Machines.Tm`). -/
abbrev SFTm := SpaceFileTerms.Tm

/-- Operator heads for `SpaceFileTerms.Tm` (`var` is handled natively as `.bvar`). -/
inductive SpaceFileHead where
  | sym (s : Nat)
  | app
  deriving DecidableEq, Repr

/-- Arity discipline for `SpaceFileHead`: symbols are nullary, applications are binary. -/
def spaceFileValidShape : SpaceFileHead → List Nat → Prop
  | .sym _, bs => bs = []
  | .app, bs => bs = [0, 0]

def spaceFileSplit : SFTm → NodeForm SpaceFileHead SFTm
  | .var x => .bvar x
  | .sym s => .op (.sym s) []
  | .app f a => .op .app [(0, f), (0, a)]

def spaceFileMkNode : SpaceFileHead → List (Nat × SFTm) → SFTm
  | .sym s, _ => .sym s
  | .app, [(_, f), (_, a)] => .app f a
  | .app, _ => .app (.var 0) (.var 0)

def spaceFileNodes : SFTm → Nat
  | .var _ | .sym _ => 1
  | .app f a => spaceFileNodes f + spaceFileNodes a + 1

def spaceFileLift (c n : Nat) : SFTm → SFTm
  | .var x => .var (if x < c then x else x + n)
  | .sym s => .sym s
  | .app f a => .app (spaceFileLift c n f) (spaceFileLift c n a)

def spaceFileSubst (σ : Nat → SFTm) : SFTm → SFTm
  | .var x => σ x
  | .sym s => .sym s
  | .app f a => .app (spaceFileSubst σ f) (spaceFileSubst σ a)

/-- Variable substitution in `spaceFileSubst` equals `SpaceFileTerms.rename`. -/
theorem spaceFileSubst_var_eq_rename (r : Nat → Nat) : ∀ t : SFTm,
    spaceFileSubst (fun x => .var (r x)) t = SpaceFileTerms.rename r t
  | .sym _ => rfl
  | .var _ => rfl
  | .app f a => by
    simp only [spaceFileSubst, SpaceFileTerms.rename, spaceFileSubst_var_eq_rename r f,
      spaceFileSubst_var_eq_rename r a]

/-- Authentic `BindingSyntax` for `SpaceFileTerms.Tm` treating slots (`Tm.var`)
as native indices so `Place` environments perform zero-copy slot decoding. -/
def spaceFileSyntax : BindingSyntax SpaceFileHead SFTm where
  validShape := spaceFileValidShape
  mkVar := SpaceFileTerms.Tm.var
  mkNode := spaceFileMkNode
  split := spaceFileSplit
  split_injective := by
    intro a b h
    cases a <;> cases b <;> simp only [spaceFileSplit] at h
    · simp only [NodeForm.op.injEq, SpaceFileHead.sym.injEq] at h; rw [h.1]
    · cases h
    · cases h
    · cases h
    · cases h; rfl
    · cases h
    · cases h
    · cases h
    · simp only [NodeForm.op.injEq, List.cons.injEq, Prod.mk.injEq] at h
      exact congrArg₂ SpaceFileTerms.Tm.app h.2.1.2 h.2.2.1.2
  split_valid := by
    intro t h fs hs
    cases t <;> simp only [spaceFileSplit] at hs <;> cases hs
    all_goals simp [spaceFileValidShape]
  split_mkVar _ := rfl
  split_mkNode := by
    intro h fs hv
    cases h with
    | sym s =>
      simp only [spaceFileValidShape, List.map_eq_nil_iff] at hv
      subst hv; rfl
    | app =>
      simp only [spaceFileValidShape] at hv
      rcases fs with _ | ⟨⟨k₁, f⟩, _ | ⟨⟨k₂, a⟩, _ | _⟩⟩ <;> simp at hv
      obtain ⟨rfl, rfl⟩ := hv; rfl
  nodes := spaceFileNodes
  nodes_lt := by
    intro t
    cases t <;> simp [spaceFileSplit, NodeForm.fields, spaceFileNodes]
  lift := spaceFileLift
  subst := spaceFileSubst
  split_lift := by
    intro c n t
    cases t <;> simp [spaceFileLift, spaceFileSplit]
  split_subst := by
    intro σ t
    cases t <;> simp [spaceFileSubst, spaceFileSplit, upN]

/-- Flat 3-word-stride serialized space-file invariant: every application record
`[2, fIdx, aIdx]` at record index `idx` (word offset `3 * idx`) points strictly
forward to in-bounds child record indices (`idx < fIdx`, `3 * fIdx < words.size`,
`idx < aIdx`, `3 * aIdx < words.size`).

Record format at word offset `3 * idx`:
* `[0, s, 0]` = `.sym s`
* `[1, x, 0]` = `.var x`
* `[2, fIdx, aIdx]` = `.app (rec fIdx) (rec aIdx)`

Fixed 3-word stride makes tag positions (`3 * idx`) completely disjoint from
payload positions (`3 * idx + 1`, `3 * idx + 2`) for arbitrary `Nat` payloads. -/
def SpaceFileBuffer.WF (words : Array Nat) : Prop :=
  ∀ idx fIdx aIdx,
    words[3 * idx]? = some 2 →
    words[3 * idx + 1]? = some fIdx →
    words[3 * idx + 2]? = some aIdx →
    idx < fIdx ∧ 3 * fIdx < words.size ∧ idx < aIdx ∧ 3 * aIdx < words.size

/-- Flat serialized forward-offset buffer of `SpaceFileTerms.Tm` records. -/
structure SpaceFileBuffer where
  words : Array Nat
  wf : SpaceFileBuffer.WF words

/-- O(1) zero-materialization single-layer inspection directly over flat
`Array Nat` words. -/
def SpaceFileBuffer.inspect (buf : SpaceFileBuffer) (idx : Nat) :
    NodeForm SpaceFileHead Nat :=
  match buf.words[3 * idx]? with
  | some 0 => .op (.sym (buf.words[3 * idx + 1]?.getD 0)) []
  | some 1 => .bvar (buf.words[3 * idx + 1]?.getD 0)
  | some 2 =>
    match buf.words[3 * idx + 1]?, buf.words[3 * idx + 2]? with
    | some fIdx, some aIdx => .op .app [(0, fIdx), (0, aIdx)]
    | _, _ => .bvar 0
  | _ => .bvar 0

/-- Total well-founded denotation of a record at index `idx` in `buf`,
terminating by remaining word budget `buf.words.size - 3 * idx`. -/
def SpaceFileBuffer.denote (buf : SpaceFileBuffer) (idx : Nat) : SFTm :=
  match h0 : buf.words[3 * idx]? with
  | some 0 => .sym (buf.words[3 * idx + 1]?.getD 0)
  | some 1 => .var (buf.words[3 * idx + 1]?.getD 0)
  | some 2 =>
    match _h1 : buf.words[3 * idx + 1]?, _h2 : buf.words[3 * idx + 2]? with
    | some fIdx, some aIdx => .app (buf.denote fIdx) (buf.denote aIdx)
    | _, _ => .var 0
  | _ => .var 0
termination_by buf.words.size - 3 * idx
decreasing_by
  · have h := buf.wf idx fIdx aIdx h0 _h1 _h2; omega
  · have h := buf.wf idx fIdx aIdx h0 _h1 _h2; omega

/-- **File-backed `Backing` for `SpaceFileTerms.Tm`:** reads directly from flat
3-word-stride `Array Nat` records via O(1) `SpaceFileBuffer.inspect` with zero
intermediate AST materialization. -/
def spaceFileBacking : Backing spaceFileSyntax SpaceFileBuffer Nat where
  denoteNode := SpaceFileBuffer.denote
  inspect := SpaceFileBuffer.inspect
  inspect_sound buf idx := by
    rw [SpaceFileBuffer.inspect, SpaceFileBuffer.denote]
    cases h0 : buf.words[3 * idx]? with
    | none => rfl
    | some tag =>
      cases tag with
      | zero => rfl
      | succ tag₁ =>
        cases tag₁ with
        | zero => rfl
        | succ tag₂ =>
          cases tag₂ with
          | zero =>
            cases buf.words[3 * idx + 1]? <;> cases buf.words[3 * idx + 2]? <;> rfl
          | succ _ => rfl

/-- Number of 3-word records required to serialize a `SpaceFileTerms.Tm`. -/
def tmRecCount : SFTm → Nat
  | .sym _ => 1
  | .var _ => 1
  | .app f a => 1 + tmRecCount f + tmRecCount a

theorem tmRecCount_pos : ∀ t : SFTm, 1 ≤ tmRecCount t
  | .sym _ => Nat.le_refl 1
  | .var _ => Nat.le_refl 1
  | .app f a => by simp only [tmRecCount]; omega

/-- Pre-order 3-word-stride serializer starting at record index `baseRec`. -/
def encodeRecWords (baseRec : Nat) : SFTm → List Nat
  | .sym s => [0, s, 0]
  | .var x => [1, x, 0]
  | .app f a =>
    let fBase := baseRec + 1
    let aBase := baseRec + 1 + tmRecCount f
    [2, fBase, aBase] ++ encodeRecWords fBase f ++ encodeRecWords aBase a

theorem encodeRecWords_length (baseRec : Nat) : ∀ t : SFTm,
    (encodeRecWords baseRec t).length = 3 * tmRecCount t
  | .sym _ => rfl
  | .var _ => rfl
  | .app f a => by
    simp only [encodeRecWords, List.length_append, List.length_cons, List.length_nil,
      encodeRecWords_length, tmRecCount]
    omega

/-- Slice predicate asserting that `words` contains `ws` starting at word offset
`3 * baseRec`. -/
def RecSlice (words : Array Nat) (baseRec : Nat) (ws : List Nat) : Prop :=
  ∀ j (hj : j < ws.length), words[3 * baseRec + j]? = some ws[j]

theorem recSlice_append_left {words : Array Nat} {baseRec : Nat} {xs ys : List Nat}
    (h : RecSlice words baseRec (xs ++ ys)) : RecSlice words baseRec xs := by
  intro j hj
  have hlt : j < (xs ++ ys).length := by rw [List.length_append]; omega
  have hg := h j hlt
  rwa [List.getElem_append_left hj] at hg

theorem recSlice_append_right {words : Array Nat} {baseRec n : Nat} {xs ys : List Nat}
    (hlen : xs.length = 3 * n) (h : RecSlice words baseRec (xs ++ ys)) :
    RecSlice words (baseRec + n) ys := by
  intro j hj
  have hlt : xs.length + j < (xs ++ ys).length := by rw [List.length_append]; omega
  have hg := h (xs.length + j) hlt
  rw [List.getElem_append_right (Nat.le_add_right _ _)] at hg
  have hidx : 3 * (baseRec + n) + j = 3 * baseRec + (xs.length + j) := by omega
  rw [hidx]
  simpa [Nat.add_sub_cancel_left] using hg

theorem encodeRecWords_wf_slice (words : Array Nat) :
    ∀ (t : SFTm) (baseRec : Nat),
      RecSlice words baseRec (encodeRecWords baseRec t) →
      3 * (baseRec + tmRecCount t) ≤ words.size →
      ∀ idx fIdx aIdx,
        baseRec ≤ idx → idx < baseRec + tmRecCount t →
        words[3 * idx]? = some 2 →
        words[3 * idx + 1]? = some fIdx →
        words[3 * idx + 2]? = some aIdx →
        idx < fIdx ∧ 3 * fIdx < words.size ∧ idx < aIdx ∧ 3 * aIdx < words.size
  | .sym s, baseRec, hsl, _, idx, _, _, hlo, hhi, h0, _, _ => by
    have heq : idx = baseRec := by simp [tmRecCount] at hhi; omega
    subst heq
    have hw := hsl 0 (by simp [encodeRecWords])
    simp only [Nat.add_zero, encodeRecWords, List.getElem_cons_zero] at hw
    rw [hw] at h0; cases h0
  | .var x, baseRec, hsl, _, idx, _, _, hlo, hhi, h0, _, _ => by
    have heq : idx = baseRec := by simp [tmRecCount] at hhi; omega
    subst heq
    have hw := hsl 0 (by simp [encodeRecWords])
    simp only [Nat.add_zero, encodeRecWords, List.getElem_cons_zero] at hw
    rw [hw] at h0; cases h0
  | .app f a, baseRec, hsl, hsz, idx, fIdx, aIdx, hlo, hhi, h0, h1, h2 => by
    simp only [tmRecCount] at hsz hhi
    simp only [encodeRecWords, List.append_assoc] at hsl
    have hsl_hdr := recSlice_append_left hsl
    have hsl_tail := recSlice_append_right (n := 1) rfl hsl
    have hsl_f := recSlice_append_left hsl_tail
    have hsl_a := recSlice_append_right (n := tmRecCount f) (encodeRecWords_length _ f) hsl_tail
    have hpos_f := tmRecCount_pos f
    have hpos_a := tmRecCount_pos a
    by_cases hroot : idx = baseRec
    · subst hroot
      have hw1 := hsl_hdr 1 (by simp)
      have hw2 := hsl_hdr 2 (by simp)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hw1 hw2
      rw [hw1] at h1; cases Option.some.inj h1
      rw [hw2] at h2; cases Option.some.inj h2
      omega
    · by_cases hinf : idx < baseRec + 1 + tmRecCount f
      · exact encodeRecWords_wf_slice words f (baseRec + 1) hsl_f (by omega) idx fIdx aIdx
          (by omega) hinf h0 h1 h2
      · exact encodeRecWords_wf_slice words a (baseRec + 1 + tmRecCount f) hsl_a (by omega)
          idx fIdx aIdx (by omega) (by omega) h0 h1 h2

theorem SpaceFileBuffer.denote_sym (buf : SpaceFileBuffer) {idx s : Nat}
    (h0 : buf.words[3 * idx]? = some 0) (h1 : buf.words[3 * idx + 1]? = some s) :
    buf.denote idx = .sym s := by
  rw [SpaceFileBuffer.denote]
  split
  · simp [h1]
  · rename_i h; rw [h0] at h; cases h
  · rename_i h; rw [h0] at h; cases h
  · simp_all

theorem SpaceFileBuffer.denote_var (buf : SpaceFileBuffer) {idx x : Nat}
    (h0 : buf.words[3 * idx]? = some 1) (h1 : buf.words[3 * idx + 1]? = some x) :
    buf.denote idx = .var x := by
  rw [SpaceFileBuffer.denote]
  split
  · rename_i h; rw [h0] at h; cases h
  · simp [h1]
  · rename_i h; rw [h0] at h; cases h
  · simp_all

theorem SpaceFileBuffer.denote_app (buf : SpaceFileBuffer) {idx fIdx aIdx : Nat}
    (h0 : buf.words[3 * idx]? = some 2)
    (h1 : buf.words[3 * idx + 1]? = some fIdx)
    (h2 : buf.words[3 * idx + 2]? = some aIdx) :
    buf.denote idx = .app (buf.denote fIdx) (buf.denote aIdx) := by
  rw [SpaceFileBuffer.denote]
  split
  · rename_i h; rw [h0] at h; cases h
  · rename_i h; rw [h0] at h; cases h
  · split
    · rename_i hf ha; rw [h1] at hf; rw [h2] at ha
      cases Option.some.inj hf; cases Option.some.inj ha; rfl
    · rename_i h; exact absurd h2 (h fIdx aIdx h1)
  · simp_all

theorem encodeRecWords_denote_slice (buf : SpaceFileBuffer) :
    ∀ (t : SFTm) (baseRec : Nat),
      RecSlice buf.words baseRec (encodeRecWords baseRec t) →
      buf.denote baseRec = t
  | .sym s, baseRec, hsl => by
    have hw0 := hsl 0 (by simp [encodeRecWords])
    have hw1 := hsl 1 (by simp [encodeRecWords])
    simp only [Nat.add_zero, encodeRecWords, List.getElem_cons_zero, List.getElem_cons_succ] at hw0 hw1
    exact buf.denote_sym hw0 hw1
  | .var x, baseRec, hsl => by
    have hw0 := hsl 0 (by simp [encodeRecWords])
    have hw1 := hsl 1 (by simp [encodeRecWords])
    simp only [Nat.add_zero, encodeRecWords, List.getElem_cons_zero, List.getElem_cons_succ] at hw0 hw1
    exact buf.denote_var hw0 hw1
  | .app f a, baseRec, hsl => by
    simp only [encodeRecWords, List.append_assoc] at hsl
    have hsl_hdr := recSlice_append_left hsl
    have hsl_tail := recSlice_append_right (n := 1) rfl hsl
    have hsl_f := recSlice_append_left hsl_tail
    have hsl_a := recSlice_append_right (n := tmRecCount f) (encodeRecWords_length _ f) hsl_tail
    have hw0 := hsl_hdr 0 (by simp)
    have hw1 := hsl_hdr 1 (by simp)
    have hw2 := hsl_hdr 2 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at hw0 hw1 hw2
    rw [buf.denote_app hw0 hw1 hw2]
    exact congrArg₂ SpaceFileTerms.Tm.app
      (encodeRecWords_denote_slice buf f (baseRec + 1) hsl_f)
      (encodeRecWords_denote_slice buf a (baseRec + 1 + tmRecCount f) hsl_a)

/-- Serialize a list of `SpaceFileTerms.Tm` records sequentially into flat words,
returning `(words, rootRecordIndices, nextRecordIndex)`. -/
def encodeRecList (baseRec : Nat) : List SFTm → List Nat × List Nat × Nat
  | [] => ([], [], baseRec)
  | t :: ts =>
    let ws := encodeRecWords baseRec t
    let next := baseRec + tmRecCount t
    let r := encodeRecList next ts
    (ws ++ r.1, baseRec :: r.2.1, r.2.2)

theorem encodeRecList_props (baseRec : Nat) : ∀ ts : List SFTm,
    (encodeRecList baseRec ts).1.length = 3 * ((encodeRecList baseRec ts).2.2 - baseRec) ∧
    baseRec ≤ (encodeRecList baseRec ts).2.2 ∧
    (encodeRecList baseRec ts).2.1.length = ts.length
  | [] => by simp [encodeRecList]
  | t :: ts => by
    obtain ⟨ih1, ih2, ih3⟩ := encodeRecList_props (baseRec + tmRecCount t) ts
    simp only [encodeRecList, List.length_append, encodeRecWords_length, List.length_cons]
    exact ⟨by omega, by omega, by omega⟩

theorem encodeRecList_wf_slice (words : Array Nat) :
    ∀ (ts : List SFTm) (baseRec : Nat),
      RecSlice words baseRec (encodeRecList baseRec ts).1 →
      3 * (encodeRecList baseRec ts).2.2 ≤ words.size →
      ∀ idx fIdx aIdx,
        baseRec ≤ idx → idx < (encodeRecList baseRec ts).2.2 →
        words[3 * idx]? = some 2 →
        words[3 * idx + 1]? = some fIdx →
        words[3 * idx + 2]? = some aIdx →
        idx < fIdx ∧ 3 * fIdx < words.size ∧ idx < aIdx ∧ 3 * aIdx < words.size
  | [], baseRec, _, _, idx, _, _, hlo, hhi, _, _, _ => by
    simp only [encodeRecList] at hhi; omega
  | t :: ts, baseRec, hsl, hsz, idx, fIdx, aIdx, hlo, hhi, h0, h1, h2 => by
    obtain ⟨_, hp2, _⟩ := encodeRecList_props (baseRec + tmRecCount t) ts
    dsimp only [encodeRecList] at hsl hsz hhi
    have hsl_t := recSlice_append_left hsl
    have hsl_rest := recSlice_append_right (n := tmRecCount t) (encodeRecWords_length _ t) hsl
    by_cases ht : idx < baseRec + tmRecCount t
    · exact encodeRecWords_wf_slice words t baseRec hsl_t (by omega) idx fIdx aIdx hlo ht h0 h1 h2
    · exact encodeRecList_wf_slice words ts (baseRec + tmRecCount t) hsl_rest hsz idx fIdx aIdx
        (by omega) hhi h0 h1 h2

theorem encodeRecList_denote_slice (buf : SpaceFileBuffer) :
    ∀ (ts : List SFTm) (baseRec : Nat),
      RecSlice buf.words baseRec (encodeRecList baseRec ts).1 →
      ∀ (k : Nat) (hk : k < ts.length),
        buf.denote ((encodeRecList baseRec ts).2.1[k]'(by rw [(encodeRecList_props baseRec ts).2.2]; exact hk)) = ts[k]
  | [], _, _, k, hk => by cases hk
  | t :: ts, baseRec, hsl, k, hk => by
    dsimp only [encodeRecList] at hsl ⊢
    have hsl_t := recSlice_append_left hsl
    have hsl_rest := recSlice_append_right (n := tmRecCount t) (encodeRecWords_length _ t) hsl
    cases k with
    | zero => exact encodeRecWords_denote_slice buf t baseRec hsl_t
    | succ k' =>
      exact encodeRecList_denote_slice buf ts (baseRec + tmRecCount t) hsl_rest k'
        (Nat.lt_of_succ_lt_succ hk)

/-- Pack any list of `SpaceFileTerms.Tm` records into ONE flat serialized
`SpaceFileBuffer`, returning `(buf, rootRecordIndices)`. -/
def SpaceFileBuffer.ofTmList (ts : List SFTm) : SpaceFileBuffer × List Nat :=
  let arr := (encodeRecList 0 ts).1.toArray
  have hlen : arr.size = 3 * (encodeRecList 0 ts).2.2 := by
    have hp := (encodeRecList_props 0 ts).1
    simpa [arr] using hp
  have hsl : RecSlice arr 0 (encodeRecList 0 ts).1 := by
    intro j hj
    have hlt : j < arr.size := by simpa [arr] using hj
    simp only [Nat.mul_zero, Nat.zero_add, Array.getElem?_eq_getElem hlt]
    rfl
  have hwf : SpaceFileBuffer.WF arr := by
    intro idx fIdx aIdx h0 h1 h2
    have hbound : 3 * idx < arr.size := by
      by_contra hge
      rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at h0; cases h0
    exact encodeRecList_wf_slice arr ts 0 hsl (by omega) idx fIdx aIdx
      (Nat.zero_le idx) (by omega) h0 h1 h2
  (⟨arr, hwf⟩, (encodeRecList 0 ts).2.1)

theorem SpaceFileBuffer.ofTmList_length (ts : List SFTm) :
    (SpaceFileBuffer.ofTmList ts).2.length = ts.length :=
  (encodeRecList_props 0 ts).2.2

theorem SpaceFileBuffer.ofTmList_denote (ts : List SFTm) (k : Nat) (hk : k < ts.length) :
    let pair := SpaceFileBuffer.ofTmList ts
    pair.1.denote (pair.2[k]'(by rw [ofTmList_length]; exact hk)) = ts[k] := by
  dsimp only [SpaceFileBuffer.ofTmList]
  have hsl : RecSlice (encodeRecList 0 ts).1.toArray 0 (encodeRecList 0 ts).1 := by
    intro j hj
    have hlt : j < (encodeRecList 0 ts).1.toArray.size := by simpa using hj
    simp only [Nat.mul_zero, Nat.zero_add, Array.getElem?_eq_getElem hlt]
    rfl
  exact encodeRecList_denote_slice _ ts 0 hsl k hk

/-- Serialize a single `SpaceFileTerms.Tm` into a `SpaceFileBuffer` rooted at
record index `0`. -/
def SpaceFileBuffer.ofTm (t : SFTm) : SpaceFileBuffer :=
  (SpaceFileBuffer.ofTmList [t]).1

/-- Serialize two `SpaceFileTerms.Tm` records side-by-side into ONE shared
`SpaceFileBuffer`, returning `(buf, idx₁, idx₂)`. -/
def SpaceFileBuffer.ofTmPair (t₁ t₂ : SFTm) : SpaceFileBuffer × Nat × Nat :=
  let pair := SpaceFileBuffer.ofTmList [t₁, t₂]
  have hlen : pair.2.length = 2 := SpaceFileBuffer.ofTmList_length [t₁, t₂]
  (pair.1, pair.2[0]'(by omega), pair.2[1]'(by omega))

theorem spaceFile_clos_nil_valid (idx d : Nat) :
    (Place.clos (Node := Nat) (H := SpaceFileHead) idx [] d).Valid spaceFileSyntax d :=
  ⟨by rw [Place.wf_clos]; exact ⟨Nat.le_refl d, fun _ h => nomatch h⟩,
   by rw [Place.wellShaped_clos]; intro _ h; exact nomatch h⟩

theorem denoteAt_spaceFile_clos_nil (buf : SpaceFileBuffer) (idx d : Nat) :
    Places.denoteAt spaceFileBacking buf d (.clos idx [] d) = buf.denote idx := by
  rw [denoteAt_clos]
  exact (spaceFileSyntax.subst_congr (fun i => by simp) _).trans (spaceFileSyntax.subst_id _)

/-- **Lossless roundtrip over flat serialized `Array Nat` records:**
`Places.denoteAt spaceFileBacking (ofTm t) 0 (.clos 0 [] 0) = t`. -/
theorem spaceFileBacking_roundtrip (t : SFTm) :
    Places.denoteAt spaceFileBacking (SpaceFileBuffer.ofTm t) 0 (.clos 0 [] 0) = t := by
  rw [denoteAt_spaceFile_clos_nil]
  exact SpaceFileBuffer.ofTmList_denote [t] 0 (by simp)

theorem spaceFileBacking_ofTmPair_denote (t₁ t₂ : SFTm) :
    let res := SpaceFileBuffer.ofTmPair t₁ t₂
    Places.denoteAt spaceFileBacking res.1 0 (.clos res.2.1 [] 0) = t₁ ∧
    Places.denoteAt spaceFileBacking res.1 0 (.clos res.2.2 [] 0) = t₂ := by
  dsimp only [SpaceFileBuffer.ofTmPair]
  rw [denoteAt_spaceFile_clos_nil, denoteAt_spaceFile_clos_nil]
  exact ⟨SpaceFileBuffer.ofTmList_denote [t₁, t₂] 0 (by simp),
    SpaceFileBuffer.ofTmList_denote [t₁, t₂] 1 (by simp)⟩

/-- **Zero-copy slot decoding of `SpaceFileTerms.encode`:**
packing `encode t` together with its slot-variable leaves `(varsOf t).map Tm.var`
into ONE flat `SpaceFileBuffer`, the zero-copy `Place` closure
`.clos encIdx (slotIdxs.map fun o => .clos o [] 0) 0` decodes EVERY slot index
back to the exact original `SpaceFileTerms.Tm` without copying the encoded
record! -/
theorem spaceFileBacking_slotPlace_decodes_original (t : SFTm) :
    let ts := SpaceFileTerms.encode t :: (SpaceFileTerms.varsOf t).map SpaceFileTerms.Tm.var
    let pair := SpaceFileBuffer.ofTmList ts
    let encIdx := pair.2[0]'(by rw [SpaceFileBuffer.ofTmList_length]; simp [ts])
    let slotIdxs := pair.2.tail
    let slotPlace : Place Nat SpaceFileHead :=
      .clos encIdx (slotIdxs.map fun o => .clos o [] 0) 0
    slotPlace.Valid spaceFileSyntax 0 ∧
    Places.denoteAt spaceFileBacking pair.1 0 slotPlace = t := by
  intro ts pair encIdx slotIdxs slotPlace
  have hvalid : slotPlace.Valid spaceFileSyntax 0 := by
    refine ⟨?_, ?_⟩
    · rw [Place.wf_clos]
      refine ⟨Nat.le_refl 0, fun q hq => ?_⟩
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
      rw [Place.wf_clos]; exact ⟨Nat.le_refl 0, fun _ h => nomatch h⟩
    · rw [Place.wellShaped_clos]
      intro q hq
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
      rw [Place.wellShaped_clos]; intro _ h; exact nomatch h
  refine ⟨hvalid, ?_⟩
  have henc : pair.1.denote encIdx = SpaceFileTerms.encode t :=
    SpaceFileBuffer.ofTmList_denote ts 0 (by simp [ts])
  have hplen : pair.2.length = 1 + (SpaceFileTerms.varsOf t).length := by
    rw [SpaceFileBuffer.ofTmList_length]; simp [ts]; omega
  have hslot_len : slotIdxs.length = (SpaceFileTerms.varsOf t).length := by
    simp [slotIdxs, hplen]
  have hslot_get : ∀ j (hj : j < (SpaceFileTerms.varsOf t).length),
      pair.1.denote (slotIdxs[j]'(by rw [hslot_len]; exact hj)) =
        .var (SpaceFileTerms.varsOf t)[j] := by
    intro j hj
    have hlt : j + 1 < ts.length := by simp [ts]; omega
    have hd := SpaceFileBuffer.ofTmList_denote ts (j + 1) hlt
    have htail : slotIdxs[j]'(by rw [hslot_len]; exact hj) =
        pair.2[j + 1]'(by rw [SpaceFileBuffer.ofTmList_length]; exact hlt) := by
      simp [slotIdxs]
    rw [htail]
    simpa [ts] using hd
  dsimp only [slotPlace]
  rw [denoteAt_clos]
  change spaceFileSubst _ (pair.1.denote encIdx) = t
  rw [henc, SpaceFileTerms.decode_encode]
  have hsub : ∀ (σ : Nat → SFTm) (u : SFTm),
      (∀ x ∈ SpaceFileTerms.varsOf u, σ (SpaceFileTerms.slotOf t x) = .var x) →
      spaceFileSubst σ (SpaceFileTerms.rename (SpaceFileTerms.slotOf t) u) = u := by
    intro σ u
    induction u with
    | sym _ => intro _; rfl
    | var x =>
      intro hx
      exact hx x (by simp [SpaceFileTerms.mem_varsOf])
    | app f a ihf iha =>
      intro hmem
      simp only [SpaceFileTerms.rename, spaceFileSubst]
      simp only [SpaceFileTerms.mem_varsOf, SpaceFileTerms.visits, List.mem_append] at hmem
      exact congrArg₂ SpaceFileTerms.Tm.app
        (ihf fun x hx => hmem x (.inl ((SpaceFileTerms.mem_varsOf x f).mp hx)))
        (iha fun x hx => hmem x (.inr ((SpaceFileTerms.mem_varsOf x a).mp hx)))
  apply hsub
  intro x hmem
  have hlt : SpaceFileTerms.slotOf t x < (SpaceFileTerms.varsOf t).length := by
    unfold SpaceFileTerms.slotOf; exact List.idxOf_lt_length_of_mem hmem
  have hget : (slotIdxs.map fun o => Place.clos (Node := Nat) (H := SpaceFileHead) o [] 0)[SpaceFileTerms.slotOf t x]? =
      some (.clos (slotIdxs[SpaceFileTerms.slotOf t x]'(by rw [hslot_len]; exact hlt)) [] 0) := by
    rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [hslot_len]; exact hlt)]; rfl
  simp only [hget, denoteAt_spaceFile_clos_nil, hslot_get (SpaceFileTerms.slotOf t x) hlt]
  simp only [SpaceFileTerms.slotOf, List.getElem_idxOf]

/-- **Alpha-invariant file equality (`Places.eqPlaceAt` ↔ `SpaceFileTerms.encode_alpha_invariant`):**
for ANY `t : SpaceFileTerms.Tm` and ANY injective variable renaming `r : Nat → Nat`,
serializing `encode t` and `encode (rename r t)` into a `SpaceFileBuffer`
yields two distinct file offsets that `eqPlaceAt spaceFileBacking` accepts as
equal directly from the flat `Array Nat` buffer with zero AST materialization. -/
theorem spaceFileBacking_encode_alpha_eqPlaceAt (r : Nat → Nat) (hr : Function.Injective r)
    (t : SFTm) :
    let res := SpaceFileBuffer.ofTmPair (SpaceFileTerms.encode t)
      (SpaceFileTerms.encode (SpaceFileTerms.rename r t))
    eqPlaceAt spaceFileBacking res.1 0 (.clos res.2.1 [] 0) 0 (.clos res.2.2 [] 0) = true := by
  dsimp only
  have hden := spaceFileBacking_ofTmPair_denote (SpaceFileTerms.encode t)
    (SpaceFileTerms.encode (SpaceFileTerms.rename r t))
  rw [eqPlaceAt_iff spaceFileBacking _
      (spaceFile_clos_nil_valid _ 0).1 (spaceFile_clos_nil_valid _ 0).2
      (spaceFile_clos_nil_valid _ 0).1 (spaceFile_clos_nil_valid _ 0).2,
    hden.1, hden.2, SpaceFileTerms.encode_alpha_invariant r hr t]

/-- Faithful embedding of `SpaceFileTerms.Tm` into `SignatureIndexedABT.Term SpaceFileHead`. -/
def tmToTerm : SFTm → Term SpaceFileHead
  | .var x => .idx x
  | .sym s => .node (.sym s) .nil
  | .app f a => .node .app (.cons 0 (tmToTerm f) (.cons 0 (tmToTerm a) .nil))

theorem tmToTerm_injective : Function.Injective tmToTerm := by
  intro a b h
  induction a generalizing b with
  | var x => cases b <;> simp [tmToTerm] at h; rw [h]
  | sym s => cases b <;> simp [tmToTerm] at h; rw [h]
  | app f a ihf iha =>
    cases b with
    | var _ => cases h
    | sym _ => cases h
    | app g b =>
      simp only [tmToTerm, Term.node.injEq, Fields.cons.injEq, true_and] at h
      exact congrArg₂ SpaceFileTerms.Tm.app (ihf h.1) (iha h.2.1)

/-- Denote a `Place Nat SpaceFileHead` substitution directly into
`Term SpaceFileHead` for commuting with `Thinnings.matchT`. -/
def denoteSpaceFileSubst {Var : Type} (buf : SpaceFileBuffer)
    (σ : Subst Var (Nat × Place Nat SpaceFileHead)) : Subst Var (Term SpaceFileHead) :=
  fun v => (σ v).map fun dp => tmToTerm (Places.denoteAt spaceFileBacking buf dp.1 dp.2)

private theorem denoteSpaceFileSubst_update {Var : Type} [DecidableEq Var]
    (buf : SpaceFileBuffer) (σ : Subst Var (Nat × Place Nat SpaceFileHead))
    (v : Var) (d : Nat) (p : Place Nat SpaceFileHead) :
    denoteSpaceFileSubst buf (Function.update σ v (some (d, p))) =
      Function.update (denoteSpaceFileSubst buf σ) v
        (some (tmToTerm (Places.denoteAt spaceFileBacking buf d p))) := by
  funext w
  by_cases h : w = v
  · subst h; simp [denoteSpaceFileSubst]
  · simp [denoteSpaceFileSubst, Function.update, h]

/-- **File-backed zero-materialization pattern matching (`Places.matchPlace` over
`spaceFileBacking`):** matching any `TreePat SpaceFileHead Var` directly on
`SpaceFileBuffer` offsets commutes identically with `Thinnings.matchT` on the
decoded term `tmToTerm (denoteAt spaceFileBacking buf d p)`. -/
theorem spaceFileBacking_matchPlace_commutes {Var : Type} [DecidableEq Var]
    (buf : SpaceFileBuffer) :
    ∀ (d : Nat) (pat : TreePat SpaceFileHead Var)
      (σ : Subst Var (Nat × Place Nat SpaceFileHead)) (p : Place Nat SpaceFileHead),
      SubstValid spaceFileSyntax σ → p.Valid spaceFileSyntax d →
      (matchPlace spaceFileBacking buf d pat σ p).map (denoteSpaceFileSubst buf) =
        matchT pat (denoteSpaceFileSubst buf σ) (tmToTerm (Places.denoteAt spaceFileBacking buf d p))
  | d, .mvar v, σ, p, hσ, hp => by
    simp only [matchPlace, matchT]
    cases hv : σ v with
    | some dq =>
      obtain ⟨d', q⟩ := dq
      have hq := hσ v d' q hv
      have hdv : denoteSpaceFileSubst buf σ v =
          some (tmToTerm (Places.denoteAt spaceFileBacking buf d' q)) := by
        simp [denoteSpaceFileSubst, hv]
      simp only [hdv]
      have heq := eqPlaceAt_iff spaceFileBacking buf hq.1 hq.2 hp.1 hp.2
      by_cases htest : eqPlaceAt spaceFileBacking buf d' q d p = true
      · rw [ite_eq_left htest, ite_eq_left (congrArg tmToTerm (heq.mp htest))]; rfl
      · rw [ite_eq_right htest, ite_eq_right (fun e => htest (heq.mpr (tmToTerm_injective e)))]; rfl
    | none =>
      have hdv : denoteSpaceFileSubst buf σ v = none := by simp [denoteSpaceFileSubst, hv]
      simp only [hdv, Option.map_some, denoteSpaceFileSubst_update]
  | d, .idx n, σ, p, _, hp => by
    have hsp := openLayer_denoteAt spaceFileBacking buf d hp.1 hp.2
    simp only [matchPlace]
    cases ho : openLayer spaceFileBacking buf d p with
    | bvar m =>
      rw [ho] at hsp
      have hp_eq : Places.denoteAt spaceFileBacking buf d p = .var m :=
        spaceFileSyntax.split_injective hsp.symm
      rw [hp_eq]
      simp only [tmToTerm, matchT, Term.idx.injEq]
      by_cases hm : m = n <;> simp [hm]
    | op hd fs =>
      rw [ho, NodeForm.mapWithBinders] at hsp
      have hnot : ∀ m, Places.denoteAt spaceFileBacking buf d p ≠ .var m := by
        intro m heq; rw [heq] at hsp; cases hsp
      cases hval : Places.denoteAt spaceFileBacking buf d p with
      | var m => exact absurd hval (hnot m)
      | sym _ | app _ _ => simp [tmToTerm, matchT]
  | d, .node hd ps, σ, p, hσ, hp => by
    have hsp := openLayer_denoteAt spaceFileBacking buf d hp.1 hp.2
    simp only [matchPlace]
    cases ho : openLayer spaceFileBacking buf d p with
    | bvar m =>
      rw [ho] at hsp
      have hp_eq : Places.denoteAt spaceFileBacking buf d p = .var m :=
        spaceFileSyntax.split_injective hsp.symm
      rw [hp_eq]; rfl
    | op hd' fs =>
      rw [ho, NodeForm.mapWithBinders] at hsp
      have hvalid := spaceFileSyntax.split_valid _ _ _ hsp.symm
      cases hd' with
      | sym s =>
        simp only [spaceFileSyntax, spaceFileValidShape, List.map_map, Function.comp_def,
          List.map_eq_nil_iff] at hvalid
        subst hvalid
        have hp_eq : Places.denoteAt spaceFileBacking buf d p = .sym s :=
          spaceFileSyntax.split_injective hsp.symm
        rw [hp_eq]
        simp only [tmToTerm]
        change (if hd = .sym s then matchPlaceFields spaceFileBacking buf d ps σ [] else none).map
            (denoteSpaceFileSubst buf) =
          if hd = .sym s then matchFieldsT ps (denoteSpaceFileSubst buf σ) .nil else none
        by_cases he : hd = .sym s
        · rw [ite_eq_left he, ite_eq_left he]
          cases ps <;> rfl
        · rw [ite_eq_right he, ite_eq_right he]; rfl
      | app =>
        simp only [spaceFileSyntax, spaceFileValidShape, List.map_map, Function.comp_def] at hvalid
        rcases fs with _ | ⟨⟨k₁, fp⟩, _ | ⟨⟨k₂, ap⟩, _ | _⟩⟩ <;> simp at hvalid
        obtain ⟨rfl, rfl⟩ := hvalid
        have hp_eq : Places.denoteAt spaceFileBacking buf d p =
            .app (Places.denoteAt spaceFileBacking buf d fp)
              (Places.denoteAt spaceFileBacking buf d ap) :=
          spaceFileSyntax.split_injective hsp.symm
        have hfp_mem : (0, fp) ∈ (openLayer spaceFileBacking buf d p).fields := by
          rw [ho]; exact List.mem_cons_self
        have hap_mem : (0, ap) ∈ (openLayer spaceFileBacking buf d p).fields := by
          rw [ho]; exact List.mem_cons_of_mem _ List.mem_cons_self
        have hfp : fp.Valid spaceFileSyntax d :=
          ⟨by simpa using openLayer_wf spaceFileBacking buf d hp.1 (0, fp) hfp_mem,
           openLayer_wellShaped spaceFileBacking buf d hp.2 (0, fp) hfp_mem⟩
        have hap : ap.Valid spaceFileSyntax d :=
          ⟨by simpa using openLayer_wf spaceFileBacking buf d hp.1 (0, ap) hap_mem,
           openLayer_wellShaped spaceFileBacking buf d hp.2 (0, ap) hap_mem⟩
        rw [hp_eq]
        simp only [tmToTerm]
        change (if hd = .app then matchPlaceFields spaceFileBacking buf d ps σ [(0, fp), (0, ap)]
            else none).map (denoteSpaceFileSubst buf) =
          if hd = .app then matchFieldsT ps (denoteSpaceFileSubst buf σ)
            (.cons 0 (tmToTerm (Places.denoteAt spaceFileBacking buf d fp))
              (.cons 0 (tmToTerm (Places.denoteAt spaceFileBacking buf d ap)) .nil))
          else none
        by_cases he : hd = .app
        · rw [ite_eq_left he, ite_eq_left he]
          rcases ps with _ | ⟨b₁, p₁, _ | ⟨b₂, p₂, _ | _⟩⟩
          · rfl
          · simp only [matchPlaceFields, matchFieldsT]
            by_cases hb₁ : b₁ = 0
            · subst hb₁
              simp only [↓reduceIte]
              have h1 := spaceFileBacking_matchPlace_commutes buf d p₁ σ fp hσ hfp
              cases hm1 : matchPlace spaceFileBacking buf d p₁ σ fp with
              | none => rw [hm1, Option.map_none] at h1; rw [← h1]; rfl
              | some σ₁ => rw [hm1, Option.map_some] at h1; rw [← h1]; rfl
            · rw [ite_eq_right hb₁, ite_eq_right hb₁]; rfl
          · simp only [matchPlaceFields, matchFieldsT]
            by_cases hb₁ : b₁ = 0
            · subst hb₁
              simp only [↓reduceIte]
              have h1 := spaceFileBacking_matchPlace_commutes buf d p₁ σ fp hσ hfp
              cases hm1 : matchPlace spaceFileBacking buf d p₁ σ fp with
              | none => rw [hm1, Option.map_none] at h1; rw [← h1]; rfl
              | some σ₁ =>
                rw [hm1, Option.map_some] at h1
                rw [← h1, Option.bind_some, Option.bind_some]
                have hσ₁ := matchPlace_valid spaceFileBacking buf hσ hfp hm1
                by_cases hb₂ : b₂ = 0
                · subst hb₂
                  simp only [↓reduceIte]
                  have h2 := spaceFileBacking_matchPlace_commutes buf d p₂ σ₁ ap hσ₁ hap
                  cases hm2 : matchPlace spaceFileBacking buf d p₂ σ₁ ap with
                  | none => rw [hm2, Option.map_none] at h2; rw [← h2]; rfl
                  | some σ₂ => rw [hm2, Option.map_some] at h2; rw [← h2]; rfl
                · rw [ite_eq_right hb₂, ite_eq_right hb₂]; rfl
            · rw [ite_eq_right hb₁, ite_eq_right hb₁]; rfl
          · simp only [matchPlaceFields, matchFieldsT]
            by_cases hb₁ : b₁ = 0
            · subst hb₁
              simp only [↓reduceIte]
              have h1 := spaceFileBacking_matchPlace_commutes buf d p₁ σ fp hσ hfp
              cases hm1 : matchPlace spaceFileBacking buf d p₁ σ fp with
              | none => rw [hm1, Option.map_none] at h1; rw [← h1]; rfl
              | some σ₁ =>
                rw [hm1, Option.map_some] at h1
                rw [← h1, Option.bind_some, Option.bind_some]
                have hσ₁ := matchPlace_valid spaceFileBacking buf hσ hfp hm1
                by_cases hb₂ : b₂ = 0
                · subst hb₂
                  simp only [↓reduceIte]
                  have h2 := spaceFileBacking_matchPlace_commutes buf d p₂ σ₁ ap hσ₁ hap
                  cases hm2 : matchPlace spaceFileBacking buf d p₂ σ₁ ap with
                  | none => rw [hm2, Option.map_none] at h2; rw [← h2]; rfl
                  | some σ₂ => rw [hm2, Option.map_some] at h2; rw [← h2]; rfl
                · rw [ite_eq_right hb₂, ite_eq_right hb₂]; rfl
            · rw [ite_eq_right hb₁, ite_eq_right hb₁]; rfl
        · rw [ite_eq_right he, ite_eq_right he]; rfl

end TransformInst

/-! ## Section 4: Positive & Negative Controls Across All Three Families (`Controls`)

Includes concrete, non-trivial positive and negative controls across every
ecosystem, with **one explicit all-fuel (`∀ wf f`) negative control for EACH**
of the three typed-conversion caveats in Family 1, explicitly separated from
the generic untyped `Places.DefEq.Controls` setting:

* **Family 1 (Lean `Expr` + `FlatExprTable`):**
  - Positive: core β-WHNF + height-ordered lazy `δ` (`alias2 → alias1` without
    unfolding `alias1`) + `DefEq.defEqPlace_cast` + `TypedHasType` cast via
    `leanHeadDefEqPlace_cast_sound` + `SpineCongruence` + positive depth-safe
    `bvarZeta` on outer `bvar 1` under a binder.
  - Negative 1 (Caveat #1 — domain-mismatched `λ`-`η`): all-fuel rejection of
    BOTH `λ (_ : Prop). g 0` vs `g` AND `λ (_ : Prop). 0` vs `λ (_ : Type). 0`,
    contrasted with generic untyped `DefEq.Controls.positive_zero_copy_lam_eta`.
  - Negative 2 (Caveat #2 — `struct`-`η` boundary): all-fuel rejection of
    `Pair.mk (Pair.0 x) (Pair.1 x)` vs `x`, contrasted with generic untyped
    `DefEq.Controls.positive_zero_copy_struct_eta`.
  - Negative 3 (Caveat #3 — binder-descent `bvarZeta`): proves raw
    depth-oblivious `Check.localVal? Γ 0` wrongly fires on `bvar 0`, whereas
    depth-safe `leanDepthHeadService` keeps inner `bvar 0` neutral at `d = d₀ + 1`
    and rejects `λ (_ : Prop). bvar 0 ≡ λ (_ : Prop). Prop` for ALL `(wf, f)`
    while legitimately zeta-reducing outer `bvar 1` at `d = d₀ + 1`.
* **Family 2 (PeTTa `|->` & HE `let*`):**
  - Positive: nested shadowed `|->` and `let*` via zero-copy `runWhnf` + open
    quoted equality across differing environments via `eqPlaceAt`.
  - Negative: capture-avoidance rejection via `matchPlaceScoped`, lexical vs
    unification scope separation, and quoted-vs-evaluated inequality.
* **Family 3 (Transform / `Thinnings.Store` / `SpaceFileBuffer`):**
  - Positive: non-linear `matchPlace` and `eqPlaceAt` on canonical
    `Thinnings.Store`, plus roundtrip, zero-copy slot readback, alpha-invariant
    `eqPlaceAt`, and non-linear `matchPlace` on flat serialized `SpaceFileBuffer`.
  - Negative: non-linear mismatch and distinct canonical refs rejected on
    `Thinnings.Store`; distinct serialized records, non-linear mismatch, and
    non-alpha-equivalent encoded shapes rejected on `SpaceFileBuffer`. -/

namespace Controls

open Lean4Lean
open _root_.Lean (Name DefinitionSafety)
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Expr
open Mettapedia.Machines.Places
open Mettapedia.Machines.Places.LeanExpr
open Mettapedia.Machines.Places.Whnf
open Mettapedia.Machines.Places.DefEq
open Mettapedia.Machines.Places.LeanHeadService
open Mettapedia.Machines.Places.SpineCongruence
open LeanInst MeTTaInst TransformInst TermBridge

/-! ### 4.0 General All-Fuel Inert-Head Rejection Lemmas for `leanConvService` -/

section LeanRejectionHelpers

variable {B Node : Type} [DecidableEq Node] (V : Backing exprSyntax B Node) (ext : Bool)

/-- Two exposed layers are head-disjoint if they cannot match under `defEqStruct`. -/
def LayerHeadDisjoint {A : Type} : NodeForm ExprHead A → NodeForm ExprHead A → Prop
  | .bvar i, .bvar j => i ≠ j
  | .bvar _, .op _ _ => True
  | .op _ _, .bvar _ => True
  | .op h₁ _, .op h₂ _ => h₁ ≠ h₂

theorem layerHeadDisjoint_of_map {A A' : Type} (f : A → A')
    {nf₁ nf₂ : NodeForm ExprHead A} (h : LayerHeadDisjoint (nf₁.map f) (nf₂.map f)) :
    LayerHeadDisjoint nf₁ nf₂ := by
  cases nf₁ <;> cases nf₂ <;> simp [NodeForm.map, LayerHeadDisjoint] at h ⊢ <;> exact h

omit [DecidableEq Node] in
theorem lean_runWhnf_inert_denote (s : LeanConvStore V ext) {d wf : Nat}
    {p w : Place Node ExprHead}
    (hp : p.Valid exprSyntax d)
    (hinert : leanFastStep (cfgAtDepth s.baseDepth s.cfg d)
      (Places.denoteAt (leanConvBacking V ext) s d p) = none)
    (hrun : runWhnf (leanDepthHeadService V ext) s d wf p = some w) :
    w.Valid exprSyntax d ∧
    Places.denoteAt (leanConvBacking V ext) s d w =
      Places.denoteAt (leanConvBacking V ext) s d p := by
  obtain ⟨hw, hred, _⟩ := whnfPlace_sound (leanDepthHeadService V ext) s d wf hp hrun
  refine ⟨hw, ?_⟩
  rcases Relation.ReflTransGen.cases_head hred with heq | ⟨mid, hstep, _⟩
  · exact heq.symm
  · change leanFastStep (cfgAtDepth s.baseDepth s.cfg d) _ = some mid at hstep
    rw [hinert] at hstep; cases hstep

/-- **General all-fuel (`∀ wf f`) rejection for distinct inert heads under
`leanConvService`:** since `enableLamEta = false` and `structEta = none`, any
two core-WHNF, `δ`-inert `Place`s with disjoint outer heads are rejected for
ALL `(wf, f)`. -/
theorem leanDefEqPlace_false_of_distinct_inert_heads (s : LeanConvStore V ext) {d : Nat}
    {p q : Place Node ExprHead}
    (hp : p.Valid exprSyntax d) (hq : q.Valid exprSyntax d)
    (hwhnf₁ : leanFastStep (cfgAtDepth s.baseDepth s.cfg d)
      (Places.denoteAt (leanConvBacking V ext) s d p) = none)
    (hwhnf₂ : leanFastStep (cfgAtDepth s.baseDepth s.cfg d)
      (Places.denoteAt (leanConvBacking V ext) s d q) = none)
    (hdelta₁ : (leanConvService V ext).deltaSourceStep s d
      (Places.denoteAt (leanConvBacking V ext) s d p) = none)
    (hdelta₂ : (leanConvService V ext).deltaSourceStep s d
      (Places.denoteAt (leanConvBacking V ext) s d q) = none)
    (hdisj : LayerHeadDisjoint
      (exprSplit (Places.denoteAt (leanConvBacking V ext) s d p))
      (exprSplit (Places.denoteAt (leanConvBacking V ext) s d q))) :
    ∀ wf f, defEqPlace (leanConvService V ext) s wf f d p q = false := by
  have hneq : Places.denoteAt (leanConvBacking V ext) s d p ≠
      Places.denoteAt (leanConvBacking V ext) s d q := by
    intro heq; rw [heq] at hdisj
    cases hsp : exprSplit (Places.denoteAt (leanConvBacking V ext) s d q) <;>
      rw [hsp] at hdisj <;> exact hdisj rfl
  intro wf f
  cases hres : defEqPlace (leanConvService V ext) s wf f d p q with
  | false => rfl
  | true =>
    cases f with
    | zero =>
      simp only [defEqPlace] at hres
      exact absurd ((leanConvService V ext).shared_sound s d p q hp hq hres) hneq
    | succ f' =>
      simp only [defEqPlace, Bool.or_eq_true] at hres
      rcases hres with (hsh | hwhnf) | heq
      · exact absurd ((leanConvService V ext).shared_sound s d p q hp hq hsh) hneq
      · cases hr₁ : runWhnf (leanConvService V ext).coreSvc s d wf p with
        | none => simp [hr₁] at hwhnf
        | some w₁ =>
          cases hr₂ : runWhnf (leanConvService V ext).coreSvc s d wf q with
          | none => simp [hr₁, hr₂] at hwhnf
          | some w₂ =>
            simp only [hr₁, hr₂, Bool.or_eq_true] at hwhnf
            obtain ⟨hw₁, hdw₁⟩ := lean_runWhnf_inert_denote V ext s hp hwhnf₁ hr₁
            obtain ⟨hw₂, hdw₂⟩ := lean_runWhnf_inert_denote V ext s hq hwhnf₂ hr₂
            rcases hwhnf with hshw | hbody
            · have he := (leanConvService V ext).shared_sound s d w₁ w₂ hw₁ hw₂ hshw
              rw [hdw₁, hdw₂] at he; exact absurd he hneq
            · unfold defEqWhnfWith at hbody
              simp only [Bool.or_eq_true] at hbody
              rcases hbody with ((hstruct | hdelta) | hlam) | hst
              · unfold defEqStruct at hstruct
                have hs₁ := openLayer_denoteAt (leanConvBacking V ext) s d hw₁.1 hw₁.2
                have hs₂ := openLayer_denoteAt (leanConvBacking V ext) s d hw₂.1 hw₂.2
                rw [hdw₁] at hs₁; rw [hdw₂] at hs₂
                cases ho₁ : openLayer (leanConvBacking V ext) s d w₁ <;>
                  cases ho₂ : openLayer (leanConvBacking V ext) s d w₂ <;>
                  (rw [ho₁] at hs₁; rw [ho₂] at hs₂; rw [ho₁, ho₂] at hstruct)
                · simp only [beq_iff_eq] at hstruct
                  change NodeForm.bvar _ = exprSplit _ at hs₁ hs₂
                  rw [← hs₁, ← hs₂] at hdisj
                  exact False.elim (hdisj hstruct)
                · cases hstruct
                · cases hstruct
                · simp only [Bool.and_eq_true, decide_eq_true_eq] at hstruct
                  change NodeForm.op _ _ = exprSplit _ at hs₁ hs₂
                  rw [← hs₁, ← hs₂] at hdisj
                  exact False.elim (hdisj hstruct.1)
              · have hd₁ := (leanConvService V ext).deltaStep_iff s d w₁ hw₁ (by rw [hdw₁]; exact hwhnf₁)
                have hd₂ := (leanConvService V ext).deltaStep_iff s d w₂ hw₂ (by rw [hdw₂]; exact hwhnf₂)
                have hn₁ : (leanConvService V ext).deltaStep s d w₁ = none := by
                  cases h : (leanConvService V ext).deltaStep s d w₁ with
                  | none => rfl
                  | some w₁' =>
                    rw [h] at hd₁
                    have hds := hd₁.2; rw [hdw₁, hdelta₁] at hds; cases hds
                have hn₂ : (leanConvService V ext).deltaStep s d w₂ = none := by
                  cases h : (leanConvService V ext).deltaStep s d w₂ with
                  | none => rfl
                  | some w₂' =>
                    rw [h] at hd₂
                    have hds := hd₂.2; rw [hdw₂, hdelta₂] at hds; cases hds
                unfold defEqLazyDelta at hdelta
                cases hu : (leanConvService V ext).unfoldOrder s d w₁ w₂ <;>
                  simp [hu, hn₁, hn₂] at hdelta
              · simp [defEqLamEta, leanConvService] at hlam
              · simp [defEqStructEta, leanConvService] at hst
      · have he := (eqPlaceAt_iff (leanConvBacking V ext) s hp.1 hp.2 hq.1 hq.2).mp heq
        exact absurd he hneq

private theorem peelAppSpineTerm_expr_eq_spine : ∀ e : Expr,
    peelAppSpineTerm exprSyntax .app e = Check.spine e []
  | .app f a => by
    rw [peelAppSpineTerm]
    change (let res := peelAppSpineTerm exprSyntax .app f; (res.1, res.2 ++ [a])) =
      Check.spine (.app f a) []
    rw [peelAppSpineTerm_expr_eq_spine f]
    have hsp : ∀ (t : Expr) (xs : List Expr),
        Check.spine t (xs ++ [a]) = ((Check.spine t xs).1, (Check.spine t xs).2 ++ [a]) := by
      intro t; induction t with
      | app u v ihu _ => intro xs; exact ihu (v :: xs)
      | _ => intro xs; rfl
    exact (hsp f []).symm
  | .bvar _ | .sort _ | .const _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _ | .lit _ | .proj _ _ _ => by
    rw [peelAppSpineTerm]; rfl

theorem leanDeltaSourceStep_eq_spine (s : LeanConvStore V ext) (d : Nat) (e : Expr) :
    (leanConvService V ext).deltaSourceStep s d e =
      match (Check.spine e []).1 with
      | .const c ls =>
        if !isDemandConst s.cfg c ls then
          (Check.deltaJ s.cfg.E s.cfg.U s.cfg.safety c ls).map fun p => p.1.appN (Check.spine e []).2
        else none
      | _ => none := by
  simp only [leanConvService, leanDeltaSourceStep, peelAppSpineTerm_expr_eq_spine]

/-- **All-fuel (`∀ wf f`) rejection for `λ`-abstractions with incompatible
domains or bodies under `leanConvService`:** handles both domain-annotation
mismatch (Caveat #1) and binder-descent `bvarZeta` protection (Caveat #3). -/
theorem leanDefEqPlace_false_of_lam_mismatch (s : LeanConvStore V ext) {d : Nat}
    {p q : Place Node ExprHead} {A₁ b₁ A₂ b₂ : Expr}
    (hp : p.Valid exprSyntax d) (hq : q.Valid exprSyntax d)
    (hdp : Places.denoteAt (leanConvBacking V ext) s d p = .lam A₁ b₁)
    (hdq : Places.denoteAt (leanConvBacking V ext) s d q = .lam A₂ b₂)
    (hmis :
      (∀ pA qA, pA.Valid exprSyntax d → qA.Valid exprSyntax d →
        Places.denoteAt (leanConvBacking V ext) s d pA = A₁ →
        Places.denoteAt (leanConvBacking V ext) s d qA = A₂ →
        ∀ wf f, defEqPlace (leanConvService V ext) s wf f d pA qA = false) ∨
      (∀ pb qb, pb.Valid exprSyntax (d + 1) → qb.Valid exprSyntax (d + 1) →
        Places.denoteAt (leanConvBacking V ext) s (d + 1) pb = b₁ →
        Places.denoteAt (leanConvBacking V ext) s (d + 1) qb = b₂ →
        ∀ wf f, defEqPlace (leanConvService V ext) s wf f (d + 1) pb qb = false)) :
    ∀ wf f, defEqPlace (leanConvService V ext) s wf f d p q = false := by
  have hneq : Places.denoteAt (leanConvBacking V ext) s d p ≠
      Places.denoteAt (leanConvBacking V ext) s d q := by
    intro heq
    rw [hdp, hdq, Expr.lam.injEq] at heq
    rcases hmis with hA | hb
    · have hA_eq := heq.1
      have hbad := hA (.app .lam []) (.app .lam [])
      clear hbad
      -- Witness distinctness via openLayer on p and q directly
      have hsp₁ := openLayer_denoteAt (leanConvBacking V ext) s d hp.1 hp.2
      rw [hdp] at hsp₁
      cases ho₁ : openLayer (leanConvBacking V ext) s d p with
      | bvar _ => rw [ho₁] at hsp₁; cases hsp₁
      | op hd₁ fs₁ =>
        rw [ho₁, NodeForm.mapWithBinders] at hsp₁
        simp only [exprSyntax, exprSplit, NodeForm.op.injEq] at hsp₁
        obtain ⟨_, hfs₁⟩ := hsp₁
        rcases fs₁ with _ | ⟨⟨k₁, pA⟩, _ | ⟨⟨k₂, pb⟩, _ | _⟩⟩ <;> simp at hfs₁
        obtain ⟨⟨rfl, hpA_eq⟩, ⟨rfl, _⟩⟩ := hfs₁
        have hpA_mem : (0, pA) ∈ (openLayer (leanConvBacking V ext) s d p).fields := by
          rw [ho₁]; exact List.mem_cons_self
        have hpA_v : pA.Valid exprSyntax d :=
          ⟨by simpa using openLayer_wf (leanConvBacking V ext) s d hp.1 (0, pA) hpA_mem,
           openLayer_wellShaped (leanConvBacking V ext) s d hp.2 (0, pA) hpA_mem⟩
        have hself := hA pA pA hpA_v hpA_v hpA_eq (hpA_eq.trans hA_eq) 0 1
        have htrue : defEqPlace (leanConvService V ext) s 0 1 d pA pA = true := by
          simp only [defEqPlace, Bool.or_eq_true]
          exact .inr ((eqPlaceAt_iff (leanConvBacking V ext) s hpA_v.1 hpA_v.2 hpA_v.1 hpA_v.2).mpr rfl)
        rw [htrue] at hself; cases hself
    · have hb_eq := heq.2
      have hsp₁ := openLayer_denoteAt (leanConvBacking V ext) s d hp.1 hp.2
      rw [hdp] at hsp₁
      cases ho₁ : openLayer (leanConvBacking V ext) s d p with
      | bvar _ => rw [ho₁] at hsp₁; cases hsp₁
      | op hd₁ fs₁ =>
        rw [ho₁, NodeForm.mapWithBinders] at hsp₁
        simp only [exprSyntax, exprSplit, NodeForm.op.injEq] at hsp₁
        obtain ⟨_, hfs₁⟩ := hsp₁
        rcases fs₁ with _ | ⟨⟨k₁, pA⟩, _ | ⟨⟨k₂, pb⟩, _ | _⟩⟩ <;> simp at hfs₁
        obtain ⟨⟨rfl, _⟩, ⟨rfl, hpb_eq⟩⟩ := hfs₁
        have hpb_mem : (1, pb) ∈ (openLayer (leanConvBacking V ext) s d p).fields := by
          rw [ho₁]; exact List.mem_cons_of_mem _ List.mem_cons_self
        have hpb_v : pb.Valid exprSyntax (d + 1) :=
          ⟨openLayer_wf (leanConvBacking V ext) s d hp.1 (1, pb) hpb_mem,
           openLayer_wellShaped (leanConvBacking V ext) s d hp.2 (1, pb) hpb_mem⟩
        have hself := hb pb pb hpb_v hpb_v hpb_eq (hpb_eq.trans hb_eq) 0 1
        have htrue : defEqPlace (leanConvService V ext) s 0 1 (d + 1) pb pb = true := by
          simp only [defEqPlace, Bool.or_eq_true]
          exact .inr ((eqPlaceAt_iff (leanConvBacking V ext) s hpb_v.1 hpb_v.2 hpb_v.1 hpb_v.2).mpr rfl)
        rw [htrue] at hself; cases hself
  have hwhnf₁ : leanFastStep (cfgAtDepth s.baseDepth s.cfg d)
      (Places.denoteAt (leanConvBacking V ext) s d p) = none := by rw [hdp]; rfl
  have hwhnf₂ : leanFastStep (cfgAtDepth s.baseDepth s.cfg d)
      (Places.denoteAt (leanConvBacking V ext) s d q) = none := by rw [hdq]; rfl
  have hdelta₁ : (leanConvService V ext).deltaSourceStep s d
      (Places.denoteAt (leanConvBacking V ext) s d p) = none := by
    rw [hdp, leanDeltaSourceStep_eq_spine]; rfl
  have hdelta₂ : (leanConvService V ext).deltaSourceStep s d
      (Places.denoteAt (leanConvBacking V ext) s d q) = none := by
    rw [hdq, leanDeltaSourceStep_eq_spine]; rfl
  intro wf f
  cases hres : defEqPlace (leanConvService V ext) s wf f d p q with
  | false => rfl
  | true =>
    cases f with
    | zero =>
      simp only [defEqPlace] at hres
      exact absurd ((leanConvService V ext).shared_sound s d p q hp hq hres) hneq
    | succ f' =>
      simp only [defEqPlace, Bool.or_eq_true] at hres
      rcases hres with (hsh | hwhnf) | heq
      · exact absurd ((leanConvService V ext).shared_sound s d p q hp hq hsh) hneq
      · cases hr₁ : runWhnf (leanConvService V ext).coreSvc s d wf p with
        | none => simp [hr₁] at hwhnf
        | some w₁ =>
          cases hr₂ : runWhnf (leanConvService V ext).coreSvc s d wf q with
          | none => simp [hr₁, hr₂] at hwhnf
          | some w₂ =>
            simp only [hr₁, hr₂, Bool.or_eq_true] at hwhnf
            obtain ⟨hw₁, hdw₁⟩ := lean_runWhnf_inert_denote V ext s hp hwhnf₁ hr₁
            obtain ⟨hw₂, hdw₂⟩ := lean_runWhnf_inert_denote V ext s hq hwhnf₂ hr₂
            rcases hwhnf with hshw | hbody
            · have he := (leanConvService V ext).shared_sound s d w₁ w₂ hw₁ hw₂ hshw
              rw [hdw₁, hdw₂] at he; exact absurd he hneq
            · unfold defEqWhnfWith at hbody
              simp only [Bool.or_eq_true] at hbody
              rcases hbody with ((hstruct | hdelta) | hlam) | hst
              · unfold defEqStruct at hstruct
                have hs₁ := openLayer_denoteAt (leanConvBacking V ext) s d hw₁.1 hw₁.2
                have hs₂ := openLayer_denoteAt (leanConvBacking V ext) s d hw₂.1 hw₂.2
                rw [hdw₁, hdp] at hs₁; rw [hdw₂, hdq] at hs₂
                cases ho₁ : openLayer (leanConvBacking V ext) s d w₁ with
                | bvar _ => rw [ho₁] at hs₁; cases hs₁
                | op hd₁ fs₁ =>
                  cases ho₂ : openLayer (leanConvBacking V ext) s d w₂ with
                  | bvar _ => rw [ho₂] at hs₂; cases hs₂
                  | op hd₂ fs₂ =>
                    rw [ho₁, ho₂] at hstruct
                    rw [ho₁, NodeForm.mapWithBinders] at hs₁
                    rw [ho₂, NodeForm.mapWithBinders] at hs₂
                    simp only [exprSyntax, exprSplit, NodeForm.op.injEq] at hs₁ hs₂
                    obtain ⟨rfl, hfs₁⟩ := hs₁
                    obtain ⟨rfl, hfs₂⟩ := hs₂
                    rcases fs₁ with _ | ⟨⟨k₁, pA⟩, _ | ⟨⟨k₂, pb⟩, _ | _⟩⟩ <;> simp at hfs₁
                    rcases fs₂ with _ | ⟨⟨m₁, qA⟩, _ | ⟨⟨m₂, qb⟩, _ | _⟩⟩ <;> simp at hfs₂
                    obtain ⟨⟨rfl, hpA_eq⟩, ⟨rfl, hpb_eq⟩⟩ := hfs₁
                    obtain ⟨⟨rfl, hqA_eq⟩, ⟨rfl, hqb_eq⟩⟩ := hfs₂
                    simp only [eqFieldsConv, Nat.add_zero, beq_self_eq_true, Bool.true_and,
                      Bool.and_true, decide_true, Bool.and_eq_true] at hstruct
                    have hpA_mem : (0, pA) ∈ (openLayer (leanConvBacking V ext) s d w₁).fields := by
                      rw [ho₁]; exact List.mem_cons_self
                    have hqA_mem : (0, qA) ∈ (openLayer (leanConvBacking V ext) s d w₂).fields := by
                      rw [ho₂]; exact List.mem_cons_self
                    have hpb_mem : (1, pb) ∈ (openLayer (leanConvBacking V ext) s d w₁).fields := by
                      rw [ho₁]; exact List.mem_cons_of_mem _ List.mem_cons_self
                    have hqb_mem : (1, qb) ∈ (openLayer (leanConvBacking V ext) s d w₂).fields := by
                      rw [ho₂]; exact List.mem_cons_of_mem _ List.mem_cons_self
                    have hpA_v : pA.Valid exprSyntax d :=
                      ⟨by simpa using openLayer_wf (leanConvBacking V ext) s d hw₁.1 (0, pA) hpA_mem,
                       openLayer_wellShaped (leanConvBacking V ext) s d hw₁.2 (0, pA) hpA_mem⟩
                    have hqA_v : qA.Valid exprSyntax d :=
                      ⟨by simpa using openLayer_wf (leanConvBacking V ext) s d hw₂.1 (0, qA) hqA_mem,
                       openLayer_wellShaped (leanConvBacking V ext) s d hw₂.2 (0, qA) hqA_mem⟩
                    have hpb_v : pb.Valid exprSyntax (d + 1) :=
                      ⟨openLayer_wf (leanConvBacking V ext) s d hw₁.1 (1, pb) hpb_mem,
                       openLayer_wellShaped (leanConvBacking V ext) s d hw₁.2 (1, pb) hpb_mem⟩
                    have hqb_v : qb.Valid exprSyntax (d + 1) :=
                      ⟨openLayer_wf (leanConvBacking V ext) s d hw₂.1 (1, qb) hqb_mem,
                       openLayer_wellShaped (leanConvBacking V ext) s d hw₂.2 (1, qb) hqb_mem⟩
                    rcases hmis with hA | hb
                    · rw [hA pA qA hpA_v hqA_v hpA_eq hqA_eq wf f'] at hstruct; cases hstruct.1
                    · rw [hb pb qb hpb_v hqb_v hpb_eq hqb_eq wf f'] at hstruct; cases hstruct.2
              · have hd₁ := (leanConvService V ext).deltaStep_iff s d w₁ hw₁ (by rw [hdw₁]; exact hwhnf₁)
                have hd₂ := (leanConvService V ext).deltaStep_iff s d w₂ hw₂ (by rw [hdw₂]; exact hwhnf₂)
                have hn₁ : (leanConvService V ext).deltaStep s d w₁ = none := by
                  cases h : (leanConvService V ext).deltaStep s d w₁ with
                  | none => rfl
                  | some w₁' =>
                    rw [h] at hd₁
                    have hds := hd₁.2; rw [hdw₁, hdelta₁] at hds; cases hds
                have hn₂ : (leanConvService V ext).deltaStep s d w₂ = none := by
                  cases h : (leanConvService V ext).deltaStep s d w₂ with
                  | none => rfl
                  | some w₂' =>
                    rw [h] at hd₂
                    have hds := hd₂.2; rw [hdw₂, hdelta₂] at hds; cases hds
                unfold defEqLazyDelta at hdelta
                cases hu : (leanConvService V ext).unfoldOrder s d w₁ w₂ <;>
                  simp [hu, hn₁, hn₂] at hdelta
              · simp [defEqLamEta, leanConvService] at hlam
              · simp [defEqStructEta, leanConvService] at hst
      · have he := (eqPlaceAt_iff (leanConvBacking V ext) s hp.1 hp.2 hq.1 hq.2).mp heq
        exact absurd he hneq

end LeanRejectionHelpers

/-! ### 4.1 Family 1 Concrete `FlatExprTable` Fixture + Positive & 3 Caveat Negative Controls -/

def ctrlAlias1Nm : Name := .str .anonymous "alias1"
def ctrlAlias2Nm : Name := .str .anonymous "alias2"
def ctrlGNm : Name := .str .anonymous "g"
def ctrlXNm : Name := .str .anonymous "x"
def ctrlPairNm : Name := .str .anonymous "Pair"
def ctrlPairMkNm : Name := .str ctrlPairNm "mk"

def ctrlAlias1Info : ConstInfo :=
  .defnInfo ctrlAlias1Nm 0 (.sort (.succ .zero)) (.sort .zero) .safe

def ctrlAlias2Info : ConstInfo :=
  .defnInfo ctrlAlias2Nm 0 (.sort (.succ .zero)) (.const ctrlAlias1Nm []) .safe

def ctrlLookup (c : Name) : Option ConstInfo :=
  if nameEqB c ctrlAlias2Nm then some ctrlAlias2Info
  else if nameEqB c ctrlAlias1Nm then some ctrlAlias1Info
  else none

def ctrlEnv : Env := ⟨ctrlLookup, false⟩

def ctrlΓ : List LocalDecl :=
  [.ldecl (.sort (.succ .zero)) (.sort .zero)]

def ctrlCfg : LeanFastCfg true where
  pg := .strictNeverZero
  E := ctrlEnv
  U := 0
  safety := .safe
  Γ := ctrlΓ
  useDelta := false
  arithL := []
  recRules := []

/-- Concrete 21-node `FlatExprTable` shared by all Family 1 positive and
negative controls. -/
def ctrlFlatTbl : FlatExprTable :=
  Mettapedia.Machines.Places.LeanHeadService.Controls.mkFlatTable #[
    .op (.sort .zero) [],                       -- 0: Prop
    .op (.sort (.succ .zero)) [],               -- 1: Type 0
    .op (.const ctrlAlias1Nm []) [],            -- 2: alias1 (height 1 := Prop)
    .op (.const ctrlAlias2Nm []) [],            -- 3: alias2 (height 2 := alias1)
    .bvar 0,                                    -- 4: bvar 0
    .bvar 1,                                    -- 5: bvar 1
    .op .lam [(0, 0), (1, 4)],                  -- 6: λ (_ : Prop). bvar 0
    .op .lam [(0, 1), (1, 4)],                  -- 7: λ (_ : Type 0). bvar 0
    .op .app [(0, 7), (0, 3)],                  -- 8: (λ (_ : Type 0). bvar 0) alias2
    .op (.const ctrlGNm []) [],                 -- 9: g
    .op .app [(0, 9), (0, 4)],                  -- 10: g (bvar 0)
    .op .lam [(0, 0), (1, 10)],                 -- 11: λ (_ : Prop). g (bvar 0)
    .op (.const ctrlPairMkNm []) [],            -- 12: Pair.mk
    .op (.const ctrlXNm []) [],                 -- 13: x
    .op (.proj ctrlPairNm 0) [(0, 13)],         -- 14: Pair.0 x
    .op (.proj ctrlPairNm 1) [(0, 13)],         -- 15: Pair.1 x
    .op .app [(0, 12), (0, 14)],                -- 16: Pair.mk (Pair.0 x)
    .op .app [(0, 16), (0, 15)],                -- 17: Pair.mk (Pair.0 x) (Pair.1 x)
    .op .lam [(0, 0), (1, 0)],                  -- 18: λ (_ : Prop). Prop
    .op .lam [(0, 0), (1, 5)],                  -- 19: λ (_ : Prop). bvar 1
    .op .forallE [(0, 2), (1, 0)]               -- 20: ∀ (_ : alias1), Prop
  ] (by decide)

private theorem ctrlTbl_den_bvar {i k : Nat} (hi : i < ctrlFlatTbl.entries.size)
    (he : ctrlFlatTbl.entries[i] = .bvar k) : ctrlFlatTbl.denote i = .bvar k := by
  rw [FlatExprTable.denote]; simp only [hi, ↓reduceDIte]
  split
  · rename_i h; rw [he] at h; cases h; rfl
  · rename_i h; rw [he] at h; cases h

private theorem ctrlTbl_den_0 : ctrlFlatTbl.denote 0 = .sort .zero := by
  rw [ctrlFlatTbl.denote_op (by decide) rfl]; rfl

private theorem ctrlTbl_den_1 : ctrlFlatTbl.denote 1 = .sort (.succ .zero) := by
  rw [ctrlFlatTbl.denote_op (by decide) rfl]; rfl

private theorem ctrlTbl_den_2 : ctrlFlatTbl.denote 2 = .const ctrlAlias1Nm [] := by
  rw [ctrlFlatTbl.denote_op (by decide) rfl]; rfl

private theorem ctrlTbl_den_3 : ctrlFlatTbl.denote 3 = .const ctrlAlias2Nm [] := by
  rw [ctrlFlatTbl.denote_op (by decide) rfl]; rfl

private theorem ctrlTbl_den_4 : ctrlFlatTbl.denote 4 = .bvar 0 :=
  ctrlTbl_den_bvar (by decide) rfl

private theorem ctrlTbl_den_5 : ctrlFlatTbl.denote 5 = .bvar 1 :=
  ctrlTbl_den_bvar (by decide) rfl

private theorem ctrlTbl_den_6 : ctrlFlatTbl.denote 6 = .lam (.sort .zero) (.bvar 0) := by
  rw [ctrlFlatTbl.denote_op (by decide) rfl]
  simp [ctrlTbl_den_0, ctrlTbl_den_4, exprMkNode]

private theorem ctrlTbl_den_7 : ctrlFlatTbl.denote 7 = .lam (.sort (.succ .zero)) (.bvar 0) := by
  rw [ctrlFlatTbl.denote_op (by decide) rfl]
  simp [ctrlTbl_den_1, ctrlTbl_den_4, exprMkNode]

private theorem ctrlTbl_den_8 :
    ctrlFlatTbl.denote 8 = .app (.lam (.sort (.succ .zero)) (.bvar 0)) (.const ctrlAlias2Nm []) := by
  rw [ctrlFlatTbl.denote_op (by decide) rfl]
  simp [ctrlTbl_den_7, ctrlTbl_den_3, exprMkNode]

private theorem ctrlTbl_den_9 : ctrlFlatTbl.denote 9 = .const ctrlGNm [] := by
  rw [ctrlFlatTbl.denote_op (by decide) rfl]; rfl

private theorem ctrlTbl_den_10 : ctrlFlatTbl.denote 10 = .app (.const ctrlGNm []) (.bvar 0) := by
  rw [ctrlFlatTbl.denote_op (by decide) rfl]
  simp [ctrlTbl_den_9, ctrlTbl_den_4, exprMkNode]

private theorem ctrlTbl_den_11 :
    ctrlFlatTbl.denote 11 = .lam (.sort .zero) (.app (.const ctrlGNm []) (.bvar 0)) := by
  rw [ctrlFlatTbl.denote_op (by decide) rfl]
  simp [ctrlTbl_den_0, ctrlTbl_den_10, exprMkNode]

private theorem ctrlTbl_den_12 : ctrlFlatTbl.denote 12 = .const ctrlPairMkNm [] := by
  rw [ctrlFlatTbl.denote_op (by decide) rfl]; rfl

private theorem ctrlTbl_den_13 : ctrlFlatTbl.denote 13 = .const ctrlXNm [] := by
  rw [ctrlFlatTbl.denote_op (by decide) rfl]; rfl

private theorem ctrlTbl_den_14 :
    ctrlFlatTbl.denote 14 = .proj ctrlPairNm 0 (.const ctrlXNm []) := by
  rw [ctrlFlatTbl.denote_op (by decide) rfl]
  simp [ctrlTbl_den_13, exprMkNode]

private theorem ctrlTbl_den_15 :
    ctrlFlatTbl.denote 15 = .proj ctrlPairNm 1 (.const ctrlXNm []) := by
  rw [ctrlFlatTbl.denote_op (by decide) rfl]
  simp [ctrlTbl_den_13, exprMkNode]

private theorem ctrlTbl_den_16 :
    ctrlFlatTbl.denote 16 = .app (.const ctrlPairMkNm []) (.proj ctrlPairNm 0 (.const ctrlXNm [])) := by
  rw [ctrlFlatTbl.denote_op (by decide) rfl]
  simp [ctrlTbl_den_12, ctrlTbl_den_14, exprMkNode]

private theorem ctrlTbl_den_17 :
    ctrlFlatTbl.denote 17 =
      .app (.app (.const ctrlPairMkNm []) (.proj ctrlPairNm 0 (.const ctrlXNm [])))
        (.proj ctrlPairNm 1 (.const ctrlXNm [])) := by
  rw [ctrlFlatTbl.denote_op (by decide) rfl]
  simp [ctrlTbl_den_16, ctrlTbl_den_15, exprMkNode]

private theorem ctrlTbl_den_18 : ctrlFlatTbl.denote 18 = .lam (.sort .zero) (.sort .zero) := by
  rw [ctrlFlatTbl.denote_op (by decide) rfl]
  simp [ctrlTbl_den_0, exprMkNode]

private theorem ctrlTbl_den_19 : ctrlFlatTbl.denote 19 = .lam (.sort .zero) (.bvar 1) := by
  rw [ctrlFlatTbl.denote_op (by decide) rfl]
  simp [ctrlTbl_den_0, ctrlTbl_den_5, exprMkNode]

private theorem ctrlEnv_lookup_cases {c : Name} {ci : ConstInfo}
    (h : ctrlEnv.lookup c = some ci) :
    (c = ctrlAlias2Nm ∧ ci = ctrlAlias2Info) ∨ (c = ctrlAlias1Nm ∧ ci = ctrlAlias1Info) := by
  unfold ctrlEnv ctrlLookup at h
  dsimp only at h
  by_cases h2 : nameEqB c ctrlAlias2Nm = true
  · rw [ite_eq_left h2] at h; cases h; exact .inl ⟨nameEqB_iff.mp h2, rfl⟩
  · rw [ite_eq_right h2] at h
    by_cases h1 : nameEqB c ctrlAlias1Nm = true
    · rw [ite_eq_left h1] at h; cases h; exact .inr ⟨nameEqB_iff.mp h1, rfl⟩
    · rw [ite_eq_right h1] at h; cases h

private theorem ctrlEnv_lookup_alias1 : ctrlEnv.lookup ctrlAlias1Nm = some ctrlAlias1Info := rfl

private theorem ctrlEnv_lookup_alias2 : ctrlEnv.lookup ctrlAlias2Nm = some ctrlAlias2Info := rfl

private theorem ctrlEnv_no_structRec (tn : Name) : Check.structRec? ctrlEnv tn = none := by
  unfold Check.structRec?
  cases h : ctrlEnv.lookup tn with
  | none => rfl
  | some ci =>
    rcases ctrlEnv_lookup_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

/-- Concrete `LeanConvStore` over `ctrlFlatTbl` with `baseDepth = 1`,
outer `.ldecl` local `#0 = Prop`, and height-ordered lazy `δ` (`alias2` at
height 2 → `alias1` at height 1 → `Prop`). -/
def ctrlFlatStore : LeanConvStore flatTableBacking true where
  store := ctrlFlatTbl
  cfg := ctrlCfg
  baseDepth := 1
  core_no_delta := rfl
  localValNode := fun i => if i == 0 then some 0 else none
  lazyDeltaNode := fun c ls =>
    if ls.isEmpty then
      if nameEqB c ctrlAlias2Nm then some 2
      else if nameEqB c ctrlAlias1Nm then some 0
      else none
    else none
  constHeight := fun c =>
    if nameEqB c ctrlAlias2Nm then 2
    else if nameEqB c ctrlAlias1Nm then 1
    else 0
  recRhsNode := fun _ => none
  localValNode_sound := by
    intro i
    cases i with
    | zero =>
      simp [flatTableBacking, ctrlCfg, ctrlΓ, Check.localVal?, ctrlTbl_den_0, Expr.lift, Expr.liftN]
    | succ j =>
      simp [ctrlCfg, ctrlΓ, Check.localVal?]
  lazyDeltaNode_sound := by
    intro c ls
    cases ls with
    | cons l ls' =>
      have hnone : Check.deltaJ ctrlEnv 0 .safe c (l :: ls') = none := by
        unfold Check.deltaJ
        cases h : ctrlEnv.lookup c with
        | none => rfl
        | some ci =>
          rcases ctrlEnv_lookup_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
            simp [ctrlAlias1Info, ctrlAlias2Info, ConstInfo.uvars, ConstInfo.deltaValue?]
      simp [ctrlCfg, isDemandConst, isArithHead, recPreArity?, hnone]
    | nil =>
      by_cases h2 : c = ctrlAlias2Nm
      · subst h2
        have hδ : Check.deltaJ ctrlEnv 0 .safe ctrlAlias2Nm [] =
            some (.const ctrlAlias1Nm [], .sort (.succ .zero)) := by
          simp [Check.deltaJ, ctrlEnv_lookup_alias2, ctrlAlias2Info, ConstInfo.deltaValue?,
            ConstInfo.type, ConstInfo.uvars, constAllowed, ConstInfo.isUnsafe, ConstInfo.isPartial,
            Expr.LevelWF, VLevel.WF, Expr.instL, VLevel.inst]
        have heq2 : nameEqB ctrlAlias2Nm ctrlAlias2Nm = true := by decide
        simp [flatTableBacking, ctrlCfg, isDemandConst, isArithHead, findArithOp, recPreArity?, hδ,
          ctrlTbl_den_2, heq2]
      · by_cases h1 : c = ctrlAlias1Nm
        · subst h1
          have hδ : Check.deltaJ ctrlEnv 0 .safe ctrlAlias1Nm [] =
              some (.sort .zero, .sort (.succ .zero)) := by
            simp [Check.deltaJ, ctrlEnv_lookup_alias1, ctrlAlias1Info, ConstInfo.deltaValue?,
              ConstInfo.type, ConstInfo.uvars, constAllowed, ConstInfo.isUnsafe, ConstInfo.isPartial,
              Expr.LevelWF, VLevel.WF, Expr.instL, VLevel.inst]
          have hne2 : nameEqB ctrlAlias1Nm ctrlAlias2Nm = false := by decide
          have heq1 : nameEqB ctrlAlias1Nm ctrlAlias1Nm = true := by decide
          simp [flatTableBacking, ctrlCfg, isDemandConst, isArithHead, findArithOp, recPreArity?, hδ,
            ctrlTbl_den_0, hne2, heq1]
        · have hne2 : nameEqB c ctrlAlias2Nm = false :=
            Bool.eq_false_iff.mpr fun h => h2 (nameEqB_iff.mp h)
          have hne1 : nameEqB c ctrlAlias1Nm = false :=
            Bool.eq_false_iff.mpr fun h => h1 (nameEqB_iff.mp h)
          have hnone : Check.deltaJ ctrlEnv 0 .safe c [] = none := by
            unfold Check.deltaJ
            cases h : ctrlEnv.lookup c with
            | none => rfl
            | some ci =>
              rcases ctrlEnv_lookup_cases h with ⟨he, _⟩ | ⟨he, _⟩
              · exact absurd he h2
              · exact absurd he h1
          simp [ctrlCfg, isDemandConst, isArithHead, recPreArity?, hne2, hne1, hnone]
  recRhsNode_sound := fun _ _ h => by simp [ctrlCfg] at h

private theorem ctrlEnv_closed : EnvClosed ctrlEnv (fun _ => False) where
  type_closed := by
    intro c ci h
    rcases ctrlEnv_lookup_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [ConstInfo.type, Expr.ClosedN, ctrlAlias1Info, ctrlAlias2Info]
  value_closed := by
    intro c ci val h hdv
    rcases ctrlEnv_lookup_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [ConstInfo.deltaValue?, ctrlAlias1Info, ctrlAlias2Info] at hdv <;>
      subst hdv <;> simp [Expr.ClosedN]
  eqn_closed := @fun _ h => False.elim h

private theorem ctrlStore_admitted :
    CfgAdmitted true .strictNeverZero ctrlFlatStore.cfg (fun _ => False) where
  pg_eq := rfl
  closed := ctrlEnv_closed
  ctx_typed := ⟨by
      simpa [ctrlFlatStore, ctrlCfg, ctrlΓ] using
        FastTyped.sort (ext := true) (pg := .strictNeverZero) (E := ctrlEnv)
          (eqs := fun _ => False) (U := 0) (safety := .safe) (Γ := []) (l := .zero) trivial,
    trivial⟩
  delta_admitted := by
    intro c ci val ls hlk _ hdv _ _ _ hls
    rcases ctrlEnv_lookup_cases hlk with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · simp only [ctrlAlias2Info, ConstInfo.uvars, List.length_eq_zero_iff] at hls
      subst hls
      simp only [ctrlAlias2Info, ConstInfo.deltaValue?, Option.some.injEq] at hdv
      subst hdv
      simpa [ctrlFlatStore, ctrlCfg, ctrlAlias1Info, ctrlAlias2Info, ConstInfo.type,
        Expr.instL, VLevel.inst] using
        FastTyped.const (ext := true) (pg := .strictNeverZero) (E := ctrlEnv)
          (eqs := fun _ => False) (U := 0) (safety := .safe) (Γ := [])
          ctrlEnv_lookup_alias1 (by simp [constAllowed, ctrlAlias1Info, ConstInfo.isUnsafe, ConstInfo.isPartial])
          (by simp [ctrlAlias1Info, ConstInfo.type, ConstInfo.uvars, Expr.LevelWF, VLevel.WF])
          (fun _ h => (List.not_mem_nil h).elim) rfl
    · simp only [ctrlAlias1Info, ConstInfo.uvars, List.length_eq_zero_iff] at hls
      subst hls
      simp only [ctrlAlias1Info, ConstInfo.deltaValue?, Option.some.injEq] at hdv
      subst hdv
      simpa [ctrlFlatStore, ctrlCfg, ctrlAlias1Info, ConstInfo.type, Expr.instL, VLevel.inst] using
        FastTyped.sort (ext := true) (pg := .strictNeverZero) (E := ctrlEnv)
          (eqs := fun _ => False) (U := 0) (safety := .safe) (Γ := []) (l := .zero) trivial
  struct_ctor_ret := fun tn _ hr => by
    change Check.structRec? ctrlEnv tn = some _ at hr
    rw [ctrlEnv_no_structRec tn] at hr; cases hr
  arith_admitted := fun _ h => (List.not_mem_nil h).elim
  rec_admitted := fun _ h => (List.not_mem_nil h).elim

private theorem ctrl_clos_valid (nd d : Nat) (hd : 1 ≤ d) :
    (Place.clos (Node := Nat) (H := ExprHead) nd [] 1).Valid exprSyntax d :=
  ⟨by rw [Place.wf_clos]; exact ⟨hd, fun _ h => nomatch h⟩,
   by rw [Place.wellShaped_clos]; intro _ h; exact nomatch h⟩

private theorem ctrl_denote_clos (nd : Nat) :
    Places.denoteAt (leanConvBacking flatTableBacking true) ctrlFlatStore 1 (.clos nd [] 1) =
      ctrlFlatTbl.denote nd := by
  rw [denoteAt_clos]
  exact (exprSyntax.subst_congr (fun i => by simp) _).trans (exprSyntax.subst_id _)

/-- **Family 1 Positive Control:** on concrete `ctrlFlatTbl` / `ctrlFlatStore`:
1. Core β-WHNF + height-ordered lazy `δ` (`alias2` at height 2 unfolds to
   `alias1` and discharges via `shared` without unfolding `alias1`!) succeeds
   under BOTH `defEqPlace (leanFlatConvService true)` and `leanHeadDefEqPlace`.
2. `DefEq.defEqPlace_cast` (`leanConvDefEqSpec`) transports any
   `LeanConvRel`-invariant judgment, and `leanHeadDefEqPlace_cast_sound`
   (with `ctrlStore_admitted`, zero unique typing) casts genuine `TypedHasType`
   from `(λ (_ : Type 0). bvar 0) alias2` to `alias1`.
3. `placeLeftSpine_enter_leanHeadConv` advances `PlaceComparedLeftSpine` on
   node 20 (`∀ (_ : alias1), Prop`) using the lazy-`δ` + core-WHNF cast.
4. Under a newly entered binder (`d = 2`), outer local `#0` (`bvar 1`, node 19)
   cleanly zeta-reduces via depth-safe `bvarZeta` so
   `λ (_ : Prop). bvar 1 ≡ λ (_ : Prop). Prop`. -/
theorem family1_positive_lazyDelta_whnf_cast_and_spine :
    let pRedex : Place Nat ExprHead := .clos 8 [] 1
    let pAlias1 : Place Nat ExprHead := .clos 2 [] 1
    defEqPlace (leanFlatConvService true) ctrlFlatStore 10 10 1 pRedex pAlias1 = true ∧
    leanHeadDefEqPlace flatTableBacking true ctrlFlatStore 10 10 1 pRedex pAlias1 = true ∧
    (∀ (J : Expr → Expr → Expr → Prop),
      (∀ t₁ t₂, LeanConvRel flatTableBacking true ctrlFlatStore 1 t₁ t₂ →
        ∀ x y, J x y t₁ → J x y t₂) →
      ∀ x y : Expr,
      J x y (Places.denoteAt (leanConvBacking flatTableBacking true) ctrlFlatStore 1 pRedex) →
      J x y (Places.denoteAt (leanConvBacking flatTableBacking true) ctrlFlatStore 1 pAlias1)) ∧
    (∀ x : Expr,
      TypedHasType true .strictNeverZero ctrlEnv (fun _ => False) 0 .safe ctrlΓ x
        (Places.denoteAt (leanConvBacking flatTableBacking true) ctrlFlatStore 1 pRedex) →
      TypedHasType true .strictNeverZero ctrlEnv (fun _ => False) 0 .safe ctrlΓ x
        (Places.denoteAt (leanConvBacking flatTableBacking true) ctrlFlatStore 1 pAlias1)) ∧
    (∀ xPlace yPlace : Place Nat ExprHead,
      xPlace.Valid exprSyntax 1 →
      TypedDefEq true .strictNeverZero ctrlEnv (fun _ => False) 0 .safe ctrlΓ
        (Places.denoteAt (leanConvBacking flatTableBacking true) ctrlFlatStore 1 xPlace)
        (Places.denoteAt (leanConvBacking flatTableBacking true) ctrlFlatStore 1 yPlace)
        (Places.denoteAt (leanConvBacking flatTableBacking true) ctrlFlatStore 1 pRedex) →
      PlaceComparedLeftSpine (leanConvBacking flatTableBacking true) ctrlFlatStore
        true .strictNeverZero ctrlEnv (fun _ => False) 0 .safe ctrlΓ 1
        (.clos 20 [] 1) [xPlace] [yPlace]
        (substBinder0 xPlace (Place.enterBinders 1 1 0 [] 1))) ∧
    defEqPlace (leanFlatConvService true) ctrlFlatStore 10 10 1 (.clos 19 [] 1) (.clos 18 [] 1) = true := by
  intro pRedex pAlias1
  have hdefeq : defEqPlace (leanFlatConvService true) ctrlFlatStore 10 10 1 pRedex pAlias1 = true := by
    decide +kernel
  have hhead : leanHeadDefEqPlace flatTableBacking true ctrlFlatStore 10 10 1 pRedex pAlias1 = true := by
    decide +kernel
  have houter : defEqPlace (leanFlatConvService true) ctrlFlatStore 10 10 1
      (.clos 19 [] 1) (.clos 18 [] 1) = true := by
    decide +kernel
  have hrelCast : ∀ (J : Expr → Expr → Expr → Prop),
      (∀ t₁ t₂, LeanConvRel flatTableBacking true ctrlFlatStore 1 t₁ t₂ →
        ∀ x y, J x y t₁ → J x y t₂) →
      ∀ x y : Expr,
      J x y (Places.denoteAt (leanConvBacking flatTableBacking true) ctrlFlatStore 1 pRedex) →
      J x y (Places.denoteAt (leanConvBacking flatTableBacking true) ctrlFlatStore 1 pAlias1) :=
    fun J hJ x y hxy =>
      defEqPlace_cast (leanFlatConvService true) ctrlFlatStore
        (leanConvDefEqSpec flatTableBacking true ctrlFlatStore) hJ
        (ctrl_clos_valid 8 1 (Nat.le_refl 1)) (ctrl_clos_valid 2 1 (Nat.le_refl 1)) hxy hdefeq
  have hft_alias2 : FastTyped true .strictNeverZero ctrlEnv (fun _ => False) 0 .safe ctrlΓ
      (.const ctrlAlias2Nm []) (.sort (.succ .zero)) := by
    simpa [ctrlAlias2Info, ConstInfo.type, Expr.instL, VLevel.inst] using
      FastTyped.const (ext := true) (pg := .strictNeverZero) (E := ctrlEnv)
        (eqs := fun _ => False) (U := 0) (safety := .safe) (Γ := ctrlΓ)
        ctrlEnv_lookup_alias2
        (by simp [constAllowed, ctrlAlias2Info, ConstInfo.isUnsafe, ConstInfo.isPartial])
        (by simp [ctrlAlias2Info, ConstInfo.type, ConstInfo.uvars, Expr.LevelWF, VLevel.WF])
        (fun _ h => (List.not_mem_nil h).elim) rfl
  have hft_alias1 : FastTyped true .strictNeverZero ctrlEnv (fun _ => False) 0 .safe ctrlΓ
      (.const ctrlAlias1Nm []) (.sort (.succ .zero)) := by
    simpa [ctrlAlias1Info, ConstInfo.type, Expr.instL, VLevel.inst] using
      FastTyped.const (ext := true) (pg := .strictNeverZero) (E := ctrlEnv)
        (eqs := fun _ => False) (U := 0) (safety := .safe) (Γ := ctrlΓ)
        ctrlEnv_lookup_alias1
        (by simp [constAllowed, ctrlAlias1Info, ConstInfo.isUnsafe, ConstInfo.isPartial])
        (by simp [ctrlAlias1Info, ConstInfo.type, ConstInfo.uvars, Expr.LevelWF, VLevel.WF])
        (fun _ h => (List.not_mem_nil h).elim) rfl
  have hft_lam : FastTyped true .strictNeverZero ctrlEnv (fun _ => False) 0 .safe ctrlΓ
      (.lam (.sort (.succ .zero)) (.bvar 0))
      (.forallE (.sort (.succ .zero)) (.sort (.succ .zero))) := by
    exact FastTyped.lam
      (FastTyped.sort (l := .succ .zero) trivial)
      (FastTyped.bvar (show LocalTyLookup (.cdecl (.sort (.succ .zero)) :: ctrlΓ) 0
        (.sort (.succ .zero)) from LocalTyLookup.zeroC))
  have hft_redex : FastTyped true .strictNeverZero ctrlEnv (fun _ => False) 0 .safe ctrlΓ
      (Places.denoteAt (leanConvBacking flatTableBacking true) ctrlFlatStore 1 pRedex)
      (.sort (.succ .zero)) := by
    rw [ctrl_denote_clos, ctrlTbl_den_8]
    simpa [Expr.inst] using FastTyped.app hft_lam hft_alias2
  have hft_exp : FastTyped true .strictNeverZero ctrlEnv (fun _ => False) 0 .safe ctrlΓ
      (Places.denoteAt (leanConvBacking flatTableBacking true) ctrlFlatStore 1 pAlias1)
      (.sort (.succ .zero)) := by
    rw [ctrl_denote_clos, ctrlTbl_den_2]
    exact hft_alias1
  have hcast : ∀ x : Expr,
      TypedHasType true .strictNeverZero ctrlEnv (fun _ => False) 0 .safe ctrlΓ x
        (Places.denoteAt (leanConvBacking flatTableBacking true) ctrlFlatStore 1 pRedex) →
      TypedHasType true .strictNeverZero ctrlEnv (fun _ => False) 0 .safe ctrlΓ x
        (Places.denoteAt (leanConvBacking flatTableBacking true) ctrlFlatStore 1 pAlias1) :=
    fun _ hx =>
      leanHeadDefEqPlace_cast_sound flatTableBacking true ctrlFlatStore ctrlStore_admitted []
        (ctrl_clos_valid 8 1 (Nat.le_refl 1)) (ctrl_clos_valid 2 1 (Nat.le_refl 1))
        hft_redex hft_exp hx hhead
  have hspine : ∀ xPlace yPlace : Place Nat ExprHead,
      xPlace.Valid exprSyntax 1 →
      TypedDefEq true .strictNeverZero ctrlEnv (fun _ => False) 0 .safe ctrlΓ
        (Places.denoteAt (leanConvBacking flatTableBacking true) ctrlFlatStore 1 xPlace)
        (Places.denoteAt (leanConvBacking flatTableBacking true) ctrlFlatStore 1 yPlace)
        (Places.denoteAt (leanConvBacking flatTableBacking true) ctrlFlatStore 1 pRedex) →
      PlaceComparedLeftSpine (leanConvBacking flatTableBacking true) ctrlFlatStore
        true .strictNeverZero ctrlEnv (fun _ => False) 0 .safe ctrlΓ 1
        (.clos 20 [] 1) [xPlace] [yPlace]
        (substBinder0 xPlace (Place.enterBinders 1 1 0 [] 1)) := by
    intro xPlace yPlace hxVal hxy
    have hinsp20 : (leanConvBacking flatTableBacking true).inspect ctrlFlatStore 20 =
        .op .forallE [(0, 2), (1, 0)] := by
      change FlatExprTable.inspect ctrlFlatTbl 20 = _
      unfold FlatExprTable.inspect
      simp only [show 20 < ctrlFlatTbl.entries.size by decide, ↓reduceDIte]
      rfl
    have hopen20 : openLayer (leanConvBacking flatTableBacking true) ctrlFlatStore 1
        (.clos 20 [] 1) =
        .op .forallE [(0, pAlias1), (1, Place.enterBinders 1 1 0 [] 1)] := by
      rw [openLayer, hinsp20]
      rfl
    exact placeLeftSpine_enter_leanHeadConv flatTableBacking true ctrlFlatStore
      ctrlStore_admitted [] (ctrl_clos_valid 20 1 (Nat.le_refl 1)) hopen20
      (ctrl_clos_valid 8 1 (Nat.le_refl 1)) hxVal hft_redex hft_exp hhead hxy
      (.stop (substBinder0_valid_of_openLayer (ctrl_clos_valid 20 1 (Nat.le_refl 1)) hopen20
        (by simp) hxVal))
  exact ⟨hdefeq, hhead, hrelCast, hcast, hspine, houter⟩

/-- **Family 1 Negative Control 1 (Caveat #1 — Domain-Mismatched `λ`-`η`
All-Fuel Rejection vs Generic Untyped `DefEq`):**
1. Typed Lean `leanFlatConvService true` (`enableLamEta = false`) rejects
   `λ (_ : Prop). g (bvar 0)` vs `g` for ALL `(wf, f)`.
2. Typed Lean `leanFlatConvService true` rejects domain-mismatched
   `λ (_ : Prop). bvar 0` vs `λ (_ : Type 0). bvar 0` for ALL `(wf, f)` (even
   though both bodies are identical `bvar 0`).
3. Contrast: generic untyped `DefEq.Controls.convService` (`enableLamEta = true`)
   accepts `λ. f 0 ≡ f` (`DefEq.Controls.positive_zero_copy_lam_eta_under_binders`). -/
theorem family1_negative_caveat1_lamEta_domain_mismatch_all_fuel :
    (leanFlatConvService true).enableLamEta = false ∧
    (∀ wf f, defEqPlace (leanFlatConvService true) ctrlFlatStore wf f 1
      (.clos 11 [] 1) (.clos 9 [] 1) = false) ∧
    (∀ wf f, defEqPlace (leanFlatConvService true) ctrlFlatStore wf f 1
      (.clos 6 [] 1) (.clos 7 [] 1) = false) ∧
    (DefEq.Controls.convService.enableLamEta = true ∧
      defEqPlace DefEq.Controls.convService DefEq.Controls.sampleConvEnv 10 4 1
        (.clos (.lam (.app (.var 1) (.var 0))) [.rigid 0] 1) (.rigid 0) = true) := by
  refine ⟨rfl, ?_, ?_, rfl, DefEq.Controls.positive_zero_copy_lam_eta_under_binders.1⟩
  · apply leanDefEqPlace_false_of_distinct_inert_heads flatTableBacking true ctrlFlatStore
      (ctrl_clos_valid 11 1 (Nat.le_refl 1)) (ctrl_clos_valid 9 1 (Nat.le_refl 1))
    · rw [ctrl_denote_clos, ctrlTbl_den_11]; rfl
    · rw [ctrl_denote_clos, ctrlTbl_den_9]; rfl
    · rw [ctrl_denote_clos, ctrlTbl_den_11, leanDeltaSourceStep_eq_spine]; rfl
    · rw [ctrl_denote_clos, ctrlTbl_den_9, leanDeltaSourceStep_eq_spine]; rfl
    · rw [ctrl_denote_clos, ctrlTbl_den_11, ctrl_denote_clos, ctrlTbl_den_9]
      simp [exprSplit, LayerHeadDisjoint]
  · apply leanDefEqPlace_false_of_lam_mismatch flatTableBacking true ctrlFlatStore
      (ctrl_clos_valid 6 1 (Nat.le_refl 1)) (ctrl_clos_valid 7 1 (Nat.le_refl 1))
      (by rw [ctrl_denote_clos, ctrlTbl_den_6])
      (by rw [ctrl_denote_clos, ctrlTbl_den_7])
    left
    intro pA qA hpA hqA hdpA hdqA
    apply leanDefEqPlace_false_of_distinct_inert_heads flatTableBacking true ctrlFlatStore hpA hqA
    · rw [hdpA]; rfl
    · rw [hdqA]; rfl
    · rw [hdpA, leanDeltaSourceStep_eq_spine]; rfl
    · rw [hdqA, leanDeltaSourceStep_eq_spine]; rfl
    · rw [hdpA, hdqA]; simp [exprSplit, LayerHeadDisjoint]

/-- **Family 1 Negative Control 2 (Caveat #2 — `struct`-`η` Boundary All-Fuel
Rejection vs Generic Untyped `DefEq`):**
1. Typed Lean `leanFlatConvService true` (`structEta = fun _ _ _ _ => none`)
   rejects `Pair.mk (Pair.0 x) (Pair.1 x)` vs `x` for ALL `(wf, f)` without a
   common non-`Prop` structure typing guard.
2. Contrast: generic untyped `DefEq.Controls.convService` accepts
   `mkPair (fst x) (snd x) ≡ x` (`DefEq.Controls.positive_zero_copy_struct_eta`). -/
theorem family1_negative_caveat2_structEta_boundary_all_fuel :
    (∀ s d p q, (leanFlatConvService true).structEta s d p q = none) ∧
    (∀ wf f, defEqPlace (leanFlatConvService true) ctrlFlatStore wf f 1
      (.clos 17 [] 1) (.clos 13 [] 1) = false) ∧
    defEqPlace DefEq.Controls.convService DefEq.Controls.sampleConvEnv 10 4 1
      (.app .mkPair [.app .fst [.rigid 0], .app .snd [.rigid 0]]) (.rigid 0) = true := by
  refine ⟨fun _ _ _ _ => rfl, ?_, DefEq.Controls.positive_zero_copy_struct_eta.1⟩
  apply leanDefEqPlace_false_of_distinct_inert_heads flatTableBacking true ctrlFlatStore
    (ctrl_clos_valid 17 1 (Nat.le_refl 1)) (ctrl_clos_valid 13 1 (Nat.le_refl 1))
  · rw [ctrl_denote_clos, ctrlTbl_den_17]; rfl
  · rw [ctrl_denote_clos, ctrlTbl_den_13]; rfl
  · rw [ctrl_denote_clos, ctrlTbl_den_17, leanDeltaSourceStep_eq_spine]; rfl
  · rw [ctrl_denote_clos, ctrlTbl_den_13, leanDeltaSourceStep_eq_spine]; rfl
  · rw [ctrl_denote_clos, ctrlTbl_den_17, ctrl_denote_clos, ctrlTbl_den_13]
    simp [exprSplit, LayerHeadDisjoint]

/-- **Family 1 Negative Control 3 (Caveat #3 — Binder-Descent `bvarZeta`
All-Fuel Rejection vs Depth-Oblivious `Check.localVal?`):**
In `ctrlFlatStore` (`baseDepth = 1`, `Γ = [.ldecl (Type 0) Prop]`):
1. Raw depth-oblivious `Check.localVal? ctrlFlatStore.cfg.Γ 0` returns
   `some (Prop, Type 0)` and raw `leanFastStep ctrlFlatStore.cfg (.bvar 0)`
   reduces `.bvar 0` to `Prop`.
2. Under a newly entered binder (`d = baseDepth + 1 = 2`), depth-safe
   `leanDepthFireHead` refuses to zeta-reduce inner `.bvar 0` (`= none`), and
   `leanFastStep (cfgAtDepth 1 ctrlFlatStore.cfg 2) (.bvar 0) = none`.
3. Consequently, `defEqPlace (leanFlatConvService true)` rejects
   `λ (_ : Prop). bvar 0` vs `λ (_ : Prop). Prop` for ALL `(wf, f)`.
4. Contrast: at the same depth `d = 2`, outer index `.bvar 1` DOES cleanly
   zeta-reduce via `leanDepthFireHead` to `.clos 0 [] 1` (`Prop`)! -/
theorem family1_negative_caveat3_bvarZeta_under_binder_all_fuel :
    Check.localVal? ctrlFlatStore.cfg.Γ 0 = some (.sort .zero, .sort (.succ .zero)) ∧
    leanFastStep ctrlFlatStore.cfg (.bvar 0) = some (.sort .zero) ∧
    leanDepthFireHead flatTableBacking true ctrlFlatStore 2 (.bvar 0) = none ∧
    leanFastStep (cfgAtDepth ctrlFlatStore.baseDepth ctrlFlatStore.cfg 2) (.bvar 0) = none ∧
    (∀ wf f, defEqPlace (leanFlatConvService true) ctrlFlatStore wf f 1
      (.clos 6 [] 1) (.clos 18 [] 1) = false) ∧
    leanDepthFireHead flatTableBacking true ctrlFlatStore 2 (.bvar 1) = some (.clos 0 [] 1) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl⟩
  apply leanDefEqPlace_false_of_lam_mismatch flatTableBacking true ctrlFlatStore
    (ctrl_clos_valid 6 1 (Nat.le_refl 1)) (ctrl_clos_valid 18 1 (Nat.le_refl 1))
    (by rw [ctrl_denote_clos, ctrlTbl_den_6])
    (by rw [ctrl_denote_clos, ctrlTbl_den_18])
  right
  intro pb qb hpb hqb hdpb hdqb
  apply leanDefEqPlace_false_of_distinct_inert_heads flatTableBacking true ctrlFlatStore hpb hqb
  · rw [hdpb]; rfl
  · rw [hdqb]; rfl
  · rw [hdpb, leanDeltaSourceStep_eq_spine]; rfl
  · rw [hdqb, leanDeltaSourceStep_eq_spine]; rfl
  · rw [hdpb, hdqb]; simp [exprSplit, LayerHeadDisjoint]

/-! ### 4.2 Family 2 Positive & Negative Controls (PeTTa `|->` & HE `let*`) -/

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.MeTTa.EvaluationControl

/-- **Family 2 Positive Control:**
1. Shadowed PeTTa `|->` environment `[("x", inner), ("x", outer), ("y", $x)]`
   evaluated via zero-copy `runWhnf mettaHeadService` resolves `$x` to `inner`
   and `$y` to open `$x` without double-substituting `"x"`, matching
   `OperandMachine.run`.
2. Shadowed HE `let*` chain `[("x", 1), ("x", 2)]` returning `$x` reduces via
   zero-copy `runWhnf mettaHeadService` to `num 2`, agreeing with
   `SequencingForms.runDo`, `letStar`, and `letLex`.
3. Zero-copy `eqPlaceAt (termBacking BoundOperands.Head)` equates open quoted
   expressions across differing environments (`BoundOperands.open_data`). -/
theorem family2_positive_shadowed_binders_and_quoted_eq :
    let σ : Subst := [("x", .symbol "inner"), ("x", .symbol "outer"), ("y", .var "x")]
    let body : Atom := .expression [.var "x", .var "y"]
    (∃ fuel w,
      runWhnf mettaHeadService () 0 fuel
        (.clos (mettaAppSpine (mettaCompile (BoundOperands.names σ) body)
          ((σ.map fun b => mettaDatum b.2).reverse)) [] 0) = some w ∧
      Places.denoteAt mettaBacking () 0 w = mettaDatum (.expression [.symbol "inner", .var "x"])) ∧
    (∃ fuel w,
      runWhnf mettaHeadService () 0 fuel
        (.clos (compileLetStar [] [("x", SequencingForms.num 1), ("x", SequencingForms.num 2)]
          (.var "x")) [] 0) = some w ∧
      Places.denoteAt mettaBacking () 0 w = mettaDatum (SequencingForms.num 2)) ∧
    (let a := Serial.form "empty" [.var "x", .var "x"]
     let b := Serial.form "empty" [.var "y", .var "y"]
     let env : Subst := [("x", .var "y"), ("x", .symbol "late"), ("y", .symbol "local")]
     eqPlaceAt (termBacking BoundOperands.Head) () 0
       (boundQuotedPlace env a 0) 0 (boundQuotedPlace [] b 0) = true) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨fuel, w, hrun, hden, _, _, _⟩ :=
      mettaRunWhnf_operand_agrees_operandMachine
        [("x", .symbol "inner"), ("x", .symbol "outer"), ("y", .var "x")]
        (.expression [.var "x", .var "y"]) 0
    exact ⟨fuel, w, hrun, hden⟩
  · obtain ⟨fuel, w, hrun, hden, _, _, _⟩ :=
      mettaRunWhnf_letStar_agrees_sequencingForms
        [("x", SequencingForms.num 1), ("x", SequencingForms.num 2)] (.var "x")
    exact ⟨fuel, w, hrun, hden⟩
  · dsimp only
    rw [eqPlaceAt_boundQuoted_iff_equalQuoted 0]
    exact BoundOperands.open_data.2.2

/-- **Family 2 Negative Control:**
1. **Capture-avoidance rejection (`matchPlaceScoped`):** matching pattern
   `(bind "x" $0)` against `(bind "x" (bvar 0))` under `termBacking` FAILS
   (`= none`) because `bvar 0` cannot escape the binder.
2. **Lexical vs unification scope separation:** rebinding `$x` returns `[2]`
   under lexical scope (`evalLetStarAtom` / `runLetLexChain` / `rebindLex`) but
   `[]` under logic-variable scope (`SequencingForms.rebindUnify`).
3. **Quoted vs evaluated inequality:** `eqPlaceAt` rejects equating
   `(empty $x $x)` and `(empty $y $y)` under the SAME `env`, AND rejects
   equating an unevaluated PeTTa `|->` redex with its reduced result. -/
theorem family2_negative_capture_lexical_vs_unify_and_quoted_vs_eval :
    let patBind : Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.TreePat BoundOperands.Head Nat :=
      .node (.bind "x") (.cons 1 (.mvar 0) .nil)
    let boundBody : Place BoundOperands.SyntaxTree BoundOperands.Head :=
      .clos (.node (.bind "x") (.cons 1 (.idx 0) .nil)) [] 0
    matchPlaceScoped (termBacking BoundOperands.Head) () 0 0 patBind (fun _ => none) boundBody = none ∧
    (evalLetStarAtom [] [("x", SequencingForms.num 1), ("x", SequencingForms.num 2)] (.var "x") =
      SequencingForms.num 2 ∧
     SequencingForms.rebindLex = [2] ∧
     SequencingForms.rebindUnify = []) ∧
    (let a := Serial.form "empty" [.var "x", .var "x"]
     let b := Serial.form "empty" [.var "y", .var "y"]
     let env : Subst := [("x", .var "y"), ("x", .symbol "late"), ("y", .symbol "local")]
     eqPlaceAt (termBacking BoundOperands.Head) () 0
       (boundQuotedPlace env a 0) 0 (boundQuotedPlace env b 0) = false) ∧
    eqPlaceAt mettaBacking () 0
      (.clos (.call (.bind "x" (.bvar 0)) (.sym "alpha")) [] 0)
      0 (.clos (.sym "alpha") [] 0) = false := by
  refine ⟨?_, ⟨rfl, SequencingForms.lexical_ne_unify⟩, ?_, metta_quoted_vs_evaluated_separated.1⟩
  · have hnf : noFreeBelow (termBacking BoundOperands.Head) () 1 1
        (Place.enterBinders 0 1 (.idx 0) [] 0) = false := by
      cases h : noFreeBelow (termBacking BoundOperands.Head) () 1 1
          (Place.enterBinders 0 1 (.idx 0) [] 0) with
      | false => rfl
      | true =>
        have hwf : (Place.enterBinders (Node := BoundOperands.SyntaxTree) (H := BoundOperands.Head)
            0 1 (.idx 0) [] 0).WF 1 := by
          simpa using Place.enterBinders_wf (Node := BoundOperands.SyntaxTree)
            (H := BoundOperands.Head) (d := 0) (k := 1) (c := .idx 0) (env := []) (orig := 0)
            (Nat.le_refl 0) (fun _ h => nomatch h)
        have hspec := (noFreeBelow_iff (termBacking BoundOperands.Head) () hwf).mp h
        have hden : Places.denoteAt (termBacking BoundOperands.Head) () 1
            (Place.enterBinders 0 1 (.idx 0) [] 0) = .idx 0 := by
          rw [Place.enterBinders, denoteAt_clos]
          simp [freshRigids, denoteAt_rigid, termBacking, Backing.identity,
            termBindingSyntax, termSubst]
        rw [hden] at hspec
        have h0 := hspec 0 (Nat.zero_lt_one)
        simp at h0
    have hopen : openLayer (termBacking BoundOperands.Head) () 0
        (.clos (.node (.bind "x") (.cons 1 (.idx 0) .nil)) [] 0) =
        .op (.bind "x") [(1, Place.enterBinders 0 1 (.idx 0) [] 0)] := by
      rw [openLayer]; rfl
    simp only [matchPlaceScoped, hopen, ↓reduceIte, matchPlaceFieldsScoped, Nat.zero_add, hnf,
      Bool.false_eq_true, Option.bind_none]
  · dsimp only
    cases h : eqPlaceAt (termBacking BoundOperands.Head) () 0
        (boundQuotedPlace [("x", .var "y"), ("x", .symbol "late"), ("y", .symbol "local")]
          (Serial.form "empty" [.var "x", .var "x"]) 0)
        0 (boundQuotedPlace [("x", .var "y"), ("x", .symbol "late"), ("y", .symbol "local")]
          (Serial.form "empty" [.var "y", .var "y"]) 0) with
    | false => rfl
    | true =>
      have hq := (eqPlaceAt_boundQuoted_iff_equalQuoted 8 0 0 _ _ _ _).mp h
      rw [BoundOperands.open_data.2.1] at hq; cases hq

/-! ### 4.3 Family 3 Positive & Negative Controls (`Thinnings.Store` & `SpaceFileBuffer`) -/

open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings

/-- Canonical `Thinnings.Store` for `(app t1 t1)` (`MatchControls.St₁`). -/
def ctrlThinStore1 : { St : Store SharingControls.H // Canonical St } :=
  ⟨MatchControls.St₁, (encodeR_spec [] canonical_nil _).2.1⟩

/-- Canonical `Thinnings.Store` for `(app t1 t2)` (`MatchControls.St₂`). -/
def ctrlThinStore2 : { St : Store SharingControls.H // Canonical St } :=
  ⟨MatchControls.St₂, (encodeR_spec [] canonical_nil _).2.1⟩

/-- Concrete `SpaceFileTerms.Tm` with repeated and distinct variables. -/
def ctrlSFTerm : SFTm := .app (.app (.sym 7) (.var 42)) (.var 99)

/-- Non-linear diagonal pattern `(app $0 $0)` for `SpaceFileHead`. -/
def ctrlSFDiagPat : TreePat SpaceFileHead Nat :=
  .node .app (.cons 0 (.mvar 0) (.cons 0 (.mvar 0) .nil))

/-- **Family 3 Positive Control (`Thinnings.Store` & `SpaceFileBuffer`):**
1. On canonical `Thinnings.Store` `MatchControls.St₁`, zero-copy `matchPlace`
   matches `(app $0 $0)` against `(app t1 t1)` (`isSome = true`, agreeing with
   `Thinnings.matchR`) and `eqPlaceAt` accepts equal canonical refs.
2. On flat serialized `SpaceFileBuffer`:
   - lossless roundtrip on `ctrlSFTerm`,
   - zero-copy slot readback of `SpaceFileTerms.encode ctrlSFTerm` back to
     `ctrlSFTerm`,
   - alpha-invariant `eqPlaceAt` accepting `encode ctrlSFTerm` vs
     `encode (rename (· + 10) ctrlSFTerm)` at distinct offsets in one buffer,
   - non-linear `matchPlace spaceFileBacking` succeeding on
     `ofTm (.app (.sym 5) (.sym 5))` against `(app $0 $0)`. -/
theorem family3_positive_thinnings_and_spaceFile :
    (matchPlace (thinningsStoreBacking SharingControls.H) ctrlThinStore1 0
      MatchControls.pDiag (fun _ => none) (placeOfRef MatchControls.r₁)).isSome = true ∧
    eqPlaceAt (thinningsStoreBacking SharingControls.H) ctrlThinStore1 0
      (placeOfRef MatchControls.r₁) 0 (placeOfRef MatchControls.r₁) = true ∧
    Places.denoteAt spaceFileBacking (SpaceFileBuffer.ofTm ctrlSFTerm) 0 (.clos 0 [] 0) = ctrlSFTerm ∧
    (let res := SpaceFileBuffer.ofTmPair
       (SpaceFileTerms.encode ctrlSFTerm)
       (SpaceFileTerms.encode (SpaceFileTerms.rename (· + 10) ctrlSFTerm))
     eqPlaceAt spaceFileBacking res.1 0 (.clos res.2.1 [] 0) 0 (.clos res.2.2 [] 0) = true) ∧
    (matchPlace spaceFileBacking (SpaceFileBuffer.ofTm (.app (.sym 5) (.sym 5))) 0
      ctrlSFDiagPat (fun _ => none) (.clos 0 [] 0)).isSome = true := by
  have hr₁ : CanonRef ctrlThinStore1.1 MatchControls.r₁ := (encodeR_spec [] canonical_nil _).2.2.1
  have hthin_match : (matchPlace (thinningsStoreBacking SharingControls.H) ctrlThinStore1 0
      MatchControls.pDiag (fun _ => none) (placeOfRef MatchControls.r₁)).isSome = true := by
    have hcomm := matchPlace_thinnings_agrees_matchR ctrlThinStore1 MatchControls.pDiag
      MatchControls.none₀ MatchControls.r₁ (fun _ _ h => by cases h) hr₁
    have hnone_eq : placeSubstOfRefs (H := SharingControls.H) MatchControls.none₀ = fun _ => none := by
      funext _; rfl
    rw [hnone_eq] at hcomm
    have hmr : (matchR MatchControls.pDiag MatchControls.St₁ MatchControls.none₀ MatchControls.r₁).isSome = true := by
      have h := MatchControls.diag_matches
      cases hm : matchR MatchControls.pDiag MatchControls.St₁ MatchControls.none₀ MatchControls.r₁ with
      | none => simp [hm] at h
      | some _ => rfl
    have hmap := congrArg Option.isSome hcomm
    simp only [Option.isSome_map] at hmap
    exact hmap.trans hmr
  have hthin_eq : eqPlaceAt (thinningsStoreBacking SharingControls.H) ctrlThinStore1 0
      (placeOfRef MatchControls.r₁) 0 (placeOfRef MatchControls.r₁) = true :=
    (eqPlaceAt_thinnings_iff_ref_eq ctrlThinStore1 hr₁ hr₁).mpr rfl
  have hsf_alpha :
      let res := SpaceFileBuffer.ofTmPair
        (SpaceFileTerms.encode ctrlSFTerm)
        (SpaceFileTerms.encode (SpaceFileTerms.rename (· + 10) ctrlSFTerm))
      eqPlaceAt spaceFileBacking res.1 0 (.clos res.2.1 [] 0) 0 (.clos res.2.2 [] 0) = true :=
    spaceFileBacking_encode_alpha_eqPlaceAt (· + 10) (fun _ _ h => Nat.add_right_cancel h) ctrlSFTerm
  have hsf_match : (matchPlace spaceFileBacking (SpaceFileBuffer.ofTm (.app (.sym 5) (.sym 5))) 0
      ctrlSFDiagPat (fun _ => none) (.clos 0 [] 0)).isSome = true := by
    have hcomm := spaceFileBacking_matchPlace_commutes (SpaceFileBuffer.ofTm (.app (.sym 5) (.sym 5)))
      0 ctrlSFDiagPat (fun _ => none) (.clos 0 [] 0)
      (fun _ _ _ h => by cases h) (spaceFile_clos_nil_valid 0 0)
    rw [spaceFileBacking_roundtrip] at hcomm
    have hmap := congrArg Option.isSome hcomm
    simp only [Option.isSome_map] at hmap
    rw [hmap]
    decide
  exact ⟨hthin_match, hthin_eq, spaceFileBacking_roundtrip ctrlSFTerm, hsf_alpha, hsf_match⟩

/-- **Family 3 Negative Control (`Thinnings.Store` & `SpaceFileBuffer`):**
1. On canonical `Thinnings.Store` `MatchControls.St₂` (`(app t1 t2)` where `t1`
   and `t2` share one stored node under distinct thinnings!), zero-copy
   `matchPlace` REJECTS `(app $0 $0)` (`= none`, agreeing with `Thinnings.matchR`),
   and `eqPlaceAt` REJECTS distinct canonical refs.
2. On flat serialized `SpaceFileBuffer`:
   - `eqPlaceAt spaceFileBacking` rejects distinct serialized records
     `.app (.sym 5) (.sym 6)` vs `.app (.sym 5) (.sym 7)`,
   - non-linear `matchPlace spaceFileBacking` rejects `(app $0 $0)` on
     `ofTm (.app (.sym 5) (.sym 6))` (`= none`),
   - distinct sharing structures `encode (.app (.var 0) (.var 0))` vs
     `encode (.app (.var 0) (.var 1))` are rejected by `eqPlaceAt spaceFileBacking`. -/
theorem family3_negative_thinnings_and_spaceFile :
    matchPlace (thinningsStoreBacking SharingControls.H) ctrlThinStore2 0
      MatchControls.pDiag (fun _ => none) (placeOfRef MatchControls.r₂) = none ∧
    (let res := SpaceFileBuffer.ofTmPair (.app (.sym 5) (.sym 6)) (.app (.sym 5) (.sym 7))
     eqPlaceAt spaceFileBacking res.1 0 (.clos res.2.1 [] 0) 0 (.clos res.2.2 [] 0) = false) ∧
    matchPlace spaceFileBacking (SpaceFileBuffer.ofTm (.app (.sym 5) (.sym 6))) 0
      ctrlSFDiagPat (fun _ => none) (.clos 0 [] 0) = none ∧
    (let res := SpaceFileBuffer.ofTmPair
       (SpaceFileTerms.encode (.app (.var 0) (.var 0)))
       (SpaceFileTerms.encode (.app (.var 0) (.var 1)))
     eqPlaceAt spaceFileBacking res.1 0 (.clos res.2.1 [] 0) 0 (.clos res.2.2 [] 0) = false) := by
  have hr₂ : CanonRef ctrlThinStore2.1 MatchControls.r₂ := (encodeR_spec [] canonical_nil _).2.2.1
  have hthin_rej : matchPlace (thinningsStoreBacking SharingControls.H) ctrlThinStore2 0
      MatchControls.pDiag (fun _ => none) (placeOfRef MatchControls.r₂) = none := by
    have hcomm := matchPlace_thinnings_agrees_matchR ctrlThinStore2 MatchControls.pDiag
      MatchControls.none₀ MatchControls.r₂ (fun _ _ h => by cases h) hr₂
    have hnone_eq : placeSubstOfRefs (H := SharingControls.H) MatchControls.none₀ = fun _ => none := by
      funext _; rfl
    rw [hnone_eq] at hcomm
    have hmr : matchR MatchControls.pDiag ctrlThinStore2.1 MatchControls.none₀ MatchControls.r₂ = none := by
      have h := MatchControls.diag_refuses
      cases hm : matchR MatchControls.pDiag MatchControls.St₂ MatchControls.none₀ MatchControls.r₂ with
      | none => exact hm
      | some _ => simp [hm] at h
    rw [hmr, Option.map_none] at hcomm
    exact Option.map_eq_none_iff.mp hcomm
  have hsf_neq :
      let res := SpaceFileBuffer.ofTmPair (.app (.sym 5) (.sym 6)) (.app (.sym 5) (.sym 7))
      eqPlaceAt spaceFileBacking res.1 0 (.clos res.2.1 [] 0) 0 (.clos res.2.2 [] 0) = false := by
    dsimp only
    cases h : eqPlaceAt spaceFileBacking
        (SpaceFileBuffer.ofTmPair (.app (.sym 5) (.sym 6)) (.app (.sym 5) (.sym 7))).1 0
        (.clos (SpaceFileBuffer.ofTmPair (.app (.sym 5) (.sym 6)) (.app (.sym 5) (.sym 7))).2.1 [] 0) 0
        (.clos (SpaceFileBuffer.ofTmPair (.app (.sym 5) (.sym 6)) (.app (.sym 5) (.sym 7))).2.2 [] 0) with
    | false => rfl
    | true =>
      have hden := spaceFileBacking_ofTmPair_denote (.app (.sym 5) (.sym 6)) (.app (.sym 5) (.sym 7))
      have heq := (eqPlaceAt_iff spaceFileBacking _
        (spaceFile_clos_nil_valid _ 0).1 (spaceFile_clos_nil_valid _ 0).2
        (spaceFile_clos_nil_valid _ 0).1 (spaceFile_clos_nil_valid _ 0).2).mp h
      rw [hden.1, hden.2] at heq; cases heq
  have hsf_match_rej :
      matchPlace spaceFileBacking (SpaceFileBuffer.ofTm (.app (.sym 5) (.sym 6))) 0
        ctrlSFDiagPat (fun _ => none) (.clos 0 [] 0) = none := by
    have hcomm := spaceFileBacking_matchPlace_commutes (SpaceFileBuffer.ofTm (.app (.sym 5) (.sym 6)))
      0 ctrlSFDiagPat (fun _ => none) (.clos 0 [] 0)
      (fun _ _ _ h => by cases h) (spaceFile_clos_nil_valid 0 0)
    rw [spaceFileBacking_roundtrip] at hcomm
    have hmt : matchT ctrlSFDiagPat (denoteSpaceFileSubst (Var := Nat)
        (SpaceFileBuffer.ofTm (.app (.sym 5) (.sym 6))) (fun _ => none))
        (tmToTerm (.app (.sym 5) (.sym 6))) = none := by
      have hfn : denoteSpaceFileSubst (Var := Nat) (SpaceFileBuffer.ofTm (.app (.sym 5) (.sym 6)))
          (fun _ => none) = (fun _ : Nat => none) := by funext _; rfl
      rw [hfn]; decide
    rw [hmt] at hcomm
    exact Option.map_eq_none_iff.mp hcomm
  have hsf_enc_neq :
      let res := SpaceFileBuffer.ofTmPair
        (SpaceFileTerms.encode (.app (.var 0) (.var 0)))
        (SpaceFileTerms.encode (.app (.var 0) (.var 1)))
      eqPlaceAt spaceFileBacking res.1 0 (.clos res.2.1 [] 0) 0 (.clos res.2.2 [] 0) = false := by
    dsimp only
    cases h : eqPlaceAt spaceFileBacking
        (SpaceFileBuffer.ofTmPair (SpaceFileTerms.encode (.app (.var 0) (.var 0)))
          (SpaceFileTerms.encode (.app (.var 0) (.var 1)))).1 0
        (.clos (SpaceFileBuffer.ofTmPair (SpaceFileTerms.encode (.app (.var 0) (.var 0)))
          (SpaceFileTerms.encode (.app (.var 0) (.var 1)))).2.1 [] 0) 0
        (.clos (SpaceFileBuffer.ofTmPair (SpaceFileTerms.encode (.app (.var 0) (.var 0)))
          (SpaceFileTerms.encode (.app (.var 0) (.var 1)))).2.2 [] 0) with
    | false => rfl
    | true =>
      have hden := spaceFileBacking_ofTmPair_denote
        (SpaceFileTerms.encode (.app (.var 0) (.var 0)))
        (SpaceFileTerms.encode (.app (.var 0) (.var 1)))
      have heq := (eqPlaceAt_iff spaceFileBacking _
        (spaceFile_clos_nil_valid _ 0).1 (spaceFile_clos_nil_valid _ 0).2
        (spaceFile_clos_nil_valid _ 0).1 (spaceFile_clos_nil_valid _ 0).2).mp h
      rw [hden.1, hden.2] at heq
      have hne : SpaceFileTerms.encode (.app (.var 0) (.var 0)) ≠
          SpaceFileTerms.encode (.app (.var 0) (.var 1)) := by decide
      exact absurd heq hne
  exact ⟨hthin_rej, hsf_neq, hsf_match_rej, hsf_enc_neq⟩

end Controls

end Mettapedia.Machines.Places.Instances
