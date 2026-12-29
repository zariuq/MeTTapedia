module

public import Mettapedia.Machines.Places.Whnf
public import Mettapedia.Machines.Places.TelescopeFormation
public import Mettapedia.Languages.Lean.Spec.Invariants

/-!
# Lean fast-path weak-head reduction service on `Place`s

This module instantiates the generic zero-materialization weak-head closure
machine `Mettapedia.Machines.Places.Whnf` (`HeadService`, `runWhnf`,
`whnfPlace_iff`) for Lean's specification syntax `Mettapedia.Languages.Lean.Spec.Expr`
over arbitrary `Backing exprSyntax B Node` stores — including direct in-memory
`exprBacking` (`Node = Expr`) and flat `Array` DAG/arena tables
`flatTableBacking` (`Node = Nat`, zero `Expr` materialization).

## Architecture

1. **Restricted fast-path configuration & source semantics (`LeanFastCfg`,
   `RecFastRule`, `leanFastStep`):**
   Covers `β`, `ζ` (when `ext = true`), local `bvarZeta` (`ext = true`),
   disjoint closed `δ` (toggleable via `useDelta : Bool`), directly saturated
   non-`Prop` `projBeta` (guarded by `Check.neverPropB` and `Check.structRec?`),
   directly saturated curried `ι`/recursor rules (`RecFastRule`, with exact
   parameter matching via zero-materialization `eqPlaceAt`), and directly
   saturated 2-argument left-to-right strict `NatOp` literal arithmetic.
   * `Prop`-sorted structures (`neverPropB = false`), unsaturated operators,
     non-constructor major premises / projection targets (where `Check.lean`'s
     `ctorFor` / `structEta` / K-like reduction would be needed), and
     non-literal `NatOp` arguments stay neutral (honest residual cases).
   * Closed `δ` heads are explicitly disjoint from `demand`-handled heads
     (`NatOp` and `RecFastRule`).

2. **Generic `HeadService` instantiation (`LeanStore`, `leanHeadService`,
   `leanExprHeadService`, `leanFlatHeadService`):**
   * 100% computable `runWhnf` with zero runtime `denoteAt` calls; `projBeta`
     extracts the field `Place` directly via `openLayer`, `ι` builds a single
     `Place.clos rhsNode env 0`, and `NatOp` constructs a 0-arity `Place.app`.
   * Exact adequacy (`leanHeadWhnf_iff`, `leanExprWhnf_iff`, `leanFlatWhnf_iff`)
     inherited directly from `Whnf.whnfPlace_iff`.

3. **Explicit revision guard (`RevisionPreserves`, `StoreRevisionPreserves`):**
   Conservative environment and arena extensions preserve `leanFastStep`,
   produce the exact same `runWhnf` `Place` (`leanWhnfPlace_of_revision`), and
   transport `TypedDefEq` soundness monotonically (`leanWhnfPlace_revision_sound`).

4. **Typed soundness into `TypedDefEq` and `DirectionalCast`'s `Check.Lift`
   (zero unique-typing assumption, zero product-injectivity postulate):**
   * `StructConvStep` and `FastTyped` characterize structural derivations whose
     fast-path reductions preserve typing and produce `TypedDefEq` from Lean
     `Spec`'s genuine rules (`beta`, `zeta`, `bvarZeta`, `delta`, `projLiteral` +
     `projBeta` + `FormedTelescope` + `Check.neverPropB_sound`, `extra` +
     `GeneralFilling`, and `NatOp.Family`).
   * `leanWhnfPlace_typed_sound` lifts single-step soundness through
     `SourceReduces` and `whnfPlace_sound`.
   * `leanWhnfPlace_checkLift_sound` and `whnfEqPlaceCheck_sound` plug
     zero-materialization WHNF directly into `DirectionalCast.place_cast_sound`
     and `DirectionalCast.place_consume_cast_openLayer`.

5. **Concrete positive and negative controls (`Controls`):**
   Full `FlatExprTable` fast path (`β` + `ζ` + `bvarZeta` + closed `δ` +
   non-`Prop` `projBeta` skipping a divergent field), curried `Nat.rec` (`ι`)
   and `Nat.add` (`NatOp`), conservative revision preservation, refused `Prop`
   projection, stuck neutral / unsaturated residuals, and detected revision
   breakage.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.LeanHeadService

open Lean4Lean
open _root_.Lean (Name DefinitionSafety)
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Expr
open Mettapedia.Languages.Lean.Spec.NatLitArith
open Mettapedia.Machines.Places
open Mettapedia.Machines.Places.LeanExpr
open Mettapedia.Machines.Places.TelescopeFormation
open Mettapedia.Machines.Places.Whnf

/-! ## 1. Head classification, curriedness, and configuration -/

/-- Head role classification for Lean `ExprHead`, parameterized by `ext`:
when `ext = true`, `.letE` contracts by `ζ`; when `ext = false` (core judgment),
`.letE` is treated as inert `.other`. -/
def leanHeadRoleOf (ext : Bool) : ExprHead → HeadRole
  | .app => .app
  | .lam => .lam 1
  | .letE => if ext then .letE 1 2 else .other
  | _ => .other

/-- Extended Lean head role classification (`β` at field 1, `ζ` at fields 1/2). -/
abbrev leanHeadRole : ExprHead → HeadRole := leanHeadRoleOf true

/-- Curried strict-operator flag on `ExprHead`: constants (`NatOp` and
recursors) are applied curried through `.app`; projections `.proj` are direct
1-argument nodes. -/
def leanIsCurried : ExprHead → Bool
  | .const _ _ => true
  | _ => false

/-- A directly saturated, pre-instantiated fast-path recursor / `ι` computation
rule.

`rhsBody` is pre-instantiated at the rule's universe levels and closed over
`preArity + ctorFields` de Bruijn binders corresponding outermost-first to
`preArgs ++ fields` (so newest-first closure environment is
`fields.reverse ++ preArgs.reverse`). -/
structure RecFastRule where
  recName : Name
  recLevels : List VLevel
  preArity : Nat
  ctorName : Name
  ctorLevels : List VLevel
  ctorParams : Nat
  ctorFields : Nat
  rhsBody : Expr

/-- Restricted Lean fast-path configuration parameterized by `ext : Bool`. -/
structure LeanFastCfg (ext : Bool) where
  pg : ProjGuardPolicy
  E : Env
  U : Nat
  safety : DefinitionSafety
  Γ : List LocalDecl
  useDelta : Bool
  arithL : List NatOp
  recRules : List RecFastRule

/-- Computable equality of two `Expr` lists via `Expr.eqB`. -/
def exprListEqB : List Expr → List Expr → Bool
  | [], [] => true
  | x :: xs, y :: ys => x.eqB y && exprListEqB xs ys
  | _, _ => false

theorem exprListEqB_iff : ∀ {xs ys : List Expr}, exprListEqB xs ys = true ↔ xs = ys
  | [], [] => by simp [exprListEqB]
  | _ :: _, [] | [], _ :: _ => by simp [exprListEqB]
  | x :: xs, y :: ys => by
    simp [exprListEqB, Expr.eqB_iff, exprListEqB_iff]

/-- Look up the first `NatOp` in `arithL` matching constant name `c`. -/
def findArithOp (arithL : List NatOp) (c : Name) : Option NatOp :=
  arithL.find? fun op => nameEqB op.name c

/-- Whether `(c, ls)` is a fast-path 2-argument `NatOp` head (requires
`ext = true`, `ls = []`, and `c` listed in `cfg.arithL`). -/
def isArithHead {ext : Bool} (cfg : LeanFastCfg ext) (c : Name) (ls : List VLevel) : Bool :=
  ext && ls.isEmpty && (findArithOp cfg.arithL c).isSome

/-- Look up the `preArity` of the first admitted recursor rule for `(c, ls)`. -/
def recPreArity? (rules : List RecFastRule) (c : Name) (ls : List VLevel) : Option Nat :=
  (rules.find? fun r => nameEqB r.recName c && decide (r.recLevels = ls)).map (·.preArity)

/-- Whether `(c, ls)` is handled by `demand` (either an admitted `NatOp` or an
admitted `RecFastRule` head). Closed `δ` is explicitly disjoint from these
heads so unsaturated `NatOp`/recursors stay neutral instead of colliding with
`fireHead`. -/
def isDemandConst {ext : Bool} (cfg : LeanFastCfg ext) (c : Name) (ls : List VLevel) : Bool :=
  isArithHead cfg c ls || (recPreArity? cfg.recRules c ls).isSome

/-- The 0-arity `ExprHead` for the value `op.eval m n` of a `NatOp` on two
natural-number literals (enabling zero-materialization `Place.app` emission). -/
def natOpEvalHead (op : NatOp) (m n : Nat) : ExprHead :=
  match op with
  | .add => .lit (.natVal (m + n))
  | .sub => .lit (.natVal (m - n))
  | .mul => .lit (.natVal (m * n))
  | .pow => .lit (.natVal (Nat.pow m n))
  | .shiftLeft => .lit (.natVal (Nat.shiftLeft m n))
  | .beq => .const (if Nat.beq m n then `Bool.true else `Bool.false) []
  | .ble => .const (if Nat.ble m n then `Bool.true else `Bool.false) []

theorem exprMkNode_natOpEvalHead (op : NatOp) (m n : Nat) :
    exprMkNode (natOpEvalHead op m n) [] = op.eval m n := by
  cases op <;> rfl

theorem exprValidShape_natOpEvalHead (op : NatOp) (m n : Nat) :
    exprValidShape (natOpEvalHead op m n) [] := by
  cases op <;> rfl

/-- Find the first `(idx, rule)` in `rules` matching recursor `(c, ls)` at
`preArity = preLen`, constructor `(ctorNm, ctorLs)` with exact arity
`ctorParams + ctorFields = ctorArity`, and parameter-agreement test `paramsOk`. -/
def findRecRuleIdx (rules : List RecFastRule) (c : Name) (ls : List VLevel)
    (preLen : Nat) (ctorNm : Name) (ctorLs : List VLevel) (ctorArity : Nat)
    (paramsOk : Nat → Bool) : Option (Nat × RecFastRule) :=
  go 0 rules
where
  go (idx : Nat) : List RecFastRule → Option (Nat × RecFastRule)
    | [] => none
    | r :: rest =>
      if nameEqB r.recName c && decide (r.recLevels = ls) &&
         decide (r.preArity = preLen) &&
         nameEqB r.ctorName ctorNm && decide (r.ctorLevels = ctorLs) &&
         decide (r.ctorParams + r.ctorFields = ctorArity) &&
         paramsOk r.ctorParams then
        some (idx, r)
      else
        go (idx + 1) rest

theorem findRecRuleIdx_go_getElem? {rules : List RecFastRule} {c : Name} {ls : List VLevel}
    {preLen : Nat} {ctorNm : Name} {ctorLs : List VLevel} {ctorArity : Nat}
    {paramsOk : Nat → Bool} {offset idx : Nat} {r : RecFastRule}
    (h : findRecRuleIdx.go c ls preLen ctorNm ctorLs ctorArity paramsOk offset rules =
      some (idx, r)) :
    offset ≤ idx ∧ rules[idx - offset]? = some r ∧
      r.recName = c ∧ r.recLevels = ls ∧ r.preArity = preLen ∧
      r.ctorName = ctorNm ∧ r.ctorLevels = ctorLs ∧
      r.ctorParams + r.ctorFields = ctorArity ∧ paramsOk r.ctorParams = true := by
  induction rules generalizing offset with
  | nil => simp [findRecRuleIdx.go] at h
  | cons hd tl ih =>
    unfold findRecRuleIdx.go at h
    split at h
    · rename_i hcond
      cases h
      simp only [Bool.and_eq_true, nameEqB_iff, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hcond
      exact ⟨Nat.le_refl _, by simp, h1, h2, h3, h4, h5, h6, h7⟩
    · obtain ⟨hle, hget, hrest⟩ := ih h
      have hpos : 0 < idx - offset := by omega
      have hsub : idx - offset = (idx - (offset + 1)) + 1 := by omega
      refine ⟨by omega, ?_, hrest⟩
      rw [hsub, List.getElem?_cons_succ]
      exact hget

theorem findRecRuleIdx_sound {rules : List RecFastRule} {c : Name} {ls : List VLevel}
    {preLen : Nat} {ctorNm : Name} {ctorLs : List VLevel} {ctorArity : Nat}
    {paramsOk : Nat → Bool} {idx : Nat} {r : RecFastRule}
    (h : findRecRuleIdx rules c ls preLen ctorNm ctorLs ctorArity paramsOk = some (idx, r)) :
    rules[idx]? = some r ∧
      r.recName = c ∧ r.recLevels = ls ∧ r.preArity = preLen ∧
      r.ctorName = ctorNm ∧ r.ctorLevels = ctorLs ∧
      r.ctorParams + r.ctorFields = ctorArity ∧ paramsOk r.ctorParams = true := by
  obtain ⟨_, hget, hrest⟩ := findRecRuleIdx_go_getElem? h
  simpa using And.intro hget hrest

/-! ## 2. Deterministic 1-step Lean fast-path source semantics (`leanFastStep`) -/

/-- Direct fast-path `projBeta` check on a WHNF target `s`: requires `ext = true`,
exact constructor saturation (`args.length = r.nP + r.nF`, `ls.length = r.indU = r.ctorU`,
`∀ l ∈ ls, l.WF cfg.U`), AND the explicit no-`Prop`-projection guard
`Check.neverPropB cfg.pg (r.lT.inst ls) = true`. -/
def projBetaFast {ext : Bool} (cfg : LeanFastCfg ext) (r : Check.StructRec) (i : Nat)
    (s : Expr) : Option Expr :=
  if ext then
    match Check.spine s [] with
    | (.const c ls, args) =>
      if nameEqB c r.ctorNm ∧ i < r.nF ∧ args.length = r.nP + r.nF ∧
         ls.length = r.indU ∧ ls.length = r.ctorU ∧ (∀ l ∈ ls, l.WF cfg.U) ∧
         Check.neverPropB cfg.pg (r.lT.inst ls) = true then
        args[r.nP + i]?
      else none
    | _ => none
  else none

/-- Direct fast-path 2-argument `NatOp` firing on two WHNF arguments. -/
def arithFast {ext : Bool} (cfg : LeanFastCfg ext) (c : Name) (x y : Expr) : Option Expr :=
  if ext then
    match findArithOp cfg.arithL c, x, y with
    | some op, .lit (.natVal m), .lit (.natVal n) => some (op.eval m n)
    | _, _, _ => none
  else none

/-- Direct fast-path recursor `ι` firing on a WHNF major premise `major`. -/
def recFast {ext : Bool} (cfg : LeanFastCfg ext) (c : Name) (ls : List VLevel)
    (preArgs : List Expr) (major : Expr) : Option Expr :=
  match Check.spine major [] with
  | (.const ctorNm ctorLs, ctorArgs) =>
    match findRecRuleIdx cfg.recRules c ls preArgs.length ctorNm ctorLs ctorArgs.length
      (fun nP => exprListEqB (ctorArgs.take nP) (preArgs.take nP)) with
    | some (_, r) =>
      some (r.rhsBody.substAll ((ctorArgs.drop r.ctorParams).reverse ++ preArgs.reverse) 0)
    | none => none
  | _ => none

/-- Deterministic 1-step Lean fast-path weak-head reduction on `Spec.Expr`:
1. `β`: `(.app (.lam _ b) a) ↦ b.inst a`
2. `ζ` (`ext = true`): `(.letE _ v b) ↦ b.inst v`
3. `bvarZeta` (`ext = true`): `.bvar i ↦ val` when `Check.localVal? cfg.Γ i = some (val, _)`
4. Disjoint closed `δ` (`cfg.useDelta = true`): `.const c ls ↦ val.instL ls` when
   `¬ isDemandConst cfg c ls` and `Check.deltaJ cfg.E cfg.U cfg.safety c ls = some (rhs, _)`
5. Directly saturated non-`Prop` `projBeta`: `.proj tn i s` strict in `s`, firing
   via `projBetaFast` when `s` reaches WHNF
6. Directly saturated left-to-right strict 2-arg `NatOp` (`ext = true`)
7. Directly saturated curried `ι` / recursor rule (`RecFastRule`), strict in the
   major premise. -/
def leanFastStep {ext : Bool} (cfg : LeanFastCfg ext) : Expr → Option Expr
  | .bvar i =>
    if ext then (Check.localVal? cfg.Γ i).map Prod.fst else none
  | .const c ls =>
    if cfg.useDelta && !isDemandConst cfg c ls then
      (Check.deltaJ cfg.E cfg.U cfg.safety c ls).map Prod.fst
    else none
  | .letE _ v b =>
    if ext then some (b.inst v) else none
  | .proj tn i s =>
    if ext then
      match Check.structRec? cfg.E tn with
      | some r =>
        if i < r.nF then
          match leanFastStep cfg s with
          | some s' => some (.proj tn i s')
          | none => projBetaFast cfg r i s
        else none
      | none => none
    else none
  | .app (.lam _ b) a => some (b.inst a)
  | .app (.app (.const c []) x) y =>
    if isArithHead cfg c [] then
      match leanFastStep cfg x with
      | some x' => some (.app (.app (.const c []) x') y)
      | none =>
        match leanFastStep cfg y with
        | some y' => some (.app (.app (.const c []) x) y')
        | none => arithFast cfg c x y
    else
      match leanFastStep cfg (.app (.const c []) x) with
      | some f' => some (.app f' y)
      | none =>
        match recPreArity? cfg.recRules c [] with
        | some pre =>
          if 2 = pre + 1 then
            match leanFastStep cfg y with
            | some y' => some (.app (.app (.const c []) x) y')
            | none => recFast cfg c [] [x] y
          else none
        | none => none
  | .app f a =>
    match leanFastStep cfg f with
    | some f' => some (.app f' a)
    | none =>
      match Check.spine (.app f a) [] with
      | (.const c ls, args) =>
        if isArithHead cfg c ls then none
        else
          match recPreArity? cfg.recRules c ls with
          | some pre =>
            if args.length = pre + 1 then
              match leanFastStep cfg a with
              | some a' => some (.app f a')
              | none => recFast cfg c ls (args.take pre) a
            else none
          | none => none
      | _ => none
  | .sort _ | .lam _ _ | .forallE _ _ | .lit _ => none

/-! ### Spine and `leanFastStep` structural helper lemmas -/

private theorem list_snoc_ind {α : Type} {P : List α → Prop}
    (hnil : P []) (hsnoc : ∀ xs x, P xs → P (xs ++ [x])) : ∀ xs, P xs := by
  intro xs
  suffices ∀ ys : List α, P ys.reverse by simpa using this xs.reverse
  intro ys
  induction ys with
  | nil => exact hnil
  | cons y ys ih => simpa [List.reverse_cons] using hsnoc ys.reverse y ih

private theorem list_snoc_cases {α : Type} (xs : List α) :
    xs = [] ∨ ∃ ys y, xs = ys ++ [y] := by
  induction xs using list_snoc_ind with
  | hnil => exact Or.inl rfl
  | hsnoc ys y _ => exact Or.inr ⟨ys, y, rfl⟩

theorem applySpineTerm_eq_appN (f : Expr) (args : List Expr) :
    applySpineTerm exprSyntax .app f args = f.appN args := by
  induction args generalizing f with
  | nil => rfl
  | cons a rest ih => exact ih (.app f a)

theorem spine_appN_of_not_app {h : Expr} (hna : ∀ f a, h ≠ .app f a)
    (args acc : List Expr) :
    Check.spine (h.appN args) acc = (h, args ++ acc) := by
  induction args using list_snoc_ind generalizing acc with
  | hnil =>
    cases h with
    | app f a => exact absurd rfl (hna f a)
    | _ => rfl
  | hsnoc ys y ih =>
    rw [Expr.appN_append, Expr.appN_cons, Expr.appN_nil, Check.spine, ih (y :: acc)]
    simp [List.append_assoc]

theorem spine_const_appN (c : Name) (ls : List VLevel) (args : List Expr) :
    Check.spine ((Expr.const c ls).appN args) [] = (.const c ls, args) := by
  simpa using spine_appN_of_not_app (h := .const c ls) (fun _ _ h => nomatch h) args []

theorem spine_app_of_eq {f a h : Expr} {args : List Expr}
    (hs : Check.spine f [] = (h, args)) :
    Check.spine (.app f a) [] = (h, args ++ [a]) := by
  have hfeq : h.appN args = f := Check.spine_eq hs
  have hna : ∀ f' a', h ≠ .app f' a' := by
    intro f' a' heq
    have hnot : ∀ (e : Expr) (acc : List Expr), ∀ x y, (Check.spine e acc).1 ≠ .app x y := by
      intro e
      induction e with
      | app g b ihg _ => intro acc x y; exact ihg (b :: acc) x y
      | _ => intro acc x y h'; cases h'
    have := hnot f [] f' a'
    rw [hs] at this
    exact this heq
  rw [← hfeq, show (h.appN args).app a = h.appN (args ++ [a]) by rw [Expr.appN_append]; rfl]
  simpa using spine_appN_of_not_app hna (args ++ [a]) []

theorem leanFastStep_arith2 {ext : Bool} (cfg : LeanFastCfg ext) {c : Name}
    (ha : isArithHead cfg c [] = true) (x y : Expr) :
    leanFastStep cfg (.app (.app (.const c []) x) y) =
      match leanFastStep cfg x with
      | some x' => some (.app (.app (.const c []) x') y)
      | none =>
        match leanFastStep cfg y with
        | some y' => some (.app (.app (.const c []) x) y')
        | none => arithFast cfg c x y := by
  simp [leanFastStep, ha]

theorem leanFastStep_app_ne_lam {ext : Bool} (cfg : LeanFastCfg ext) {f a : Expr}
    (hnl : ∀ A b, f ≠ .lam A b) :
    leanFastStep cfg (.app f a) =
      match f with
      | .app (.const c []) x =>
        if isArithHead cfg c [] then
          match leanFastStep cfg x with
          | some x' => some (.app (.app (.const c []) x') a)
          | none =>
            match leanFastStep cfg a with
            | some a' => some (.app (.app (.const c []) x) a')
            | none => arithFast cfg c x a
        else
          match leanFastStep cfg f with
          | some f' => some (.app f' a)
          | none =>
            match recPreArity? cfg.recRules c [] with
            | some pre =>
              if 2 = pre + 1 then
                match leanFastStep cfg a with
                | some a' => some (.app f a')
                | none => recFast cfg c [] [x] a
              else none
            | none => none
      | _ =>
        match leanFastStep cfg f with
        | some f' => some (.app f' a)
        | none =>
          match Check.spine (.app f a) [] with
          | (.const c ls, args) =>
            if isArithHead cfg c ls then none
            else
              match recPreArity? cfg.recRules c ls with
              | some pre =>
                if args.length = pre + 1 then
                  match leanFastStep cfg a with
                  | some a' => some (.app f a')
                  | none => recFast cfg c ls (args.take pre) a
                else none
              | none => none
          | _ => none := by
  cases f with
  | lam A b => exact absurd rfl (hnl A b)
  | app g x =>
    cases g with
    | const c ls =>
      cases ls with
      | nil => rfl
      | cons _ _ => rfl
    | _ => rfl
  | _ => rfl

theorem leanFastStep_app_cong {ext : Bool} (cfg : LeanFastCfg ext) {f f' a : Expr}
    (hf : leanFastStep cfg f = some f') :
    leanFastStep cfg (.app f a) = some (.app f' a) := by
  have hnl : ∀ A b, f ≠ .lam A b := by
    intro A b heq; subst heq; simp [leanFastStep] at hf
  rw [leanFastStep_app_ne_lam cfg hnl]
  cases f with
  | app g x =>
    cases g with
    | const c ls =>
      cases ls with
      | nil =>
        by_cases ha : isArithHead cfg c [] = true
        · have hdem : isDemandConst cfg c [] = true := by simp [isDemandConst, ha]
          have hnone : leanFastStep cfg (.app (.const c []) x) = none := by
            simp [leanFastStep, hdem, Check.spine, ha]
          rw [hnone] at hf; cases hf
        · simp [ha, hf]
      | cons _ _ => simp [hf]
    | _ => simp [hf]
  | _ => simp [hf]

private theorem appN_ne_app_const_nil (c : Name) (ls : List VLevel)
    (a₁ a₂ : Expr) (xs : List Expr) (c' : Name) (x' : Expr) :
    (Expr.const c ls).appN (a₁ :: a₂ :: xs) ≠ .app (.const c' []) x' := by
  intro heq
  rcases list_snoc_cases xs with rfl | ⟨ys, y, rfl⟩
  · cases heq
  · rw [show a₁ :: a₂ :: (ys ++ [y]) = (a₁ :: a₂ :: ys) ++ [y] from rfl,
      Expr.appN_append, Expr.appN_cons, Expr.appN_nil] at heq
    have heq' : (Expr.const c ls).appN (a₁ :: a₂ :: ys) = .const c' [] := (Expr.app.inj heq).1
    rcases list_snoc_cases ys with rfl | ⟨zs, z, rfl⟩
    · simp [Expr.appN] at heq'
    · rw [show a₁ :: a₂ :: (zs ++ [z]) = (a₁ :: a₂ :: zs) ++ [z] from rfl,
        Expr.appN_append, Expr.appN_cons, Expr.appN_nil] at heq'
      cases heq'

private theorem leanFastStep_app_of_ne_const1 {ext : Bool} (cfg : LeanFastCfg ext)
    {f a : Expr} (hnl : ∀ A b, f ≠ .lam A b) (hn1 : ∀ c' x', f ≠ .app (.const c' []) x') :
    leanFastStep cfg (.app f a) =
      match leanFastStep cfg f with
      | some f' => some (.app f' a)
      | none =>
        match Check.spine (.app f a) [] with
        | (.const c ls, args) =>
          if isArithHead cfg c ls then none
          else
            match recPreArity? cfg.recRules c ls with
            | some pre =>
              if args.length = pre + 1 then
                match leanFastStep cfg a with
                | some a' => some (.app f a')
                | none => recFast cfg c ls (args.take pre) a
              else none
            | none => none
        | _ => none := by
  rw [leanFastStep_app_ne_lam cfg hnl]
  cases f with
  | app g x =>
    cases g with
    | const c ls =>
      cases ls with
      | nil => exact absurd rfl (hn1 c x)
      | cons _ _ => rfl
    | _ => rfl
  | _ => rfl

theorem leanFastStep_demandConst_prefix_none {ext : Bool} (cfg : LeanFastCfg ext)
    {c : Name} {ls : List VLevel}
    (hdem : isDemandConst cfg c ls = true)
    {args : List Expr}
    (hshort :
      (isArithHead cfg c ls = true → args.length < 2) ∧
      (isArithHead cfg c ls = false → ∀ pre, recPreArity? cfg.recRules c ls = some pre →
        args.length < pre + 1)) :
    leanFastStep cfg ((Expr.const c ls).appN args) = none := by
  induction args using list_snoc_ind with
  | hnil =>
    simp [Expr.appN_nil, leanFastStep, hdem]
  | hsnoc xs x ih =>
    rw [Expr.appN_append, Expr.appN_cons, Expr.appN_nil]
    have hprev : leanFastStep cfg ((Expr.const c ls).appN xs) = none := by
      apply ih
      refine ⟨fun ha => by have := hshort.1 ha; simp at this; omega,
        fun hna pre hpre => by have := hshort.2 hna pre hpre; simp at this; omega⟩
    have hnl : ∀ A b, (Expr.const c ls).appN xs ≠ .lam A b := by
      intro A b heq
      rcases list_snoc_cases xs with rfl | ⟨ys, y, rfl⟩
      · cases heq
      · rw [Expr.appN_append] at heq; cases heq
    have hsp : Check.spine (((Expr.const c ls).appN xs).app x) [] = (.const c ls, xs ++ [x]) := by
      have : ((Expr.const c ls).appN xs).app x = (Expr.const c ls).appN (xs ++ [x]) := by
        rw [Expr.appN_append]; rfl
      rw [this, spine_const_appN]
    cases xs with
    | nil =>
      rw [leanFastStep_app_of_ne_const1 cfg hnl (fun _ _ h => by cases h)]
      simp only [Expr.appN_nil] at hprev hsp ⊢
      rw [hprev, hsp]
      dsimp only
      by_cases ha : isArithHead cfg c ls = true
      · simp [ha]
      · have hnaf : isArithHead cfg c ls = false := Bool.eq_false_iff.mpr ha
        rw [ite_eq_right ha]
        cases hpre : recPreArity? cfg.recRules c ls with
        | none => rfl
        | some pre =>
          have hlen : ([] ++ [x]).length < pre + 1 := hshort.2 hnaf pre hpre
          simp only [List.nil_append, List.length_singleton] at hlen ⊢
          rw [ite_eq_right (by omega)]
    | cons a₁ xs₁ =>
      cases xs₁ with
      | nil =>
        cases ls with
        | nil =>
          rw [leanFastStep_app_ne_lam cfg hnl]
          simp only [Expr.appN_cons, Expr.appN_nil] at hprev ⊢
          by_cases ha : isArithHead cfg c [] = true
          · have hlen := hshort.1 ha
            simp at hlen
          · have hnaf : isArithHead cfg c [] = false := Bool.eq_false_iff.mpr ha
            rw [ite_eq_right ha, hprev]
            dsimp only
            cases hpre : recPreArity? cfg.recRules c [] with
            | none => rfl
            | some pre =>
              have hlen := hshort.2 hnaf pre hpre
              simp at hlen
              dsimp only
              rw [ite_eq_right (by omega)]
        | cons l ls' =>
          rw [leanFastStep_app_of_ne_const1 cfg hnl (fun _ _ h => by cases h)]
          simp only [Expr.appN_cons, Expr.appN_nil] at hprev hsp ⊢
          rw [hprev, hsp]
          dsimp only
          have hnaf : isArithHead cfg c (l :: ls') = false := by simp [isArithHead]
          rw [ite_eq_right (by simp [hnaf])]
          cases hpre : recPreArity? cfg.recRules c (l :: ls') with
          | none => rfl
          | some pre =>
            have hlen := hshort.2 hnaf pre hpre
            simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
            rw [ite_eq_right (by omega)]
      | cons a₂ xs₂ =>
        rw [leanFastStep_app_of_ne_const1 cfg hnl (appN_ne_app_const_nil c ls a₁ a₂ xs₂),
          hprev, hsp]
        dsimp only
        by_cases ha : isArithHead cfg c ls = true
        · simp [ha]
        · have hnaf : isArithHead cfg c ls = false := Bool.eq_false_iff.mpr ha
          rw [ite_eq_right ha]
          cases hpre : recPreArity? cfg.recRules c ls with
          | none => rfl
          | some pre =>
            have hlen := hshort.2 hnaf pre hpre
            dsimp only
            rw [ite_eq_right (by omega)]

theorem leanFastStep_recSat {ext : Bool} (cfg : LeanFastCfg ext) {c : Name} {ls : List VLevel}
    {pre : Nat} (hna : isArithHead cfg c ls = false)
    (hpre : recPreArity? cfg.recRules c ls = some pre)
    {preArgs : List Expr} (hlen : preArgs.length = pre) (major : Expr) :
    leanFastStep cfg (((Expr.const c ls).appN preArgs).app major) =
      match leanFastStep cfg major with
      | some m' => some (((Expr.const c ls).appN preArgs).app m')
      | none => recFast cfg c ls preArgs major := by
  have hdem : isDemandConst cfg c ls = true := by simp [isDemandConst, hpre]
  have hf : leanFastStep cfg ((Expr.const c ls).appN preArgs) = none := by
    apply leanFastStep_demandConst_prefix_none cfg hdem
    exact ⟨fun ha => absurd ha (by simp [hna]),
      fun _ pre' hpre' => by rw [hpre] at hpre'; cases Option.some.inj hpre'; omega⟩
  have hnl : ∀ A b, (Expr.const c ls).appN preArgs ≠ .lam A b := by
    intro A b heq
    rcases list_snoc_cases preArgs with rfl | ⟨ys, y, rfl⟩
    · cases heq
    · rw [Expr.appN_append] at heq; cases heq
  have hsp : Check.spine (((Expr.const c ls).appN preArgs).app major) [] =
      (.const c ls, preArgs ++ [major]) := by
    have : ((Expr.const c ls).appN preArgs).app major =
        (Expr.const c ls).appN (preArgs ++ [major]) := by
      rw [Expr.appN_append]; rfl
    rw [this, spine_const_appN]
  cases preArgs with
  | nil =>
    rw [leanFastStep_app_of_ne_const1 cfg hnl (fun _ _ h => by cases h)]
    simp only [Expr.appN_nil, List.length_nil] at hlen hf hsp ⊢
    subst hlen
    rw [hf, hsp]
    simp [hna, hpre]
  | cons a₁ rest₁ =>
    cases rest₁ with
    | nil =>
      cases ls with
      | nil =>
        rw [leanFastStep_app_ne_lam cfg hnl]
        simp only [Expr.appN_cons, Expr.appN_nil, List.length_singleton] at hlen hf ⊢
        subst hlen
        simp [hna, hf, hpre]
      | cons l ls' =>
        rw [leanFastStep_app_of_ne_const1 cfg hnl (fun _ _ h => by cases h)]
        simp only [Expr.appN_cons, Expr.appN_nil, List.length_singleton] at hlen hf hsp ⊢
        subst hlen
        rw [hf, hsp]
        simp [hna, hpre]
    | cons a₂ rest₂ =>
      rw [leanFastStep_app_of_ne_const1 cfg hnl (appN_ne_app_const_nil c ls a₁ a₂ rest₂), hf, hsp]
      simp only [hna, Bool.false_eq_true, ↓reduceIte, hpre, List.length_append,
        List.length_singleton, hlen, List.take_left']

theorem leanFastStep_stuck_extra {ext : Bool} (cfg : LeanFastCfg ext)
    {t : Expr} (hwhnf : leanFastStep cfg t = none)
    (hnl : ∀ A b, t ≠ .lam A b)
    (hnsat : ∀ c ls args, Check.spine t [] = (.const c ls, args) →
      (isArithHead cfg c ls = true → 2 ≤ args.length) ∧
      (isArithHead cfg c ls = false → ∀ pre, recPreArity? cfg.recRules c ls = some pre →
        pre + 1 ≤ args.length))
    (extra : List Expr) :
    leanFastStep cfg (t.appN extra) = none := by
  induction extra using list_snoc_ind with
  | hnil => exact hwhnf
  | hsnoc xs x ih =>
    rw [Expr.appN_append, Expr.appN_cons, Expr.appN_nil]
    have hnl' : ∀ A b, t.appN xs ≠ .lam A b := by
      intro A b heq
      rcases list_snoc_cases xs with rfl | ⟨ys, y, rfl⟩
      · exact hnl A b heq
      · rw [Expr.appN_append] at heq; cases heq
    have hsp_full : ∀ hd targs, Check.spine t [] = (hd, targs) →
        Check.spine ((t.appN xs).app x) [] = (hd, targs ++ (xs ++ [x])) := by
      intro hd targs hst
      have hteq : hd.appN targs = t := Check.spine_eq hst
      have hna : ∀ f' a', hd ≠ .app f' a' := by
        intro f' a' heq
        have hnot : ∀ (e : Expr) (acc : List Expr), ∀ u v, (Check.spine e acc).1 ≠ .app u v := by
          intro e; induction e with
          | app g b ihg _ => intro acc u v; exact ihg (b :: acc) u v
          | _ => intro acc u v h'; cases h'
        have := hnot t [] f' a'
        rw [hst] at this
        exact this heq
      rw [← hteq, show ((hd.appN targs).appN xs).app x = hd.appN (targs ++ (xs ++ [x])) by
        rw [Expr.appN_append, Expr.appN_append]; rfl]
      simpa using spine_appN_of_not_app hna (targs ++ (xs ++ [x])) []
    by_cases h1 : ∃ c x₁, t.appN xs = .app (.const c []) x₁
    · obtain ⟨c, x₁, hfx⟩ := h1
      have hsp_t : Check.spine (t.appN xs) [] = (.const c [], [x₁]) := by rw [hfx]; rfl
      cases hst : Check.spine t [] with
      | mk hd targs =>
        have hsp_xs : Check.spine (t.appN xs) [] = (hd, targs ++ xs) := by
          have hteq := Check.spine_eq hst
          have hna : ∀ f' a', hd ≠ .app f' a' := by
            intro f' a' heq
            have hnot : ∀ (e : Expr) (acc : List Expr), ∀ u v, (Check.spine e acc).1 ≠ .app u v := by
              intro e; induction e with
              | app g b ihg _ => intro acc u v; exact ihg (b :: acc) u v
              | _ => intro acc u v h'; cases h'
            have := hnot t [] f' a'; rw [hst] at this; exact this heq
          rw [← hteq, ← Expr.appN_append]
          simpa using spine_appN_of_not_app hna (targs ++ xs) []
        rw [hsp_xs] at hsp_t
        simp only [Prod.mk.injEq] at hsp_t
        obtain ⟨rfl, hlen1⟩ := hsp_t
        have htlen : targs.length ≤ 1 := by
          have := congrArg List.length hlen1; simp at this; omega
        have hge := hnsat c [] targs hst
        have hnaf : isArithHead cfg c [] = false := by
          cases ha : isArithHead cfg c [] with
          | false => rfl
          | true => have := hge.1 ha; omega
        rw [hfx] at ih ⊢
        rw [leanFastStep_app_ne_lam cfg (fun _ _ h => by cases h)]
        dsimp only
        rw [ite_eq_right (by simp [hnaf]), ih]
        dsimp only
        cases hpre : recPreArity? cfg.recRules c [] with
        | none => rfl
        | some pre =>
          have := hge.2 hnaf pre hpre
          dsimp only
          rw [ite_eq_right (by omega)]
    · have hn1 : ∀ c x₁, t.appN xs ≠ .app (.const c []) x₁ := fun c x₁ h => h1 ⟨c, x₁, h⟩
      rw [leanFastStep_app_of_ne_const1 cfg hnl' hn1, ih]
      dsimp only
      cases hst : Check.spine t [] with
      | mk hd targs =>
        rw [hsp_full hd targs hst]
        cases hd with
        | const c' ls'' =>
          dsimp only
          have hge := hnsat c' ls'' targs hst
          by_cases ha : isArithHead cfg c' ls'' = true
          · simp [ha]
          · have hnaf : isArithHead cfg c' ls'' = false := Bool.eq_false_iff.mpr ha
            rw [ite_eq_right ha]
            cases hpre : recPreArity? cfg.recRules c' ls'' with
            | none => rfl
            | some pre =>
              have := hge.2 hnaf pre hpre
              dsimp only
              rw [ite_eq_right (by simp; omega)]
        | _ => rfl

/-! ## 3. Generic zero-materialization `HeadService` over any `Backing` -/

/-- Pinned backing bundle pairing a `LeanFastCfg ext` with any `Backing exprSyntax B Node`
(such as `exprBacking` with `Node = Expr` or `flatTableBacking` with `Node = Nat` on
`FlatExprTable`), together with pre-indexed node handles for `bvarZeta`, disjoint closed
`δ`, and `RecFastRule` RHS bodies. -/
structure LeanStore {B Node : Type} (V : Backing exprSyntax B Node) (ext : Bool) where
  cfg : LeanFastCfg ext
  store : B
  localValNode : Nat → Option Node
  deltaNode : Name → List VLevel → Option Node
  recRhsNode : Nat → Option Node
  localValNode_sound : ∀ i,
    (localValNode i).map (V.denoteNode store) =
      if ext then (Check.localVal? cfg.Γ i).map Prod.fst else none
  deltaNode_sound : ∀ c ls,
    (deltaNode c ls).map (V.denoteNode store) =
      if cfg.useDelta && !isDemandConst cfg c ls then
        (Check.deltaJ cfg.E cfg.U cfg.safety c ls).map Prod.fst
      else none
  recRhsNode_sound : ∀ idx r,
    cfg.recRules[idx]? = some r →
      ∃ nd, recRhsNode idx = some nd ∧ V.denoteNode store nd = r.rhsBody ∧
        r.rhsBody.ClosedN (r.preArity + r.ctorFields)

/-- Lift any `Backing exprSyntax B Node` to `Backing exprSyntax (LeanStore V ext) Node`. -/
def leanBacking {B Node : Type} (V : Backing exprSyntax B Node) (ext : Bool) :
    Backing exprSyntax (LeanStore V ext) Node where
  denoteNode s nd := V.denoteNode s.store nd
  inspect s nd := V.inspect s.store nd
  inspect_sound s nd := V.inspect_sound s.store nd

/-- Direct in-memory `LeanStore` over `exprBacking` (`Node = Expr`). -/
def mkExprStore {ext : Bool} (cfg : LeanFastCfg ext)
    (hrecClosed : ∀ r ∈ cfg.recRules, r.rhsBody.ClosedN (r.preArity + r.ctorFields)) :
    LeanStore exprBacking ext where
  cfg := cfg
  store := ()
  localValNode i := if ext then (Check.localVal? cfg.Γ i).map Prod.fst else none
  deltaNode c ls :=
    if cfg.useDelta && !isDemandConst cfg c ls then
      (Check.deltaJ cfg.E cfg.U cfg.safety c ls).map Prod.fst
    else none
  recRhsNode idx := (cfg.recRules[idx]?).map (·.rhsBody)
  localValNode_sound i := by simp [exprBacking, Backing.identity]
  deltaNode_sound c ls := by simp [exprBacking, Backing.identity]
  recRhsNode_sound idx r hget :=
    ⟨r.rhsBody, by simp [hget], rfl, hrecClosed r (List.mem_of_getElem? hget)⟩

section GenericService

variable {B Node : Type} (V : Backing exprSyntax B Node) (ext : Bool)

/-- Pop `n` leading `.arg` frames from the continuation stack in application order. -/
def popArgFrames :
    Nat → List (Frame Node ExprHead) →
    Option (List (Place Node ExprHead) × List (Frame Node ExprHead))
  | 0, frames => some ([], frames)
  | n + 1, .arg a :: rest => (popArgFrames n rest).map fun p => (a :: p.1, p.2)
  | _ + 1, _ => none

theorem popArgFrames_some : ∀ {n : Nat} {frames : List (Frame Node ExprHead)}
    {args : List (Place Node ExprHead)} {rest : List (Frame Node ExprHead)},
    popArgFrames n frames = some (args, rest) →
    args.length = n ∧ frames = args.map Frame.arg ++ rest
  | 0, frames, args, rest, h => by
    simp only [popArgFrames, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | n + 1, .arg a :: more, args, rest, h => by
    simp only [popArgFrames, Option.map_eq_some_iff] at h
    obtain ⟨⟨as, rs⟩, hpop, heq⟩ := h
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨hlen, hfr⟩ := popArgFrames_some hpop
    exact ⟨congrArg Nat.succ hlen, by simp [hfr]⟩
  | _ + 1, [], _, _, h => by simp [popArgFrames] at h
  | _ + 1, .strictF _ _ _ :: _, _, _, h => by simp [popArgFrames] at h

theorem popArgFrames_none : ∀ {n : Nat} {frames : List (Frame Node ExprHead)}
    (s : LeanStore V ext) (d : Nat),
    popArgFrames n frames = none →
    (leadingArgTerms (leanBacking V ext) s d frames).length < n
  | 0, _, _, _, h => by simp [popArgFrames] at h
  | _ + 1, [], _, _, _ => by simp [leadingArgTerms]
  | _ + 1, .strictF _ _ _ :: _, _, _, _ => by simp [leadingArgTerms]
  | n + 1, .arg a :: more, s, d, h => by
    simp only [popArgFrames, Option.map_eq_none_iff] at h
    have ih := popArgFrames_none s d h
    simp only [leadingArgTerms, List.length_cons]
    omega

/-- Peel exactly `k` `.app` layers from a `Place` via `openLayer` without
materializing any `Expr`, returning `(headPlace, args)`. -/
def peelExactArgsPlace (s : LeanStore V ext) (d : Nat) :
    Nat → Place Node ExprHead → List (Place Node ExprHead) →
    Option (Place Node ExprHead × List (Place Node ExprHead))
  | 0, p, acc => some (p, acc)
  | k + 1, p, acc =>
    match openLayer (leanBacking V ext) s d p with
    | .op .app [(0, f), (0, a)] => peelExactArgsPlace s d k f (a :: acc)
    | _ => none

theorem peelExactArgsPlace_sound (s : LeanStore V ext) (d : Nat) :
    ∀ {k : Nat} {p : Place Node ExprHead} {acc : List (Place Node ExprHead)}
      {hd : Place Node ExprHead} {args : List (Place Node ExprHead)},
      p.Valid exprSyntax d →
      (∀ q ∈ acc, q.Valid exprSyntax d) →
      peelExactArgsPlace V ext s d k p acc = some (hd, args) →
      hd.Valid exprSyntax d ∧
      (∀ q ∈ args, q.Valid exprSyntax d) ∧
      args.length = k + acc.length ∧
      (Places.denoteAt (leanBacking V ext) s d hd).appN
        (args.map (Places.denoteAt (leanBacking V ext) s d)) =
        (Places.denoteAt (leanBacking V ext) s d p).appN
          (acc.map (Places.denoteAt (leanBacking V ext) s d)) := by
  intro k
  induction k with
  | zero =>
    intro p acc hd args hp hacc h
    simp only [peelExactArgsPlace, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hp, hacc, by simp, rfl⟩
  | succ k ih =>
    intro p acc hd args hp hacc h
    unfold peelExactArgsPlace at h
    cases ho : openLayer (leanBacking V ext) s d p with
    | bvar _ => rw [ho] at h; cases h
    | op head fs =>
      rw [ho] at h
      cases head with
      | app =>
        rcases fs with _ | ⟨⟨k₁, f⟩, _ | ⟨⟨k₂, a⟩, _ | _⟩⟩
        · simp at h
        · simp at h
        · cases k₁ with
          | succ _ => simp at h
          | zero =>
            cases k₂ with
            | succ _ => simp at h
            | zero =>
              have hf_mem : (0, f) ∈ (openLayer (leanBacking V ext) s d p).fields := by
                rw [ho]; exact List.mem_cons_self
              have ha_mem : (0, a) ∈ (openLayer (leanBacking V ext) s d p).fields := by
                rw [ho]; exact List.mem_cons_of_mem _ List.mem_cons_self
              have hf : f.Valid exprSyntax d :=
                ⟨by simpa using openLayer_wf (leanBacking V ext) s d hp.1 _ hf_mem,
                 openLayer_wellShaped (leanBacking V ext) s d hp.2 _ hf_mem⟩
              have ha : a.Valid exprSyntax d :=
                ⟨by simpa using openLayer_wf (leanBacking V ext) s d hp.1 _ ha_mem,
                 openLayer_wellShaped (leanBacking V ext) s d hp.2 _ ha_mem⟩
              have hacc' : ∀ q ∈ a :: acc, q.Valid exprSyntax d := by
                intro q hq
                rcases List.mem_cons.mp hq with rfl | hq
                · exact ha
                · exact hacc q hq
              obtain ⟨hhd, hargs, hlen, hden⟩ := ih hf hacc' h
              have hp_eq : Places.denoteAt (leanBacking V ext) s d p =
                  .app (Places.denoteAt (leanBacking V ext) s d f)
                    (Places.denoteAt (leanBacking V ext) s d a) := by
                apply exprSyntax.split_injective
                have hs := openLayer_denoteAt (leanBacking V ext) s d hp.1 hp.2
                rw [ho, NodeForm.mapWithBinders] at hs
                exact hs.symm
              refine ⟨hhd, hargs, by simp only [List.length_cons] at hlen; omega, ?_⟩
              rw [hden, hp_eq]
              rfl
        · simp at h
      | _ => simp at h

theorem peelExactArgsPlace_of_appN (s : LeanStore V ext) (d : Nat) :
    ∀ {k : Nat} {p : Place Node ExprHead} {acc : List (Place Node ExprHead)}
      {hExpr : Expr} {args : List Expr},
      p.Valid exprSyntax d →
      args.length = k →
      Places.denoteAt (leanBacking V ext) s d p = hExpr.appN args →
      ∃ hd argPlaces,
        peelExactArgsPlace V ext s d k p acc = some (hd, argPlaces) ∧
        Places.denoteAt (leanBacking V ext) s d hd = hExpr ∧
        argPlaces.map (Places.denoteAt (leanBacking V ext) s d) =
          args ++ acc.map (Places.denoteAt (leanBacking V ext) s d) := by
  intro k
  induction k with
  | zero =>
    intro p acc hExpr args _ hlen hden
    cases args with
    | nil => exact ⟨p, acc, rfl, hden, by simp⟩
    | cons _ _ => cases hlen
  | succ k ih =>
    intro p acc hExpr args hp hlen hden
    rcases list_snoc_cases args with rfl | ⟨ys, y, rfl⟩
    · simp at hlen
    · rw [List.length_append, List.length_singleton] at hlen
      have hy_len : ys.length = k := Nat.succ.inj hlen
      rw [Expr.appN_append, Expr.appN_cons, Expr.appN_nil] at hden
      have hs := openLayer_denoteAt (leanBacking V ext) s d hp.1 hp.2
      rw [hden] at hs
      cases ho : openLayer (leanBacking V ext) s d p with
      | bvar _ => rw [ho] at hs; simp [exprSyntax, exprSplit, NodeForm.mapWithBinders] at hs
      | op head fs =>
        rw [ho, NodeForm.mapWithBinders] at hs
        cases head with
        | app =>
          rcases fs with _ | ⟨⟨k₁, f⟩, _ | ⟨⟨k₂, a⟩, _ | _⟩⟩ <;>
            simp [exprSyntax, exprSplit] at hs
          obtain ⟨⟨rfl, hf_eq⟩, ⟨rfl, ha_eq⟩⟩ := hs
          have hf_mem : (0, f) ∈ (openLayer (leanBacking V ext) s d p).fields := by
            rw [ho]; exact List.mem_cons_self
          have hf : f.Valid exprSyntax d :=
            ⟨by simpa using openLayer_wf (leanBacking V ext) s d hp.1 _ hf_mem,
             openLayer_wellShaped (leanBacking V ext) s d hp.2 _ hf_mem⟩
          obtain ⟨hd, argPlaces, hpeel, hhd, hmap⟩ := ih hf hy_len hf_eq
          refine ⟨hd, argPlaces, ?_, hhd, ?_⟩
          · rw [peelExactArgsPlace, ho]; exact hpeel
          · rw [hmap, List.map_cons, ← ha_eq, List.append_assoc]; rfl
        | _ => simp [exprSyntax, exprSplit] at hs

/-- Zero-materialization pointwise equality of two `Place` lists at depth `d`. -/
def placeListEqAt (s : LeanStore V ext) (d : Nat) :
    List (Place Node ExprHead) → List (Place Node ExprHead) → Bool
  | [], [] => true
  | p :: ps, q :: qs =>
    eqPlaceAt (leanBacking V ext) s d p d q && placeListEqAt s d ps qs
  | _, _ => false

theorem placeListEqAt_iff (s : LeanStore V ext) (d : Nat) :
    ∀ {ps qs : List (Place Node ExprHead)},
      (∀ p ∈ ps, p.Valid exprSyntax d) →
      (∀ q ∈ qs, q.Valid exprSyntax d) →
      (placeListEqAt V ext s d ps qs = true ↔
        ps.map (Places.denoteAt (leanBacking V ext) s d) =
          qs.map (Places.denoteAt (leanBacking V ext) s d))
  | [], [], _, _ => by simp [placeListEqAt]
  | _ :: _, [], _, _ | [], _ :: _, _, _ => by simp [placeListEqAt]
  | p :: ps, q :: qs, hps, hqs => by
    have hp := hps p List.mem_cons_self
    have hq := hqs q List.mem_cons_self
    have hps' : ∀ x ∈ ps, x.Valid exprSyntax d := fun x hx => hps x (List.mem_cons_of_mem _ hx)
    have hqs' : ∀ x ∈ qs, x.Valid exprSyntax d := fun x hx => hqs x (List.mem_cons_of_mem _ hx)
    simp only [placeListEqAt, Bool.and_eq_true, List.map_cons, List.cons.injEq]
    rw [eqPlaceAt_iff (leanBacking V ext) s hp.1 hp.2 hq.1 hq.2,
      placeListEqAt_iff s d hps' hqs']

/-- Zero-materialization recursor rule search matching a WHNF major `Place`
against each rule's exact constructor arity via `peelExactArgsPlace`. -/
def findRecRulePlace (s : LeanStore V ext) (d : Nat) (c : Name) (ls : List VLevel)
    (preArgs : List (Place Node ExprHead)) (major : Place Node ExprHead) :
    Option (Nat × RecFastRule × List (Place Node ExprHead)) :=
  go 0 s.cfg.recRules
where
  go (idx : Nat) : List RecFastRule →
      Option (Nat × RecFastRule × List (Place Node ExprHead))
    | [] => none
    | r :: rest =>
      if nameEqB r.recName c && decide (r.recLevels = ls) &&
         decide (r.preArity = preArgs.length) then
        match peelExactArgsPlace V ext s d (r.ctorParams + r.ctorFields) major [] with
        | some (hd, ctorArgs) =>
          match openLayer (leanBacking V ext) s d hd with
          | .op (.const ctorNm ctorLs) [] =>
            if nameEqB r.ctorName ctorNm && decide (r.ctorLevels = ctorLs) &&
               placeListEqAt V ext s d (ctorArgs.take r.ctorParams)
                 (preArgs.take r.ctorParams) then
              some (idx, r, ctorArgs)
            else go (idx + 1) rest
          | _ => go (idx + 1) rest
        | none => go (idx + 1) rest
      else go (idx + 1) rest

/-- Zero-materialization head redex firing (`bvarZeta` and disjoint closed `δ`). -/
def leanFireHead (s : LeanStore V ext) (d : Nat) :
    NodeForm ExprHead (Place Node ExprHead) → Option (Place Node ExprHead)
  | .bvar i => (s.localValNode i).map fun nd => .clos nd [] d
  | .op (.const c ls) [] => (s.deltaNode c ls).map fun nd => .clos nd [] d
  | _ => none

/-- Zero-materialization strict-operator demand:
* direct 1-argument `.proj tn i s` when `ext = true`, `structRec? E tn = some r`,
  and `i < r.nF`;
* curried 2-argument left-to-right strict `NatOp` when `isArithHead`;
* curried `(pre + 1)`-argument recursor when `recPreArity? = some pre` (keeping
  the `pre` preceding arguments lazy in `done` and demanding only the major
  premise). -/
def leanDemand (s : LeanStore V ext) (d : Nat) (p : Place Node ExprHead)
    (frames : List (Frame Node ExprHead)) :
    Option (Place Node ExprHead × Frame Node ExprHead × List (Frame Node ExprHead)) :=
  match openLayer (leanBacking V ext) s d p with
  | .op (.proj tn i) [(0, target)] =>
    if ext then
      match Check.structRec? s.cfg.E tn with
      | some r =>
        if i < r.nF then some (target, .strictF (.proj tn i) [] [], frames) else none
      | none => none
    else none
  | .op (.const c ls) [] =>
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
      | none => none
  | _ => none

/-- Zero-materialization strict-operator firing:
* `.proj tn i` on `[w]`: peels exact constructor arity `r.nP + r.nF` via
  `peelExactArgsPlace`, verifies `neverPropB` (refusing `Prop` projections!),
  and returns the field `Place` directly without touching sibling fields.
* `NatOp` on `[w₁, w₂]`: checks literal heads via `openLayer` and emits a
  0-arity `Place.app (natOpEvalHead op m n) []`.
* Recursor `ι` on `preArgs ++ [major]`: matches via `findRecRulePlace` and
  allocates a single `Place.clos rhsNd ((ctorArgs.drop nP).reverse ++ preArgs.reverse) 0`. -/
def leanFireStrict (s : LeanStore V ext) (d : Nat) :
    ExprHead → List (Place Node ExprHead) → Option (Place Node ExprHead)
  | .proj tn i, [w] =>
    if ext then
      match Check.structRec? s.cfg.E tn with
      | some r =>
        if i < r.nF then
          match peelExactArgsPlace V ext s d (r.nP + r.nF) w [] with
          | some (hd, argPlaces) =>
            match openLayer (leanBacking V ext) s d hd with
            | .op (.const c ls) [] =>
              if nameEqB c r.ctorNm ∧ ls.length = r.indU ∧ ls.length = r.ctorU ∧
                 (∀ l ∈ ls, l.WF s.cfg.U) ∧
                 Check.neverPropB s.cfg.pg (r.lT.inst ls) = true then
                argPlaces[r.nP + i]?
              else none
            | _ => none
          | none => none
        else none
      | none => none
    else none
  | .const c ls, args =>
    if isArithHead s.cfg c ls then
      match findArithOp s.cfg.arithL c, args with
      | some op, [w₁, w₂] =>
        match openLayer (leanBacking V ext) s d w₁, openLayer (leanBacking V ext) s d w₂ with
        | .op (.lit (.natVal m)) [], .op (.lit (.natVal n)) [] =>
          some (.app (natOpEvalHead op m n) [])
        | _, _ => none
      | _, _ => none
    else
      match args.reverse with
      | major :: revPre =>
        match findRecRulePlace V ext s d c ls revPre.reverse major with
        | some (idx, r, ctorArgs) =>
          (s.recRhsNode idx).map fun rhsNd =>
            .clos rhsNd ((ctorArgs.drop r.ctorParams).reverse ++ revPre) 0
        | none => none
      | [] => none
  | _, _ => none

/-! ### Proofs discharging all `HeadService` obligations -/

private theorem exprSyntax_mkNode (h : ExprHead) (fs : List (Nat × Expr)) :
    exprSyntax.mkNode h fs = exprMkNode h fs := rfl

private theorem exprSyntax_nodes (e : Expr) :
    exprSyntax.nodes e = Extent.count e := rfl

private theorem ext_false_of_letE_other {ext : Bool} (h : leanHeadRoleOf ext .letE = .other) :
    ext = false := by
  cases ext <;> simp [leanHeadRoleOf] at h ⊢

private theorem leanDemand_proj (s : LeanStore V ext) (d : Nat)
    {p target : Place Node ExprHead} {tn : Name} {i : Nat} {frames : List (Frame Node ExprHead)}
    (ho : openLayer (leanBacking V ext) s d p = .op (.proj tn i) [(0, target)]) :
    leanDemand V ext s d p frames =
      if ext then
        match Check.structRec? s.cfg.E tn with
        | some r => if i < r.nF then some (target, .strictF (.proj tn i) [] [], frames) else none
        | none => none
      else none := by
  unfold leanDemand; rw [ho]; rfl

private theorem leanDemand_const (s : LeanStore V ext) (d : Nat)
    {p : Place Node ExprHead} {c : Name} {ls : List VLevel} {frames : List (Frame Node ExprHead)}
    (ho : openLayer (leanBacking V ext) s d p = .op (.const c ls) []) :
    leanDemand V ext s d p frames =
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
  unfold leanDemand; rw [ho]; rfl

private theorem clos_nil_self_valid (d : Nat) (nd : Node) :
    (Place.clos (H := ExprHead) nd [] d).Valid exprSyntax d := by
  refine ⟨?_, ?_⟩
  · rw [Place.wf_clos]; exact ⟨Nat.le_refl d, fun _ h => nomatch h⟩
  · rw [Place.wellShaped_clos]; intro _ h; cases h

private theorem denoteAt_clos_nil_self (s : LeanStore V ext) (d : Nat) (nd : Node) :
    Places.denoteAt (leanBacking V ext) s d (.clos nd [] d) = V.denoteNode s.store nd := by
  rw [denoteAt_clos_eq_substAll]
  simp [leanBacking, Expr.substAll_nil, Expr.liftN_zero]

private theorem denoteAt_eq_of_openLayer_const (s : LeanStore V ext) {d : Nat}
    {p : Place Node ExprHead} (hp : p.Valid exprSyntax d) {c : Name} {ls : List VLevel}
    (ho : openLayer (leanBacking V ext) s d p = .op (.const c ls) []) :
    Places.denoteAt (leanBacking V ext) s d p = .const c ls := by
  apply exprSyntax.split_injective
  have hs := openLayer_denoteAt (leanBacking V ext) s d hp.1 hp.2
  rw [ho] at hs
  exact hs.symm

private theorem denoteAt_eq_of_openLayer_lit (s : LeanStore V ext) {d : Nat}
    {p : Place Node ExprHead} (hp : p.Valid exprSyntax d) {l : _root_.Lean.Literal}
    (ho : openLayer (leanBacking V ext) s d p = .op (.lit l) []) :
    Places.denoteAt (leanBacking V ext) s d p = .lit l := by
  apply exprSyntax.split_injective
  have hs := openLayer_denoteAt (leanBacking V ext) s d hp.1 hp.2
  rw [ho] at hs
  exact hs.symm

private theorem openLayer_const_of_denoteAt (s : LeanStore V ext) {d : Nat}
    {p : Place Node ExprHead} (hp : p.Valid exprSyntax d) {c : Name} {ls : List VLevel}
    (hden : Places.denoteAt (leanBacking V ext) s d p = .const c ls) :
    openLayer (leanBacking V ext) s d p = .op (.const c ls) [] := by
  have hs := openLayer_denoteAt (leanBacking V ext) s d hp.1 hp.2
  rw [hden] at hs
  cases ho : openLayer (leanBacking V ext) s d p with
  | bvar _ => rw [ho] at hs; simp [NodeForm.mapWithBinders, exprSyntax, exprSplit] at hs
  | op head fs =>
    rw [ho, NodeForm.mapWithBinders] at hs
    simp only [exprSyntax, exprSplit, NodeForm.op.injEq, List.map_eq_nil_iff] at hs
    obtain ⟨rfl, rfl⟩ := hs
    rfl

private theorem openLayer_lit_of_denoteAt (s : LeanStore V ext) {d : Nat}
    {p : Place Node ExprHead} (hp : p.Valid exprSyntax d) {l : _root_.Lean.Literal}
    (hden : Places.denoteAt (leanBacking V ext) s d p = .lit l) :
    openLayer (leanBacking V ext) s d p = .op (.lit l) [] := by
  have hs := openLayer_denoteAt (leanBacking V ext) s d hp.1 hp.2
  rw [hden] at hs
  cases ho : openLayer (leanBacking V ext) s d p with
  | bvar _ => rw [ho] at hs; simp [NodeForm.mapWithBinders, exprSyntax, exprSplit] at hs
  | op head fs =>
    rw [ho, NodeForm.mapWithBinders] at hs
    simp only [exprSyntax, exprSplit, NodeForm.op.injEq, List.map_eq_nil_iff] at hs
    obtain ⟨rfl, rfl⟩ := hs
    rfl

private theorem findRecRulePlace_go_correspondence (s : LeanStore V ext) (d : Nat)
    (c : Name) (ls : List VLevel)
    {preArgs : List (Place Node ExprHead)} (hpre : ∀ q ∈ preArgs, q.Valid exprSyntax d)
    {major : Place Node ExprHead} (hmajor : major.Valid exprSyntax d)
    (rules : List RecFastRule) (offset : Nat) :
    (match findRecRulePlace.go V ext s d c ls preArgs major offset rules with
     | some (idx, r, ctorArgs) =>
       (∀ q ∈ ctorArgs, q.Valid exprSyntax d) ∧
       ∃ ctorNm ctorLs,
         Check.spine (Places.denoteAt (leanBacking V ext) s d major) [] =
           (.const ctorNm ctorLs, ctorArgs.map (Places.denoteAt (leanBacking V ext) s d)) ∧
         findRecRuleIdx.go c ls preArgs.length ctorNm ctorLs ctorArgs.length
           (fun nP => exprListEqB
             ((ctorArgs.map (Places.denoteAt (leanBacking V ext) s d)).take nP)
             ((preArgs.map (Places.denoteAt (leanBacking V ext) s d)).take nP))
           offset rules = some (idx, r)
     | none =>
       ∀ ctorNm ctorLs ctorArgs,
         Check.spine (Places.denoteAt (leanBacking V ext) s d major) [] =
           (.const ctorNm ctorLs, ctorArgs) →
         findRecRuleIdx.go c ls preArgs.length ctorNm ctorLs ctorArgs.length
           (fun nP => exprListEqB (ctorArgs.take nP)
             ((preArgs.map (Places.denoteAt (leanBacking V ext) s d)).take nP))
           offset rules = none) := by
  induction rules generalizing offset with
  | nil =>
    simp [findRecRulePlace.go, findRecRuleIdx.go]
  | cons r rest ih =>
    have hskip :
        (∀ cn cls ca,
          Check.spine (Places.denoteAt (leanBacking V ext) s d major) [] = (.const cn cls, ca) →
          ¬ (nameEqB r.recName c && decide (r.recLevels = ls) &&
             decide (r.preArity = preArgs.length) &&
             nameEqB r.ctorName cn && decide (r.ctorLevels = cls) &&
             decide (r.ctorParams + r.ctorFields = ca.length) &&
             exprListEqB (ca.take r.ctorParams)
               ((preArgs.map (Places.denoteAt (leanBacking V ext) s d)).take r.ctorParams)) = true) →
        (match findRecRulePlace.go V ext s d c ls preArgs major (offset + 1) rest with
         | some (idx, r', ctorArgs) =>
           (∀ q ∈ ctorArgs, q.Valid exprSyntax d) ∧
           ∃ ctorNm ctorLs,
             Check.spine (Places.denoteAt (leanBacking V ext) s d major) [] =
               (.const ctorNm ctorLs, ctorArgs.map (Places.denoteAt (leanBacking V ext) s d)) ∧
             findRecRuleIdx.go c ls preArgs.length ctorNm ctorLs ctorArgs.length
               (fun nP => exprListEqB
                 ((ctorArgs.map (Places.denoteAt (leanBacking V ext) s d)).take nP)
                 ((preArgs.map (Places.denoteAt (leanBacking V ext) s d)).take nP))
               offset (r :: rest) = some (idx, r')
         | none =>
           ∀ ctorNm ctorLs ctorArgs,
             Check.spine (Places.denoteAt (leanBacking V ext) s d major) [] =
               (.const ctorNm ctorLs, ctorArgs) →
             findRecRuleIdx.go c ls preArgs.length ctorNm ctorLs ctorArgs.length
               (fun nP => exprListEqB (ctorArgs.take nP)
                 ((preArgs.map (Places.denoteAt (leanBacking V ext) s d)).take nP))
               offset (r :: rest) = none) := by
      intro hno
      have hih := ih (offset + 1)
      cases hrec : findRecRulePlace.go V ext s d c ls preArgs major (offset + 1) rest with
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
      cases hpeel : peelExactArgsPlace V ext s d (r.ctorParams + r.ctorFields) major [] with
      | none =>
        dsimp only
        apply hskip
        intro cn cls ca hsp' hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        have hm : Places.denoteAt (leanBacking V ext) s d major = (Expr.const cn cls).appN ca :=
          (Check.spine_eq hsp').symm
        obtain ⟨_, _, hp', _, _⟩ :=
          peelExactArgsPlace_of_appN V ext s d hmajor hc.1.2.symm hm
        rw [hpeel] at hp'; cases hp'
      | some res =>
        rcases res with ⟨hd, ctorArgs⟩
        dsimp only
        obtain ⟨hhd, hca, hlen, hden⟩ := peelExactArgsPlace_sound V ext s d hmajor
          (fun _ h => (List.not_mem_nil h).elim) hpeel
        simp only [List.length_nil, Nat.add_zero, List.map_nil, Expr.appN_nil] at hlen hden
        have hnot_open_const :
            (∀ cn cls, openLayer (leanBacking V ext) s d hd ≠ .op (.const cn cls) []) →
            ∀ cn cls ca,
              Check.spine (Places.denoteAt (leanBacking V ext) s d major) [] = (.const cn cls, ca) →
              ¬ (nameEqB r.recName c && decide (r.recLevels = ls) &&
                 decide (r.preArity = preArgs.length) &&
                 nameEqB r.ctorName cn && decide (r.ctorLevels = cls) &&
                 decide (r.ctorParams + r.ctorFields = ca.length) &&
                 exprListEqB (ca.take r.ctorParams)
                   ((preArgs.map (Places.denoteAt (leanBacking V ext) s d)).take r.ctorParams)) = true := by
          intro hno cn cls ca hsp' hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          have hm : Places.denoteAt (leanBacking V ext) s d major = (Expr.const cn cls).appN ca :=
            (Check.spine_eq hsp').symm
          obtain ⟨hd', _, hp', hhd', _⟩ :=
            peelExactArgsPlace_of_appN V ext s d hmajor hc.1.2.symm hm
          rw [hpeel] at hp'
          have hhd_eq : hd = hd' := (Prod.mk.inj (Option.some.inj hp')).1
          subst hhd_eq
          exact hno cn cls (openLayer_const_of_denoteAt V ext s hhd hhd')
        cases hopen : openLayer (leanBacking V ext) s d hd with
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
              have hhd_eq : Places.denoteAt (leanBacking V ext) s d hd = .const ctorNm ctorLs :=
                denoteAt_eq_of_openLayer_const V ext s hhd hopen
              have hsp : Check.spine (Places.denoteAt (leanBacking V ext) s d major) [] =
                  (.const ctorNm ctorLs, ctorArgs.map (Places.denoteAt (leanBacking V ext) s d)) := by
                rw [← hden, hhd_eq, spine_const_appN]
              have htake_ca : ∀ q ∈ ctorArgs.take r.ctorParams, q.Valid exprSyntax d :=
                fun q hq => hca q (List.mem_of_mem_take hq)
              have htake_pre : ∀ q ∈ preArgs.take r.ctorParams, q.Valid exprSyntax d :=
                fun q hq => hpre q (List.mem_of_mem_take hq)
              have hpeq : placeListEqAt V ext s d (ctorArgs.take r.ctorParams)
                  (preArgs.take r.ctorParams) =
                  exprListEqB ((ctorArgs.map (Places.denoteAt (leanBacking V ext) s d)).take r.ctorParams)
                    ((preArgs.map (Places.denoteAt (leanBacking V ext) s d)).take r.ctorParams) := by
                apply Bool.eq_iff_iff.mpr
                rw [placeListEqAt_iff V ext s d htake_ca htake_pre, exprListEqB_iff,
                  List.map_take, List.map_take]
              by_cases hmatch :
                  (nameEqB r.ctorName ctorNm && decide (r.ctorLevels = ctorLs) &&
                    placeListEqAt V ext s d (ctorArgs.take r.ctorParams)
                      (preArgs.take r.ctorParams)) = true
              · rw [ite_eq_left hmatch]
                refine ⟨hca, ctorNm, ctorLs, hsp, ?_⟩
                unfold findRecRuleIdx.go
                have hcond : (nameEqB r.recName c && decide (r.recLevels = ls) &&
                    decide (r.preArity = preArgs.length) &&
                    nameEqB r.ctorName ctorNm && decide (r.ctorLevels = ctorLs) &&
                    decide (r.ctorParams + r.ctorFields = ctorArgs.length) &&
                    exprListEqB ((ctorArgs.map (Places.denoteAt (leanBacking V ext) s d)).take r.ctorParams)
                      ((preArgs.map (Places.denoteAt (leanBacking V ext) s d)).take r.ctorParams)) = true := by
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

private theorem proj_strictFrameReady (s : LeanStore V ext) (d : Nat)
    {tn : Name} {i : Nat} {r : Check.StructRec}
    (hext : ext = true) (hr : Check.structRec? s.cfg.E tn = some r) (hi : i < r.nF) :
    StrictFrameReady (leanBacking V ext) .app leanIsCurried
      (fun st _ => leanFastStep st.cfg) (leanFireStrict V ext) s d (.proj tn i) [] [] := by
  refine ⟨?_, ?_⟩
  · intro t t' hstep
    dsimp only at hstep ⊢
    simp only [rebuildStrictTerm, leanIsCurried, Bool.false_eq_true, ↓reduceIte,
      List.reverse_nil, List.map_nil, List.nil_append, List.map_cons, exprSyntax_mkNode, exprMkNode]
    rw [leanFastStep, ite_eq_left hext, hr]
    dsimp only
    rw [ite_eq_left hi, hstep]
  · intro w hw hwhnf
    dsimp only at hwhnf ⊢
    simp only [List.reverse_nil, List.nil_append, leanFireStrict, hext, ↓reduceIte, hr, hi]
    have hnone_case :
        (projBetaFast s.cfg r i (Places.denoteAt (leanBacking V ext) s d w) = none) →
        ∀ extra : List Expr,
          leanFastStep s.cfg
            (applySpineTerm exprSyntax .app
              (rebuildStrictTerm exprSyntax .app leanIsCurried (.proj tn i)
                [Places.denoteAt (leanBacking V ext) s d w]) extra) = none := by
      intro hpnone extra
      rw [applySpineTerm_eq_appN]
      simp only [rebuildStrictTerm, leanIsCurried, Bool.false_eq_true, ↓reduceIte,
        exprSyntax_mkNode, exprMkNode, List.map_singleton]
      apply leanFastStep_stuck_extra s.cfg
      · rw [leanFastStep, ite_eq_left hext, hr]
        dsimp only
        rw [ite_eq_left hi, hwhnf, hpnone]
      · intro _ _ h; cases h
      · intro _ _ _ hsp; simp [Check.spine] at hsp
    cases hpeel : peelExactArgsPlace V ext s d (r.nP + r.nF) w [] with
    | none =>
      dsimp only
      apply hnone_case
      unfold projBetaFast
      rw [ite_eq_left hext]
      cases hsp : Check.spine (Places.denoteAt (leanBacking V ext) s d w) [] with
      | mk hd args =>
        cases hd with
        | const c ls =>
          dsimp only
          split
          · rename_i hc
            have hw_eq : Places.denoteAt (leanBacking V ext) s d w = (Expr.const c ls).appN args :=
              (Check.spine_eq hsp).symm
            obtain ⟨_, _, hp', _, _⟩ :=
              peelExactArgsPlace_of_appN V ext s d hw hc.2.2.1 hw_eq
            rw [hpeel] at hp'; cases hp'
          · rfl
        | _ => rfl
    | some res =>
      rcases res with ⟨hd, argPlaces⟩
      dsimp only
      obtain ⟨hhd, hargs, hlen, hden⟩ :=
        peelExactArgsPlace_sound V ext s d hw (fun _ h => (List.not_mem_nil h).elim) hpeel
      simp only [List.length_nil, Nat.add_zero, List.map_nil, Expr.appN_nil] at hlen hden
      have hnot_open_const :
          (∀ c ls, openLayer (leanBacking V ext) s d hd ≠ .op (.const c ls) []) →
          projBetaFast s.cfg r i (Places.denoteAt (leanBacking V ext) s d w) = none := by
        intro hno
        unfold projBetaFast
        rw [ite_eq_left hext]
        cases hsp : Check.spine (Places.denoteAt (leanBacking V ext) s d w) [] with
        | mk hd' args' =>
          cases hd' with
          | const c' ls' =>
            dsimp only
            split
            · rename_i hc
              have hw_eq : Places.denoteAt (leanBacking V ext) s d w =
                  (Expr.const c' ls').appN args' := (Check.spine_eq hsp).symm
              obtain ⟨hd₂, _, hp', hhd₂, _⟩ :=
                peelExactArgsPlace_of_appN V ext s d hw hc.2.2.1 hw_eq
              rw [hpeel] at hp'
              have heq_hd : hd = hd₂ := (Prod.mk.inj (Option.some.inj hp')).1
              subst heq_hd
              exact absurd (openLayer_const_of_denoteAt V ext s hhd hhd₂) (hno c' ls')
            · rfl
          | _ => rfl
      cases hopen : openLayer (leanBacking V ext) s d hd with
      | bvar _ =>
        dsimp only
        exact hnone_case (hnot_open_const fun _ _ h => by rw [hopen] at h; cases h)
      | op hdOp hdFs =>
        cases hdOp with
        | const c ls =>
          cases hdFs with
          | cons _ _ =>
            dsimp only
            exact hnone_case (hnot_open_const fun _ _ h => by rw [hopen] at h; cases h)
          | nil =>
            dsimp only
            have hhd_eq : Places.denoteAt (leanBacking V ext) s d hd = .const c ls :=
              denoteAt_eq_of_openLayer_const V ext s hhd hopen
            have hsp : Check.spine (Places.denoteAt (leanBacking V ext) s d w) [] =
                (.const c ls, argPlaces.map (Places.denoteAt (leanBacking V ext) s d)) := by
              rw [← hden, hhd_eq, spine_const_appN]
            by_cases hc : nameEqB c r.ctorNm ∧ ls.length = r.indU ∧ ls.length = r.ctorU ∧
                (∀ l ∈ ls, l.WF s.cfg.U) ∧ Check.neverPropB s.cfg.pg (r.lT.inst ls) = true
            · rw [ite_eq_left hc]
              have hlt : r.nP + i < argPlaces.length := by omega
              rw [List.getElem?_eq_getElem hlt]
              refine ⟨hargs _ (List.getElem_mem hlt), ?_⟩
              simp only [rebuildStrictTerm, leanIsCurried, Bool.false_eq_true, ↓reduceIte,
                List.map_singleton, exprSyntax_mkNode, exprMkNode]
              rw [leanFastStep, ite_eq_left hext, hr]
              dsimp only
              rw [ite_eq_left hi, hwhnf]
              unfold projBetaFast
              rw [ite_eq_left hext, hsp]
              have hc' : nameEqB c r.ctorNm ∧ i < r.nF ∧
                  (argPlaces.map (Places.denoteAt (leanBacking V ext) s d)).length = r.nP + r.nF ∧
                  ls.length = r.indU ∧ ls.length = r.ctorU ∧ (∀ l ∈ ls, l.WF s.cfg.U) ∧
                  Check.neverPropB s.cfg.pg (r.lT.inst ls) = true :=
                ⟨hc.1, hi, by simpa using hlen, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩
              dsimp only
              rw [ite_eq_left hc', List.getElem?_map, List.getElem?_eq_getElem hlt]
              rfl
            · rw [ite_eq_right hc]
              apply hnone_case
              unfold projBetaFast
              rw [ite_eq_left hext, hsp]
              have hc' : ¬ (nameEqB c r.ctorNm ∧ i < r.nF ∧
                  (argPlaces.map (Places.denoteAt (leanBacking V ext) s d)).length = r.nP + r.nF ∧
                  ls.length = r.indU ∧ ls.length = r.ctorU ∧ (∀ l ∈ ls, l.WF s.cfg.U) ∧
                  Check.neverPropB s.cfg.pg (r.lT.inst ls) = true) :=
                fun h => hc ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
              dsimp only
              rw [ite_eq_right hc']
        | _ =>
          dsimp only
          exact hnone_case (hnot_open_const fun _ _ h => by rw [hopen] at h; cases h)

private theorem arith_strictFrameReady (s : LeanStore V ext) (d : Nat)
    {c : Name} (ha : isArithHead s.cfg c [] = true) (bPlace : Place Node ExprHead) :
    StrictFrameReady (leanBacking V ext) .app leanIsCurried
      (fun st _ => leanFastStep st.cfg) (leanFireStrict V ext) s d (.const c []) [] [bPlace] := by
  have hext : ext = true := by
    unfold isArithHead at ha
    simp only [Bool.and_eq_true] at ha
    exact ha.1.1
  have hop_some : (findArithOp s.cfg.arithL c).isSome = true := by
    unfold isArithHead at ha
    simp only [Bool.and_eq_true] at ha
    exact ha.2
  obtain ⟨op, hop⟩ := Option.isSome_iff_exists.mp hop_some
  refine ⟨?_, ?_⟩
  · intro t t' hstep
    dsimp only at hstep ⊢
    simp only [rebuildStrictTerm, leanIsCurried, ↓reduceIte, List.reverse_nil, List.map_nil,
      List.nil_append, List.singleton_append, List.map_cons, applySpineTerm_eq_appN]
    simp only [exprSyntax_mkNode, exprMkNode, Expr.appN]
    rw [leanFastStep_arith2 s.cfg ha, hstep]
  · intro w₁ hw₁ hwhnf₁
    dsimp only at hwhnf₁
    refine ⟨?_, ?_⟩
    · intro t t' hstep
      dsimp only at hstep ⊢
      simp only [rebuildStrictTerm, leanIsCurried, ↓reduceIte, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append, List.map_cons, List.map_nil,
        applySpineTerm_eq_appN]
      simp only [exprSyntax_mkNode, exprMkNode, Expr.appN]
      rw [leanFastStep_arith2 s.cfg ha, hwhnf₁, hstep]
    · intro w₂ hw₂ hwhnf₂
      dsimp only at hwhnf₂ ⊢
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
        leanFireStrict, ha, ↓reduceIte, hop]
      have hstuck :
          arithFast s.cfg c (Places.denoteAt (leanBacking V ext) s d w₁)
            (Places.denoteAt (leanBacking V ext) s d w₂) = none →
          ∀ extra : List Expr,
            leanFastStep s.cfg
              (applySpineTerm exprSyntax .app
                (rebuildStrictTerm exprSyntax .app leanIsCurried (.const c [])
                  [Places.denoteAt (leanBacking V ext) s d w₁,
                   Places.denoteAt (leanBacking V ext) s d w₂]) extra) = none := by
        intro hanone extra
        simp only [rebuildStrictTerm, leanIsCurried, ↓reduceIte, applySpineTerm_eq_appN]
        simp only [exprSyntax_mkNode, exprMkNode, Expr.appN_cons, Expr.appN_nil]
        apply leanFastStep_stuck_extra s.cfg
        · rw [leanFastStep_arith2 s.cfg ha, hwhnf₁, hwhnf₂, hanone]
        · intro _ _ h; cases h
        · intro c' ls' args' hsp
          have hsp0 : Check.spine (.app (.app (.const c []) (Places.denoteAt (leanBacking V ext) s d w₁))
              (Places.denoteAt (leanBacking V ext) s d w₂)) [] = (.const c [], [_, _]) := rfl
          rw [hsp0] at hsp
          simp only [Prod.mk.injEq, Expr.const.injEq] at hsp
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hsp
          exact ⟨fun _ => Nat.le_refl 2, fun hna => absurd ha (by simp [hna])⟩
      have hnot_lit₁ : (∀ m, openLayer (leanBacking V ext) s d w₁ ≠ .op (.lit (.natVal m)) []) →
          arithFast s.cfg c (Places.denoteAt (leanBacking V ext) s d w₁)
            (Places.denoteAt (leanBacking V ext) s d w₂) = none := by
        intro hno
        unfold arithFast; rw [ite_eq_left hext, hop]
        cases hw₁' : Places.denoteAt (leanBacking V ext) s d w₁ with
        | lit l =>
          cases l with
          | natVal m => exact absurd (openLayer_lit_of_denoteAt V ext s hw₁ hw₁') (hno m)
          | strVal _ => rfl
        | _ => rfl
      have hnot_lit₂ : ∀ m, Places.denoteAt (leanBacking V ext) s d w₁ = .lit (.natVal m) →
          (∀ n, openLayer (leanBacking V ext) s d w₂ ≠ .op (.lit (.natVal n)) []) →
          arithFast s.cfg c (Places.denoteAt (leanBacking V ext) s d w₁)
            (Places.denoteAt (leanBacking V ext) s d w₂) = none := by
        intro m hm hno
        unfold arithFast; rw [ite_eq_left hext, hop, hm]
        cases hw₂' : Places.denoteAt (leanBacking V ext) s d w₂ with
        | lit l =>
          cases l with
          | natVal n => exact absurd (openLayer_lit_of_denoteAt V ext s hw₂ hw₂') (hno n)
          | strVal _ => rfl
        | _ => rfl
      cases ho₁ : openLayer (leanBacking V ext) s d w₁ with
      | bvar _ =>
        dsimp only
        exact hstuck (hnot_lit₁ fun _ h => by rw [ho₁] at h; cases h)
      | op h₁ fs₁ =>
        cases h₁ with
        | lit l₁ =>
          cases l₁ with
          | strVal _ =>
            dsimp only
            exact hstuck (hnot_lit₁ fun _ h => by rw [ho₁] at h; cases h)
          | natVal m =>
            cases fs₁ with
            | cons _ _ =>
              dsimp only
              exact hstuck (hnot_lit₁ fun _ h => by rw [ho₁] at h; cases h)
            | nil =>
              have heq₁ : Places.denoteAt (leanBacking V ext) s d w₁ = .lit (.natVal m) :=
                denoteAt_eq_of_openLayer_lit V ext s hw₁ ho₁
              cases ho₂ : openLayer (leanBacking V ext) s d w₂ with
              | bvar _ =>
                dsimp only
                exact hstuck (hnot_lit₂ m heq₁ fun _ h => by rw [ho₂] at h; cases h)
              | op h₂ fs₂ =>
                cases h₂ with
                | lit l₂ =>
                  cases l₂ with
                  | strVal _ =>
                    dsimp only
                    exact hstuck (hnot_lit₂ m heq₁ fun _ h => by rw [ho₂] at h; cases h)
                  | natVal n =>
                    cases fs₂ with
                    | cons _ _ =>
                      dsimp only
                      exact hstuck (hnot_lit₂ m heq₁ fun _ h => by rw [ho₂] at h; cases h)
                    | nil =>
                      dsimp only
                      have heq₂ : Places.denoteAt (leanBacking V ext) s d w₂ = .lit (.natVal n) :=
                        denoteAt_eq_of_openLayer_lit V ext s hw₂ ho₂
                      refine ⟨⟨(by rw [Place.wf_app]; intro _ h; cases h),
                        (by rw [Place.wellShaped_app]
                            exact ⟨exprValidShape_natOpEvalHead op m n,
                              fun _ h => (List.not_mem_nil h).elim⟩)⟩, ?_⟩
                      simp only [rebuildStrictTerm, leanIsCurried, ↓reduceIte,
                        applySpineTerm_eq_appN, denoteAt_app]
                      simp only [exprSyntax_mkNode, Expr.appN, List.map_cons, List.map_nil]
                      rw [exprMkNode, exprMkNode_natOpEvalHead,
                        leanFastStep_arith2 s.cfg ha, hwhnf₁, hwhnf₂, heq₁, heq₂]
                      simp [arithFast, hext, hop]
                | _ =>
                  dsimp only
                  exact hstuck (hnot_lit₂ m heq₁ fun _ h => by rw [ho₂] at h; cases h)
        | _ =>
          dsimp only
          exact hstuck (hnot_lit₁ fun _ h => by rw [ho₁] at h; cases h)

private theorem rec_strictFrameReady (s : LeanStore V ext) (d : Nat)
    {c : Name} {ls : List VLevel} {pre : Nat}
    (hna : isArithHead s.cfg c ls = false)
    (hpre : recPreArity? s.cfg.recRules c ls = some pre)
    {revPre : List (Place Node ExprHead)}
    (hlen : revPre.length = pre)
    (hrevPre : ∀ q ∈ revPre, q.Valid exprSyntax d) :
    StrictFrameReady (leanBacking V ext) .app leanIsCurried
      (fun st _ => leanFastStep st.cfg) (leanFireStrict V ext) s d (.const c ls) revPre [] := by
  have hpre_val : ∀ q ∈ revPre.reverse, q.Valid exprSyntax d :=
    fun q hq => hrevPre q (List.mem_reverse.mp hq)
  refine ⟨?_, ?_⟩
  · intro t t' hstep
    dsimp only at hstep ⊢
    simp only [rebuildStrictTerm, leanIsCurried, ↓reduceIte, applySpineTerm_eq_appN]
    simp only [exprSyntax_mkNode, exprMkNode, Expr.appN_append, Expr.appN_cons, Expr.appN_nil]
    rw [leanFastStep_recSat s.cfg hna hpre (by simp [hlen]), hstep]
  · intro w hw hwhnf
    dsimp only at hwhnf ⊢
    simp only [leanFireStrict, hna, Bool.false_eq_true, ↓reduceIte,
      List.reverse_append, List.reverse_singleton, List.singleton_append, List.reverse_reverse]
    have hcorr := findRecRulePlace_go_correspondence V ext s d c ls hpre_val hw s.cfg.recRules 0
    cases hfind : findRecRulePlace V ext s d c ls revPre.reverse w with
    | some res =>
      rcases res with ⟨idx, r, ctorArgs⟩
      dsimp only
      unfold findRecRulePlace at hfind
      rw [hfind] at hcorr
      obtain ⟨hca, ctorNm, ctorLs, hsp, hidx⟩ := hcorr
      obtain ⟨hget, _, _, hr_pre, _, _, hr_ca, _⟩ := findRecRuleIdx_sound hidx
      obtain ⟨rhsNd, hrhsNd, hrhsDen, hrhsClosed⟩ := s.recRhsNode_sound idx r hget
      rw [hrhsNd, Option.map_some]
      have hres_val : (Place.clos rhsNd ((ctorArgs.drop r.ctorParams).reverse ++ revPre) 0).Valid
          exprSyntax d := by
        refine ⟨?_, ?_⟩
        · rw [Place.wf_clos]
          refine ⟨Nat.zero_le d, fun q hq => ?_⟩
          rcases List.mem_append.mp hq with hq | hq
          · exact (hca q (List.mem_of_mem_drop (List.mem_reverse.mp hq))).1
          · exact (hrevPre q hq).1
        · rw [Place.wellShaped_clos]
          intro q hq
          rcases List.mem_append.mp hq with hq | hq
          · exact (hca q (List.mem_of_mem_drop (List.mem_reverse.mp hq))).2
          · exact (hrevPre q hq).2
      refine ⟨hres_val, ?_⟩
      simp only [rebuildStrictTerm, leanIsCurried, ↓reduceIte, applySpineTerm_eq_appN,
        List.map_append, List.map_singleton]
      simp only [exprSyntax_mkNode, exprMkNode, Expr.appN_append, Expr.appN_cons, Expr.appN_nil]
      rw [leanFastStep_recSat s.cfg hna hpre (by simp [hlen]), hwhnf]
      unfold recFast
      rw [hsp]
      have hidx' : findRecRuleIdx s.cfg.recRules c ls
          (revPre.reverse.map (Places.denoteAt (leanBacking V ext) s d)).length
          ctorNm ctorLs (ctorArgs.map (Places.denoteAt (leanBacking V ext) s d)).length
          (fun nP => exprListEqB
            ((ctorArgs.map (Places.denoteAt (leanBacking V ext) s d)).take nP)
            ((revPre.reverse.map (Places.denoteAt (leanBacking V ext) s d)).take nP)) =
          some (idx, r) := by
        unfold findRecRuleIdx
        simpa [List.length_map] using hidx
      dsimp only
      rw [hidx']
      dsimp only
      have hden_len : ((ctorArgs.drop r.ctorParams).reverse ++ revPre).length =
          r.preArity + r.ctorFields := by
        rw [List.length_append, List.length_reverse, List.length_drop, hlen]
        have hr_pre' : r.preArity = pre := by simpa [hlen] using hr_pre
        omega
      rw [denoteAt_clos_eq_substAll_zero (V := leanBacking V ext) (b := s) hrhsClosed hden_len
        hrhsDen]
      simp [List.map_append, List.map_reverse, List.map_drop]
    | none =>
      unfold findRecRulePlace at hfind
      rw [hfind] at hcorr
      intro extra
      simp only [rebuildStrictTerm, leanIsCurried, ↓reduceIte, applySpineTerm_eq_appN,
        List.map_append, List.map_singleton]
      simp only [exprSyntax_mkNode, exprMkNode, Expr.appN_append, Expr.appN_cons, Expr.appN_nil]
      apply leanFastStep_stuck_extra s.cfg
      · rw [leanFastStep_recSat s.cfg hna hpre (by simp [hlen]), hwhnf]
        unfold recFast
        cases hsp : Check.spine (Places.denoteAt (leanBacking V ext) s d w) [] with
        | mk hd ca =>
          cases hd with
          | const ctorNm ctorLs =>
            have hnone := hcorr ctorNm ctorLs ca hsp
            have hnone' : findRecRuleIdx s.cfg.recRules c ls
                (revPre.reverse.map (Places.denoteAt (leanBacking V ext) s d)).length
                ctorNm ctorLs ca.length
                (fun nP => exprListEqB (ca.take nP)
                  ((revPre.reverse.map (Places.denoteAt (leanBacking V ext) s d)).take nP)) =
                none := by
              unfold findRecRuleIdx
              simpa [List.length_map] using hnone
            dsimp only
            rw [hnone']
          | _ => rfl
      · intro _ _ h; cases h
      · intro c' ls' args' hsp
        have hsp0 : Check.spine (((Expr.const c ls).appN
            (revPre.reverse.map (Places.denoteAt (leanBacking V ext) s d))).app
            (Places.denoteAt (leanBacking V ext) s d w)) [] =
            (.const c ls, revPre.reverse.map (Places.denoteAt (leanBacking V ext) s d) ++
              [Places.denoteAt (leanBacking V ext) s d w]) := by
          have : (((Expr.const c ls).appN
              (revPre.reverse.map (Places.denoteAt (leanBacking V ext) s d))).app
              (Places.denoteAt (leanBacking V ext) s d w)) =
              (Expr.const c ls).appN (revPre.reverse.map (Places.denoteAt (leanBacking V ext) s d) ++
                [Places.denoteAt (leanBacking V ext) s d w]) := by
            rw [Expr.appN_append]; rfl
          rw [this, spine_const_appN]
        rw [hsp0] at hsp
        simp only [Prod.mk.injEq, Expr.const.injEq] at hsp
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hsp
        exact ⟨fun ha => absurd ha (by simp [hna]), fun _ pre' hpre' => by
          rw [hpre] at hpre'; cases Option.some.inj hpre'; simp [hlen]⟩

/-- Generic Lean `HeadService` instance over ANY `Backing exprSyntax B Node`
(specialized below to `leanExprHeadService` and `leanFlatHeadService`). -/
def leanHeadService : HeadService (leanBacking V ext) (leanHeadRoleOf ext) where
  appHead := .app
  isCurried := leanIsCurried
  sourceStep s _ := leanFastStep s.cfg
  fireHead := leanFireHead V ext
  demand := leanDemand V ext
  fireStrict := leanFireStrict V ext
  role_app := by
    intro h
    cases h <;> cases ext <;> simp [leanHeadRoleOf]
  app_shape := by intro bs; rfl
  lam_shape := by
    intro h bodyIdx bs hr hs
    cases h <;> cases ext <;> simp [leanHeadRoleOf] at hr
    all_goals
      subst hr
      simp [exprSyntax, exprValidShape] at hs
      subst hs; rfl
  letE_shape := by
    intro h valIdx bodyIdx bs hr hs
    cases h <;> cases ext <;> simp [leanHeadRoleOf] at hr
    obtain ⟨rfl, rfl⟩ := hr
    simp [exprSyntax, exprValidShape] at hs
    subst hs; exact ⟨rfl, rfl⟩
  sourceStep_beta := by
    intro s d f a h fs bodyIdx body hsp hr hget
    cases h <;> cases ext <;> simp [leanHeadRoleOf] at hr
    all_goals
      subst hr
      cases f <;> simp [exprSyntax, exprSplit] at hsp
      obtain ⟨rfl⟩ := hsp
      simp at hget
      subst hget
      rw [exprSyntax_inst0_eq_inst]
      rfl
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
    simp at hgv hgb
    subst hgv; subst hgb
    rw [exprSyntax_inst0_eq_inst]
    rfl
  sourceStep_app_cong := by
    intro s d f f' a hf
    exact leanFastStep_app_cong s.cfg hf
  fireHead_bvar_sound := by
    intro s d i p' hfh
    simp only [leanFireHead, Option.map_eq_some_iff] at hfh
    obtain ⟨nd, hnd, rfl⟩ := hfh
    refine ⟨clos_nil_self_valid d nd, ?_⟩
    have hs := s.localValNode_sound i
    rw [hnd, Option.map_some] at hs
    rw [denoteAt_clos_nil_self]
    change leanFastStep s.cfg (.bvar i) = some (V.denoteNode s.store nd)
    rw [leanFastStep, ← hs]
  fireHead_bvar_none := by
    intro s d i hfh args
    simp only [leanFireHead, Option.map_eq_none_iff] at hfh
    have hs := s.localValNode_sound i
    rw [hfh, Option.map_none] at hs
    rw [applySpineTerm_eq_appN]
    apply leanFastStep_stuck_extra s.cfg
    · change leanFastStep s.cfg (.bvar i) = none
      rw [leanFastStep, ← hs]
    · intro _ _ h; cases h
    · intro _ _ _ hsp; cases hsp
  fireHead_op_sound := by
    intro s d p h fs p' hp hopen hrole hfh
    cases h with
    | const c ls =>
      cases fs with
      | nil =>
        simp only [leanFireHead, Option.map_eq_some_iff] at hfh
        obtain ⟨nd, hnd, rfl⟩ := hfh
        refine ⟨clos_nil_self_valid d nd, ?_⟩
        have hs := s.deltaNode_sound c ls
        rw [hnd, Option.map_some] at hs
        have hp_eq := denoteAt_eq_of_openLayer_const V ext s hp hopen
        rw [hp_eq, denoteAt_clos_nil_self, leanFastStep, ← hs]
      | cons _ _ => cases hfh
    | _ => cases hfh
  demand_some := by
    intro s d p h fs frames focus frame rest hp hopen hrole hfh hframes hdem
    cases h with
    | proj tn i =>
      rcases fs with _ | ⟨⟨k₁, target⟩, _ | _⟩
      · unfold leanDemand at hdem; rw [hopen] at hdem; exact absurd hdem (by simp)
      · cases k₁ with
        | succ _ => unfold leanDemand at hdem; rw [hopen] at hdem; exact absurd hdem (by simp)
        | zero =>
          rw [leanDemand_proj V ext s d hopen] at hdem
          split at hdem
          · rename_i hext
            cases hr : Check.structRec? s.cfg.E tn with
            | none => rw [hr] at hdem; cases hdem
            | some r =>
              rw [hr] at hdem
              dsimp only at hdem
              split at hdem
              · rename_i hi
                have ht_mem : (0, target) ∈ (openLayer (leanBacking V ext) s d p).fields := by
                  rw [hopen]; exact List.mem_cons_self
                have htarget : target.Valid exprSyntax d :=
                  ⟨by simpa using openLayer_wf (leanBacking V ext) s d hp.1 _ ht_mem,
                   openLayer_wellShaped (leanBacking V ext) s d hp.2 _ ht_mem⟩
                have hp_eq : Places.denoteAt (leanBacking V ext) s d p =
                    .proj tn i (Places.denoteAt (leanBacking V ext) s d target) := by
                  apply exprSyntax.split_injective
                  have hs := openLayer_denoteAt (leanBacking V ext) s d hp.1 hp.2
                  rw [hopen, NodeForm.mapWithBinders] at hs
                  exact hs.symm
                cases hdem
                refine ⟨htarget, ?_, hframes, ?_, ?_⟩
                · exact ⟨fun _ h => (List.not_mem_nil h).elim,
                    fun _ h => (List.not_mem_nil h).elim, rfl,
                    proj_strictFrameReady V ext s d hext hr hi⟩
                · simp [WhnfState.denoteAt, wrapFrames_cons, wrapFrame, rebuildStrictTerm,
                    leanIsCurried, exprSyntax_mkNode, exprMkNode, hp_eq]
                · apply demand_budget_lt_direct
                  simp only [List.map_nil, List.sum_nil, Nat.add_zero, hp_eq,
                    exprSyntax_nodes, Extent.count]
                  omega
              · cases hdem
          · cases hdem
      · unfold leanDemand at hdem; rw [hopen] at hdem; exact absurd hdem (by simp)
    | const c ls =>
      cases fs with
      | cons _ _ => unfold leanDemand at hdem; rw [hopen] at hdem; exact absurd hdem (by simp)
      | nil =>
        rw [leanDemand_const V ext s d hopen] at hdem
        have hp_eq := denoteAt_eq_of_openLayer_const V ext s hp hopen
        by_cases ha : isArithHead s.cfg c ls = true
        · rw [ite_eq_left ha] at hdem
          have hls : ls = [] := by
            unfold isArithHead at ha
            simp only [Bool.and_eq_true, List.isEmpty_iff] at ha
            exact ha.1.2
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
                    FrameValid (leanBacking V ext) .app leanIsCurried
                      (fun st _ => leanFastStep st.cfg) (leanFireStrict V ext) s d g :=
                  fun g hg => hframes g (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg))
                cases hdem
                refine ⟨ha_val, ?_, hrest', ?_, ?_⟩
                · refine ⟨fun _ h => (List.not_mem_nil h).elim, ?_, rfl,
                    arith_strictFrameReady V ext s d ha bArg⟩
                  intro q hq; simp only [List.mem_singleton] at hq; subst hq; exact hb_val
                · simp [WhnfState.denoteAt, wrapFrames_cons, wrapFrame, rebuildStrictTerm,
                    leanIsCurried, applySpineTerm_eq_appN, exprSyntax_mkNode, exprMkNode,
                    hp_eq, Expr.appN]
                · simpa using
                    demand_budget_lt_curried (leanBacking V ext) s d (p := p) (focus := focus)
                      (op := .const c []) (done := []) (todo := [bArg]) (args := [focus, bArg])
                      (rest := rest) (by simp)
        · have hnaf : isArithHead s.cfg c ls = false := Bool.eq_false_iff.mpr ha
          rw [ite_eq_right ha] at hdem
          cases hpre : recPreArity? s.cfg.recRules c ls with
          | none => rw [hpre] at hdem; cases hdem
          | some pre =>
            rw [hpre] at hdem
            dsimp only at hdem
            cases hpop : popArgFrames (pre + 1) frames with
            | none => rw [hpop] at hdem; cases hdem
            | some res =>
              rw [hpop] at hdem
              rcases res with ⟨argPlaces, rest'⟩
              dsimp only at hdem
              obtain ⟨hlen, hfr_eq⟩ := popArgFrames_some hpop
              cases hrev : argPlaces.reverse with
              | nil =>
                have := congrArg List.length hrev
                simp [hlen] at this
              | cons major revPre =>
                rw [hrev] at hdem
                have hargs_eq : argPlaces = revPre.reverse ++ [major] := by
                  have := congrArg List.reverse hrev
                  simpa using this
                have hrevPre_len : revPre.length = pre := by
                  have := congrArg List.length hrev
                  simp [hlen] at this
                  exact this.symm
                have hargs_val : ∀ q ∈ argPlaces, q.Valid exprSyntax d := by
                  intro q hq
                  have hmem : Frame.arg q ∈ frames := by
                    rw [hfr_eq]
                    exact List.mem_append_left _ (List.mem_map_of_mem hq)
                  exact hframes _ hmem
                have hmajor_val : major.Valid exprSyntax d := by
                  apply hargs_val
                  rw [hargs_eq]; simp
                have hrevPre_val : ∀ q ∈ revPre, q.Valid exprSyntax d := by
                  intro q hq
                  apply hargs_val
                  rw [hargs_eq]
                  exact List.mem_append_left _ (List.mem_reverse.mpr hq)
                have hrest' : ∀ g ∈ rest',
                    FrameValid (leanBacking V ext) .app leanIsCurried
                      (fun st _ => leanFastStep st.cfg) (leanFireStrict V ext) s d g :=
                  fun g hg => hframes g (by rw [hfr_eq]; exact List.mem_append_right _ hg)
                cases hdem
                refine ⟨hmajor_val, ?_, hrest', ?_, ?_⟩
                · exact ⟨hrevPre_val, fun _ h => (List.not_mem_nil h).elim, rfl,
                    rec_strictFrameReady V ext s d hnaf hpre hrevPre_len hrevPre_val⟩
                · rw [hfr_eq]
                  simp only [WhnfState.denoteAt, wrapFrames_append, wrapFrames_map_arg,
                    wrapFrames_cons, wrapFrames_nil, wrapFrame, rebuildStrictTerm, leanIsCurried,
                    ↓reduceIte, List.map_nil, List.append_nil, hp_eq, hargs_eq, List.map_append,
                    List.map_singleton, exprSyntax_mkNode, exprMkNode]
                  rw [applySpineTerm_eq_appN, applySpineTerm_eq_appN, Expr.appN_append,
                    Expr.appN_cons, Expr.appN_nil]
                · rw [hfr_eq]
                  apply demand_budget_lt_curried (leanBacking V ext) s d (p := p)
                    (focus := focus) (op := .const c ls) (done := revPre) (todo := [])
                    (args := argPlaces) (rest := rest)
                  rw [hargs_eq]
                  simp only [List.map_nil, List.sum_nil, Nat.add_zero, List.map_append,
                    List.map_singleton, List.sum_append, List.sum_singleton]
                  omega
    | _ => unfold leanDemand at hdem; rw [hopen] at hdem; exact absurd hdem (by simp)
  demand_none := by
    intro s d p h fs frames hp hopen hrole hfh hframes hdem
    rw [applySpineTerm_eq_appN]
    have hsp := openLayer_denoteAt (leanBacking V ext) s d hp.1 hp.2
    rw [hopen, NodeForm.mapWithBinders] at hsp
    cases h with
    | const c ls =>
      cases fs with
      | cons _ _ =>
        have hv := exprSyntax.split_valid _ _ _ hsp.symm
        simp [exprSyntax, exprValidShape] at hv
      | nil =>
        have hp_eq := denoteAt_eq_of_openLayer_const V ext s hp hopen
        rw [hp_eq]
        rw [leanDemand_const V ext s d hopen] at hdem
        by_cases ha : isArithHead s.cfg c ls = true
        · rw [ite_eq_left ha] at hdem
          have hdemC : isDemandConst s.cfg c ls = true := by simp [isDemandConst, ha]
          apply leanFastStep_demandConst_prefix_none s.cfg hdemC
          refine ⟨fun _ => ?_, fun hna => absurd ha (by simp [hna])⟩
          rcases frames with _ | ⟨f₁, _ | ⟨f₂, _⟩⟩
          · simp [leadingArgTerms]
          · cases f₁ <;> simp [leadingArgTerms]
          · cases f₁ with
            | strictF _ _ _ => simp [leadingArgTerms]
            | arg aArg =>
              cases f₂ with
              | strictF _ _ _ => simp [leadingArgTerms]
              | arg bArg => cases hdem
        · have hnaf : isArithHead s.cfg c ls = false := Bool.eq_false_iff.mpr ha
          rw [ite_eq_right ha] at hdem
          cases hpre : recPreArity? s.cfg.recRules c ls with
          | some pre =>
            rw [hpre] at hdem
            dsimp only at hdem
            have hdemC : isDemandConst s.cfg c ls = true := by simp [isDemandConst, hpre]
            apply leanFastStep_demandConst_prefix_none s.cfg hdemC
            refine ⟨fun ha' => absurd ha' (by simp [hnaf]), fun _ pre' hpre' => ?_⟩
            rw [hpre] at hpre'; cases Option.some.inj hpre'
            cases hpop : popArgFrames (pre + 1) frames with
            | none => exact popArgFrames_none V ext s d hpop
            | some res =>
              rw [hpop] at hdem
              rcases res with ⟨argPlaces, _⟩
              dsimp only at hdem
              obtain ⟨hlen, _⟩ := popArgFrames_some hpop
              cases hrev : argPlaces.reverse with
              | nil => have := congrArg List.length hrev; simp [hlen] at this
              | cons _ _ => rw [hrev] at hdem; cases hdem
          | none =>
            apply leanFastStep_stuck_extra s.cfg
            · simp only [leanFireHead, Option.map_eq_none_iff] at hfh
              have hds := s.deltaNode_sound c ls
              rw [hfh, Option.map_none] at hds
              rw [leanFastStep, ← hds]
            · intro _ _ h'; cases h'
            · intro c' ls' args' hsp'
              simp only [Check.spine, Prod.mk.injEq, Expr.const.injEq] at hsp'
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hsp'
              exact ⟨fun ha' => absurd ha' (by simp [hnaf]),
                fun _ pre' hpre' => by rw [hpre] at hpre'; cases hpre'⟩
    | proj tn i =>
      have hv := exprSyntax.split_valid _ _ _ hsp.symm
      simp only [exprSyntax, exprValidShape, List.map_map, Function.comp_def] at hv
      rcases fs with _ | ⟨⟨k₁, target⟩, _ | _⟩ <;> simp at hv
      subst hv
      have hp_eq : Places.denoteAt (leanBacking V ext) s d p =
          .proj tn i (Places.denoteAt (leanBacking V ext) s d target) :=
        exprSyntax.split_injective hsp.symm
      rw [hp_eq]
      rw [leanDemand_proj V ext s d hopen] at hdem
      apply leanFastStep_stuck_extra s.cfg
      · rw [leanFastStep]
        split
        · rename_i hext
          rw [ite_eq_left hext] at hdem
          cases hr : Check.structRec? s.cfg.E tn with
          | none => rfl
          | some r =>
            rw [hr] at hdem
            dsimp only at hdem ⊢
            split
            · rename_i hi; rw [ite_eq_left hi] at hdem; cases hdem
            · rfl
        · rfl
      · intro _ _ h'; cases h'
      · intro _ _ _ hsp'; simp [Check.spine] at hsp'
    | sort u =>
      have hv := exprSyntax.split_valid _ _ _ hsp.symm
      cases fs with
      | cons _ _ => simp [exprSyntax, exprValidShape] at hv
      | nil =>
        have hp_eq : Places.denoteAt (leanBacking V ext) s d p = .sort u :=
          exprSyntax.split_injective hsp.symm
        rw [hp_eq]
        apply leanFastStep_stuck_extra s.cfg rfl (fun _ _ h => by cases h)
          (fun _ _ _ hsp' => by simp [Check.spine] at hsp')
    | lit l =>
      have hv := exprSyntax.split_valid _ _ _ hsp.symm
      cases fs with
      | cons _ _ => simp [exprSyntax, exprValidShape] at hv
      | nil =>
        have hp_eq : Places.denoteAt (leanBacking V ext) s d p = .lit l :=
          exprSyntax.split_injective hsp.symm
        rw [hp_eq]
        apply leanFastStep_stuck_extra s.cfg rfl (fun _ _ h => by cases h)
          (fun _ _ _ hsp' => by simp [Check.spine] at hsp')
    | forallE =>
      have hv := exprSyntax.split_valid _ _ _ hsp.symm
      simp only [exprSyntax, exprValidShape, List.map_map, Function.comp_def] at hv
      rcases fs with _ | ⟨⟨k₁, A⟩, _ | ⟨⟨k₂, B⟩, _ | _⟩⟩ <;> simp at hv
      obtain ⟨rfl, rfl⟩ := hv
      have hp_eq : Places.denoteAt (leanBacking V ext) s d p =
          .forallE (Places.denoteAt (leanBacking V ext) s d A)
            (Places.denoteAt (leanBacking V ext) s (d + 1) B) :=
        exprSyntax.split_injective hsp.symm
      rw [hp_eq]
      apply leanFastStep_stuck_extra s.cfg rfl (fun _ _ h => by cases h)
        (fun _ _ _ hsp' => by simp [Check.spine] at hsp')
    | letE =>
      have hext : ext = false := ext_false_of_letE_other hrole
      have hv := exprSyntax.split_valid _ _ _ hsp.symm
      simp only [exprSyntax, exprValidShape, List.map_map, Function.comp_def] at hv
      rcases fs with _ | ⟨⟨k₁, A⟩, _ | ⟨⟨k₂, v⟩, _ | ⟨⟨k₃, b⟩, _ | _⟩⟩⟩ <;> simp at hv
      obtain ⟨rfl, rfl, rfl⟩ := hv
      have hp_eq : Places.denoteAt (leanBacking V ext) s d p =
          .letE (Places.denoteAt (leanBacking V ext) s d A)
            (Places.denoteAt (leanBacking V ext) s d v)
            (Places.denoteAt (leanBacking V ext) s (d + 1) b) :=
        exprSyntax.split_injective hsp.symm
      rw [hp_eq]
      apply leanFastStep_stuck_extra s.cfg (by simp [leanFastStep, hext])
        (fun _ _ h => by cases h)
        (fun _ _ _ hsp' => by simp [Check.spine] at hsp')
    | app => simp [leanHeadRoleOf] at hrole
    | lam => simp [leanHeadRoleOf] at hrole

/-- Exact weak-head adequacy for `leanHeadService` over any `Backing`. -/
theorem leanHeadWhnf_iff (s : LeanStore V ext) (d : Nat)
    {p : Place Node ExprHead} {y : Expr} (hp : p.Valid exprSyntax d) :
    (∃ n w, runWhnf (leanHeadService V ext) s d n p = some w ∧
      Places.denoteAt (leanBacking V ext) s d w = y) ↔
    SourceReduces (leanHeadService V ext) s d
      (Places.denoteAt (leanBacking V ext) s d p) y ∧
    leanFastStep s.cfg y = none :=
  whnfPlace_iff (leanHeadService V ext) s d hp

end GenericService

/-! ## 4. Concrete `exprBacking` and `flatTableBacking` service instances -/

/-- In-memory `HeadService` instance over `exprBacking` (`Node = Expr`). -/
abbrev leanExprHeadService (ext : Bool) :
    HeadService (leanBacking exprBacking ext) (leanHeadRoleOf ext) :=
  leanHeadService exprBacking ext

/-- Zero-materialization `HeadService` instance over `flatTableBacking`
(`Node = Nat` on `FlatExprTable`). -/
abbrev leanFlatHeadService (ext : Bool) :
    HeadService (leanBacking flatTableBacking ext) (leanHeadRoleOf ext) :=
  leanHeadService flatTableBacking ext

/-- Exact weak-head adequacy for `leanExprHeadService`. -/
theorem leanExprWhnf_iff {ext : Bool} (s : LeanStore exprBacking ext) (d : Nat)
    {p : Place Expr ExprHead} {y : Expr} (hp : p.Valid exprSyntax d) :
    (∃ n w, runWhnf (leanExprHeadService ext) s d n p = some w ∧
      Places.denoteAt (leanBacking exprBacking ext) s d w = y) ↔
    SourceReduces (leanExprHeadService ext) s d
      (Places.denoteAt (leanBacking exprBacking ext) s d p) y ∧
    leanFastStep s.cfg y = none :=
  leanHeadWhnf_iff exprBacking ext s d hp

/-- Exact weak-head adequacy for `leanFlatHeadService` on `FlatExprTable`. -/
theorem leanFlatWhnf_iff {ext : Bool} (s : LeanStore flatTableBacking ext) (d : Nat)
    {p : Place Nat ExprHead} {y : Expr} (hp : p.Valid exprSyntax d) :
    (∃ n w, runWhnf (leanFlatHeadService ext) s d n p = some w ∧
      Places.denoteAt (leanBacking flatTableBacking ext) s d w = y) ↔
    SourceReduces (leanFlatHeadService ext) s d
      (Places.denoteAt (leanBacking flatTableBacking ext) s d p) y ∧
    leanFastStep s.cfg y = none :=
  leanHeadWhnf_iff flatTableBacking ext s d hp

/-! ## 5. Explicit revision guard and revision invariance -/

/-- Explicit revision-stability guard `RevisionPreserves cfg₁ cfg₂`:
`cfg₂` is a conservative revision of `cfg₁` preserving every constant record
already declared in `cfg₁.E` (`cfg₁.E.LE cfg₂.E`), the projection guard policy,
universe scope, safety level, delta mode, local context, admitted `NatOp` list,
and admitted `RecFastRule` list.

Adding new fresh declarations to `cfg₂.E` satisfies `RevisionPreserves`;
mutating any existing definition, structure record, or parameter violates it. -/
structure RevisionPreserves {ext : Bool} (cfg₁ cfg₂ : LeanFastCfg ext) : Prop where
  same_U : cfg₁.U = cfg₂.U
  same_safety : cfg₁.safety = cfg₂.safety
  same_pg : cfg₁.pg = cfg₂.pg
  same_useDelta : cfg₁.useDelta = cfg₂.useDelta
  same_Γ : cfg₁.Γ = cfg₂.Γ
  same_arithL : cfg₁.arithL = cfg₂.arithL
  same_recRules : cfg₁.recRules = cfg₂.recRules
  env_le : cfg₁.E.LE cfg₂.E
  structRec_eq : ∀ tn, (cfg₁.E.lookup tn).isSome = true →
    Check.structRec? cfg₂.E tn = Check.structRec? cfg₁.E tn

/-- Construct `RevisionPreserves` directly from `Env.LE` whenever every
single-constructor inductive type already in `cfg₁.E` has its constructor
already declared in `cfg₁.E` (true of every admitted inductive block). -/
theorem RevisionPreserves.of_envLE {ext : Bool} {cfg₁ cfg₂ : LeanFastCfg ext}
    (hU : cfg₁.U = cfg₂.U) (hs : cfg₁.safety = cfg₂.safety) (hpg : cfg₁.pg = cfg₂.pg)
    (hδ : cfg₁.useDelta = cfg₂.useDelta) (hΓ : cfg₁.Γ = cfg₂.Γ)
    (ha : cfg₁.arithL = cfg₂.arithL) (hr : cfg₁.recRules = cfg₂.recRules)
    (hle : cfg₁.E.LE cfg₂.E)
    (hctors : ∀ tn tn' indU indTy nP nI nN allNms ctorNm isRec isRefl uInd,
      cfg₁.E.lookup tn =
        some (.inductInfo tn' indU indTy nP nI nN allNms [ctorNm] isRec isRefl uInd) →
      (cfg₁.E.lookup ctorNm).isSome = true) :
    RevisionPreserves cfg₁ cfg₂ where
  same_U := hU
  same_safety := hs
  same_pg := hpg
  same_useDelta := hδ
  same_Γ := hΓ
  same_arithL := ha
  same_recRules := hr
  env_le := hle
  structRec_eq := by
    intro tn htn
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp htn
    unfold Check.structRec?
    rw [hle.lookup hci, hci]
    cases ci with
    | inductInfo tn' indU indTy nP nI nN allNms ctors isRec isRefl uInd =>
      cases ctors with
      | nil => rfl
      | cons ctorNm rest =>
        cases rest with
        | cons _ _ => rfl
        | nil =>
          dsimp only
          obtain ⟨cci, hcci⟩ := Option.isSome_iff_exists.mp (hctors _ _ _ _ _ _ _ _ _ _ _ _ hci)
          rw [hle.lookup hcci, hcci]
    | _ => rfl

theorem RevisionPreserves.refl {ext : Bool} (cfg : LeanFastCfg ext) :
    RevisionPreserves cfg cfg :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Env.LE.refl _, fun _ _ => rfl⟩

theorem RevisionPreserves.trans {ext : Bool} {cfg₁ cfg₂ cfg₃ : LeanFastCfg ext}
    (h₁ : RevisionPreserves cfg₁ cfg₂) (h₂ : RevisionPreserves cfg₂ cfg₃) :
    RevisionPreserves cfg₁ cfg₃ where
  same_U := h₁.same_U.trans h₂.same_U
  same_safety := h₁.same_safety.trans h₂.same_safety
  same_pg := h₁.same_pg.trans h₂.same_pg
  same_useDelta := h₁.same_useDelta.trans h₂.same_useDelta
  same_Γ := h₁.same_Γ.trans h₂.same_Γ
  same_arithL := h₁.same_arithL.trans h₂.same_arithL
  same_recRules := h₁.same_recRules.trans h₂.same_recRules
  env_le := h₁.env_le.trans h₂.env_le
  structRec_eq := by
    intro tn htn
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp htn
    have htn₂ : (cfg₂.E.lookup tn).isSome = true := by rw [h₁.env_le.lookup hci]; rfl
    exact (h₂.structRec_eq tn htn₂).trans (h₁.structRec_eq tn htn)

/-- Every constant name and projection structure name occurring in `e` is
already declared in environment `E`. -/
def AllNamesDeclared (E : Env) : Expr → Prop
  | .bvar _ | .sort _ | .lit _ => True
  | .const c _ => (E.lookup c).isSome = true
  | .app f a => AllNamesDeclared E f ∧ AllNamesDeclared E a
  | .lam A b | .forallE A b => AllNamesDeclared E A ∧ AllNamesDeclared E b
  | .letE A v b => AllNamesDeclared E A ∧ AllNamesDeclared E v ∧ AllNamesDeclared E b
  | .proj tn _ s => (E.lookup tn).isSome = true ∧ AllNamesDeclared E s

theorem RevisionPreserves.lookup_eq {ext : Bool} {cfg₁ cfg₂ : LeanFastCfg ext}
    (hrev : RevisionPreserves cfg₁ cfg₂) {c : Name} (hc : (cfg₁.E.lookup c).isSome = true) :
    cfg₂.E.lookup c = cfg₁.E.lookup c := by
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hc
  rw [hci, hrev.env_le.lookup hci]

theorem RevisionPreserves.isArithHead_eq {ext : Bool} {cfg₁ cfg₂ : LeanFastCfg ext}
    (hrev : RevisionPreserves cfg₁ cfg₂) (c : Name) (ls : List VLevel) :
    isArithHead cfg₂ c ls = isArithHead cfg₁ c ls := by
  simp [isArithHead, hrev.same_arithL]

theorem RevisionPreserves.isDemandConst_eq {ext : Bool} {cfg₁ cfg₂ : LeanFastCfg ext}
    (hrev : RevisionPreserves cfg₁ cfg₂) (c : Name) (ls : List VLevel) :
    isDemandConst cfg₂ c ls = isDemandConst cfg₁ c ls := by
  simp [isDemandConst, hrev.isArithHead_eq, hrev.same_recRules]

theorem RevisionPreserves.deltaJ_eq {ext : Bool} {cfg₁ cfg₂ : LeanFastCfg ext}
    (hrev : RevisionPreserves cfg₁ cfg₂) {c : Name} (hc : (cfg₁.E.lookup c).isSome = true)
    (ls : List VLevel) :
    Check.deltaJ cfg₂.E cfg₂.U cfg₂.safety c ls = Check.deltaJ cfg₁.E cfg₁.U cfg₁.safety c ls := by
  unfold Check.deltaJ
  rw [hrev.lookup_eq hc, ← hrev.same_U, ← hrev.same_safety]

theorem RevisionPreserves.projBetaFast_eq {ext : Bool} {cfg₁ cfg₂ : LeanFastCfg ext}
    (hrev : RevisionPreserves cfg₁ cfg₂) (r : Check.StructRec) (i : Nat) (s : Expr) :
    projBetaFast cfg₂ r i s = projBetaFast cfg₁ r i s := by
  unfold projBetaFast
  rw [← hrev.same_U, ← hrev.same_pg]

theorem RevisionPreserves.arithFast_eq {ext : Bool} {cfg₁ cfg₂ : LeanFastCfg ext}
    (hrev : RevisionPreserves cfg₁ cfg₂) (c : Name) (x y : Expr) :
    arithFast cfg₂ c x y = arithFast cfg₁ c x y := by
  unfold arithFast
  rw [← hrev.same_arithL]

theorem RevisionPreserves.recFast_eq {ext : Bool} {cfg₁ cfg₂ : LeanFastCfg ext}
    (hrev : RevisionPreserves cfg₁ cfg₂) (c : Name) (ls : List VLevel)
    (preArgs : List Expr) (major : Expr) :
    recFast cfg₂ c ls preArgs major = recFast cfg₁ c ls preArgs major := by
  unfold recFast
  rw [← hrev.same_recRules]

/-- **Single-step revision invariance (`leanFastStep_of_revision`):**
under a conservative revision `RevisionPreserves cfg₁ cfg₂`, every expression
whose names are declared in `cfg₁.E` takes the exact same fast-path reduction
step (or stays identically neutral) under `cfg₂`. -/
theorem leanFastStep_of_revision {ext : Bool} {cfg₁ cfg₂ : LeanFastCfg ext}
    (hrev : RevisionPreserves cfg₁ cfg₂) :
    ∀ {e : Expr}, AllNamesDeclared cfg₁.E e →
      leanFastStep cfg₂ e = leanFastStep cfg₁ e := by
  intro e
  induction hn : sizeOf e using Nat.strongRecOn generalizing e with
  | ind sz ih =>
    intro hdec
    cases e with
    | bvar i => simp [leanFastStep, hrev.same_Γ]
    | sort _ | lam _ _ | forallE _ _ | lit _ => rfl
    | letE _ _ _ => rfl
    | const c ls =>
      simp only [leanFastStep, ← hrev.same_useDelta, hrev.isDemandConst_eq, hrev.deltaJ_eq hdec]
    | proj tn i s =>
      obtain ⟨htn, hs⟩ := hdec
      have hlt : sizeOf s < sz := by simp only [Expr.proj.sizeOf_spec] at hn; omega
      simp only [leanFastStep, hrev.structRec_eq tn htn, ih _ hlt rfl hs, hrev.projBetaFast_eq]
    | app f a =>
      obtain ⟨hf, ha⟩ := hdec
      have hlt_f : sizeOf f < sz := by simp only [Expr.app.sizeOf_spec] at hn; omega
      have hlt_a : sizeOf a < sz := by simp only [Expr.app.sizeOf_spec] at hn; omega
      have ihf := ih _ hlt_f rfl hf
      have iha := ih _ hlt_a rfl ha
      cases f with
      | lam _ _ => rfl
      | app g x =>
        have hlt_x : sizeOf x < sz := by
          simp only [Expr.app.sizeOf_spec] at hn; omega
        cases g with
        | const c ls =>
          cases ls with
          | nil =>
            rw [leanFastStep_app_ne_lam cfg₂ (fun _ _ h => by cases h),
                leanFastStep_app_ne_lam cfg₁ (fun _ _ h => by cases h)]
            dsimp only
            rw [hrev.isArithHead_eq, ← hrev.same_recRules]
            by_cases har : isArithHead cfg₁ c [] = true
            · rw [ite_eq_left har, ite_eq_left har, ih _ hlt_x rfl hf.2, iha, hrev.arithFast_eq]
            · rw [ite_eq_right har, ite_eq_right har, ihf]
              cases leanFastStep cfg₁ (.app (.const c []) x) with
              | some _ => rfl
              | none =>
                dsimp only
                cases recPreArity? cfg₁.recRules c [] with
                | none => rfl
                | some pre =>
                  dsimp only
                  split
                  · rw [iha, hrev.recFast_eq]
                  · rfl
          | cons l ls' =>
            rw [leanFastStep_app_of_ne_const1 cfg₂ (fun _ _ h => by cases h) (fun _ _ h => by cases h),
                leanFastStep_app_of_ne_const1 cfg₁ (fun _ _ h => by cases h) (fun _ _ h => by cases h),
                ihf]
            cases leanFastStep cfg₁ (.app (.const c (l :: ls')) x) with
            | some _ => rfl
            | none =>
              dsimp only
              cases Check.spine (.app (.app (.const c (l :: ls')) x) a) [] with
              | mk hd args =>
                cases hd with
                | const c' ls'' =>
                  dsimp only
                  rw [hrev.isArithHead_eq, ← hrev.same_recRules]
                  split
                  · rfl
                  · cases recPreArity? cfg₁.recRules c' ls'' with
                    | none => rfl
                    | some pre =>
                      split
                      · rw [iha, hrev.recFast_eq]
                      · rfl
                | _ => rfl
        | _ =>
          rw [leanFastStep_app_of_ne_const1 cfg₂ (fun _ _ h => by cases h) (fun _ _ h => by cases h),
              leanFastStep_app_of_ne_const1 cfg₁ (fun _ _ h => by cases h) (fun _ _ h => by cases h),
              ihf]
          cases leanFastStep cfg₁ (.app _ x) with
          | some _ => rfl
          | none =>
            dsimp only
            cases Check.spine (.app (.app _ x) a) [] with
            | mk hd args =>
              cases hd with
              | const c' ls'' =>
                dsimp only
                rw [hrev.isArithHead_eq, ← hrev.same_recRules]
                split
                · rfl
                · cases recPreArity? cfg₁.recRules c' ls'' with
                  | none => rfl
                  | some pre =>
                    split
                    · rw [iha, hrev.recFast_eq]
                    · rfl
              | _ => rfl
      | _ =>
        rw [leanFastStep_app_of_ne_const1 cfg₂ (fun _ _ h => by cases h) (fun _ _ h => by cases h),
            leanFastStep_app_of_ne_const1 cfg₁ (fun _ _ h => by cases h) (fun _ _ h => by cases h),
            ihf]
        cases leanFastStep cfg₁ _ with
        | some _ => rfl
        | none =>
          dsimp only
          cases Check.spine (.app _ a) [] with
          | mk hd args =>
            cases hd with
            | const c' ls'' =>
              dsimp only
              rw [hrev.isArithHead_eq, ← hrev.same_recRules]
              split
              · rfl
              · cases recPreArity? cfg₁.recRules c' ls'' with
                | none => rfl
                | some pre =>
                  split
                  · rw [iha, hrev.recFast_eq]
                  · rfl
            | _ => rfl

/-- Whether an operator head's referenced constant or structure name is declared in `E`. -/
def headNameDeclared (E : Env) : ExprHead → Prop
  | .const c _ => (E.lookup c).isSome = true
  | .proj tn _ => (E.lookup tn).isSome = true
  | _ => True

/-- Node-domain confinement for a `Place`: every closure handle sits inside `D`. -/
def PlaceInDomain {Node : Type} (D : Node → Prop) : Place Node ExprHead → Prop
  | .rigid _ => True
  | .app _ args => ∀ a ∈ args, PlaceInDomain D a
  | .clos nd env _ => D nd ∧ ∀ q ∈ env, PlaceInDomain D q

/-- Every synthetic `.app` operator head in a `Place` has its constant or
structure name declared in `E`. -/
def PlaceAppNamesIn {Node : Type} (E : Env) : Place Node ExprHead → Prop
  | .rigid _ => True
  | .app h args => headNameDeclared E h ∧ ∀ a ∈ args, PlaceAppNamesIn E a
  | .clos _ env _ => ∀ q ∈ env, PlaceAppNamesIn E q

/-- Every operator head returned by `inspect` has its constant or structure
name declared in `E`, and all child handles stay in `D`. -/
def NodeFormInDomain {Node : Type} (E : Env) (D : Node → Prop) :
    NodeForm ExprHead Node → Prop
  | .bvar _ => True
  | .op h fields => headNameDeclared E h ∧ ∀ kc ∈ fields, D kc.2

/-- Store-level conservative revision guard between `s₁` and `s₂` over a node
domain `D` (for `FlatExprTable`, `D nd := nd < s₁.store.entries.size` is
automatically closed under `FlatExprTable.inspect` by `FlatExprTable.wf`!). -/
structure StoreRevisionPreserves {B Node : Type} (V : Backing exprSyntax B Node)
    {ext : Bool} (D : Node → Prop) (s₁ s₂ : LeanStore V ext) : Prop where
  cfg_rev : RevisionPreserves s₁.cfg s₂.cfg
  inspect_eq : ∀ nd, D nd → V.inspect s₂.store nd = V.inspect s₁.store nd
  domain_closed : ∀ nd, D nd → NodeFormInDomain s₁.cfg.E D (V.inspect s₁.store nd)
  localVal_eq : ∀ i, s₂.localValNode i = s₁.localValNode i ∧
    ∀ nd, s₁.localValNode i = some nd → D nd
  delta_eq : ∀ c ls, (s₁.cfg.E.lookup c).isSome = true →
    s₂.deltaNode c ls = s₁.deltaNode c ls ∧
    ∀ nd, s₁.deltaNode c ls = some nd → D nd
  recRhs_eq : ∀ idx, s₂.recRhsNode idx = s₁.recRhsNode idx ∧
    ∀ nd, s₁.recRhsNode idx = some nd → D nd

/-- Prefix extension of a `FlatExprTable`: appending new arena entries preserves
all existing handles `i < tbl₁.entries.size`. -/
structure FlatTableExtends (tbl₁ tbl₂ : FlatExprTable) : Prop where
  size_le : tbl₁.entries.size ≤ tbl₂.entries.size
  entry_eq : ∀ (i : Nat) (h : i < tbl₁.entries.size),
    tbl₂.entries[i]'(Nat.lt_of_lt_of_le h size_le) = tbl₁.entries[i]

theorem FlatTableExtends.inspect_eq {tbl₁ tbl₂ : FlatExprTable}
    (hext : FlatTableExtends tbl₁ tbl₂) {i : Nat} (hi : i < tbl₁.entries.size) :
    tbl₂.inspect i = tbl₁.inspect i := by
  unfold FlatExprTable.inspect
  rw [dite_eq_left (Nat.lt_of_lt_of_le hi hext.size_le), dite_eq_left hi, hext.entry_eq i hi]

private theorem flatExprTable_denote_bvar (tbl : FlatExprTable) {n k : Nat}
    (hn : n < tbl.entries.size) (hE : tbl.entries[n] = .bvar k) :
    tbl.denote n = .bvar k := by
  rw [FlatExprTable.denote, dite_eq_left hn]
  split
  · rename_i k' h'; rw [hE] at h'; cases h'; rfl
  · rename_i _ _ h'; rw [hE] at h'; cases h'

theorem FlatTableExtends.denote_eq {tbl₁ tbl₂ : FlatExprTable}
    (hext : FlatTableExtends tbl₁ tbl₂) :
    ∀ {i : Nat}, i < tbl₁.entries.size → tbl₂.denote i = tbl₁.denote i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    have h2 : n < tbl₂.entries.size := Nat.lt_of_lt_of_le hn hext.size_le
    cases hE₁ : tbl₁.entries[n] with
    | bvar k =>
      have hE₂ : tbl₂.entries[n] = .bvar k := (hext.entry_eq n hn).trans hE₁
      rw [flatExprTable_denote_bvar tbl₂ h2 hE₂, flatExprTable_denote_bvar tbl₁ hn hE₁]
    | op head fs =>
      have hE₂ : tbl₂.entries[n] = .op head fs := (hext.entry_eq n hn).trans hE₁
      rw [tbl₂.denote_op h2 hE₂, tbl₁.denote_op hn hE₁]
      congr 1
      apply List.map_congr_left
      intro p hp
      have hlt : p.2 < n := (tbl₁.wf n hn head fs hE₁).2 p hp
      exact Prod.ext rfl (ih p.2 hlt (Nat.lt_trans hlt hn))

section RevisionMachine

variable {B Node : Type} {V : Backing exprSyntax B Node} {ext : Bool}
  {D : Node → Prop} {s₁ s₂ : LeanStore V ext}

private theorem freshRigids_inDomain {d k : Nat} :
    ∀ q ∈ freshRigids (Node := Node) (H := ExprHead) d k, PlaceInDomain D q := by
  induction k with
  | zero => intro _ h; cases h
  | succ k ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · simp [PlaceInDomain]
    · exact ih q hq

private theorem freshRigids_appNamesIn {E : Env} {d k : Nat} :
    ∀ q ∈ freshRigids (Node := Node) (H := ExprHead) d k, PlaceAppNamesIn E q := by
  induction k with
  | zero => intro _ h; cases h
  | succ k ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · simp [PlaceAppNamesIn]
    · exact ih q hq

private theorem placeInDomain_enterBinders {d k orig : Nat} {c : Node}
    {env : List (Place Node ExprHead)} (hc : D c) (henv : ∀ q ∈ env, PlaceInDomain D q) :
    PlaceInDomain D (Place.enterBinders d k c env orig) := by
  rw [Place.enterBinders, PlaceInDomain]
  refine ⟨hc, fun q hq => ?_⟩
  rcases List.mem_append.mp hq with hf | he
  · exact freshRigids_inDomain q hf
  · exact henv q he

private theorem placeAppNamesIn_enterBinders {E : Env} {d k orig : Nat} {c : Node}
    {env : List (Place Node ExprHead)} (henv : ∀ q ∈ env, PlaceAppNamesIn E q) :
    PlaceAppNamesIn E (Place.enterBinders d k c env orig) := by
  rw [Place.enterBinders, PlaceAppNamesIn]
  intro q hq
  rcases List.mem_append.mp hq with hf | he
  · exact freshRigids_appNamesIn q hf
  · exact henv q he

private theorem openLayer_of_revision (hrev : StoreRevisionPreserves V D s₁ s₂) (d : Nat)
    {p : Place Node ExprHead} (hD : PlaceInDomain D p) (hN : PlaceAppNamesIn s₁.cfg.E p) :
    openLayer (leanBacking V ext) s₂ d p = openLayer (leanBacking V ext) s₁ d p ∧
    (match openLayer (leanBacking V ext) s₁ d p with
     | .bvar _ => True
     | .op h fs =>
       headNameDeclared s₁.cfg.E h ∧
       ∀ kc ∈ fs, PlaceInDomain D kc.2 ∧ PlaceAppNamesIn s₁.cfg.E kc.2) := by
  induction hn : sizeOf p using Nat.strongRecOn generalizing p with
  | ind n ih =>
    cases p with
    | rigid lvl =>
      rw [openLayer, openLayer]; exact ⟨rfl, trivial⟩
    | app h args =>
      simp only [PlaceInDomain, PlaceAppNamesIn] at hD hN
      rw [openLayer, openLayer]
      refine ⟨rfl, hN.1, fun kc hkc => ?_⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hkc
      exact ⟨hD a ha, hN.2 a ha⟩
    | clos nd env orig =>
      simp only [PlaceInDomain, PlaceAppNamesIn] at hD hN
      rw [openLayer, openLayer]
      have hinsp : (leanBacking V ext).inspect s₂ nd = (leanBacking V ext).inspect s₁ nd :=
        hrev.inspect_eq nd hD.1
      have hdom := hrev.domain_closed nd hD.1
      rw [hinsp]
      cases hV : (leanBacking V ext).inspect s₁ nd with
      | bvar i =>
        dsimp only
        by_cases hi : i < env.length
        · rw [dite_eq_left hi, dite_eq_left hi]
          have hmem := List.getElem_mem hi
          have hlt : sizeOf env[i] < n := by
            have := List.sizeOf_lt_of_mem hmem
            simp only [Place.clos.sizeOf_spec] at hn
            omega
          exact ih _ hlt (hD.2 _ hmem) (hN _ hmem) rfl
        · rw [dite_eq_right hi, dite_eq_right hi]
          exact ⟨rfl, trivial⟩
      | op h fields =>
        rw [show V.inspect s₁.store nd = .op h fields from hV] at hdom
        simp only [NodeFormInDomain] at hdom
        dsimp only
        refine ⟨rfl, hdom.1, fun kc hkc => ?_⟩
        obtain ⟨fc, hfc, rfl⟩ := List.mem_map.mp hkc
        exact ⟨placeInDomain_enterBinders (hdom.2 fc hfc) hD.2,
          placeAppNamesIn_enterBinders hN⟩

private theorem eqPlaceAt_of_revision (hrev : StoreRevisionPreserves V D s₁ s₂)
    {d₁ d₂ : Nat} {p₁ p₂ : Place Node ExprHead}
    (hD₁ : PlaceInDomain D p₁) (hN₁ : PlaceAppNamesIn s₁.cfg.E p₁)
    (hD₂ : PlaceInDomain D p₂) (hN₂ : PlaceAppNamesIn s₁.cfg.E p₂) :
    eqPlaceAt (leanBacking V ext) s₂ d₁ p₁ d₂ p₂ =
      eqPlaceAt (leanBacking V ext) s₁ d₁ p₁ d₂ p₂ := by
  induction hht : placeHeight (leanBacking V ext) s₁ p₁ using Nat.strongRecOn
      generalizing d₁ p₁ d₂ p₂ with
  | ind ht ih =>
    apply Bool.eq_iff_iff.mpr
    obtain ⟨ho₁, hok₁⟩ := openLayer_of_revision hrev d₁ hD₁ hN₁
    obtain ⟨ho₂, hok₂⟩ := openLayer_of_revision hrev d₂ hD₂ hN₂
    rw [eqPlaceAt, eqPlaceAt]
    split
    · rename_i i₁ i₂ hl₁₂ hl₂₂
      have hl₁ : openLayer (leanBacking V ext) s₁ d₁ p₁ = .bvar i₁ := ho₁.symm.trans hl₁₂
      have hl₂ : openLayer (leanBacking V ext) s₁ d₂ p₂ = .bvar i₂ := ho₂.symm.trans hl₂₂
      split
      · rename_i j₁ j₂ hl₁' hl₂'
        rw [hl₁] at hl₁'; rw [hl₂] at hl₂'
        cases hl₁'; cases hl₂'; exact Iff.rfl
      · rename_i _ _ _ _ hl₁' _; rw [hl₁] at hl₁'; cases hl₁'
      · rename_i hne₁ _; exact (hne₁ i₁ i₂ hl₁ hl₂).elim
    · rename_i head₁ fs₁ head₂ fs₂ hl₁₂ hl₂₂
      have hl₁ : openLayer (leanBacking V ext) s₁ d₁ p₁ = .op head₁ fs₁ := ho₁.symm.trans hl₁₂
      have hl₂ : openLayer (leanBacking V ext) s₁ d₂ p₂ = .op head₂ fs₂ := ho₂.symm.trans hl₂₂
      split
      · rename_i _ _ hl₁' _; rw [hl₁] at hl₁'; cases hl₁'
      · rename_i head₁' fs₁' head₂' fs₂' hl₁' hl₂'
        rw [hl₁] at hl₁'; rw [hl₂] at hl₂'
        cases hl₁'; cases hl₂'
        rw [hl₁] at hok₁; rw [hl₂] at hok₂
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine and_congr_right fun _ => ?_
        rw [eqFieldListP_iff (R := fun k c₁ c₂ =>
              eqPlaceAt (leanBacking V ext) s₂ (d₁ + k) c₁ (d₂ + k) c₂ = true)
              (fun _ _ _ => Iff.rfl),
            eqFieldListP_iff (R := fun k c₁ c₂ =>
              eqPlaceAt (leanBacking V ext) s₁ (d₁ + k) c₁ (d₂ + k) c₂ = true)
              (fun _ _ _ => Iff.rfl)]
        have hlt_fs₁ : ∀ kc ∈ fs₁, placeHeight (leanBacking V ext) s₁ kc.2 < ht := by
          intro kc hkc
          have := openLayer_height_lt (leanBacking V ext) s₁ d₁ p₁ kc (by rw [hl₁]; exact hkc)
          omega
        have hcongr : ∀ (xs ys : List (Nat × Place Node ExprHead)),
            (∀ kc ∈ xs, placeHeight (leanBacking V ext) s₁ kc.2 < ht ∧
              PlaceInDomain D kc.2 ∧ PlaceAppNamesIn s₁.cfg.E kc.2) →
            (∀ kc ∈ ys, PlaceInDomain D kc.2 ∧ PlaceAppNamesIn s₁.cfg.E kc.2) →
            (List.Forall₂ (fun x y => x.1 = y.1 ∧
                eqPlaceAt (leanBacking V ext) s₂ (d₁ + x.1) x.2 (d₂ + x.1) y.2 = true) xs ys ↔
             List.Forall₂ (fun x y => x.1 = y.1 ∧
                eqPlaceAt (leanBacking V ext) s₁ (d₁ + x.1) x.2 (d₂ + x.1) y.2 = true) xs ys) := by
          intro xs
          induction xs with
          | nil => intro ys _ _; cases ys <;> simp
          | cons x xs' ihx =>
            intro ys hxs hys
            cases ys with
            | nil => simp
            | cons y ys' =>
              have hx := hxs x List.mem_cons_self
              have hy := hys y List.mem_cons_self
              simp only [List.forall₂_cons]
              refine and_congr (and_congr_right fun _ => ?_) (ihx ys'
                (fun kc hkc => hxs kc (List.mem_cons_of_mem _ hkc))
                (fun kc hkc => hys kc (List.mem_cons_of_mem _ hkc)))
              rw [ih _ hx.1 hx.2.1 hx.2.2 hy.1 hy.2 rfl]
        exact hcongr fs₁ fs₂ (fun kc hkc => ⟨hlt_fs₁ kc hkc, hok₁.2 kc hkc⟩) hok₂.2
      · rename_i _ hne₂; exact (hne₂ head₁ fs₁ head₂ fs₂ hl₁ hl₂).elim
    · rename_i hne₁ hne₂
      split
      · rename_i i₁ i₂ hl₁ hl₂
        exact (hne₁ i₁ i₂ (ho₁.trans hl₁) (ho₂.trans hl₂)).elim
      · rename_i head₁ fs₁ head₂ fs₂ hl₁ hl₂
        exact (hne₂ head₁ fs₁ head₂ fs₂ (ho₁.trans hl₁) (ho₂.trans hl₂)).elim
      · exact Iff.rfl

private theorem placeListEqAt_of_revision (hrev : StoreRevisionPreserves V D s₁ s₂) (d : Nat)
    {ps qs : List (Place Node ExprHead)}
    (hps : ∀ p ∈ ps, PlaceInDomain D p ∧ PlaceAppNamesIn s₁.cfg.E p)
    (hqs : ∀ q ∈ qs, PlaceInDomain D q ∧ PlaceAppNamesIn s₁.cfg.E q) :
    placeListEqAt V ext s₂ d ps qs = placeListEqAt V ext s₁ d ps qs := by
  induction ps generalizing qs with
  | nil => cases qs <;> rfl
  | cons p ps ih =>
    cases qs with
    | nil => rfl
    | cons q qs =>
      have hp := hps p List.mem_cons_self
      have hq := hqs q List.mem_cons_self
      simp only [placeListEqAt]
      rw [eqPlaceAt_of_revision hrev hp.1 hp.2 hq.1 hq.2,
        ih (fun x hx => hps x (List.mem_cons_of_mem _ hx))
           (fun y hy => hqs y (List.mem_cons_of_mem _ hy))]

private theorem peelExactArgsPlace_of_revision (hrev : StoreRevisionPreserves V D s₁ s₂) (d : Nat) :
    ∀ (k : Nat) {p : Place Node ExprHead} {acc : List (Place Node ExprHead)},
      PlaceInDomain D p → PlaceAppNamesIn s₁.cfg.E p →
      (∀ q ∈ acc, PlaceInDomain D q ∧ PlaceAppNamesIn s₁.cfg.E q) →
      peelExactArgsPlace V ext s₂ d k p acc = peelExactArgsPlace V ext s₁ d k p acc ∧
      ∀ hd args, peelExactArgsPlace V ext s₁ d k p acc = some (hd, args) →
        PlaceInDomain D hd ∧ PlaceAppNamesIn s₁.cfg.E hd ∧
        ∀ q ∈ args, PlaceInDomain D q ∧ PlaceAppNamesIn s₁.cfg.E q
  | 0, p, acc, hD, hN, hacc =>
    ⟨rfl, fun hd args h => by cases h; exact ⟨hD, hN, hacc⟩⟩
  | k + 1, p, acc, hD, hN, hacc => by
    unfold peelExactArgsPlace
    obtain ⟨ho, hok⟩ := openLayer_of_revision hrev d hD hN
    rw [ho]
    cases hopen : openLayer (leanBacking V ext) s₁ d p with
    | bvar _ => exact ⟨rfl, fun _ _ h => by cases h⟩
    | op hd fs =>
      rw [hopen] at hok
      cases hd with
      | app =>
        split
        · rename_i f a hfs
          have hfs' : fs = [(0, f), (0, a)] := (NodeForm.op.inj hfs).2
          subst hfs'
          have hf := hok.2 (0, f) List.mem_cons_self
          have ha := hok.2 (0, a) (List.mem_cons_of_mem _ List.mem_cons_self)
          have hacc' : ∀ q ∈ a :: acc, PlaceInDomain D q ∧ PlaceAppNamesIn s₁.cfg.E q := by
            intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ha
            · exact hacc q hq
          exact peelExactArgsPlace_of_revision hrev d k hf.1 hf.2 hacc'
        · exact ⟨rfl, fun _ _ h => by cases h⟩
      | _ => exact ⟨rfl, fun _ _ h => by cases h⟩

/-- Frame domain & declared-names confinement invariant. -/
def FrameInDomain (E : Env) (D : Node → Prop) : Frame Node ExprHead → Prop
  | .arg a => PlaceInDomain D a ∧ PlaceAppNamesIn E a
  | .strictF op done todo =>
    headNameDeclared E op ∧
    (∀ q ∈ done, PlaceInDomain D q ∧ PlaceAppNamesIn E q) ∧
    (∀ q ∈ todo, PlaceInDomain D q ∧ PlaceAppNamesIn E q)

/-- Machine state domain & declared-names confinement invariant. -/
def StateInDomain (E : Env) (D : Node → Prop) (st : WhnfState Node ExprHead) : Prop :=
  (∀ f ∈ st.frames, FrameInDomain E D f) ∧
  match st.ctrl with
  | .ev p => PlaceInDomain D p ∧ PlaceAppNamesIn E p
  | .ret w => PlaceInDomain D w ∧ PlaceAppNamesIn E w

private theorem applySpinePlace_inDomain {E : Env} {f : Place Node ExprHead}
    {args : List (Place Node ExprHead)}
    (hf : PlaceInDomain D f ∧ PlaceAppNamesIn E f)
    (hargs : ∀ a ∈ args, PlaceInDomain D a ∧ PlaceAppNamesIn E a) :
    PlaceInDomain D (applySpinePlace .app f args) ∧
    PlaceAppNamesIn E (applySpinePlace .app f args) := by
  induction args generalizing f with
  | nil => exact hf
  | cons a rest ih =>
    rw [applySpinePlace_cons]
    apply ih
    · simp only [PlaceInDomain, PlaceAppNamesIn, headNameDeclared]
      refine ⟨?_, trivial, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hf.1
        · simp only [List.mem_singleton] at hx; rw [hx]; exact (hargs a List.mem_cons_self).1
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hf.2
        · simp only [List.mem_singleton] at hx; rw [hx]; exact (hargs a List.mem_cons_self).2
    · intro x hx; exact hargs x (List.mem_cons_of_mem _ hx)

private theorem rebuildStrictPlace_inDomain {E : Env} {op : ExprHead}
    {args : List (Place Node ExprHead)}
    (hop : headNameDeclared E op)
    (hargs : ∀ a ∈ args, PlaceInDomain D a ∧ PlaceAppNamesIn E a) :
    PlaceInDomain D (rebuildStrictPlace .app leanIsCurried op args) ∧
    PlaceAppNamesIn E (rebuildStrictPlace .app leanIsCurried op args) := by
  unfold rebuildStrictPlace
  split
  · apply applySpinePlace_inDomain _ hargs
    simp only [PlaceInDomain, PlaceAppNamesIn]
    exact ⟨fun _ h => (List.not_mem_nil h).elim, hop, fun _ h => (List.not_mem_nil h).elim⟩
  · simp only [PlaceInDomain, PlaceAppNamesIn]
    exact ⟨fun a ha => (hargs a ha).1, hop, fun a ha => (hargs a ha).2⟩

private theorem findRecRulePlace_of_revision (hrev : StoreRevisionPreserves V D s₁ s₂) (d : Nat)
    (c : Name) (ls : List VLevel)
    {preArgs : List (Place Node ExprHead)}
    (hpre : ∀ q ∈ preArgs, PlaceInDomain D q ∧ PlaceAppNamesIn s₁.cfg.E q)
    {major : Place Node ExprHead}
    (hmD : PlaceInDomain D major) (hmN : PlaceAppNamesIn s₁.cfg.E major)
    (rules : List RecFastRule) (offset : Nat) :
    findRecRulePlace.go V ext s₂ d c ls preArgs major offset rules =
      findRecRulePlace.go V ext s₁ d c ls preArgs major offset rules ∧
    ∀ idx r ctorArgs,
      findRecRulePlace.go V ext s₁ d c ls preArgs major offset rules = some (idx, r, ctorArgs) →
      ∀ q ∈ ctorArgs, PlaceInDomain D q ∧ PlaceAppNamesIn s₁.cfg.E q := by
  induction rules generalizing offset with
  | nil => exact ⟨rfl, fun _ _ _ h => by cases h⟩
  | cons r rest ih =>
    unfold findRecRulePlace.go
    split
    · obtain ⟨hpeel_eq, hpeel_ok⟩ :=
        peelExactArgsPlace_of_revision hrev d (r.ctorParams + r.ctorFields) hmD hmN
          (fun _ h => (List.not_mem_nil h).elim)
      rw [hpeel_eq]
      cases hpeel : peelExactArgsPlace V ext s₁ d (r.ctorParams + r.ctorFields) major [] with
      | none => exact ih (offset + 1)
      | some res =>
        rcases res with ⟨hd, ctorArgs⟩
        dsimp only
        obtain ⟨hhdD, hhdN, hca⟩ := hpeel_ok hd ctorArgs hpeel
        obtain ⟨ho_eq, _⟩ := openLayer_of_revision hrev d hhdD hhdN
        rw [ho_eq]
        cases openLayer (leanBacking V ext) s₁ d hd with
        | bvar _ => exact ih (offset + 1)
        | op hdOp hdFs =>
          cases hdOp with
          | const ctorNm ctorLs =>
            cases hdFs with
            | cons _ _ => exact ih (offset + 1)
            | nil =>
              have hlist_eq := placeListEqAt_of_revision hrev d
                (ps := ctorArgs.take r.ctorParams) (qs := preArgs.take r.ctorParams)
                (fun q hq => hca q (List.mem_of_mem_take hq))
                (fun q hq => hpre q (List.mem_of_mem_take hq))
              dsimp only
              rw [hlist_eq]
              split
              · exact ⟨rfl, fun _ _ _ h => by cases h; exact hca⟩
              · exact ih (offset + 1)
          | _ => exact ih (offset + 1)
    · exact ih (offset + 1)

private theorem whnfStep_of_revision (hrev : StoreRevisionPreserves V D s₁ s₂) (d : Nat)
    {st : WhnfState Node ExprHead} (hst : StateInDomain s₁.cfg.E D st)
    (hbool : ∀ b : Bool,
      (s₁.cfg.E.lookup (if b then `Bool.true else `Bool.false)).isSome = true ∨
      ∀ op ∈ s₁.cfg.arithL, op ≠ .beq ∧ op ≠ .ble) :
    whnfStep (leanHeadService V ext) s₂ d st = whnfStep (leanHeadService V ext) s₁ d st ∧
    ∀ st', whnfStep (leanHeadService V ext) s₁ d st = some st' →
      StateInDomain s₁.cfg.E D st' := by
  rcases st with ⟨ctrl, frames⟩
  rcases hst with ⟨hframes, hctrl⟩
  cases ctrl with
  | ret w =>
    cases frames with
    | nil => exact ⟨rfl, fun _ h => by cases h⟩
    | cons f rest =>
      have hf := hframes f List.mem_cons_self
      have hrest : ∀ g ∈ rest, FrameInDomain s₁.cfg.E D g :=
        fun g hg => hframes g (List.mem_cons_of_mem _ hg)
      cases f with
      | arg a =>
        simp only [FrameInDomain] at hf
        refine ⟨rfl, fun st' hst' => ?_⟩
        cases hst'
        simp only [StateInDomain, PlaceInDomain, PlaceAppNamesIn, leanHeadService]
        refine ⟨hrest, ?_, trivial, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hctrl.1
          · simp only [List.mem_singleton] at hx; subst hx; exact hf.1
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hctrl.2
          · simp only [List.mem_singleton] at hx; subst hx; exact hf.2
      | strictF op done todo =>
        simp only [FrameInDomain] at hf
        rcases hf with ⟨hop, hdone, htodo⟩
        cases todo with
        | cons next more =>
          refine ⟨rfl, fun st' hst' => ?_⟩
          cases hst'
          refine ⟨?_, htodo next List.mem_cons_self⟩
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · refine ⟨hop, ?_, fun q hq => htodo q (List.mem_cons_of_mem _ hq)⟩
            intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · exact hctrl
            · exact hdone q hq
          · exact hrest g hg
        | nil =>
          have hargs_in : ∀ q ∈ done.reverse ++ [w],
              PlaceInDomain D q ∧ PlaceAppNamesIn s₁.cfg.E q := by
            intro q hq
            rcases List.mem_append.mp hq with hq | hq
            · exact hdone q (List.mem_reverse.mp hq)
            · simp only [List.mem_singleton] at hq; subst hq; exact hctrl
          have hfire : leanFireStrict V ext s₂ d op (done.reverse ++ [w]) =
              leanFireStrict V ext s₁ d op (done.reverse ++ [w]) ∧
              ∀ p', leanFireStrict V ext s₁ d op (done.reverse ++ [w]) = some p' →
                PlaceInDomain D p' ∧ PlaceAppNamesIn s₁.cfg.E p' := by
            cases op with
            | proj tn i =>
              cases hargs : done.reverse ++ [w] with
              | nil => simp [leanFireStrict]
              | cons u tail =>
                cases tail with
                | cons _ _ => simp [leanFireStrict]
                | nil =>
                  have hu := hargs_in u (by rw [hargs]; exact List.mem_cons_self)
                  unfold leanFireStrict
                  dsimp only
                  split
                  · rw [hrev.cfg_rev.structRec_eq tn hop]
                    cases Check.structRec? s₁.cfg.E tn with
                    | none => exact ⟨rfl, fun _ h => by cases h⟩
                    | some r =>
                      dsimp only
                      split
                      · obtain ⟨hpeel_eq, hpeel_ok⟩ :=
                          peelExactArgsPlace_of_revision hrev d (r.nP + r.nF) hu.1 hu.2
                            (fun _ h => (List.not_mem_nil h).elim)
                        rw [hpeel_eq]
                        cases hp : peelExactArgsPlace V ext s₁ d (r.nP + r.nF) u [] with
                        | none => exact ⟨rfl, fun _ h => by cases h⟩
                        | some res =>
                          rcases res with ⟨hd, argPs⟩
                          dsimp only
                          obtain ⟨hhdD, hhdN, hargPs⟩ := hpeel_ok hd argPs hp
                          obtain ⟨ho_eq, _⟩ := openLayer_of_revision hrev d hhdD hhdN
                          rw [ho_eq]
                          cases openLayer (leanBacking V ext) s₁ d hd with
                          | bvar _ => exact ⟨rfl, fun _ h => by cases h⟩
                          | op hOp hFs =>
                            cases hOp with
                            | const c ls =>
                              cases hFs with
                              | cons _ _ => exact ⟨rfl, fun _ h => by cases h⟩
                              | nil =>
                                dsimp only
                                rw [← hrev.cfg_rev.same_U, ← hrev.cfg_rev.same_pg]
                                split
                                · exact ⟨rfl, fun p' hp' => hargPs p' (List.mem_of_getElem? hp')⟩
                                · exact ⟨rfl, fun _ h => by cases h⟩
                            | _ => exact ⟨rfl, fun _ h => by cases h⟩
                      · exact ⟨rfl, fun _ h => by cases h⟩
                  · exact ⟨rfl, fun _ h => by cases h⟩
            | const c ls =>
              unfold leanFireStrict
              dsimp only
              rw [hrev.cfg_rev.isArithHead_eq, ← hrev.cfg_rev.same_arithL]
              by_cases ha : isArithHead s₁.cfg c ls = true
              · rw [ite_eq_left ha, ite_eq_left ha]
                cases hfind : findArithOp s₁.cfg.arithL c with
                | none => exact ⟨rfl, fun _ h => by cases h⟩
                | some op =>
                  cases hargs : done.reverse ++ [w] with
                  | nil => exact ⟨rfl, fun _ h => by cases h⟩
                  | cons u₁ tail₁ =>
                    cases tail₁ with
                    | nil => exact ⟨rfl, fun _ h => by cases h⟩
                    | cons u₂ tail₂ =>
                      cases tail₂ with
                      | cons _ _ => exact ⟨rfl, fun _ h => by cases h⟩
                      | nil =>
                        dsimp only
                        have hu₁ := hargs_in u₁ (by rw [hargs]; exact List.mem_cons_self)
                        have hu₂ := hargs_in u₂
                          (by rw [hargs]; exact List.mem_cons_of_mem _ List.mem_cons_self)
                        obtain ⟨ho₁, _⟩ := openLayer_of_revision hrev d hu₁.1 hu₁.2
                        obtain ⟨ho₂, _⟩ := openLayer_of_revision hrev d hu₂.1 hu₂.2
                        rw [ho₁, ho₂]
                        cases openLayer (leanBacking V ext) s₁ d u₁ with
                        | op hd₁ fs₁ =>
                          cases hd₁ with
                          | lit l₁ =>
                            cases l₁ with
                            | natVal m =>
                              cases fs₁ with
                              | nil =>
                                cases openLayer (leanBacking V ext) s₁ d u₂ with
                                | op hd₂ fs₂ =>
                                  cases hd₂ with
                                  | lit l₂ =>
                                    cases l₂ with
                                    | natVal n =>
                                      cases fs₂ with
                                      | nil =>
                                        refine ⟨rfl, fun p' hp' => ?_⟩
                                        cases hp'
                                        simp only [PlaceInDomain, PlaceAppNamesIn]
                                        refine ⟨fun _ h => (List.not_mem_nil h).elim, ?_,
                                          fun _ h => (List.not_mem_nil h).elim⟩
                                        cases op with
                                        | add | sub | mul | pow | shiftLeft =>
                                          simp [natOpEvalHead, headNameDeclared]
                                        | beq =>
                                          rcases hbool (Nat.beq m n) with hok | hno
                                          · simpa [natOpEvalHead, headNameDeclared] using hok
                                          · exact absurd rfl
                                              (hno .beq (List.mem_of_find?_eq_some hfind)).1
                                        | ble =>
                                          rcases hbool (Nat.ble m n) with hok | hno
                                          · simpa [natOpEvalHead, headNameDeclared] using hok
                                          · exact absurd rfl
                                              (hno .ble (List.mem_of_find?_eq_some hfind)).2
                                      | cons _ _ => exact ⟨rfl, fun _ h => by cases h⟩
                                    | strVal _ => exact ⟨rfl, fun _ h => by cases h⟩
                                  | _ => exact ⟨rfl, fun _ h => by cases h⟩
                                | bvar _ => exact ⟨rfl, fun _ h => by cases h⟩
                              | cons _ _ => exact ⟨rfl, fun _ h => by cases h⟩
                            | strVal _ => exact ⟨rfl, fun _ h => by cases h⟩
                          | _ => exact ⟨rfl, fun _ h => by cases h⟩
                        | bvar _ => exact ⟨rfl, fun _ h => by cases h⟩
              · rw [ite_eq_right ha, ite_eq_right ha]
                simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
                  List.reverse_reverse]
                have hpre_in : ∀ q ∈ done.reverse,
                    PlaceInDomain D q ∧ PlaceAppNamesIn s₁.cfg.E q :=
                  fun q hq => hdone q (List.mem_reverse.mp hq)
                unfold findRecRulePlace
                rw [← hrev.cfg_rev.same_recRules]
                obtain ⟨hfr_eq, hfr_ok⟩ :=
                  findRecRulePlace_of_revision hrev d c ls hpre_in hctrl.1 hctrl.2
                    s₁.cfg.recRules 0
                rw [hfr_eq]
                cases hfr : findRecRulePlace.go V ext s₁ d c ls done.reverse w 0 s₁.cfg.recRules with
                | none => exact ⟨rfl, fun _ h => by cases h⟩
                | some res =>
                  rcases res with ⟨idx, r, ctorArgs⟩
                  dsimp only
                  have hca := hfr_ok idx r ctorArgs hfr
                  obtain ⟨hrhs_eq, hrhs_dom⟩ := hrev.recRhs_eq idx
                  rw [hrhs_eq]
                  cases hrnd : s₁.recRhsNode idx with
                  | none => exact ⟨rfl, fun _ h => by cases h⟩
                  | some rhsNd =>
                    refine ⟨rfl, fun p' hp' => ?_⟩
                    cases hp'
                    simp only [PlaceInDomain, PlaceAppNamesIn]
                    refine ⟨⟨hrhs_dom rhsNd hrnd, ?_⟩, ?_⟩
                    · intro q hq
                      rcases List.mem_append.mp hq with hq | hq
                      · exact (hca q (List.mem_of_mem_drop (List.mem_reverse.mp hq))).1
                      · exact (hdone q hq).1
                    · intro q hq
                      rcases List.mem_append.mp hq with hq | hq
                      · exact (hca q (List.mem_of_mem_drop (List.mem_reverse.mp hq))).2
                      · exact (hdone q hq).2
            | _ => simp [leanFireStrict]
          rw [whnfStep, whnfStep]
          simp only [leanHeadService]
          rw [hfire.1]
          cases hfs : leanFireStrict V ext s₁ d op (done.reverse ++ [w]) with
          | some p' =>
            exact ⟨rfl, fun st' hst' => by cases hst'; exact ⟨hrest, hfire.2 p' hfs⟩⟩
          | none =>
            exact ⟨rfl, fun st' hst' => by
              cases hst'
              exact ⟨hrest, rebuildStrictPlace_inDomain hop hargs_in⟩⟩
  | ev p =>
    have hdem_eq : ∀ (h : ExprHead) (hN : PlaceAppNamesIn s₁.cfg.E p) (hD : PlaceInDomain D p),
        leanDemand V ext s₂ d p frames = leanDemand V ext s₁ d p frames ∧
        ∀ focus frame rest, leanDemand V ext s₁ d p frames = some (focus, frame, rest) →
          (PlaceInDomain D focus ∧ PlaceAppNamesIn s₁.cfg.E focus) ∧
          FrameInDomain s₁.cfg.E D frame ∧
          ∀ g ∈ rest, FrameInDomain s₁.cfg.E D g := by
      intro _ hNp hDp
      obtain ⟨ho_eq, hok⟩ := openLayer_of_revision hrev d hDp hNp
      cases ho : openLayer (leanBacking V ext) s₁ d p with
      | bvar _ =>
        unfold leanDemand; rw [ho_eq, ho]; exact ⟨rfl, fun _ _ _ h => by cases h⟩
      | op hd fs =>
        rw [ho] at hok
        cases hd with
        | proj tn i =>
          rcases fs with _ | ⟨⟨k₁, target⟩, _ | _⟩
          · simp [leanDemand, ho_eq, ho]
          · cases k₁ with
            | succ _ => simp [leanDemand, ho_eq, ho]
            | zero =>
              rw [leanDemand_proj V ext s₂ d (ho_eq.trans ho),
                  leanDemand_proj V ext s₁ d ho]
              split
              · rw [hrev.cfg_rev.structRec_eq tn hok.1]
                cases Check.structRec? s₁.cfg.E tn with
                | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
                | some r =>
                  dsimp only
                  split
                  · refine ⟨rfl, fun focus frame rest h => ?_⟩
                    cases h
                    exact ⟨hok.2 (0, target) List.mem_cons_self,
                      ⟨hok.1, fun _ h => (List.not_mem_nil h).elim,
                        fun _ h => (List.not_mem_nil h).elim⟩, hframes⟩
                  · exact ⟨rfl, fun _ _ _ h => by cases h⟩
              · exact ⟨rfl, fun _ _ _ h => by cases h⟩
          · simp [leanDemand, ho_eq, ho]
        | const c ls =>
          cases fs with
          | cons _ _ => simp [leanDemand, ho_eq, ho]
          | nil =>
            rw [leanDemand_const V ext s₂ d (ho_eq.trans ho),
                leanDemand_const V ext s₁ d ho]
            rw [hrev.cfg_rev.isArithHead_eq, ← hrev.cfg_rev.same_recRules]
            by_cases ha : isArithHead s₁.cfg c ls = true
            · rw [ite_eq_left ha]
              rcases frames with _ | ⟨f₁, _ | ⟨f₂, rest'⟩⟩
              · exact ⟨rfl, fun _ _ _ h => by cases h⟩
              · cases f₁ <;> exact ⟨rfl, fun _ _ _ h => by cases h⟩
              · cases f₁ with
                | strictF _ _ _ => exact ⟨rfl, fun _ _ _ h => by cases h⟩
                | arg a =>
                  cases f₂ with
                  | strictF _ _ _ => exact ⟨rfl, fun _ _ _ h => by cases h⟩
                  | arg b =>
                    refine ⟨rfl, fun focus frame rest h => ?_⟩
                    cases h
                    exact ⟨hframes (.arg a) List.mem_cons_self,
                      ⟨hok.1, fun _ h => (List.not_mem_nil h).elim, fun q hq => by
                        simp only [List.mem_singleton] at hq; rw [hq]
                        exact hframes (.arg b) (List.mem_cons_of_mem _ List.mem_cons_self)⟩,
                      fun g hg => hframes g (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg))⟩
            · rw [ite_eq_right ha]
              cases recPreArity? s₁.cfg.recRules c ls with
              | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
              | some pre =>
                dsimp only
                cases hpop : popArgFrames (pre + 1) frames with
                | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
                | some res =>
                  rcases res with ⟨argPs, rest'⟩
                  dsimp only
                  obtain ⟨_, hfr_eq⟩ := popArgFrames_some hpop
                  cases hrevA : argPs.reverse with
                  | nil => exact ⟨rfl, fun _ _ _ h => by cases h⟩
                  | cons major revPre =>
                    refine ⟨rfl, fun focus frame rest h => ?_⟩
                    cases h
                    have hargs_in : ∀ q ∈ argPs,
                        PlaceInDomain D q ∧ PlaceAppNamesIn s₁.cfg.E q := by
                      intro q hq
                      exact hframes (.arg q)
                        (by rw [hfr_eq]; exact List.mem_append_left _ (List.mem_map_of_mem hq))
                    have harg_eq : argPs = revPre.reverse ++ [major] := by
                      have := congrArg List.reverse hrevA; simpa using this
                    exact ⟨hargs_in major (by rw [harg_eq]; simp),
                      ⟨hok.1,
                        fun q hq => hargs_in q (by
                          rw [harg_eq]
                          exact List.mem_append_left _ (List.mem_reverse.mpr hq)),
                        fun _ h => (List.not_mem_nil h).elim⟩,
                      fun g hg => hframes g (by rw [hfr_eq]; exact List.mem_append_right _ hg)⟩
        | _ => simp [leanDemand, ho_eq, ho]
    cases p with
    | rigid lvl =>
      rw [whnfStep, whnfStep]
      simp only [leanHeadService, leanFireHead]
      obtain ⟨hlv_eq, hlv_dom⟩ := hrev.localVal_eq (d - 1 - lvl)
      rw [hlv_eq]
      cases hlv : s₁.localValNode (d - 1 - lvl) with
      | none => exact ⟨rfl, fun st' hst' => by cases hst'; exact ⟨hframes, hctrl⟩⟩
      | some nd =>
        exact ⟨rfl, fun st' hst' => by
          cases hst'
          simp only [StateInDomain, PlaceInDomain, PlaceAppNamesIn]
          exact ⟨hframes, ⟨hlv_dom nd hlv, fun _ h => (List.not_mem_nil h).elim⟩,
            fun _ h => (List.not_mem_nil h).elim⟩⟩
    | app h args =>
      have hctrl' := hctrl
      simp only [PlaceInDomain, PlaceAppNamesIn] at hctrl'
      unfold whnfStep
      simp only [leanHeadService]
      cases hrole : leanHeadRoleOf ext h with
      | app =>
        dsimp only
        cases args with
        | nil => exact ⟨rfl, fun st' hst' => by cases hst'; exact ⟨hframes, hctrl⟩⟩
        | cons f tail =>
          cases tail with
          | nil => exact ⟨rfl, fun st' hst' => by cases hst'; exact ⟨hframes, hctrl⟩⟩
          | cons a tail2 =>
            cases tail2 with
            | cons _ _ => exact ⟨rfl, fun st' hst' => by cases hst'; exact ⟨hframes, hctrl⟩⟩
            | nil =>
              refine ⟨rfl, fun st' hst' => ?_⟩
              cases hst'
              refine ⟨?_, hctrl'.1 f List.mem_cons_self, hctrl'.2.2 f List.mem_cons_self⟩
              intro g hg
              rcases List.mem_cons.mp hg with rfl | hg
              · exact ⟨hctrl'.1 a (List.mem_cons_of_mem _ List.mem_cons_self),
                  hctrl'.2.2 a (List.mem_cons_of_mem _ List.mem_cons_self)⟩
              · exact hframes g hg
      | lam _ | letE _ _ =>
        dsimp only
        exact ⟨rfl, fun st' hst' => by cases hst'; exact ⟨hframes, hctrl⟩⟩
      | other =>
        dsimp only
        have hfh_eq : leanFireHead V ext s₂ d (.op h (args.map fun a => (0, a))) =
            leanFireHead V ext s₁ d (.op h (args.map fun a => (0, a))) ∧
            ∀ p', leanFireHead V ext s₁ d (.op h (args.map fun a => (0, a))) = some p' →
              PlaceInDomain D p' ∧ PlaceAppNamesIn s₁.cfg.E p' := by
          cases h with
          | const c ls =>
            cases args with
            | cons _ _ => exact ⟨rfl, fun _ h => by cases h⟩
            | nil =>
              simp only [List.map_nil, leanFireHead]
              obtain ⟨hd_eq, hd_dom⟩ := hrev.delta_eq c ls hctrl'.2.1
              rw [hd_eq]
              cases hdn : s₁.deltaNode c ls with
              | none => exact ⟨rfl, fun _ h => by cases h⟩
              | some nd =>
                exact ⟨rfl, fun p' hp' => by
                  cases hp'
                  simp only [PlaceInDomain, PlaceAppNamesIn]
                  exact ⟨⟨hd_dom nd hdn, fun _ h => (List.not_mem_nil h).elim⟩,
                    fun _ h => (List.not_mem_nil h).elim⟩⟩
          | _ => exact ⟨rfl, fun _ h => by cases h⟩
        rw [hfh_eq.1]
        cases hfh : leanFireHead V ext s₁ d (.op h (args.map fun a => (0, a))) with
        | some p' =>
          exact ⟨rfl, fun st' hst' => by cases hst'; exact ⟨hframes, hfh_eq.2 p' hfh⟩⟩
        | none =>
          obtain ⟨hd_eq, hd_ok⟩ := hdem_eq h hctrl.2 hctrl.1
          rw [hd_eq]
          cases hdm : leanDemand V ext s₁ d (.app h args) frames with
          | none => exact ⟨rfl, fun st' hst' => by cases hst'; exact ⟨hframes, hctrl⟩⟩
          | some res =>
            rcases res with ⟨focus, frame, rest'⟩
            obtain ⟨hfoc, hfr, hrest'⟩ := hd_ok focus frame rest' hdm
            refine ⟨rfl, fun st' hst' => ?_⟩
            cases hst'
            refine ⟨?_, hfoc⟩
            intro g hg
            rcases List.mem_cons.mp hg with rfl | hg
            · exact hfr
            · exact hrest' g hg
    | clos nd env orig =>
      have hctrl' := hctrl
      simp only [PlaceInDomain, PlaceAppNamesIn] at hctrl'
      rw [whnfStep, whnfStep]
      simp only [leanHeadService]
      have hinsp : (leanBacking V ext).inspect s₂ nd = (leanBacking V ext).inspect s₁ nd :=
        hrev.inspect_eq nd hctrl'.1.1
      have hdom := hrev.domain_closed nd hctrl'.1.1
      rw [hinsp]
      cases hV : (leanBacking V ext).inspect s₁ nd with
      | bvar i =>
        dsimp only
        by_cases hi : i < env.length
        · rw [dite_eq_left hi, dite_eq_left hi]
          have hmem := List.getElem_mem hi
          exact ⟨rfl, fun st' hst' => by
            cases hst'; exact ⟨hframes, hctrl'.1.2 _ hmem, hctrl'.2 _ hmem⟩⟩
        · rw [dite_eq_right hi, dite_eq_right hi]
          simp only [leanFireHead]
          obtain ⟨hlv_eq, hlv_dom⟩ := hrev.localVal_eq (i - env.length + (d - orig))
          rw [hlv_eq]
          cases hlv : s₁.localValNode (i - env.length + (d - orig)) with
          | none => exact ⟨rfl, fun st' hst' => by cases hst'; exact ⟨hframes, hctrl⟩⟩
          | some nd' =>
            exact ⟨rfl, fun st' hst' => by
              cases hst'
              simp only [StateInDomain, PlaceInDomain, PlaceAppNamesIn]
              exact ⟨hframes, ⟨hlv_dom nd' hlv, fun _ h => (List.not_mem_nil h).elim⟩,
                fun _ h => (List.not_mem_nil h).elim⟩⟩
      | op h fields =>
        rw [show V.inspect s₁.store nd = .op h fields from hV] at hdom
        simp only [NodeFormInDomain] at hdom
        dsimp only
        cases hrole : leanHeadRoleOf ext h with
        | app =>
          dsimp only
          split
          · rename_i _ fn arg
            refine ⟨rfl, fun st' hst' => ?_⟩
            cases hst'
            simp only [StateInDomain, PlaceInDomain, PlaceAppNamesIn]
            refine ⟨?_, ⟨hdom.2 (0, fn) List.mem_cons_self, hctrl'.1.2⟩, hctrl'.2⟩
            intro g hg
            rcases List.mem_cons.mp hg with rfl | hg
            · simp only [FrameInDomain, PlaceInDomain, PlaceAppNamesIn]
              exact ⟨⟨hdom.2 (0, arg) (List.mem_cons_of_mem _ List.mem_cons_self),
                hctrl'.1.2⟩, hctrl'.2⟩
            · exact hframes g hg
          · exact ⟨rfl, fun st' hst' => by cases hst'; exact ⟨hframes, hctrl⟩⟩
        | lam bodyIdx =>
          dsimp only
          split
          · rename_i _ a rest
            split
            · rename_i _ bodyNd hget
              have ha := hframes (.arg a) List.mem_cons_self
              simp only [FrameInDomain] at ha
              refine ⟨rfl, fun st' hst' => ?_⟩
              cases hst'
              simp only [StateInDomain, PlaceInDomain, PlaceAppNamesIn]
              refine ⟨fun g hg => hframes g (List.mem_cons_of_mem _ hg),
                ⟨hdom.2 (1, bodyNd) (List.mem_of_getElem? hget), ?_⟩, ?_⟩
              · intro q hq
                rcases List.mem_cons.mp hq with rfl | hq
                · exact ha.1
                · exact hctrl'.1.2 q hq
              · intro q hq
                rcases List.mem_cons.mp hq with rfl | hq
                · exact ha.2
                · exact hctrl'.2 q hq
            · exact ⟨rfl, fun st' hst' => by cases hst'; exact ⟨hframes, hctrl⟩⟩
          · exact ⟨rfl, fun st' hst' => by cases hst'; exact ⟨hframes, hctrl⟩⟩
        | letE valIdx bodyIdx =>
          dsimp only
          split
          · rename_i _ _ valNd bodyNd hgv hgb
            refine ⟨rfl, fun st' hst' => ?_⟩
            cases hst'
            simp only [StateInDomain, PlaceInDomain, PlaceAppNamesIn]
            refine ⟨hframes, ⟨hdom.2 (1, bodyNd) (List.mem_of_getElem? hgb), ?_⟩, ?_⟩
            · intro q hq
              rcases List.mem_cons.mp hq with rfl | hq
              · simp only [PlaceInDomain]
                exact ⟨hdom.2 (0, valNd) (List.mem_of_getElem? hgv), hctrl'.1.2⟩
              · exact hctrl'.1.2 q hq
            · intro q hq
              rcases List.mem_cons.mp hq with rfl | hq
              · simp only [PlaceAppNamesIn]; exact hctrl'.2
              · exact hctrl'.2 q hq
          · exact ⟨rfl, fun st' hst' => by cases hst'; exact ⟨hframes, hctrl⟩⟩
        | other =>
          dsimp only
          have hfh_eq :
              leanFireHead V ext s₂ d
                (.op h (fields.map fun fc => (fc.1, Place.enterBinders d fc.1 fc.2 env orig))) =
              leanFireHead V ext s₁ d
                (.op h (fields.map fun fc => (fc.1, Place.enterBinders d fc.1 fc.2 env orig))) ∧
              ∀ p', leanFireHead V ext s₁ d
                (.op h (fields.map fun fc => (fc.1, Place.enterBinders d fc.1 fc.2 env orig))) =
                  some p' →
                PlaceInDomain D p' ∧ PlaceAppNamesIn s₁.cfg.E p' := by
            cases h with
            | const c ls =>
              cases fields with
              | cons _ _ => exact ⟨rfl, fun _ h => by cases h⟩
              | nil =>
                simp only [List.map_nil, leanFireHead]
                obtain ⟨hd_eq, hd_dom⟩ := hrev.delta_eq c ls hdom.1
                rw [hd_eq]
                cases hdn : s₁.deltaNode c ls with
                | none => exact ⟨rfl, fun _ h => by cases h⟩
                | some nd' =>
                  exact ⟨rfl, fun p' hp' => by
                    cases hp'
                    simp only [PlaceInDomain, PlaceAppNamesIn]
                    exact ⟨⟨hd_dom nd' hdn, fun _ h => (List.not_mem_nil h).elim⟩,
                      fun _ h => (List.not_mem_nil h).elim⟩⟩
            | _ => exact ⟨rfl, fun _ h => by cases h⟩
          rw [hfh_eq.1]
          cases hfh : leanFireHead V ext s₁ d
              (.op h (fields.map fun fc => (fc.1, Place.enterBinders d fc.1 fc.2 env orig))) with
          | some p' =>
            exact ⟨rfl, fun st' hst' => by cases hst'; exact ⟨hframes, hfh_eq.2 p' hfh⟩⟩
          | none =>
            obtain ⟨hd_eq, hd_ok⟩ := hdem_eq h hctrl.2 hctrl.1
            rw [hd_eq]
            cases hdm : leanDemand V ext s₁ d (.clos nd env orig) frames with
            | none => exact ⟨rfl, fun st' hst' => by cases hst'; exact ⟨hframes, hctrl⟩⟩
            | some res =>
              rcases res with ⟨focus, frame, rest'⟩
              obtain ⟨hfoc, hfr, hrest'⟩ := hd_ok focus frame rest' hdm
              refine ⟨rfl, fun st' hst' => ?_⟩
              cases hst'
              refine ⟨?_, hfoc⟩
              intro g hg
              rcases List.mem_cons.mp hg with rfl | hg
              · exact hfr
              · exact hrest' g hg

private theorem runWhnfLoop_of_revision (hrev : StoreRevisionPreserves V D s₁ s₂) (d : Nat)
    (hbool : ∀ b : Bool,
      (s₁.cfg.E.lookup (if b then `Bool.true else `Bool.false)).isSome = true ∨
      ∀ op ∈ s₁.cfg.arithL, op ≠ .beq ∧ op ≠ .ble) :
    ∀ (fuel : Nat) {st : WhnfState Node ExprHead},
      StateInDomain s₁.cfg.E D st →
      runWhnfLoop (leanHeadService V ext) s₂ d fuel st =
        runWhnfLoop (leanHeadService V ext) s₁ d fuel st
  | 0, _, _ => rfl
  | fuel + 1, st, hst => by
    rw [runWhnfLoop, runWhnfLoop]
    obtain ⟨hstep_eq, hstep_dom⟩ := whnfStep_of_revision hrev d hst hbool
    rw [hstep_eq]
    cases hstep : whnfStep (leanHeadService V ext) s₁ d st with
    | none => rfl
    | some st' => exact runWhnfLoop_of_revision hrev d hbool fuel (hstep_dom st' hstep)

/-- **Full-machine revision invariance (`leanWhnfPlace_of_revision`):**
under a conservative store/environment revision `StoreRevisionPreserves V D s₁ s₂`,
`runWhnf` produces the **exact same `Place`** under `s₂` as under `s₁` for every
fuel budget `fuel`. -/
theorem leanWhnfPlace_of_revision (hrev : StoreRevisionPreserves V D s₁ s₂) (d fuel : Nat)
    {p : Place Node ExprHead}
    (hD : PlaceInDomain D p) (hN : PlaceAppNamesIn s₁.cfg.E p)
    (hbool : ∀ b : Bool,
      (s₁.cfg.E.lookup (if b then `Bool.true else `Bool.false)).isSome = true ∨
      ∀ op ∈ s₁.cfg.arithL, op ≠ .beq ∧ op ≠ .ble) :
    runWhnf (leanHeadService V ext) s₂ d fuel p =
      runWhnf (leanHeadService V ext) s₁ d fuel p :=
  runWhnfLoop_of_revision hrev d hbool fuel ⟨fun _ h => (List.not_mem_nil h).elim, hD, hN⟩

end RevisionMachine

/-! ## 6. Layer 2 foundations: `StructConv`, `FastTyped`, and structural metatheory

To discharge fast-path WHNF steps into `TypedDefEq` **without unique typing,
without Pi-injectivity, and without type-constructor injectivity**, we separate
general definitional conversion into a structural conversion relation
`StructConv` (closed under `∀`-congruence, parameter-preserving structure index
conversion, and rigid atomic conversion) and a structural-conversion-disciplined
typing judgment `FastTyped` that erases directly to `TypedHasType`
(`FastTyped.toTyped`) and supports exact inversion on every head form. -/

section Layer2Foundations

/-! ### Auxiliary substitution, lifting, and spine-head lemmas -/

private theorem liftN_inst_self (e : Expr) (k : Nat) :
    (e.liftN 1 (k + 1)).inst (.bvar 0) k = e := by
  induction e generalizing k with
  | bvar i =>
    rw [Expr.liftN_bvar]
    by_cases h1 : i < k + 1
    · rw [ite_eq_left h1, Expr.inst_bvar]
      by_cases h2 : i < k
      · rw [ite_eq_left h2]
      · have hi : i = k := by omega
        subst hi
        rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl, Expr.liftN_bvar,
          ite_eq_right (Nat.not_lt_zero _)]
        simp
    · rw [ite_eq_right h1, Expr.inst_bvar, ite_eq_right (by omega), ite_eq_right (by omega)]
      simp
  | sort _ | const _ _ | lit _ => rfl
  | app f a ihf iha => simp only [Expr.liftN, Expr.inst, ihf, iha]
  | lam A b ihA ihb | forallE A b ihA ihb => simp only [Expr.liftN, Expr.inst, ihA, ihb]
  | letE A v b ihA ihv ihb => simp only [Expr.liftN, Expr.inst, ihA, ihv, ihb]
  | proj _ _ s ihs => simp only [Expr.liftN, Expr.inst, ihs]

private theorem substAll_liftN_closed (σ : List Expr) (n k : Nat) :
    ∀ {e : Expr} {j : Nat}, e.ClosedN (σ.length + j) →
      (e.substAll σ 0 j).liftN n (k + j) = e.substAll (σ.map (·.liftN n k)) 0 j := by
  intro e
  induction e with
  | bvar i =>
    intro j hi
    dsimp [Expr.ClosedN] at hi
    rw [Expr.substAll_bvar, Expr.substAll_bvar]
    by_cases h1 : i < j
    · rw [ite_eq_left h1, ite_eq_left h1, Expr.liftN_bvar, ite_eq_left (by omega)]
    · rw [ite_eq_right h1, ite_eq_right h1]
      have hlt : i - j < σ.length := by omega
      rw [List.getElem?_eq_getElem hlt, List.getElem?_map, List.getElem?_eq_getElem hlt]
      simp only [Option.map_some, Option.getD_some]
      exact Expr.liftN_liftN_comm σ[i - j] j n 0 k (Nat.zero_le _)
  | sort _ | const _ _ | lit _ => intro _ _; rfl
  | app f a ihf iha =>
    intro j ⟨hf, ha⟩
    simp only [Expr.substAll, Expr.liftN, ihf hf, iha ha]
  | lam A b ihA ihb | forallE A b ihA ihb =>
    intro j ⟨hA, hb⟩
    have hb' : b.ClosedN (σ.length + (j + 1)) := by simpa [Nat.add_assoc] using hb
    simp only [Expr.substAll, Expr.liftN, ihA hA,
      show k + j + 1 = k + (j + 1) by omega, ihb hb']
  | letE A v b ihA ihv ihb =>
    intro j ⟨hA, hv, hb⟩
    have hb' : b.ClosedN (σ.length + (j + 1)) := by simpa [Nat.add_assoc] using hb
    simp only [Expr.substAll, Expr.liftN, ihA hA, ihv hv,
      show k + j + 1 = k + (j + 1) by omega, ihb hb']
  | proj _ _ s ihs =>
    intro j hs
    simp only [Expr.substAll, Expr.liftN, ihs hs]

private theorem substAll_inst_closed (σ : List Expr) (x : Expr) (k : Nat) :
    ∀ {e : Expr} {j : Nat}, e.ClosedN (σ.length + j) →
      (e.substAll σ 0 j).inst x (k + j) = e.substAll (σ.map (·.inst x k)) 0 j := by
  intro e
  induction e with
  | bvar i =>
    intro j hi
    dsimp [Expr.ClosedN] at hi
    rw [Expr.substAll_bvar, Expr.substAll_bvar]
    by_cases h1 : i < j
    · rw [ite_eq_left h1, ite_eq_left h1, Expr.inst_bvar, ite_eq_left (by omega)]
    · rw [ite_eq_right h1, ite_eq_right h1]
      have hlt : i - j < σ.length := by omega
      rw [List.getElem?_eq_getElem hlt, List.getElem?_map, List.getElem?_eq_getElem hlt]
      simp only [Option.map_some, Option.getD_some]
      simpa [Nat.add_comm] using (Expr.liftN_inst_lo σ[i - j] x j 0 k (Nat.zero_le _)).symm
  | sort _ | const _ _ | lit _ => intro _ _; rfl
  | app f a ihf iha =>
    intro j ⟨hf, ha⟩
    simp only [Expr.substAll, Expr.inst, ihf hf, iha ha]
  | lam A b ihA ihb | forallE A b ihA ihb =>
    intro j ⟨hA, hb⟩
    have hb' : b.ClosedN (σ.length + (j + 1)) := by simpa [Nat.add_assoc] using hb
    simp only [Expr.substAll, Expr.inst, ihA hA,
      show k + j + 1 = k + (j + 1) by omega, ihb hb']
  | letE A v b ihA ihv ihb =>
    intro j ⟨hA, hv, hb⟩
    have hb' : b.ClosedN (σ.length + (j + 1)) := by simpa [Nat.add_assoc] using hb
    simp only [Expr.substAll, Expr.inst, ihA hA, ihv hv,
      show k + j + 1 = k + (j + 1) by omega, ihb hb']
  | proj _ _ s ihs =>
    intro j hs
    simp only [Expr.substAll, Expr.inst, ihs hs]

private theorem substAll_instL (us : List VLevel) (σ : List Expr) :
    ∀ (e : Expr) (j : Nat),
      (e.substAll σ 0 j).instL us = (e.instL us).substAll (σ.map (·.instL us)) 0 j := by
  intro e
  induction e with
  | bvar i =>
    intro j
    dsimp only [Expr.instL]
    rw [Expr.substAll_bvar, Expr.substAll_bvar]
    by_cases h1 : i < j
    · rw [ite_eq_left h1, ite_eq_left h1]; rfl
    · rw [ite_eq_right h1, ite_eq_right h1]
      cases hget : σ[i - j]? with
      | none =>
        have hge : σ.length ≤ i - j := List.getElem?_eq_none_iff.mp hget
        rw [List.getElem?_eq_none (by simpa using hge)]
        simp [Expr.instL]
      | some v =>
        rw [List.getElem?_map, hget]
        simp [Option.map_some, Expr.instL_liftN]
  | sort _ | const _ _ | lit _ => intro _; rfl
  | app f a ihf iha => intro j; simp only [Expr.substAll, Expr.instL, ihf, iha]
  | lam A b ihA ihb | forallE A b ihA ihb =>
    intro j; simp only [Expr.substAll, Expr.instL, ihA, ihb]
  | letE A v b ihA ihv ihb =>
    intro j; simp only [Expr.substAll, Expr.instL, ihA, ihv, ihb]
  | proj _ _ s ihs => intro j; simp only [Expr.substAll, Expr.instL, ihs]

private theorem substAll_append_eq_of_no_loose (σ₁ σ₂ : List Expr) :
    ∀ {e : Expr} {j : Nat},
      (∀ k < σ₁.length, e.hasLooseBVar (k + j) = false) →
      e.substAll (σ₁ ++ σ₂) 0 j = e.substAll (σ₁.map (fun _ => .sort .zero) ++ σ₂) 0 j := by
  intro e
  induction e with
  | bvar i =>
    intro j hno
    rw [Expr.substAll_bvar, Expr.substAll_bvar]
    by_cases h1 : i < j
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : i - j < σ₁.length
      · have hfalse := hno (i - j) h2
        have heq : i - j + j = i := by omega
        rw [heq] at hfalse
        simp [Expr.hasLooseBVar] at hfalse
      · rw [List.getElem?_append_right (by omega),
            List.getElem?_append_right (by simp; omega)]
        simp
  | sort _ | const _ _ | lit _ => intro _ _; rfl
  | app f a ihf iha =>
    intro j hno
    have hf : ∀ k < σ₁.length, f.hasLooseBVar (k + j) = false := fun k hk => by
      have := hno k hk; simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at this; exact this.1
    have ha : ∀ k < σ₁.length, a.hasLooseBVar (k + j) = false := fun k hk => by
      have := hno k hk; simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at this; exact this.2
    simp only [Expr.substAll, ihf hf, iha ha]
  | lam A b ihA ihb | forallE A b ihA ihb =>
    intro j hno
    have hA : ∀ k < σ₁.length, A.hasLooseBVar (k + j) = false := fun k hk => by
      have := hno k hk; simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at this; exact this.1
    have hb : ∀ k < σ₁.length, b.hasLooseBVar (k + (j + 1)) = false := fun k hk => by
      have := hno k hk; simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at this
      simpa [Nat.add_assoc] using this.2
    simp only [Expr.substAll, ihA hA, ihb hb]
  | letE A v b ihA ihv ihb =>
    intro j hno
    have hA : ∀ k < σ₁.length, A.hasLooseBVar (k + j) = false := fun k hk => by
      have := hno k hk; simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at this; exact this.1.1
    have hv : ∀ k < σ₁.length, v.hasLooseBVar (k + j) = false := fun k hk => by
      have := hno k hk; simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at this; exact this.1.2
    have hb : ∀ k < σ₁.length, b.hasLooseBVar (k + (j + 1)) = false := fun k hk => by
      have := hno k hk; simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at this
      simpa [Nat.add_assoc] using this.2
    simp only [Expr.substAll, ihA hA, ihv hv, ihb hb]
  | proj _ _ s ihs =>
    intro j hno
    simp only [Expr.substAll, ihs hno]

private theorem substAll_append_indep {σ₁ σ₁' σ₂ : List Expr} (hlen : σ₁.length = σ₁'.length)
    {e : Expr} (hno : ∀ k < σ₁.length, e.hasLooseBVar k = false) :
    e.substAll (σ₁ ++ σ₂) 0 = e.substAll (σ₁' ++ σ₂) 0 := by
  have h1 := substAll_append_eq_of_no_loose σ₁ σ₂ (j := 0) (by simpa using hno)
  have h2 := substAll_append_eq_of_no_loose σ₁' σ₂ (j := 0) (by simpa [← hlen] using hno)
  have hmap : σ₁.map (fun _ => Expr.sort .zero) = σ₁'.map (fun _ => Expr.sort .zero) := by
    rw [List.map_const', List.map_const', hlen]
  rw [h1, h2, hmap]

private theorem inst_eq_of_hasLooseBVar_false {e : Expr} {k : Nat}
    (h : e.hasLooseBVar k = false) (x y : Expr) :
    e.inst x k = e.inst y k := by
  induction e generalizing k with
  | bvar i =>
    rw [Expr.inst_bvar, Expr.inst_bvar]
    by_cases h1 : i < k
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : i = k
      · subst h2; simp [Expr.hasLooseBVar] at h
      · rw [ite_eq_right h2, ite_eq_right h2]
  | sort _ | const _ _ | lit _ => rfl
  | app f a ihf iha =>
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at h
    simp only [Expr.inst, ihf h.1, iha h.2]
  | lam A b ihA ihb | forallE A b ihA ihb =>
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at h
    simp only [Expr.inst, ihA h.1, ihb h.2]
  | letE A v b ihA ihv ihb =>
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at h
    simp only [Expr.inst, ihA h.1.1, ihv h.1.2, ihb h.2]
  | proj _ _ s ihs =>
    simp only [Expr.hasLooseBVar] at h
    simp only [Expr.inst, ihs h]

private theorem hasLooseBVar_substAll_zero_of_false {e : Expr} (σ : List Expr)
    (h : e.hasLooseBVar 0 = false) :
    (e.substAll σ 0 1).hasLooseBVar 0 = false := by
  suffices ∀ (e : Expr) (j : Nat), e.hasLooseBVar j = false →
      (e.substAll σ 0 (j + 1)).hasLooseBVar j = false from this e 0 h
  intro e
  induction e with
  | bvar i =>
    intro j hj
    rw [Expr.substAll_bvar]
    by_cases h1 : i < j + 1
    · rw [ite_eq_left h1]
      exact hj
    · rw [ite_eq_right h1]
      cases hget : σ[i - (j + 1)]? with
      | none =>
        have hge : σ.length ≤ i - (j + 1) := List.getElem?_eq_none_iff.mp hget
        simp only [Option.map_none, Option.getD_none, Expr.hasLooseBVar, beq_eq_false_iff_ne]
        omega
      | some v =>
        simp only [Option.map_some, Option.getD_some]
        have : ∀ (u : Expr) (m c : Nat), c < m → (u.liftN m 0).hasLooseBVar c = false := by
          intro u
          induction u with
          | bvar r =>
            intro m c hcm
            rw [Expr.liftN_bvar, ite_eq_right (Nat.not_lt_zero _)]
            simp only [Expr.hasLooseBVar, beq_eq_false_iff_ne]
            omega
          | sort _ | const _ _ | lit _ => intro _ _ _; rfl
          | app f a ihf iha =>
            intro m c hcm; simp [Expr.liftN, Expr.hasLooseBVar, ihf m c hcm, iha m c hcm]
          | lam A b ihA ihb | forallE A b ihA ihb =>
            intro m c hcm
            have hstep : ∀ (w : Expr) (m c d : Nat), d ≤ c → c < d + m →
                (w.liftN m d).hasLooseBVar c = false := by
              intro w
              induction w with
              | bvar r =>
                intro m c d hdc hcm'
                rw [Expr.liftN_bvar]
                by_cases hr : r < d
                · rw [ite_eq_left hr]; simp only [Expr.hasLooseBVar, beq_eq_false_iff_ne]; omega
                · rw [ite_eq_right hr]; simp only [Expr.hasLooseBVar, beq_eq_false_iff_ne]; omega
              | sort _ | const _ _ | lit _ => intro _ _ _ _ _; rfl
              | app f a ihf iha =>
                intro m c d hdc hcm'
                simp [Expr.liftN, Expr.hasLooseBVar, ihf m c d hdc hcm', iha m c d hdc hcm']
              | lam A b ihA ihb | forallE A b ihA ihb =>
                intro m c d hdc hcm'
                simp [Expr.liftN, Expr.hasLooseBVar, ihA m c d hdc hcm',
                  ihb m (c + 1) (d + 1) (by omega) (by omega)]
              | letE A v b ihA ihv ihb =>
                intro m c d hdc hcm'
                simp [Expr.liftN, Expr.hasLooseBVar, ihA m c d hdc hcm', ihv m c d hdc hcm',
                  ihb m (c + 1) (d + 1) (by omega) (by omega)]
              | proj _ _ s ihs =>
                intro m c d hdc hcm'
                simp [Expr.liftN, Expr.hasLooseBVar, ihs m c d hdc hcm']
            simp [Expr.liftN, Expr.hasLooseBVar, ihA m c hcm,
              hstep b m (c + 1) 1 (by omega) (by omega)]
          | letE A v b ihA ihv ihb =>
            intro m c hcm
            have hstep : ∀ (w : Expr) (m c d : Nat), d ≤ c → c < d + m →
                (w.liftN m d).hasLooseBVar c = false := by
              intro w
              induction w with
              | bvar r =>
                intro m c d hdc hcm'
                rw [Expr.liftN_bvar]
                by_cases hr : r < d
                · rw [ite_eq_left hr]; simp only [Expr.hasLooseBVar, beq_eq_false_iff_ne]; omega
                · rw [ite_eq_right hr]; simp only [Expr.hasLooseBVar, beq_eq_false_iff_ne]; omega
              | sort _ | const _ _ | lit _ => intro _ _ _ _ _; rfl
              | app f a ihf iha =>
                intro m c d hdc hcm'
                simp [Expr.liftN, Expr.hasLooseBVar, ihf m c d hdc hcm', iha m c d hdc hcm']
              | lam A b ihA ihb | forallE A b ihA ihb =>
                intro m c d hdc hcm'
                simp [Expr.liftN, Expr.hasLooseBVar, ihA m c d hdc hcm',
                  ihb m (c + 1) (d + 1) (by omega) (by omega)]
              | letE A v b ihA ihv ihb =>
                intro m c d hdc hcm'
                simp [Expr.liftN, Expr.hasLooseBVar, ihA m c d hdc hcm', ihv m c d hdc hcm',
                  ihb m (c + 1) (d + 1) (by omega) (by omega)]
              | proj _ _ s ihs =>
                intro m c d hdc hcm'
                simp [Expr.liftN, Expr.hasLooseBVar, ihs m c d hdc hcm']
            simp [Expr.liftN, Expr.hasLooseBVar, ihA m c hcm, ihv m c hcm,
              hstep b m (c + 1) 1 (by omega) (by omega)]
          | proj _ _ s ihs => intro m c hcm; simp [Expr.liftN, Expr.hasLooseBVar, ihs m c hcm]
        exact this v (j + 1) j (Nat.lt_succ_self j)
  | sort _ | const _ _ | lit _ => intro _ _; rfl
  | app f a ihf iha =>
    intro j hj; simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at hj
    simp [Expr.substAll, Expr.hasLooseBVar, ihf j hj.1, iha j hj.2]
  | lam A b ihA ihb | forallE A b ihA ihb =>
    intro j hj; simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at hj
    simp [Expr.substAll, Expr.hasLooseBVar, ihA j hj.1, ihb (j + 1) hj.2]
  | letE A v b ihA ihv ihb =>
    intro j hj; simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at hj
    simp [Expr.substAll, Expr.hasLooseBVar, ihA j hj.1.1, ihv j hj.1.2, ihb (j + 1) hj.2]
  | proj _ _ s ihs =>
    intro j hj; simp only [Expr.hasLooseBVar] at hj
    simp [Expr.substAll, Expr.hasLooseBVar, ihs j hj]

private theorem appN_liftN (f : Expr) (xs : List Expr) (n k : Nat) :
    (f.appN xs).liftN n k = (f.liftN n k).appN (xs.map (·.liftN n k)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => simp [Expr.appN, Expr.liftN, ih]

private theorem appN_inst (f : Expr) (xs : List Expr) (a : Expr) (k : Nat) :
    (f.appN xs).inst a k = (f.inst a k).appN (xs.map (·.inst a k)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => simp [Expr.appN, Expr.inst, ih]

private theorem appN_instL (f : Expr) (xs : List Expr) (us : List VLevel) :
    (f.appN xs).instL us = (f.instL us).appN (xs.map (·.instL us)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => simp [Expr.appN, Expr.instL, ih]

private theorem appN_substAll (f : Expr) (xs σ : List Expr) (k j : Nat) :
    (f.appN xs).substAll σ k j = (f.substAll σ k j).appN (xs.map (·.substAll σ k j)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => simp [Expr.appN, Expr.substAll, ih]

private theorem spine_head_liftN (e : Expr) (n c : Nat) :
    ∀ acc, (Check.spine (e.liftN n c) (acc.map (·.liftN n c))).1 =
      ((Check.spine e acc).1).liftN n c := by
  induction e with
  | app f a ihf _ =>
    intro acc
    simpa [Expr.liftN, Check.spine] using ihf (a :: acc)
  | _ => intro _; rfl

private theorem spine_head_instL (e : Expr) (ls : List VLevel) :
    ∀ acc, (Check.spine (e.instL ls) (acc.map (·.instL ls))).1 =
      ((Check.spine e acc).1).instL ls := by
  induction e with
  | app f a ihf _ =>
    intro acc
    simpa [Expr.instL, Check.spine] using ihf (a :: acc)
  | _ => intro _; rfl

private theorem spine_head_inst_of_ne_bvar (e x : Expr) (k : Nat) :
    ∀ acc, (∀ i, (Check.spine e acc).1 ≠ .bvar i) →
      (Check.spine (e.inst x k) (acc.map (·.inst x k))).1 =
        ((Check.spine e acc).1).inst x k := by
  induction e with
  | app f a ihf _ =>
    intro acc hne
    simpa [Expr.inst, Check.spine] using ihf (a :: acc) hne
  | bvar i =>
    intro acc hne
    exact absurd rfl (hne i)
  | _ => intro _ _; rfl

private theorem spine_head_eq_self_of_not_app {e : Expr} (h : ∀ f a, e ≠ .app f a)
    (acc : List Expr) : (Check.spine e acc).1 = e := by
  cases e with
  | app f a => exact absurd rfl (h f a)
  | _ => rfl

private theorem structRec?_mono {E E' : Env}
    (hlk : ∀ {c ci}, E.lookup c = some ci → E'.lookup c = some ci)
    {tn : Name} {r : Check.StructRec} (hr : Check.structRec? E tn = some r) :
    Check.structRec? E' tn = some r := by
  obtain ⟨nN, allNms, isRefl, uInd, uCtor, htn, hctor, hΓT, hΔC⟩ := Check.structRec?_sound hr
  unfold Check.structRec?
  rw [hlk htn]
  dsimp only
  rw [hlk hctor]
  dsimp only
  simp only [nameEqB_iff.mpr rfl, true_and, ↓reduceIte]
  rw [← hΓT, Expr.peelForall_forallTel, ← hΔC, Expr.peelForall_forallTel]

private theorem localValLookup_ty_eq {Γ : List LocalDecl} {i : Nat} {v A B : Expr}
    (hv : LocalValLookup Γ i v A) (ht : LocalTyLookup Γ i B) : A = B := by
  induction hv generalizing B with
  | zero => cases ht; rfl
  | succ _ ih =>
    cases ht with
    | succ ht' => rw [ih ht']

/-! ### Rigid atomic types and structural conversion (`StructConvStep`, `StructConv`) -/

/-- A type expression is **rigidly atomic** in `E` if it is neither a `∀`-type,
nor headed by a loose bound variable (which substitution could replace with a
`∀` or structure type), nor headed by a single-constructor inductive type
former (which `StructConvStep.structApp` governs separately).

In particular, `Nat`, `Bool`, `Sort u`, multi-constructor indexed families such
as `Vec A n`, axioms, opaques, and beta-redexes of concrete motives all satisfy
`isRigidAtomicType E`, and the predicate is unconditionally invariant under
`liftN`, `instL`, `inst`, `substAll`, and environment extension `Env.LE`. -/
def isRigidAtomicType (E : Env) (e : Expr) : Prop :=
  (∀ A B, e ≠ .forallE A B) ∧
  (∀ i, (Check.spine e []).1 ≠ .bvar i) ∧
  (∀ c ls, (Check.spine e []).1 = .const c ls →
    ∃ ci, E.lookup c = some ci ∧
      match ci with
      | .inductInfo _ _ _ _ _ _ _ [_] _ _ _ => False
      | _ => True)

theorem isRigidAtomicType.liftN {E : Env} {e : Expr} (h : isRigidAtomicType E e) (n c : Nat) :
    isRigidAtomicType E (e.liftN n c) := by
  obtain ⟨hnp, hnb, hnc⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro A B heq
    cases e with
    | bvar i =>
      have : (Check.spine (.bvar i) []).1 = .bvar i := rfl
      exact hnb i this
    | forallE A' B' => exact hnp A' B' rfl
    | _ => simp [Expr.liftN] at heq
  · intro i heq
    have hs := spine_head_liftN e n c []
    simp only [List.map_nil] at hs
    rw [hs] at heq
    cases hsp : (Check.spine e []).1 with
    | bvar j => exact hnb j hsp
    | _ => rw [hsp] at heq; simp [Expr.liftN] at heq
  · intro nm ls heq
    have hs := spine_head_liftN e n c []
    simp only [List.map_nil] at hs
    rw [hs] at heq
    cases hsp : (Check.spine e []).1 with
    | const nm' ls' =>
      rw [hsp] at heq
      simp only [Expr.liftN, Expr.const.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact hnc nm' ls' hsp
    | bvar j => exact absurd hsp (hnb j)
    | _ => rw [hsp] at heq; simp [Expr.liftN] at heq

theorem isRigidAtomicType.instL {E : Env} {e : Expr} (h : isRigidAtomicType E e)
    (us : List VLevel) : isRigidAtomicType E (e.instL us) := by
  obtain ⟨hnp, hnb, hnc⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro A B heq
    cases e with
    | forallE A' B' => exact hnp A' B' rfl
    | _ => simp [Expr.instL] at heq
  · intro i heq
    have hs := spine_head_instL e us []
    simp only [List.map_nil] at hs
    rw [hs] at heq
    cases hsp : (Check.spine e []).1 with
    | bvar j => exact hnb j hsp
    | _ => rw [hsp] at heq; simp [Expr.instL] at heq
  · intro nm ls heq
    have hs := spine_head_instL e us []
    simp only [List.map_nil] at hs
    rw [hs] at heq
    cases hsp : (Check.spine e []).1 with
    | const nm' ls' =>
      rw [hsp] at heq
      simp only [Expr.instL, Expr.const.injEq] at heq
      obtain ⟨rfl, _⟩ := heq
      exact hnc nm' ls' hsp
    | _ => rw [hsp] at heq; simp [Expr.instL] at heq

theorem isRigidAtomicType.inst {E : Env} {e : Expr} (h : isRigidAtomicType E e)
    (x : Expr) (k : Nat) : isRigidAtomicType E (e.inst x k) := by
  obtain ⟨hnp, hnb, hnc⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro A B heq
    cases e with
    | bvar i => exact hnb i rfl
    | forallE A' B' => exact hnp A' B' rfl
    | _ => simp [Expr.inst] at heq
  · intro i heq
    have hs := spine_head_inst_of_ne_bvar e x k [] hnb
    simp only [List.map_nil] at hs
    rw [hs] at heq
    cases hsp : (Check.spine e []).1 with
    | bvar j => exact hnb j hsp
    | _ => rw [hsp] at heq; simp [Expr.inst] at heq
  · intro nm ls heq
    have hs := spine_head_inst_of_ne_bvar e x k [] hnb
    simp only [List.map_nil] at hs
    rw [hs] at heq
    cases hsp : (Check.spine e []).1 with
    | const nm' ls' =>
      rw [hsp] at heq
      simp only [Expr.inst, Expr.const.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact hnc nm' ls' hsp
    | bvar j => exact absurd hsp (hnb j)
    | _ => rw [hsp] at heq; simp [Expr.inst] at heq

theorem isRigidAtomicType.substAll {E : Env} {e : Expr} (h : isRigidAtomicType E e)
    (σ : List Expr) (j : Nat) : isRigidAtomicType E (e.substAll σ 0 j) := by
  induction σ generalizing j with
  | nil => simpa [Expr.substAll_nil, Expr.liftN_zero] using h
  | cons a rest ih =>
    rw [Expr.substAll_cons]
    exact (ih (j + 1)).inst a j

theorem isRigidAtomicType.envMono {E E' : Env}
    (hlk : ∀ {c ci}, E.lookup c = some ci → E'.lookup c = some ci)
    {e : Expr} (h : isRigidAtomicType E e) : isRigidAtomicType E' e :=
  ⟨h.1, h.2.1, fun c ls hs =>
    let ⟨ci, hci, hok⟩ := h.2.2 c ls hs
    ⟨ci, hlk hci, hok⟩⟩

theorem not_isRigidAtomicType_forallE {E : Env} (A B : Expr) :
    ¬ isRigidAtomicType E (.forallE A B) :=
  fun h => h.1 A B rfl

theorem not_isRigidAtomicType_structApp {E : Env} {tn : Name} {r : Check.StructRec}
    (hr : Check.structRec? E tn = some r) (ls : List VLevel) (args : List Expr) :
    ¬ isRigidAtomicType E ((Expr.const tn ls).appN args) := by
  intro h
  obtain ⟨_, _, _, _, _, htn, _, _, _⟩ := Check.structRec?_sound hr
  have hsp : (Check.spine ((Expr.const tn ls).appN args) []).1 = .const tn ls := by
    rw [spine_const_appN]
  obtain ⟨ci, hci, hnot⟩ := h.2.2 tn ls hsp
  rw [htn] at hci
  cases hci
  exact hnot

/-- Single step of structural type conversion without unique typing or
Pi-injectivity: preserves `∀`-structure, preserves single-constructor structure
parameters while allowing index conversion, and allows arbitrary `TypedDefEq`
conversion between rigidly atomic types. -/
inductive StructConvStep (ext : Bool) (pg : ProjGuardPolicy) (E : Env)
    (eqs : Equation → Prop) (U : Nat) (safety : DefinitionSafety) :
    List LocalDecl → Expr → Expr → VLevel → Prop where
  | refl {Γ T u} :
      TypedHasType ext pg E eqs U safety Γ T (.sort u) →
      StructConvStep ext pg E eqs U safety Γ T T u
  | forallE {Γ A₁ A₂ B₁ B₂ u v} :
      StructConvStep ext pg E eqs U safety Γ A₁ A₂ u →
      StructConvStep ext pg E eqs U safety (.cdecl A₁ :: Γ) B₁ B₂ v →
      StructConvStep ext pg E eqs U safety Γ (.forallE A₁ B₁) (.forallE A₂ B₂) (.imax u v)
  | structApp {Γ tn r ls params idx₁ idx₂} :
      Check.structRec? E tn = some r →
      params.length = r.nP → idx₁.length = r.nI → idx₂.length = r.nI →
      ls.length = r.indU → ls.length = r.ctorU → (∀ l ∈ ls, l.WF U) →
      TypedDefEq ext pg E eqs U safety Γ
        ((Expr.const tn ls).appN (params ++ idx₁))
        ((Expr.const tn ls).appN (params ++ idx₂))
        (.sort (r.lT.inst ls)) →
      StructConvStep ext pg E eqs U safety Γ
        ((Expr.const tn ls).appN (params ++ idx₁))
        ((Expr.const tn ls).appN (params ++ idx₂))
        (r.lT.inst ls)
  | atomic {Γ T₁ T₂ u} :
      isRigidAtomicType E T₁ → isRigidAtomicType E T₂ →
      TypedDefEq ext pg E eqs U safety Γ T₁ T₂ (.sort u) →
      StructConvStep ext pg E eqs U safety Γ T₁ T₂ u

theorem StructConvStep.toTypedDefEq {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    {Γ : List LocalDecl} {T₁ T₂ : Expr} {u : VLevel}
    (h : StructConvStep ext pg E eqs U safety Γ T₁ T₂ u) :
    TypedDefEq ext pg E eqs U safety Γ T₁ T₂ (.sort u) := by
  induction h with
  | refl ht => exact ht
  | forallE _ _ ihA ihB => exact .forallEDF ihA ihB
  | structApp _ _ _ _ _ _ _ ht => exact ht
  | atomic _ _ ht => exact ht

theorem StructConvStep.envMono {ext : Bool} {pg : ProjGuardPolicy} {E E' : Env}
    {eqs eqs' : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (hlk : ∀ {c ci}, E.lookup c = some ci → E'.lookup c = some ci)
    (heqs : ∀ df, eqs df → eqs' df)
    {Γ : List LocalDecl} {T₁ T₂ : Expr} {u : VLevel}
    (h : StructConvStep ext pg E eqs U safety Γ T₁ T₂ u) :
    StructConvStep ext pg E' eqs' U safety Γ T₁ T₂ u := by
  induction h with
  | refl ht => exact .refl (ht.envMono hlk heqs)
  | forallE _ _ ihA ihB => exact .forallE ihA ihB
  | structApp hr hp hi1 hi2 hlu1 hlu2 hlwf ht =>
    exact .structApp (structRec?_mono hlk hr) hp hi1 hi2 hlu1 hlu2 hlwf (ht.envMono hlk heqs)
  | atomic h1 h2 ht =>
    exact .atomic (h1.envMono hlk) (h2.envMono hlk) (ht.envMono hlk heqs)

theorem StructConvStep.weakN {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs)
    {Γ : List LocalDecl} {T₁ T₂ : Expr} {u : VLevel}
    (h : StructConvStep ext pg E eqs U safety Γ T₁ T₂ u) :
    ∀ {n k : Nat} {Γ' : List LocalDecl}, LiftCtx n k Γ Γ' →
      StructConvStep ext pg E eqs U safety Γ' (T₁.liftN n k) (T₂.liftN n k) u := by
  induction h with
  | refl ht =>
    intro n k Γ' W
    exact .refl (TypedDefEq.weakN closed ht W)
  | forallE _ _ ihA ihB =>
    intro n k Γ' W
    exact .forallE (ihA W) (ihB W.succ)
  | structApp hr hp hi1 hi2 hlu1 hlu2 hlwf ht =>
    intro n k Γ' W
    have ht' := TypedDefEq.weakN closed ht W
    simp only [appN_liftN, Expr.liftN, List.map_append] at ht' ⊢
    exact .structApp hr (by simpa using hp) (by simpa using hi1) (by simpa using hi2)
      hlu1 hlu2 hlwf ht'
  | atomic h1 h2 ht =>
    intro n k Γ' W
    exact .atomic (h1.liftN n k) (h2.liftN n k) (TypedDefEq.weakN closed ht W)

theorem StructConvStep.instN {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs) {Γ₀ : List LocalDecl} {d₀ : LocalDecl} {e₀ : Expr}
    (h₀ : SubstFits ext pg E eqs U safety Γ₀ e₀ d₀)
    {Γ₁ : List LocalDecl} {T₁ T₂ : Expr} {u : VLevel}
    (h : StructConvStep ext pg E eqs U safety Γ₁ T₁ T₂ u) :
    ∀ {k : Nat} {Γ : List LocalDecl}, InstCtx Γ₀ d₀ e₀ k Γ₁ Γ →
      StructConvStep ext pg E eqs U safety Γ (T₁.inst e₀ k) (T₂.inst e₀ k) u := by
  induction h with
  | refl ht =>
    intro k Γ W
    exact .refl (TypedDefEq.instN closed h₀ ht W)
  | forallE _ _ ihA ihB =>
    intro k Γ W
    exact .forallE (ihA W) (ihB W.succ)
  | structApp hr hp hi1 hi2 hlu1 hlu2 hlwf ht =>
    intro k Γ W
    have ht' := TypedDefEq.instN closed h₀ ht W
    simp only [appN_inst, Expr.inst, List.map_append] at ht' ⊢
    exact .structApp hr (by simpa using hp) (by simpa using hi1) (by simpa using hi2)
      hlu1 hlu2 hlwf ht'
  | atomic h1 h2 ht =>
    intro k Γ W
    exact .atomic (h1.inst e₀ k) (h2.inst e₀ k) (TypedDefEq.instN closed h₀ ht W)

theorem StructConvStep.instL {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U U' : Nat} {safety : DefinitionSafety}
    {us : List VLevel} (hus : ∀ u ∈ us, u.WF U')
    (hpg : ext = true → ProjGuardStable pg us)
    {Γ : List LocalDecl} {T₁ T₂ : Expr} {u : VLevel}
    (h : StructConvStep ext pg E eqs U safety Γ T₁ T₂ u) :
    StructConvStep ext pg E eqs U' safety (Γ.map (LocalDecl.instL us))
      (T₁.instL us) (T₂.instL us) (u.inst us) := by
  induction h with
  | refl ht => exact .refl (TypedDefEq.instL hus hpg ht)
  | forallE _ _ ihA ihB => exact .forallE ihA ihB
  | structApp hr hp hi1 hi2 hlu1 hlu2 hlwf ht =>
    have ht' := TypedDefEq.instL hus hpg ht
    simp only [appN_instL, Expr.instL, List.map_append, VLevel.inst_inst] at ht' ⊢
    exact .structApp hr (by simpa using hp) (by simpa using hi1) (by simpa using hi2)
      (by simpa using hlu1) (by simpa using hlu2)
      (fun l hl => let ⟨l', hl', heq⟩ := List.mem_map.mp hl; heq ▸ VLevel.WF.inst hus) ht'
  | atomic h1 h2 ht =>
    exact .atomic (h1.instL us) (h2.instL us) (TypedDefEq.instL hus hpg ht)

/-- Context conversion along a type equality at binder `0` (proved via weakening
and `instN` at `.bvar 0`, requiring no conversion rule on contexts). -/
theorem StructConvStep.changeCtx {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs) {Γ : List LocalDecl} {A₁ A₂ B₁ B₂ : Expr} {u v : VLevel}
    (hA : TypedDefEq ext pg E eqs U safety Γ A₁ A₂ (.sort u))
    (hB : StructConvStep ext pg E eqs U safety (.cdecl A₁ :: Γ) B₁ B₂ v) :
    StructConvStep ext pg E eqs U safety (.cdecl A₂ :: Γ) B₁ B₂ v := by
  have hweak := hB.weakN closed (LiftCtx.succ (d := .cdecl A₁) (LiftCtx.one (d := .cdecl A₂)))
  have hvar : TypedHasType ext pg E eqs U safety (.cdecl A₂ :: Γ) (.bvar 0) A₁.lift :=
    .defeqDF (.symm (TypedDefEq.weak closed (.cdecl A₂) hA)) (.bvar .zeroC)
  have hinst := hweak.instN closed (d₀ := .cdecl A₁.lift) hvar .zero
  simpa only [liftN_inst_self] using hinst

theorem StructConvStep.symm {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs) {Γ : List LocalDecl} {T₁ T₂ : Expr} {u : VLevel}
    (h : StructConvStep ext pg E eqs U safety Γ T₁ T₂ u) :
    StructConvStep ext pg E eqs U safety Γ T₂ T₁ u := by
  induction h with
  | refl ht => exact .refl ht
  | forallE hA _ ihA ihB =>
    exact .forallE ihA (ihB.changeCtx closed hA.toTypedDefEq)
  | structApp hr hp hi1 hi2 hlu1 hlu2 hlwf ht =>
    exact .structApp hr hp hi2 hi1 hlu1 hlu2 hlwf (.symm ht)
  | atomic h1 h2 ht =>
    exact .atomic h2 h1 (.symm ht)

/-- Reflexive-transitive closure of `StructConvStep`. Notice intermediate steps
may live at distinct universe levels (erasing to `Check.Lift` via
`Check.Lift.of_sort` + `Check.Lift.trans` without any unique-typing assumption). -/
inductive StructConv (ext : Bool) (pg : ProjGuardPolicy) (E : Env)
    (eqs : Equation → Prop) (U : Nat) (safety : DefinitionSafety)
    (Γ : List LocalDecl) : Expr → Expr → Prop where
  | refl (T : Expr) : StructConv ext pg E eqs U safety Γ T T
  | step {T₁ T₂ T₃ : Expr} {u : VLevel} :
      StructConvStep ext pg E eqs U safety Γ T₁ T₂ u →
      StructConv ext pg E eqs U safety Γ T₂ T₃ →
      StructConv ext pg E eqs U safety Γ T₁ T₃

theorem StructConv.single {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    {Γ : List LocalDecl} {T₁ T₂ : Expr} {u : VLevel}
    (h : StructConvStep ext pg E eqs U safety Γ T₁ T₂ u) :
    StructConv ext pg E eqs U safety Γ T₁ T₂ :=
  .step h (.refl T₂)

theorem StructConv.trans {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    {Γ : List LocalDecl} {T₁ T₂ T₃ : Expr}
    (h₁ : StructConv ext pg E eqs U safety Γ T₁ T₂)
    (h₂ : StructConv ext pg E eqs U safety Γ T₂ T₃) :
    StructConv ext pg E eqs U safety Γ T₁ T₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

theorem StructConv.symm {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs) {Γ : List LocalDecl} {T₁ T₂ : Expr}
    (h : StructConv ext pg E eqs U safety Γ T₁ T₂) :
    StructConv ext pg E eqs U safety Γ T₂ T₁ := by
  induction h with
  | refl T => exact .refl T
  | step hs _ ih => exact ih.trans (.single (hs.symm closed))

theorem StructConv.toLift {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    {Γ : List LocalDecl} {T₁ T₂ : Expr}
    (h : StructConv ext pg E eqs U safety Γ T₁ T₂) :
    Check.Lift ext pg E eqs U safety Γ T₁ T₂ := by
  induction h with
  | refl T => exact Check.Lift.refl T
  | step hs _ ih => exact Check.Lift.trans (Check.Lift.of_sort hs.toTypedDefEq) ih

theorem StructConv.envMono {ext : Bool} {pg : ProjGuardPolicy} {E E' : Env}
    {eqs eqs' : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (hlk : ∀ {c ci}, E.lookup c = some ci → E'.lookup c = some ci)
    (heqs : ∀ df, eqs df → eqs' df)
    {Γ : List LocalDecl} {T₁ T₂ : Expr}
    (h : StructConv ext pg E eqs U safety Γ T₁ T₂) :
    StructConv ext pg E' eqs' U safety Γ T₁ T₂ := by
  induction h with
  | refl T => exact .refl T
  | step hs _ ih => exact .step (hs.envMono hlk heqs) ih

theorem StructConv.weakN {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs) {Γ Γ' : List LocalDecl} {n k : Nat}
    (W : LiftCtx n k Γ Γ') {T₁ T₂ : Expr}
    (h : StructConv ext pg E eqs U safety Γ T₁ T₂) :
    StructConv ext pg E eqs U safety Γ' (T₁.liftN n k) (T₂.liftN n k) := by
  induction h with
  | refl T => exact .refl _
  | step hs _ ih => exact .step (hs.weakN closed W) ih

theorem StructConv.instN {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs) {Γ₀ Γ₁ Γ : List LocalDecl} {d₀ : LocalDecl} {e₀ : Expr} {k : Nat}
    (h₀ : SubstFits ext pg E eqs U safety Γ₀ e₀ d₀) (W : InstCtx Γ₀ d₀ e₀ k Γ₁ Γ)
    {T₁ T₂ : Expr} (h : StructConv ext pg E eqs U safety Γ₁ T₁ T₂) :
    StructConv ext pg E eqs U safety Γ (T₁.inst e₀ k) (T₂.inst e₀ k) := by
  induction h with
  | refl T => exact .refl _
  | step hs _ ih => exact .step (hs.instN closed h₀ W) ih

theorem StructConv.inst_cdecl {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs) {Γ : List LocalDecl} {A a T₁ T₂ : Expr}
    (ha : TypedHasType ext pg E eqs U safety Γ a A)
    (h : StructConv ext pg E eqs U safety (.cdecl A :: Γ) T₁ T₂) :
    StructConv ext pg E eqs U safety Γ (T₁.inst a 0) (T₂.inst a 0) :=
  h.instN closed (d₀ := .cdecl A) ha .zero

theorem StructConv.instL {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U U' : Nat} {safety : DefinitionSafety}
    {us : List VLevel} (hus : ∀ u ∈ us, u.WF U')
    (hpg : ext = true → ProjGuardStable pg us)
    {Γ : List LocalDecl} {T₁ T₂ : Expr}
    (h : StructConv ext pg E eqs U safety Γ T₁ T₂) :
    StructConv ext pg E eqs U' safety (Γ.map (LocalDecl.instL us)) (T₁.instL us) (T₂.instL us) := by
  induction h with
  | refl T => exact .refl _
  | step hs _ ih => exact .step (hs.instL hus hpg) ih

theorem StructConv.changeCtx {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs) {Γ : List LocalDecl} {A₁ A₂ B₁ B₂ : Expr}
    (hA : StructConv ext pg E eqs U safety Γ A₁ A₂)
    (hB : StructConv ext pg E eqs U safety (.cdecl A₁ :: Γ) B₁ B₂) :
    StructConv ext pg E eqs U safety (.cdecl A₂ :: Γ) B₁ B₂ := by
  induction hA with
  | refl _ => exact hB
  | step hs _ ih =>
    apply ih
    clear ih
    induction hB with
    | refl T => exact .refl T
    | step hbs _ ihb => exact .step (hbs.changeCtx closed hs.toTypedDefEq) ihb

/-- Exact inversion of `StructConv` at a `∀`-type (NO Pi-injectivity axiom!). -/
theorem StructConv.forallE_left {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs) {Γ : List LocalDecl} {T₁ T₂ : Expr}
    (h : StructConv ext pg E eqs U safety Γ T₁ T₂) :
    ∀ {A₁ B₁ : Expr}, T₁ = .forallE A₁ B₁ →
      ∃ A₂ B₂, T₂ = .forallE A₂ B₂ ∧
        StructConv ext pg E eqs U safety Γ A₁ A₂ ∧
        StructConv ext pg E eqs U safety (.cdecl A₁ :: Γ) B₁ B₂ := by
  induction h with
  | refl T =>
    intro A₁ B₁ heq; subst heq
    exact ⟨A₁, B₁, rfl, .refl A₁, .refl B₁⟩
  | step hs _ ih =>
    intro A₁ B₁ heq
    cases hs with
    | refl _ => exact ih heq
    | forallE hA hB =>
      cases heq
      obtain ⟨A₃, B₃, rfl, hA', hB'⟩ := ih rfl
      refine ⟨A₃, B₃, rfl, .step hA hA',
        .step hB (StructConv.changeCtx closed (.single (hA.symm closed)) hB')⟩
    | structApp _ _ _ _ _ _ _ _ =>
      have hsp := congrArg (fun e => (Check.spine e []).1) heq
      rw [spine_const_appN] at hsp
      cases hsp
    | atomic h1 _ _ =>
      rw [heq] at h1
      exact absurd h1 (not_isRigidAtomicType_forallE A₁ B₁)

theorem StructConv.forallE_inv {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs) {Γ : List LocalDecl} {A₁ B₁ A₂ B₂ : Expr}
    (h : StructConv ext pg E eqs U safety Γ (.forallE A₁ B₁) (.forallE A₂ B₂)) :
    StructConv ext pg E eqs U safety Γ A₁ A₂ ∧
    StructConv ext pg E eqs U safety (.cdecl A₁ :: Γ) B₁ B₂ := by
  obtain ⟨A₂', B₂', heq, hA, hB⟩ := h.forallE_left closed rfl
  cases heq
  exact ⟨hA, hB⟩

/-- Exact inversion of `StructConv` at a single-constructor structure type
(NO type-constructor injectivity axiom!). -/
theorem StructConv.structApp_left {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    {Γ : List LocalDecl} {T₁ T₂ : Expr}
    (h : StructConv ext pg E eqs U safety Γ T₁ T₂) :
    ∀ {tn : Name} {r : Check.StructRec} {ls : List VLevel} {params idx₁ : List Expr},
      Check.structRec? E tn = some r →
      params.length = r.nP → idx₁.length = r.nI →
      T₁ = (Expr.const tn ls).appN (params ++ idx₁) →
      ∃ idx₂, idx₂.length = r.nI ∧ T₂ = (Expr.const tn ls).appN (params ++ idx₂) := by
  induction h with
  | refl T =>
    intro tn r ls params idx₁ _ _ hi1 heq
    exact ⟨idx₁, hi1, heq⟩
  | step hs _ ih =>
    intro tn r ls params idx₁ hr hp hi1 heq
    cases hs with
    | refl _ => exact ih hr hp hi1 heq
    | forallE _ _ =>
      have hsp := congrArg (fun e => (Check.spine e []).1) heq
      rw [spine_const_appN] at hsp
      cases hsp
    | @structApp _ tn' r' ls' params' idx₁' idx₂' hr' hp' hi1' hi2' _ _ _ _ =>
      have hsp := congrArg (fun e => Check.spine e []) heq
      rw [spine_const_appN, spine_const_appN] at hsp
      simp only [Prod.mk.injEq, Expr.const.injEq] at hsp
      obtain ⟨⟨rfl, rfl⟩, happ⟩ := hsp
      rw [hr] at hr'
      cases Option.some.inj hr'
      obtain ⟨rfl, _⟩ := List.append_inj happ (by omega)
      exact ih hr hp hi2' rfl
    | atomic h1 _ _ =>
      rw [heq] at h1
      exact absurd h1 (not_isRigidAtomicType_structApp hr ls (params ++ idx₁))

/-! ### `lamTel`, `GeneralFilling`, and 5-line substitution congruence -/

theorem GeneralFilling.weakN {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs) {Γ Γ' : List LocalDecl} {n k : Nat} (W : LiftCtx n k Γ Γ')
    {types values : List Expr}
    (hcl : ∀ (j : Nat) (hj : j < types.length),
      types[j].ClosedN (types.length - 1 - j))
    (fill : GeneralFilling ext pg E eqs U safety Γ types values) :
    GeneralFilling ext pg E eqs U safety Γ' types (values.map (·.liftN n k)) := by
  induction fill with
  | empty => exact .empty
  | @next domain v types values fillPrev hv ih =>
    have hdom_cl : domain.ClosedN values.length := by
      have h0 := hcl 0 (Nat.succ_pos _)
      simpa [fillPrev.size] using h0
    have hprev_cl : ∀ (j : Nat) (hj : j < types.length),
        types[j].ClosedN (types.length - 1 - j) := by
      intro j hj
      have h' := hcl (j + 1) (Nat.succ_lt_succ hj)
      simp only [List.length_cons, List.getElem_cons_succ, Nat.succ_sub_one] at h'
      rwa [show types.length - 1 - j = types.length - (j + 1) by omega]
    have hv' := TypedDefEq.weakN closed hv W
    rw [show k = k + 0 from rfl,
      substAll_liftN_closed values n k (j := 0) (by simpa using hdom_cl)] at hv'
    exact .next (ih hprev_cl) hv'

theorem GeneralFilling.instN {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs) {Γ₀ Γ₁ Γ : List LocalDecl} {d₀ : LocalDecl} {e₀ : Expr} {k : Nat}
    (h₀ : SubstFits ext pg E eqs U safety Γ₀ e₀ d₀) (W : InstCtx Γ₀ d₀ e₀ k Γ₁ Γ)
    {types values : List Expr}
    (hcl : ∀ (j : Nat) (hj : j < types.length),
      types[j].ClosedN (types.length - 1 - j))
    (fill : GeneralFilling ext pg E eqs U safety Γ₁ types values) :
    GeneralFilling ext pg E eqs U safety Γ types (values.map (·.inst e₀ k)) := by
  induction fill with
  | empty => exact .empty
  | @next domain v types values fillPrev hv ih =>
    have hdom_cl : domain.ClosedN values.length := by
      have h0 := hcl 0 (Nat.succ_pos _)
      simpa [fillPrev.size] using h0
    have hprev_cl : ∀ (j : Nat) (hj : j < types.length),
        types[j].ClosedN (types.length - 1 - j) := by
      intro j hj
      have h' := hcl (j + 1) (Nat.succ_lt_succ hj)
      simp only [List.length_cons, List.getElem_cons_succ, Nat.succ_sub_one] at h'
      rwa [show types.length - 1 - j = types.length - (j + 1) by omega]
    have hv' := TypedDefEq.instN closed h₀ hv W
    rw [show k = k + 0 from rfl,
      substAll_inst_closed values e₀ k (j := 0) (by simpa using hdom_cl)] at hv'
    exact .next (ih hprev_cl) hv'

theorem GeneralFilling.instL {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U U' : Nat} {safety : DefinitionSafety}
    {us : List VLevel} (hus : ∀ u ∈ us, u.WF U')
    (hpg : ext = true → ProjGuardStable pg us)
    {Γ : List LocalDecl} {types values : List Expr}
    (fill : GeneralFilling ext pg E eqs U safety Γ types values) :
    GeneralFilling ext pg E eqs U' safety (Γ.map (LocalDecl.instL us))
      (types.map (·.instL us)) (values.map (·.instL us)) := by
  induction fill with
  | empty => exact .empty
  | @next domain v types values _ hv ih =>
    have hv' := TypedDefEq.instL hus hpg hv
    rw [substAll_instL us values domain 0] at hv'
    exact .next ih hv'

theorem GeneralFilling.envMono {ext : Bool} {pg : ProjGuardPolicy} {E E' : Env}
    {eqs eqs' : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (hlk : ∀ {c ci}, E.lookup c = some ci → E'.lookup c = some ci)
    (heqs : ∀ df, eqs df → eqs' df)
    {Γ : List LocalDecl} {types values : List Expr}
    (fill : GeneralFilling ext pg E eqs U safety Γ types values) :
    GeneralFilling ext pg E' eqs' U safety Γ types values := by
  induction fill with
  | empty => exact .empty
  | next _ hv ih => exact .next ih (hv.envMono hlk heqs)

theorem FormedTelescope.envMono {ext : Bool} {pg : ProjGuardPolicy} {E E' : Env}
    {eqs eqs' : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (hlk : ∀ {c ci}, E.lookup c = some ci → E'.lookup c = some ci)
    (heqs : ∀ df, eqs df → eqs' df)
    {Δ₀ : List LocalDecl} {doms : List Expr} {lvls : List VLevel}
    (formed : FormedTelescope ext pg E eqs U safety Δ₀ doms lvls) :
    FormedTelescope ext pg E' eqs' U safety Δ₀ doms lvls where
  length_eq := formed.length_eq
  binder_formed k hk := (formed.binder_formed k hk).envMono hlk heqs

theorem FormedTelescope.prefixClosed {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs) {doms : List Expr} {lvls : List VLevel}
    (formed : FormedTelescope ext pg E eqs U safety [] doms lvls)
    {m : Nat} (hm : m ≤ doms.length) :
    ∀ (j : Nat) (hj : j < (telescopePrefix doms m).length),
      (telescopePrefix doms m)[j].ClosedN ((telescopePrefix doms m).length - 1 - j) := by
  intro j hj
  have hlen : (telescopePrefix doms m).length = m := telescopePrefix_length hm
  have hlt : m - 1 - j < doms.length := by omega
  have hget : (telescopePrefix doms m)[j] = doms[m - 1 - j] := by
    simp only [telescopePrefix, List.getElem_reverse, List.length_take, Nat.min_eq_left hm,
      List.getElem_take]
  rw [hget, hlen]
  exact formed.domClosedN_nil closed hlt

private theorem liftCtx_append_right (Γ : List LocalDecl) :
    ∀ (Δ : List LocalDecl), CtxClosed Δ → LiftCtx Γ.length Δ.length Δ (Δ ++ Γ)
  | [], _ => by simpa [List.append_nil] using LiftCtx.zero (Γ := []) Γ rfl
  | .cdecl T :: Δ', hcl => by
    simpa [LocalDecl.liftN, hcl.2.liftN_eq (Nat.le_refl _)] using
      LiftCtx.succ (d := .cdecl T) (liftCtx_append_right Γ Δ' hcl.1)
  | .ldecl T v :: Δ', hcl => by
    simpa [LocalDecl.liftN, hcl.2.1.liftN_eq (Nat.le_refl _),
      hcl.2.2.liftN_eq (Nat.le_refl _)] using
      LiftCtx.succ (d := .ldecl T v) (liftCtx_append_right Γ Δ' hcl.1)

/-- Forward typing of an iterated lambda `Expr.lamTel doms body` over a formed
telescope `doms`. -/
theorem lamTel_formed {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    {Δ₀ : List LocalDecl} {doms : List Expr} {lvls : List VLevel} {body B : Expr}
    (formed : FormedTelescope ext pg E eqs U safety Δ₀ doms lvls)
    (hbody : TypedHasType ext pg E eqs U safety
      (telescopePrefixCtx doms doms.length ++ Δ₀) body B) :
    TypedHasType ext pg E eqs U safety Δ₀ (Expr.lamTel doms body) (Expr.forallTel doms B) := by
  induction doms generalizing Δ₀ lvls with
  | nil => simpa using hbody
  | cons A ds ih =>
    cases lvls with
    | nil => cases formed.length_eq
    | cons l ls =>
      have hA : TypedHasType ext pg E eqs U safety Δ₀ A (.sort l) := by
        simpa using formed.binder_formed 0 (Nat.succ_pos _)
      have hrest : FormedTelescope ext pg E eqs U safety (.cdecl A :: Δ₀) ds ls :=
        { length_eq := Nat.succ.inj formed.length_eq
          binder_formed := fun j hj => by
            simpa only [telescopePrefixCtx_cons_succ, List.append_assoc,
              List.singleton_append, List.getElem_cons_succ] using
              formed.binder_formed (j + 1) (Nat.succ_lt_succ hj) }
      have hbody' : TypedHasType ext pg E eqs U safety
          (telescopePrefixCtx ds ds.length ++ (.cdecl A :: Δ₀)) body B := by
        simpa only [List.length_cons, telescopePrefixCtx_cons_succ, List.append_assoc,
          List.singleton_append] using hbody
      exact .lamDF hA (ih hrest hbody')

/-- Multi-step β-reduction of `(Expr.lamTel doms body).appN args` over an
**arbitrary** ambient context `Γ : List LocalDecl` (supporting `.ldecl`s). -/
theorem lamTel_appN_beta {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs) {Γ : List LocalDecl}
    {doms : List Expr} {lvls : List VLevel} {body B : Expr}
    (formed : FormedTelescope ext pg E eqs U safety [] doms lvls)
    (hbody : TypedHasType ext pg E eqs U safety
      (telescopePrefixCtx doms doms.length) body B)
    {args : List Expr}
    (fill : GeneralFilling ext pg E eqs U safety Γ
      (telescopePrefix doms doms.length) args.reverse) :
    TypedDefEq ext pg E eqs U safety Γ
      ((Expr.lamTel doms body).appN args)
      (body.substAll args.reverse 0)
      (B.substAll args.reverse 0) := by
  have hlen : args.length = doms.length := by
    have := fill.size
    simp only [telescopePrefix_length (Nat.le_refl _), List.length_reverse] at this
    exact this.symm
  -- Walk from outermost argument to innermost, maintaining the remaining tail `doms.drop k`
  suffices ∀ (k : Nat) (hk : k ≤ doms.length),
      TypedDefEq ext pg E eqs U safety Γ
        ((Expr.lamTel doms body).appN (args.take k))
        ((Expr.lamTel (doms.drop k) body).substAll (args.take k).reverse 0)
        ((Expr.forallTel (doms.drop k) B).substAll (args.take k).reverse 0) by
    have hfull := this doms.length (Nat.le_refl _)
    rw [List.take_of_length_le (by omega), List.drop_length, Expr.lamTel_nil,
      Expr.forallTel_nil] at hfull
    exact hfull
  -- Extract prefix fillings from `fill`
  have hprefix_fill : ∀ (k : Nat) (hk : k ≤ doms.length),
      GeneralFilling ext pg E eqs U safety Γ
        (telescopePrefix doms k) (args.take k).reverse := by
    intro k hk
    have hdrop : ∀ (m : Nat) (ts vs : List Expr),
        GeneralFilling ext pg E eqs U safety Γ ts vs →
        GeneralFilling ext pg E eqs U safety Γ (ts.drop m) (vs.drop m) := by
      intro m
      induction m with
      | zero => intro _ _ hf; exact hf
      | succ m ihm =>
        intro ts vs hf
        cases hf with
        | empty => exact .empty
        | next prev _ => exact ihm _ _ prev
    have h1 := hdrop (doms.length - k) _ _ fill
    have hts : (telescopePrefix doms doms.length).drop (doms.length - k) =
        telescopePrefix doms k := by
      simp only [telescopePrefix, List.take_length, ← List.reverse_take]
    have hvs : args.reverse.drop (doms.length - k) = (args.take k).reverse := by
      rw [← hlen, ← List.reverse_take]
    rwa [hts, hvs] at h1
  intro k hk
  induction k with
  | zero =>
    simp only [List.take_zero, Expr.appN_nil, List.drop_zero, List.reverse_nil,
      Expr.substAll_nil, Expr.liftN_zero]
    exact TypedDefEq.weak0 closed (lamTel_formed formed (by simpa using hbody)) Γ
  | succ k ih =>
    have hlt : k < doms.length := Nat.lt_of_succ_le hk
    have hlt_a : k < args.length := hlen ▸ hlt
    have hprev := ih (Nat.le_of_lt hlt)
    have htake : args.take (k + 1) = args.take k ++ [args[k]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt_a]; rfl
    have hdrop : doms.drop k = doms[k] :: doms.drop (k + 1) := List.drop_eq_getElem_cons hlt
    rw [htake, Expr.appN_append, Expr.appN_cons, Expr.appN_nil]
    rw [hdrop, Expr.lamTel_cons, Expr.forallTel_cons, Expr.substAll, Expr.substAll] at hprev
    have hfill_k1 := hprefix_fill (k + 1) hk
    rw [telescopePrefix_succ hlt, htake, List.reverse_append, List.reverse_singleton,
      List.singleton_append] at hfill_k1
    cases hfill_k1 with
    | next hfill_k harg_k =>
      have happ := TypedDefEq.appDF hprev harg_k
      -- Build typing of the inner `lamTel` body under `cdecl doms[k]`
      have hformed_tail : FormedTelescope ext pg E eqs U safety
          (telescopePrefixCtx doms (k + 1)) (doms.drop (k + 1)) (lvls.drop (k + 1)) :=
        { length_eq := by simp [formed.length_eq]
          binder_formed := fun j hj => by
            have hj' : k + 1 + j < doms.length := by simp at hj; omega
            have hstep := formed.binder_formed (k + 1 + j) hj'
            have hctx : telescopePrefixCtx (doms.drop (k + 1)) j ++
                telescopePrefixCtx doms (k + 1) =
                telescopePrefixCtx doms (k + 1 + j) ++ [] := by
              simp only [List.append_nil, telescopePrefixCtx, ← List.map_append, telescopePrefix,
                ← List.reverse_append]
              congr 2
              exact (List.take_add (l := doms) (i := k + 1) (j := j)).symm
            rw [hctx]
            simpa [List.getElem_drop] using hstep }
      have hbody_tail : TypedHasType ext pg E eqs U safety
          (telescopePrefixCtx (doms.drop (k + 1)) (doms.drop (k + 1)).length ++
            telescopePrefixCtx doms (k + 1)) body B := by
        have hctx : telescopePrefixCtx (doms.drop (k + 1)) (doms.drop (k + 1)).length ++
            telescopePrefixCtx doms (k + 1) = telescopePrefixCtx doms doms.length := by
          simp only [telescopePrefixCtx, ← List.map_append, telescopePrefix, ← List.reverse_append,
            List.take_length]
          congr 2
          exact List.take_append_drop (k + 1) doms
        rw [hctx]; exact hbody
      have hlam_k1 := lamTel_formed hformed_tail hbody_tail
      rw [telescopePrefixCtx_succ hlt] at hlam_k1
      have hbeta_sub : TypedHasType ext pg E eqs U safety
          (.cdecl (doms[k].substAll (args.take k).reverse 0) :: Γ)
          ((Expr.lamTel (doms.drop (k + 1)) body).substAll (args.take k).reverse 0 1)
          ((Expr.forallTel (doms.drop (k + 1)) B).substAll (args.take k).reverse 0 1) := by
        have hcl_ctx : CtxClosed (telescopePrefixCtx doms (k + 1)) :=
          formed.ctxClosed_nil closed hk
        have hlam_w := TypedDefEq.weakN closed hlam_k1
          (by simpa only [telescopePrefixCtx_succ hlt] using liftCtx_append_right Γ _ hcl_ctx)
        obtain ⟨h1, _, h3⟩ := TypedDefEq.closedN closed hlam_k1
          (by simpa only [← telescopePrefixCtx_succ hlt] using hcl_ctx)
        rw [h1.liftN_eq (Nat.le_refl _), h3.liftN_eq (Nat.le_refl _)] at hlam_w
        have hsub := hfill_k.substitute closed (before := [doms[k]])
          (by simpa [telescopePrefixCtx] using hlam_w)
        simpa [ProductFormation.under] using hsub
      have hbeta := TypedDefEq.beta hbeta_sub harg_k
      have hres := TypedDefEq.trans happ hbeta
      simpa only [List.reverse_append, List.reverse_singleton, List.singleton_append,
        Expr.substAll_cons] using hres

/-- **5-line substitution congruence for `TypedDefEq` types:**
if `Γ ⊢ x₁ ≡ x₂ : D`, `Γ ⊢ D : Sort u`, and `D :: Γ ⊢ B : Sort v`, then
`Γ ⊢ B[x₁] ≡ B[x₂] : Sort v`. Zero unique typing, zero axioms! -/
theorem typedDefEq_inst_congr {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    {Γ : List LocalDecl} {D B x₁ x₂ : Expr} {u v : VLevel}
    (hD : TypedHasType ext pg E eqs U safety Γ D (.sort u))
    (hB : TypedHasType ext pg E eqs U safety (.cdecl D :: Γ) B (.sort v))
    (hx : TypedDefEq ext pg E eqs U safety Γ x₁ x₂ D) :
    TypedDefEq ext pg E eqs U safety Γ (B.inst x₁ 0) (B.inst x₂ 0) (.sort v) := by
  have hx₁ : TypedHasType ext pg E eqs U safety Γ x₁ D := .trans hx (.symm hx)
  have hx₂ : TypedHasType ext pg E eqs U safety Γ x₂ D := .trans (.symm hx) hx
  have hlam : TypedHasType ext pg E eqs U safety Γ (.lam D B) (.forallE D (.sort v)) :=
    .lamDF hD hB
  have happ : TypedDefEq ext pg E eqs U safety Γ
      (.app (.lam D B) x₁) (.app (.lam D B) x₂) (.sort v) := .appDF hlam hx
  exact .trans (.symm (.beta hB hx₁)) (.trans happ (.beta hB hx₂))

/-- Simultaneous substitution congruence over a formed telescope via `lamTel` +
`appDF` + `lamTel_appN_beta`. -/
theorem typedDefEq_substAll_congr {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs) {Γ : List LocalDecl}
    {doms : List Expr} {lvls : List VLevel} {C : Expr} {lC : VLevel}
    (formed : FormedTelescope ext pg E eqs U safety [] doms lvls)
    (hC : TypedHasType ext pg E eqs U safety (telescopePrefixCtx doms doms.length) C (.sort lC))
    {as bs : List Expr}
    (hlena : as.length = doms.length) (hlenb : bs.length = doms.length)
    (heq : ∀ (k : Nat) (hk : k < doms.length),
      TypedDefEq ext pg E eqs U safety Γ
        (as[k]'(hlena.symm ▸ hk)) (bs[k]'(hlenb.symm ▸ hk))
        (doms[k].substAll (as.take k).reverse 0)) :
    TypedDefEq ext pg E eqs U safety Γ
      (C.substAll as.reverse 0) (C.substAll bs.reverse 0) (.sort lC) := by
  -- Simultaneously prove prefix fillings for `as` and `bs`, and `F.appN (as.take k) ≡ F.appN (bs.take k)`
  have hF : TypedHasType ext pg E eqs U safety Γ
      (Expr.lamTel doms C) (Expr.forallTel doms (.sort lC)) :=
    TypedDefEq.weak0 closed (lamTel_formed formed (by simpa using hC)) Γ
  have hmain : ∀ (k : Nat) (hk : k ≤ doms.length),
      GeneralFilling ext pg E eqs U safety Γ (telescopePrefix doms k) (as.take k).reverse ∧
      GeneralFilling ext pg E eqs U safety Γ (telescopePrefix doms k) (bs.take k).reverse ∧
      TypedDefEq ext pg E eqs U safety Γ
        ((Expr.lamTel doms C).appN (as.take k))
        ((Expr.lamTel doms C).appN (bs.take k))
        ((Expr.forallTel (doms.drop k) (.sort lC)).substAll (as.take k).reverse 0) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨.empty, .empty, ?_⟩
      simpa only [List.take_zero, Expr.appN_nil, List.drop_zero, List.reverse_nil,
        Expr.substAll_nil, Expr.liftN_zero] using hF
    | succ k ih =>
      have hlt : k < doms.length := Nat.lt_of_succ_le hk
      obtain ⟨hfa, hfb, happ⟩ := ih (Nat.le_of_lt hlt)
      have hta : as.take (k + 1) = as.take k ++ [as[k]'(hlena.symm ▸ hlt)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (hlena.symm ▸ hlt)]; rfl
      have htb : bs.take (k + 1) = bs.take k ++ [bs[k]'(hlenb.symm ▸ hlt)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (hlenb.symm ▸ hlt)]; rfl
      have hdrop : doms.drop k = doms[k] :: doms.drop (k + 1) := List.drop_eq_getElem_cons hlt
      rw [hdrop, Expr.forallTel_cons, Expr.substAll] at happ
      have hab_k := heq k hlt
      have ha_k : TypedHasType ext pg E eqs U safety Γ
          (as[k]'(hlena.symm ▸ hlt)) (doms[k].substAll (as.take k).reverse 0) :=
        .trans hab_k (.symm hab_k)
      have hb_k_at_a : TypedHasType ext pg E eqs U safety Γ
          (bs[k]'(hlenb.symm ▸ hlt)) (doms[k].substAll (as.take k).reverse 0) :=
        .trans (.symm hab_k) hab_k
      -- Convert `doms[k][as.take k] ≡ doms[k][bs.take k]` via `lamTel` over `doms.take k`!
      have hformed_k : FormedTelescope ext pg E eqs U safety [] (doms.take k) (lvls.take k) :=
        { length_eq := by simp [formed.length_eq]
          binder_formed := fun j hj => by
            have hj' : j < k := by simp [Nat.min_eq_left (Nat.le_of_lt hlt)] at hj; exact hj
            have hj'' : j < doms.length := Nat.lt_trans hj' hlt
            have hstep := formed.binder_formed j hj''
            have hpre : telescopePrefixCtx (doms.take k) j = telescopePrefixCtx doms j := by
              simp [telescopePrefixCtx, telescopePrefix, List.take_take, Nat.min_eq_left (Nat.le_of_lt hj')]
            simpa [hpre, List.getElem_take] using hstep }
      have hdomk_ty : TypedHasType ext pg E eqs U safety
          (telescopePrefixCtx (doms.take k) (doms.take k).length)
          doms[k] (.sort (lvls[k]'(formed.length_eq ▸ hlt))) := by
        have hpre : telescopePrefixCtx (doms.take k) (doms.take k).length =
            telescopePrefixCtx doms k := by
          simp [telescopePrefixCtx, telescopePrefix, List.length_take,
            Nat.min_eq_left (Nat.le_of_lt hlt), List.take_take]
        rw [hpre]
        simpa using formed.binder_formed k hlt
      have hF_dom : TypedHasType ext pg E eqs U safety Γ
          (Expr.lamTel (doms.take k) doms[k])
          (Expr.forallTel (doms.take k) (.sort (lvls[k]'(formed.length_eq ▸ hlt)))) :=
        TypedDefEq.weak0 closed (lamTel_formed hformed_k (by simpa using hdomk_ty)) Γ
      have hdom_app_eq : ∀ (m : Nat) (hm : m ≤ k),
          TypedDefEq ext pg E eqs U safety Γ
            ((Expr.lamTel (doms.take k) doms[k]).appN (as.take m))
            ((Expr.lamTel (doms.take k) doms[k]).appN (bs.take m))
            ((Expr.forallTel ((doms.take k).drop m) (.sort (lvls[k]'(formed.length_eq ▸ hlt)))).substAll
              (as.take m).reverse 0) := by
        intro m hm
        induction m with
        | zero =>
          simpa only [List.take_zero, Expr.appN_nil, List.drop_zero, List.reverse_nil,
            Expr.substAll_nil, Expr.liftN_zero] using hF_dom
        | succ m ihm =>
          have hmlt : m < k := Nat.lt_of_succ_le hm
          have hmlt' : m < doms.length := Nat.lt_trans hmlt hlt
          have hpm := ihm (Nat.le_of_lt hmlt)
          have hdropm : (doms.take k).drop m = doms[m] :: (doms.take k).drop (m + 1) := by
            rw [List.drop_eq_getElem_cons (by simp [Nat.min_eq_left (Nat.le_of_lt hlt)]; omega)]
            simp
          rw [hdropm, Expr.forallTel_cons, Expr.substAll] at hpm
          have htam : as.take (m + 1) = as.take m ++ [as[m]'(hlena.symm ▸ hmlt')] := by
            rw [List.take_add_one, List.getElem?_eq_getElem (hlena.symm ▸ hmlt')]; rfl
          have htbm : bs.take (m + 1) = bs.take m ++ [bs[m]'(hlenb.symm ▸ hmlt')] := by
            rw [List.take_add_one, List.getElem?_eq_getElem (hlenb.symm ▸ hmlt')]; rfl
          rw [htam, htbm, Expr.appN_append, Expr.appN_cons, Expr.appN_nil,
            Expr.appN_append, Expr.appN_cons, Expr.appN_nil]
          have := TypedDefEq.appDF hpm (heq m hmlt')
          simpa only [List.reverse_append, List.reverse_singleton, List.singleton_append,
            Expr.substAll_cons] using this
      have hdom_app := hdom_app_eq k (Nat.le_refl k)
      rw [List.drop_eq_nil_iff.mpr (by simp; omega)] at hdom_app
      simp only [Expr.forallTel_nil, Expr.substAll] at hdom_app
      have hpre_eq : telescopePrefix (doms.take k) (doms.take k).length = telescopePrefix doms k := by
        simp [telescopePrefix, List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt), List.take_take]
      have hbeta_a := lamTel_appN_beta closed hformed_k hdomk_ty (args := as.take k) (by rwa [hpre_eq])
      have hbeta_b := lamTel_appN_beta closed hformed_k hdomk_ty (args := bs.take k) (by rwa [hpre_eq])
      simp only [Expr.substAll] at hbeta_a hbeta_b
      have hdom_conv : TypedDefEq ext pg E eqs U safety Γ
          (doms[k].substAll (as.take k).reverse 0)
          (doms[k].substAll (bs.take k).reverse 0)
          (.sort (lvls[k]'(formed.length_eq ▸ hlt))) :=
        .trans (.symm hbeta_a) (.trans hdom_app hbeta_b)
      have hb_k : TypedHasType ext pg E eqs U safety Γ
          (bs[k]'(hlenb.symm ▸ hlt)) (doms[k].substAll (bs.take k).reverse 0) :=
        .defeqDF hdom_conv hb_k_at_a
      refine ⟨?_, ?_, ?_⟩
      · rw [telescopePrefix_succ hlt, hta, List.reverse_append, List.reverse_singleton,
          List.singleton_append]
        exact .next hfa ha_k
      · rw [telescopePrefix_succ hlt, htb, List.reverse_append, List.reverse_singleton,
          List.singleton_append]
        exact .next hfb hb_k
      · rw [hta, htb, Expr.appN_append, Expr.appN_cons, Expr.appN_nil,
          Expr.appN_append, Expr.appN_cons, Expr.appN_nil]
        have := TypedDefEq.appDF happ hab_k
        simpa only [List.reverse_append, List.reverse_singleton, List.singleton_append,
          Expr.substAll_cons] using this
  obtain ⟨hfa, hfb, happ⟩ := hmain doms.length (Nat.le_refl _)
  rw [List.take_of_length_le (by omega)] at hfa
  rw [List.take_of_length_le (by omega)] at hfb
  rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega),
    List.drop_length, Expr.forallTel_nil, Expr.substAll] at happ
  have hba := lamTel_appN_beta closed formed hC hfa
  have hbb := lamTel_appN_beta closed formed hC hfb
  simp only [Expr.substAll] at hba hbb
  exact .trans (.symm hba) (.trans happ hbb)

/-! ### Structure projection field type and `projLiteral_of_formed` -/

/-- Substitution environment for field `i` of a projection `.proj tn i s`
(newest binder first: `[.proj tn (i-1) s, ..., .proj tn 0 s, params[nP-1], ..., params[0]]`). -/
def projEnv (params : List Expr) (tn : Name) (s : Expr) (i : Nat) : List Expr :=
  ((List.range i).map fun j => Expr.proj tn j s).reverse ++ params.reverse

theorem projEnv_length (params : List Expr) (tn : Name) (s : Expr) (i : Nat) :
    (projEnv params tn s i).length = i + params.length := by
  simp [projEnv]

/-- The inferred type of `.proj tn i s` along constructor `r`'s literal telescope. -/
def projFieldType (r : Check.StructRec) (ls : List VLevel) (params : List Expr)
    (tn : Name) (s : Expr) (i : Nat) : Expr :=
  ((r.ΔC.getD (r.nP + i) (.sort .zero)).instL ls).substAll (projEnv params tn s i) 0

/-- Transferability of field types up to `i` for structure `r`: every field `j ≤ i`
is either non-dependent on earlier fields `0 .. j-1` (the universal case for
non-dependent structures like `Prod`, `PProd`, `Point`, even with higher-order
or nested-structure fields) OR has a rigidly atomic type (supporting dependent
structures into `Nat`, `Bool`, `Vec`, etc.). -/
def FieldTypeTransferable (E : Env) (r : Check.StructRec) (i : Nat) : Prop :=
  ∀ j ≤ i, (hj : r.nP + j < r.ΔC.length) →
    (∀ k < j, (r.ΔC[r.nP + j]'hj).hasLooseBVar k = false) ∨
    isRigidAtomicType E (r.ΔC[r.nP + j]'hj)

theorem FieldTypeTransferable.envMono {E E' : Env}
    (hlk : ∀ {c ci}, E.lookup c = some ci → E'.lookup c = some ci)
    {r : Check.StructRec} {i : Nat} (h : FieldTypeTransferable E r i) :
    FieldTypeTransferable E' r i :=
  fun j hj hlt => (h j hj hlt).elim Or.inl (fun ha => Or.inr (ha.envMono hlk))

theorem projFieldType_eq_of_no_loose {r : Check.StructRec} {ls : List VLevel}
    {params : List Expr} {tn : Name} {s₁ s₂ : Expr} {i : Nat}
    (hlt : r.nP + i < r.ΔC.length)
    (hno : ∀ k < i, (r.ΔC[r.nP + i]'hlt).hasLooseBVar k = false) :
    projFieldType r ls params tn s₁ i = projFieldType r ls params tn s₂ i := by
  unfold projFieldType projEnv
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  apply substAll_append_indep (by simp)
  intro k hk
  simp only [List.length_reverse, List.length_map, List.length_range] at hk
  rw [Expr.hasLooseBVar_instL]
  exact hno k hk

theorem projFieldType_liftN {r : Check.StructRec} {ls : List VLevel}
    {params : List Expr} {tn : Name} {s : Expr} {i n k : Nat}
    (hp : params.length = r.nP) (hlt : r.nP + i < r.ΔC.length)
    (hcl : (r.ΔC[r.nP + i]'hlt).ClosedN (r.nP + i)) :
    (projFieldType r ls params tn s i).liftN n k =
      projFieldType r ls (params.map (·.liftN n k)) tn (s.liftN n k) i := by
  unfold projFieldType projEnv
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  have hcl' : ((r.ΔC[r.nP + i]'hlt).instL ls).ClosedN
      ((((List.range i).map fun j => Expr.proj tn j s).reverse ++ params.reverse).length + 0) := by
    simpa [hp, Nat.add_comm] using hcl.instL ls
  rw [show k = k + 0 from rfl, substAll_liftN_closed _ n k hcl']
  simp [List.map_append, List.map_reverse, List.map_map, Function.comp_def, Expr.liftN]

theorem projFieldType_inst {r : Check.StructRec} {ls : List VLevel}
    {params : List Expr} {tn : Name} {s x : Expr} {i k : Nat}
    (hp : params.length = r.nP) (hlt : r.nP + i < r.ΔC.length)
    (hcl : (r.ΔC[r.nP + i]'hlt).ClosedN (r.nP + i)) :
    (projFieldType r ls params tn s i).inst x k =
      projFieldType r ls (params.map (·.inst x k)) tn (s.inst x k) i := by
  unfold projFieldType projEnv
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  have hcl' : ((r.ΔC[r.nP + i]'hlt).instL ls).ClosedN
      ((((List.range i).map fun j => Expr.proj tn j s).reverse ++ params.reverse).length + 0) := by
    simpa [hp, Nat.add_comm] using hcl.instL ls
  rw [show k = k + 0 from rfl, substAll_inst_closed _ x k hcl']
  simp [List.map_append, List.map_reverse, List.map_map, Function.comp_def, Expr.inst]

theorem projFieldType_instL {r : Check.StructRec} {ls us : List VLevel}
    {params : List Expr} {tn : Name} {s : Expr} {i : Nat} :
    (projFieldType r ls params tn s i).instL us =
      projFieldType r (ls.map (VLevel.inst us)) (params.map (·.instL us)) tn (s.instL us) i := by
  unfold projFieldType projEnv
  rw [substAll_instL, Expr.instL_instL]
  simp [List.map_append, List.map_reverse, List.map_map, Function.comp_def, Expr.instL]

/-- Canonical literal telescope walk lists for `TypedDefEq.projLiteral` and
`TypedDefEq.projBeta`: given `doms`, `body`, and `xs` (length `m ≤ doms.length`),
produces the `m + 1` intermediate types, `m` step domains, and `m` step bodies. -/
private def telWalkTys (doms : List Expr) (body : Expr) (xs : List Expr) (m : Nat) : List Expr :=
  (List.range (m + 1)).map fun k =>
    (Expr.forallTel (doms.drop k) body).substAll (xs.take k).reverse 0

private def telWalkDoms (doms : List Expr) (xs : List Expr) (m : Nat) : List Expr :=
  (List.range m).map fun k =>
    (doms.getD k (.sort .zero)).substAll (xs.take k).reverse 0

private def telWalkBodies (doms : List Expr) (body : Expr) (xs : List Expr) (m : Nat) : List Expr :=
  (List.range m).map fun k =>
    (Expr.forallTel (doms.drop (k + 1)) body).substAll (xs.take k).reverse 0 1

private theorem telWalk_specs (doms : List Expr) (body : Expr) (xs : List Expr) (m : Nat)
    (hmd : m ≤ doms.length) (hmx : m ≤ xs.length) :
    (telWalkTys doms body xs m).length = m + 1 ∧
    (telWalkDoms doms xs m).length = m ∧
    (telWalkBodies doms body xs m).length = m ∧
    (telWalkTys doms body xs m)[0]? = some (Expr.forallTel doms body) ∧
    (∀ k : Fin m,
      (telWalkTys doms body xs m)[k.val]? = some (.forallE
        ((telWalkDoms doms xs m).getD k.val (.sort .zero))
        ((telWalkBodies doms body xs m).getD k.val (.sort .zero)))) ∧
    (∀ k : Fin m,
      (telWalkTys doms body xs m)[k.val + 1]? = some
        (((telWalkBodies doms body xs m).getD k.val (.sort .zero)).inst
          (xs.getD k.val (.sort .zero)) 0)) := by
  refine ⟨by simp [telWalkTys], by simp [telWalkDoms], by simp [telWalkBodies], ?_, ?_, ?_⟩
  · simp [telWalkTys, Expr.substAll_nil, Expr.liftN_zero]
  · intro ⟨k, hk⟩
    have hkd : k < doms.length := Nat.lt_of_lt_of_le hk hmd
    simp only [telWalkTys, telWalkDoms, telWalkBodies, List.getElem?_map,
      List.getElem?_range (Nat.lt_succ_of_lt hk), Option.map_some, List.getD_eq_getElem?_getD,
      List.getElem?_range hk, Option.getD_some, List.getElem?_eq_getElem hkd]
    rw [List.drop_eq_getElem_cons hkd, Expr.forallTel_cons, Expr.substAll]
  · intro ⟨k, hk⟩
    have hkx : k < xs.length := Nat.lt_of_lt_of_le hk hmx
    simp only [telWalkTys, telWalkBodies, List.getElem?_map,
      List.getElem?_range (Nat.succ_lt_succ hk), Option.map_some, List.getD_eq_getElem?_getD,
      List.getElem?_range hk, Option.getD_some, List.getElem?_eq_getElem hkx]
    rw [List.take_add_one, List.getElem?_eq_getElem hkx, Option.toList_some,
      List.reverse_append, List.reverse_singleton, List.singleton_append, Expr.substAll_cons]

/-- **One-shot projection typing and congruence from `FormedTelescope`:**
given a non-`Prop` structure `r`, formed instantiated constructor telescope
`r.ΔC.map (·.instL ls)`, typed parameters, and `Γ ⊢ s₁ ≡ s₂ : T.{ls} params indices`,
simultaneously establishes:
1. `GeneralFilling` of the first `r.nP + i` constructor domains by
   `projEnv params tn s₁ i`, AND
2. `TypedDefEq Γ (.proj tn i s₁) (.proj tn i s₂) (projFieldType r ls params tn s₁ i)`
for every `i < r.nF` — using ZERO unique typing! -/
theorem projLiteral_of_formed {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs) {Γ : List LocalDecl}
    {tn : Name} {r : Check.StructRec} {ls : List VLevel}
    {params indices : List Expr} {s₁ s₂ : Expr} {lvls : List VLevel}
    (hext : ext = true)
    (hr : Check.structRec? E tn = some r)
    (hparams : params.length = r.nP) (hindices : indices.length = r.nI)
    (hls1 : ls.length = r.indU) (hls2 : ls.length = r.ctorU)
    (hlsScope : ∀ l ∈ ls, l.WF U) (hctorScope : r.ctorTy.LevelWF r.ctorU)
    (hnp : projStructNeverProp pg (r.lT.inst ls))
    (formed : FormedTelescope ext pg E eqs U safety [] (r.ΔC.map (·.instL ls)) lvls)
    (hsort : TypedHasType ext pg E eqs U safety Γ
      ((Expr.const tn ls).appN (params ++ indices)) (.sort (r.lT.inst ls)))
    (hs : TypedDefEq ext pg E eqs U safety Γ s₁ s₂ ((Expr.const tn ls).appN (params ++ indices)))
    (hparamFill : GeneralFilling ext pg E eqs U safety Γ
      (telescopePrefix (r.ΔC.map (·.instL ls)) r.nP) params.reverse) :
    ∀ (i : Nat), i < r.nF →
      GeneralFilling ext pg E eqs U safety Γ
        (telescopePrefix (r.ΔC.map (·.instL ls)) (r.nP + i)) (projEnv params tn s₁ i) ∧
      TypedDefEq ext pg E eqs U safety Γ
        (.proj tn i s₁) (.proj tn i s₂) (projFieldType r ls params tn s₁ i) := by
  obtain ⟨nN, allNms, isRefl, uInd, uCtor, htn, hctor, hΓT, hΔC⟩ := Check.structRec?_sound hr
  have hs₁ : TypedHasType ext pg E eqs U safety Γ s₁ ((Expr.const tn ls).appN (params ++ indices)) :=
    .trans hs (.symm hs)
  have hstep_all : ∀ (j : Nat), j ≤ r.nF →
      GeneralFilling ext pg E eqs U safety Γ
        (telescopePrefix (r.ΔC.map (·.instL ls)) (r.nP + j)) (projEnv params tn s₁ j) ∧
      (∀ (hji : j < r.nF),
        TypedDefEq ext pg E eqs U safety Γ
          (.proj tn j s₁) (.proj tn j s₂) (projFieldType r ls params tn s₁ j)) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨by simpa [projEnv] using hparamFill, fun h0 => ?_⟩
      -- Build `projLiteral` at `i = 0`
      let doms := r.ΔC.map (·.instL ls)
      let xs := params ++ (List.range 0).map fun k => Expr.proj tn k s₁
      have hdoms_len : doms.length = r.nP + r.nF := by simp [doms, hΔC]
      have hxs_len : xs.length = r.nP + 0 := by simp [xs, hparams]
      obtain ⟨hl1, hl2, hl3, hr0, hsteps, hnext⟩ :=
        telWalk_specs doms (r.BC.instL ls) xs (r.nP + 0) (by omega) (by omega)
      have hfin_lt : r.nP + 0 < doms.length := by omega
      have hfin : (telWalkTys doms (r.BC.instL ls) xs (r.nP + 0))[r.nP + 0]? =
          some (.forallE (projFieldType r ls params tn s₁ 0)
            ((Expr.forallTel (doms.drop (r.nP + 0 + 1)) (r.BC.instL ls)).substAll xs.reverse 0 1)) := by
        rw [telWalkTys, List.getElem?_map, List.getElem?_range (Nat.lt_succ_self (r.nP + 0)),
          Option.map_some]
        rw [List.drop_eq_getElem_cons hfin_lt, Expr.forallTel_cons, Expr.substAll,
          List.take_of_length_le (by omega)]
        congr 2
        unfold projFieldType projEnv
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        simp [doms, xs]
      have hfield_ty : TypedHasType ext pg E eqs U safety Γ
          (projFieldType r ls params tn s₁ 0)
          (.sort (lvls[r.nP + 0]'(formed.length_eq ▸ hfin_lt))) := by
        have hdom_f : TypedHasType ext pg E eqs U safety (telescopePrefixCtx doms (r.nP + 0))
            doms[r.nP + 0] (.sort (lvls[r.nP + 0]'(formed.length_eq ▸ hfin_lt))) := by
          simpa only [List.append_nil] using formed.binder_formed (r.nP + 0) hfin_lt
        have hctx_cl := formed.ctxClosed_nil closed (Nat.le_of_lt hfin_lt)
        have hw := TypedDefEq.weakN closed hdom_f (liftCtx_append_right Γ _ hctx_cl)
        have hcl_dom := formed.domClosedN_nil closed hfin_lt
        rw [telescopePrefixCtx_length (Nat.le_of_lt hfin_lt)] at hw
        rw [hcl_dom.liftN_eq (Nat.le_refl _)] at hw
        simp only [Expr.liftN] at hw
        have hsub := hparamFill.substitute_top closed (by simpa [telescopePrefixCtx] using hw)
        simpa [projFieldType, projEnv, doms, Expr.substAll, Nat.add_zero,
          List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : r.nP < r.ΔC.length)] using hsub
      exact TypedDefEq.projLiteral (ΓT := r.ΓT) (lT := r.lT) (ΔC := r.ΔC) (BC := r.BC)
        (rTys := telWalkTys doms (r.BC.instL ls) xs (r.nP + 0))
        (stepDoms := telWalkDoms doms xs (r.nP + 0))
        (stepBodies := telWalkBodies doms (r.BC.instL ls) xs (r.nP + 0))
        (finalBody := (Expr.forallTel (doms.drop (r.nP + 0 + 1)) (r.BC.instL ls)).substAll xs.reverse 0 1)
        (fieldLvl := lvls[r.nP + 0]'(formed.length_eq ▸ hfin_lt))
        hext htn hctor hΓT hΔC h0 hparams hindices hls1 hls2 hlsScope hctorScope
        hsort hs hl1 hl2 hl3
        (by simpa [doms, Expr.instL_forallTel] using hr0)
        hsteps hnext (fun _ _ hnot _ => absurd hnp hnot) hfin hfield_ty (Or.inl hnp)
    | succ j ih =>
      have hlt : j < r.nF := Nat.lt_of_succ_le hj
      obtain ⟨hfill_j, hproj_j⟩ := ih (Nat.le_of_lt hlt)
      have hproj_s₁ : TypedHasType ext pg E eqs U safety Γ
          (.proj tn j s₁) (projFieldType r ls params tn s₁ j) := by
        -- Apply `projLiteral` at `j` to `hs₁` (same proof as `hproj_j`, or take `.trans ... (.symm ...)`!)
        have hp := hproj_j hlt
        exact .trans hp (.symm hp)
      have hfill_j1 : GeneralFilling ext pg E eqs U safety Γ
          (telescopePrefix (r.ΔC.map (·.instL ls)) (r.nP + (j + 1))) (projEnv params tn s₁ (j + 1)) := by
        have hlt_d : r.nP + j < (r.ΔC.map (·.instL ls)).length := by simp [hΔC]; omega
        rw [show r.nP + (j + 1) = (r.nP + j) + 1 by omega, telescopePrefix_succ hlt_d]
        have henv : projEnv params tn s₁ (j + 1) = Expr.proj tn j s₁ :: projEnv params tn s₁ j := by
          simp [projEnv, List.range_succ]
        rw [henv]
        refine .next hfill_j ?_
        simpa [projFieldType, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : r.nP + j < r.ΔC.length)] using hproj_s₁
      refine ⟨hfill_j1, fun hji => ?_⟩
      let doms := r.ΔC.map (·.instL ls)
      let xs := params ++ (List.range (j + 1)).map fun k => Expr.proj tn k s₁
      have hdoms_len : doms.length = r.nP + r.nF := by simp [doms, hΔC]
      have hxs_len : xs.length = r.nP + (j + 1) := by simp [xs, hparams]
      obtain ⟨hl1, hl2, hl3, hr0, hsteps, hnext⟩ :=
        telWalk_specs doms (r.BC.instL ls) xs (r.nP + (j + 1)) (by omega) (by omega)
      have hfin_lt : r.nP + (j + 1) < doms.length := by omega
      have hfin : (telWalkTys doms (r.BC.instL ls) xs (r.nP + (j + 1)))[r.nP + (j + 1)]? =
          some (.forallE (projFieldType r ls params tn s₁ (j + 1))
            ((Expr.forallTel (doms.drop (r.nP + (j + 1) + 1)) (r.BC.instL ls)).substAll xs.reverse 0 1)) := by
        simp only [telWalkTys, List.getElem?_map, List.getElem?_range (Nat.lt_succ_self _),
          Option.map_some]
        rw [List.drop_eq_getElem_cons hfin_lt, Expr.forallTel_cons, Expr.substAll,
          List.take_of_length_le (by omega)]
        congr 2
        unfold projFieldType projEnv
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        simp [doms, xs, List.reverse_append]
      have hfield_ty : TypedHasType ext pg E eqs U safety Γ
          (projFieldType r ls params tn s₁ (j + 1))
          (.sort (lvls[r.nP + (j + 1)]'(formed.length_eq ▸ hfin_lt))) := by
        have hdom_f : TypedHasType ext pg E eqs U safety (telescopePrefixCtx doms (r.nP + (j + 1)))
            doms[r.nP + (j + 1)] (.sort (lvls[r.nP + (j + 1)]'(formed.length_eq ▸ hfin_lt))) := by
          simpa only [List.append_nil] using formed.binder_formed (r.nP + (j + 1)) hfin_lt
        have hctx_cl := formed.ctxClosed_nil closed (Nat.le_of_lt hfin_lt)
        have hw := TypedDefEq.weakN closed hdom_f (liftCtx_append_right Γ _ hctx_cl)
        have hcl_dom := formed.domClosedN_nil closed hfin_lt
        rw [telescopePrefixCtx_length (Nat.le_of_lt hfin_lt)] at hw
        rw [hcl_dom.liftN_eq (Nat.le_refl _)] at hw
        simp only [Expr.liftN] at hw
        have hsub := hfill_j1.substitute_top closed (by simpa [telescopePrefixCtx] using hw)
        simpa [projFieldType, projEnv, doms, Expr.substAll, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : r.nP + (j + 1) < r.ΔC.length)] using hsub
      exact TypedDefEq.projLiteral (ΓT := r.ΓT) (lT := r.lT) (ΔC := r.ΔC) (BC := r.BC)
        (rTys := telWalkTys doms (r.BC.instL ls) xs (r.nP + (j + 1)))
        (stepDoms := telWalkDoms doms xs (r.nP + (j + 1)))
        (stepBodies := telWalkBodies doms (r.BC.instL ls) xs (r.nP + (j + 1)))
        (finalBody := (Expr.forallTel (doms.drop (r.nP + (j + 1) + 1)) (r.BC.instL ls)).substAll xs.reverse 0 1)
        (fieldLvl := lvls[r.nP + (j + 1)]'(formed.length_eq ▸ hfin_lt))
        hext htn hctor hΓT hΔC hji hparams hindices hls1 hls2 hlsScope hctorScope
        hsort hs hl1 hl2 hl3
        (by simpa [doms, Expr.instL_forallTel] using hr0)
        hsteps hnext (fun _ _ hnot _ => absurd hnp hnot) hfin hfield_ty (Or.inl hnp)
  intro i hi
  obtain ⟨hf, hp⟩ := hstep_all i (Nat.le_of_lt hi)
  exact ⟨hf, hp hi⟩

/-! ### `FastTyped`: structural-conversion-disciplined typing judgment -/

/-- Structural-conversion-disciplined typing judgment for the fast-path WHNF
fragment. Every rule derives `TypedHasType` (`FastTyped.toTyped`), requires
**zero unique-typing assumption and zero Pi-injectivity postulate**, and
preserves `FastTyped` across every `leanFastStep` reduction. -/
inductive FastTyped (ext : Bool) (pg : ProjGuardPolicy) (E : Env)
    (eqs : Equation → Prop) (U : Nat) (safety : DefinitionSafety) :
    List LocalDecl → Expr → Expr → Prop where
  | bvar {Γ i A} :
      LocalTyLookup Γ i A →
      FastTyped ext pg E eqs U safety Γ (.bvar i) A
  | sort {Γ l} :
      l.WF U →
      FastTyped ext pg E eqs U safety Γ (.sort l) (.sort (.succ l))
  | const {Γ c ci ls} :
      E.lookup c = some ci →
      constAllowed safety ci →
      ci.type.LevelWF ci.uvars →
      (∀ l ∈ ls, l.WF U) →
      ls.length = ci.uvars →
      FastTyped ext pg E eqs U safety Γ (.const c ls) (ci.type.instL ls)
  | app {Γ f a A B} :
      FastTyped ext pg E eqs U safety Γ f (.forallE A B) →
      FastTyped ext pg E eqs U safety Γ a A →
      FastTyped ext pg E eqs U safety Γ (.app f a) (B.inst a 0)
  | lam {Γ A u b B} :
      FastTyped ext pg E eqs U safety Γ A (.sort u) →
      FastTyped ext pg E eqs U safety (.cdecl A :: Γ) b B →
      FastTyped ext pg E eqs U safety Γ (.lam A b) (.forallE A B)
  | forallE {Γ A u B v} :
      FastTyped ext pg E eqs U safety Γ A (.sort u) →
      FastTyped ext pg E eqs U safety (.cdecl A :: Γ) B (.sort v) →
      FastTyped ext pg E eqs U safety Γ (.forallE A B) (.sort (.imax u v))
  | letE {Γ A u v b B} :
      ext = true →
      FastTyped ext pg E eqs U safety Γ A (.sort u) →
      FastTyped ext pg E eqs U safety Γ v A →
      FastTyped ext pg E eqs U safety (.ldecl A v :: Γ) b B →
      FastTyped ext pg E eqs U safety Γ (.letE A v b) (B.inst v 0)
  | natLit {Γ n} :
      ext = true →
      E.lookup natName = some natInductInfo →
      TypedHasType ext pg E eqs U safety Γ (natLitToConstructor n) (.const natName []) →
      FastTyped ext pg E eqs U safety Γ (.lit (.natVal n)) (.const natName [])
  | strLit {Γ s} :
      ext = true →
      (∃ ci, E.lookup stringName = some ci ∧ constAllowed safety ci) →
      TypedHasType ext pg E eqs U safety Γ (strLitToConstructor s) (.const stringName []) →
      FastTyped ext pg E eqs U safety Γ (.lit (.strVal s)) (.const stringName [])
  | proj {Γ tn r ls params indices s i lvls} :
      ext = true →
      Check.structRec? E tn = some r →
      i < r.nF →
      params.length = r.nP →
      indices.length = r.nI →
      ls.length = r.indU →
      ls.length = r.ctorU →
      (∀ l ∈ ls, l.WF U) →
      r.ctorTy.LevelWF r.ctorU →
      projStructNeverProp pg (r.lT.inst ls) →
      FormedTelescope ext pg E eqs U safety [] (r.ΔC.map (·.instL ls)) lvls →
      FieldTypeTransferable E r i →
      TypedHasType ext pg E eqs U safety Γ
        ((Expr.const tn ls).appN (params ++ indices)) (.sort (r.lT.inst ls)) →
      FastTyped ext pg E eqs U safety Γ s ((Expr.const tn ls).appN (params ++ indices)) →
      GeneralFilling ext pg E eqs U safety Γ
        (telescopePrefix (r.ΔC.map (·.instL ls)) r.nP) params.reverse →
      FastTyped ext pg E eqs U safety Γ (.proj tn i s)
        (projFieldType r ls params tn s i)
  | conv {Γ e T₁ T₂ u} :
      FastTyped ext pg E eqs U safety Γ e T₁ →
      StructConvStep ext pg E eqs U safety Γ T₁ T₂ u →
      FastTyped ext pg E eqs U safety Γ e T₂

theorem FastTyped.conv_chain {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    {Γ : List LocalDecl} {e T₁ T₂ : Expr}
    (he : FastTyped ext pg E eqs U safety Γ e T₁)
    (hc : StructConv ext pg E eqs U safety Γ T₁ T₂) :
    FastTyped ext pg E eqs U safety Γ e T₂ := by
  induction hc with
  | refl _ => exact he
  | step hs _ ih => exact ih (.conv he hs)

/-- Every `FastTyped` judgment erases cleanly to Lean `Spec`'s `TypedHasType`. -/
theorem FastTyped.toTyped {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs) {Γ : List LocalDecl} {e A : Expr}
    (h : FastTyped ext pg E eqs U safety Γ e A) :
    TypedHasType ext pg E eqs U safety Γ e A := by
  induction h with
  | bvar hl => exact .bvar hl
  | sort hl => exact .sortDF hl hl rfl
  | const hc hall hwf hls hlen =>
    exact .constDF hc hall hwf hls hls hlen (forall₂_equiv_refl _)
  | app _ _ ihf iha => exact .appDF ihf iha
  | lam _ _ ihA ihb => exact .lamDF ihA ihb
  | forallE _ _ ihA ihB => exact .forallEDF ihA ihB
  | letE hext _ _ _ ihA ihv ihb => exact .letDF hext ihA ihv ihb
  | natLit hext hnat hctor =>
    have h := TypedDefEq.natLitDF hext hnat hctor
    exact .trans h (.symm h)
  | strLit hext hstr hctor =>
    have h := TypedDefEq.strLitDF hext hstr hctor
    exact .trans h (.symm h)
  | proj hext hr hi hp hind hls1 hls2 hlsScope hctorScope hnp formed _ hsort _ hfill ihs =>
    exact (projLiteral_of_formed closed hext hr hp hind hls1 hls2 hlsScope hctorScope
      hnp formed hsort ihs hfill _ hi).2
  | conv _ hs ihe => exact .defeqDF hs.toTypedDefEq ihe

theorem FastTyped.envMono {ext : Bool} {pg : ProjGuardPolicy} {E E' : Env}
    {eqs eqs' : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (hlk : ∀ {c ci}, E.lookup c = some ci → E'.lookup c = some ci)
    (heqs : ∀ df, eqs df → eqs' df)
    {Γ : List LocalDecl} {e A : Expr}
    (h : FastTyped ext pg E eqs U safety Γ e A) :
    FastTyped ext pg E' eqs' U safety Γ e A := by
  induction h with
  | bvar hl => exact .bvar hl
  | sort hl => exact .sort hl
  | const hc hall hwf hls hlen => exact .const (hlk hc) hall hwf hls hlen
  | app _ _ ihf iha => exact .app ihf iha
  | lam _ _ ihA ihb => exact .lam ihA ihb
  | forallE _ _ ihA ihB => exact .forallE ihA ihB
  | letE hext _ _ _ ihA ihv ihb => exact .letE hext ihA ihv ihb
  | natLit hext hnat hctor => exact .natLit hext (hlk hnat) (hctor.envMono hlk heqs)
  | strLit hext hstr hctor =>
    obtain ⟨ci, hci, hall⟩ := hstr
    exact .strLit hext ⟨ci, hlk hci, hall⟩ (hctor.envMono hlk heqs)
  | proj hext hr hi hp hind hls1 hls2 hlsScope hctorScope hnp formed htr hsort _ hfill ihs =>
    exact .proj hext (structRec?_mono hlk hr) hi hp hind hls1 hls2 hlsScope hctorScope
      hnp (FormedTelescope.envMono hlk heqs formed) (htr.envMono hlk) (hsort.envMono hlk heqs)
      ihs (GeneralFilling.envMono hlk heqs hfill)
  | conv _ hs ihe => exact .conv ihe (hs.envMono hlk heqs)

/-- Closedness of an expression is preserved backward across `instL`. -/
private theorem closedN_of_instL {e : Expr} {ls : List VLevel} {k : Nat}
    (h : (e.instL ls).ClosedN k) : e.ClosedN k := by
  induction e generalizing k with
  | bvar _ => exact h
  | sort _ | const _ _ | lit _ => trivial
  | app f a ihf iha => exact ⟨ihf h.1, iha h.2⟩
  | lam A b ihA ihb | forallE A b ihA ihb => exact ⟨ihA h.1, ihb h.2⟩
  | letE A v b ihA ihv ihb => exact ⟨ihA h.1, ihv h.2.1, ihb h.2.2⟩
  | proj _ _ s ihs => exact ihs h

private theorem weakN_bvar_lookup {Γ Γ' : List LocalDecl} {i n k : Nat} {A : Expr}
    (hl : LocalTyLookup Γ i A) (W : LiftCtx n k Γ Γ') :
    LocalTyLookup Γ' (if i < k then i else i + n) (A.liftN n k) := by
  induction W generalizing i A with
  | zero Δ hlen =>
    subst hlen
    rw [ite_eq_right (Nat.not_lt_zero _)]
    induction Δ with
    | nil => simpa [Expr.liftN_zero] using hl
    | cons d Δ ih =>
      have h := LocalTyLookup.succ (d := d) ih
      have hm : (A.liftN Δ.length 0).liftN 1 0 = A.liftN (Δ.length + 1) 0 := by
        simpa [Nat.add_comm] using Expr.liftN_liftN_merge A Δ.length 1 0 0 (Nat.le_refl 0) (Nat.zero_le _)
      simpa only [Expr.lift, hm, Nat.add_assoc, List.cons_append, List.length_cons] using h
  | @succ k' _ _ _ W' ih =>
    cases hl with
    | zeroC =>
      rw [ite_eq_left (Nat.succ_pos _)]
      simp only [Expr.lift]
      rw [Expr.liftN_liftN_comm _ _ _ _ _ (Nat.zero_le _)]
      exact LocalTyLookup.zeroC
    | zeroL =>
      rw [ite_eq_left (Nat.succ_pos _)]
      simp only [Expr.lift]
      rw [Expr.liftN_liftN_comm _ _ _ _ _ (Nat.zero_le _)]
      exact LocalTyLookup.zeroL
    | @succ _ _ i' _ hl' =>
      have hstep := ih hl'
      by_cases hlt : i' < k'
      · rw [ite_eq_left hlt] at hstep
        rw [ite_eq_left (Nat.succ_lt_succ hlt)]
        simp only [Expr.lift]
        rw [Expr.liftN_liftN_comm _ _ _ _ _ (Nat.zero_le _)]
        exact LocalTyLookup.succ hstep
      · rw [ite_eq_right hlt] at hstep
        rw [ite_eq_right (by omega)]
        have : i' + 1 + n = i' + n + 1 := by omega
        rw [this]
        simp only [Expr.lift]
        rw [Expr.liftN_liftN_comm _ _ _ _ _ (Nat.zero_le _)]
        exact LocalTyLookup.succ hstep

theorem FastTyped.weakN {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs) {Γ : List LocalDecl} {e A : Expr}
    (h : FastTyped ext pg E eqs U safety Γ e A) :
    ∀ {n k : Nat} {Γ' : List LocalDecl}, LiftCtx n k Γ Γ' →
      FastTyped ext pg E eqs U safety Γ' (e.liftN n k) (A.liftN n k) := by
  induction h with
  | bvar hl =>
    intro n k Γ' W
    rw [Expr.liftN_bvar]
    exact .bvar (weakN_bvar_lookup hl W)
  | sort hl => intro _ _ _ _; exact .sort hl
  | const hc hall hwf hls hlen =>
    intro n k Γ' _
    rw [((closed.type_closed hc).instL _).liftN_eq (Nat.zero_le k)]
    exact .const hc hall hwf hls hlen
  | app _ _ ihf iha =>
    intro n k Γ' W
    rw [show k = k + 0 from rfl, Expr.liftN_inst_hi]
    exact .app (ihf W) (iha W)
  | lam _ _ ihA ihb => intro _ _ _ W; exact .lam (ihA W) (ihb W.succ)
  | forallE _ _ ihA ihB => intro _ _ _ W; exact .forallE (ihA W) (ihB W.succ)
  | letE hext _ _ _ ihA ihv ihb =>
    intro n k Γ' W
    rw [show k = k + 0 from rfl, Expr.liftN_inst_hi]
    exact .letE hext (ihA W) (ihv W) (ihb W.succ)
  | @natLit _ nLit hext hnat hctor =>
    intro n k Γ' W
    have hctor' := TypedDefEq.weakN closed hctor W
    rw [(natLitToConstructor_closed nLit 0).liftN_eq (Nat.zero_le k)] at hctor'
    exact .natLit hext hnat hctor'
  | @strLit _ sLit hext hstr hctor =>
    intro n k Γ' W
    have hctor' := TypedDefEq.weakN closed hctor W
    rw [(strLitToConstructor_closed sLit 0).liftN_eq (Nat.zero_le k)] at hctor'
    exact .strLit hext hstr hctor'
  | @proj _ tn r ls params indices s i lvls hext hr hi hp hind hls1 hls2 hlsScope hctorScope
      hnp formed htr hsort _ hfill ihs =>
    intro n k Γ' W
    obtain ⟨_, _, _, _, _, _, _, _, hΔC⟩ := Check.structRec?_sound hr
    have hlt_d : r.nP + i < (r.ΔC.map (·.instL ls)).length := by simp [hΔC]; omega
    have hcl_dom : (r.ΔC[r.nP + i]'(by omega)).ClosedN (r.nP + i) := by
      have := formed.domClosedN_nil closed hlt_d
      rw [List.getElem_map] at this
      exact closedN_of_instL this
    rw [projFieldType_liftN hp (by omega) hcl_dom]
    have hsort' := TypedDefEq.weakN closed hsort W
    simp only [appN_liftN, Expr.liftN, List.map_append] at hsort'
    have ihs' := ihs W
    simp only [appN_liftN, Expr.liftN, List.map_append] at ihs'
    have hfill' := GeneralFilling.weakN closed W
      (FormedTelescope.prefixClosed closed formed (by simp [hΔC])) hfill
    rw [List.map_reverse] at hfill'
    exact .proj hext hr hi (by simpa using hp) (by simpa using hind) hls1 hls2 hlsScope hctorScope
      hnp formed htr hsort' ihs' hfill'
  | conv _ hs ihe =>
    intro _ _ _ W
    exact .conv (ihe W) (hs.weakN closed W)

/-- Local context well-formedness for `FastTyped`: every `.ldecl A v` in `Γ`
has its value `FastTyped` at `A` in the tail context. -/
def CtxFastTyped (ext : Bool) (pg : ProjGuardPolicy) (E : Env)
    (eqs : Equation → Prop) (U : Nat) (safety : DefinitionSafety) :
    List LocalDecl → Prop
  | [] => True
  | .cdecl _ :: Γ => CtxFastTyped ext pg E eqs U safety Γ
  | .ldecl A v :: Γ =>
    FastTyped ext pg E eqs U safety Γ v A ∧ CtxFastTyped ext pg E eqs U safety Γ

theorem CtxFastTyped.lookupVal {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs) {Γ : List LocalDecl} {i : Nat} {v A : Expr}
    (hΓ : CtxFastTyped ext pg E eqs U safety Γ)
    (hl : LocalValLookup Γ i v A) :
    FastTyped ext pg E eqs U safety Γ v A := by
  induction hl with
  | zero => exact hΓ.1.weakN closed LiftCtx.one
  | @succ d Γ' _ _ _ _ ih =>
    cases d with
    | cdecl _ => exact (ih hΓ).weakN closed LiftCtx.one
    | ldecl _ _ => exact (ih hΓ.2).weakN closed LiftCtx.one

theorem FastTyped.weak0 {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs) {e A : Expr}
    (h : FastTyped ext pg E eqs U safety [] e A) (Γ : List LocalDecl) :
    FastTyped ext pg E eqs U safety Γ e A := by
  have hw := h.weakN closed (LiftCtx.zero Γ rfl)
  obtain ⟨he, _, hA⟩ := TypedDefEq.closedN closed (h.toTyped closed) trivial
  rwa [List.append_nil, he.liftN_eq (Nat.le_refl 0), hA.liftN_eq (Nat.le_refl 0)] at hw

/-- Substitution into `FastTyped` for either `.cdecl A` (`FastTyped Γ₀ e₀ A`)
or `.ldecl A v` (`FastTyped Γ₀ e₀ A ∧ TypedDefEq Γ₀ e₀ v A`). -/
def FastSubstFits (ext : Bool) (pg : ProjGuardPolicy) (E : Env)
    (eqs : Equation → Prop) (U : Nat) (safety : DefinitionSafety)
    (Γ₀ : List LocalDecl) (e₀ : Expr) : LocalDecl → Prop
  | .cdecl A => FastTyped ext pg E eqs U safety Γ₀ e₀ A
  | .ldecl A v =>
    FastTyped ext pg E eqs U safety Γ₀ e₀ A ∧ TypedDefEq ext pg E eqs U safety Γ₀ e₀ v A

theorem FastSubstFits.toSubstFits {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs) {Γ₀ : List LocalDecl} {e₀ : Expr} {d₀ : LocalDecl}
    (h : FastSubstFits ext pg E eqs U safety Γ₀ e₀ d₀) :
    SubstFits ext pg E eqs U safety Γ₀ e₀ d₀ := by
  cases d₀ with
  | cdecl _ => exact h.toTyped closed
  | ldecl _ _ => exact h.2

private theorem instN_bvar_fast {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    {Γ₀ Γ₁ Γ : List LocalDecl} {d₀ : LocalDecl} {e₀ : Expr} {k i : Nat} {A : Expr}
    (closed : EnvClosed E eqs)
    (h₀ : FastSubstFits ext pg E eqs U safety Γ₀ e₀ d₀)
    (W : InstCtx Γ₀ d₀ e₀ k Γ₁ Γ) (hl : LocalTyLookup Γ₁ i A) :
    FastTyped ext pg E eqs U safety Γ ((Expr.bvar i).inst e₀ k) (A.inst e₀ k) := by
  induction W generalizing i A with
  | zero =>
    cases hl with
    | zeroC =>
      simp only [FastSubstFits] at h₀
      simp only [Expr.inst_bvar, Nat.not_lt_zero, ↓reduceIte, Expr.lift, Expr.liftN_zero]
      rw [Expr.inst_lift_self]
      exact h₀
    | zeroL =>
      simp only [FastSubstFits] at h₀
      simp only [Expr.inst_bvar, Nat.not_lt_zero, ↓reduceIte, Expr.lift, Expr.liftN_zero]
      rw [Expr.inst_lift_self]
      exact h₀.1
    | succ hl' =>
      simp only [Expr.inst_bvar, Nat.not_lt_zero, ↓reduceIte, Nat.succ_ne_zero,
        Nat.add_sub_cancel, Expr.lift]
      rw [Expr.inst_lift_self]
      exact .bvar hl'
  | @succ k' _ _ d W' ih =>
    cases hl with
    | zeroC =>
      simp only [Expr.inst_bvar, Nat.succ_pos, ↓reduceIte, Expr.lift]
      rw [← Expr.liftN_inst_lo _ e₀ 1 0 k' (Nat.zero_le _)]
      exact .bvar .zeroC
    | zeroL =>
      simp only [Expr.inst_bvar, Nat.succ_pos, ↓reduceIte, Expr.lift]
      rw [← Expr.liftN_inst_lo _ e₀ 1 0 k' (Nat.zero_le _)]
      exact .bvar .zeroL
    | succ hl' =>
      have hstep := (ih hl').weakN closed (LiftCtx.one (d := d.inst e₀ k'))
      rw [Expr.liftN_inst_lo _ e₀ 1 0 k' (Nat.zero_le _),
          Expr.liftN_inst_lo _ e₀ 1 0 k' (Nat.zero_le _),
          Expr.lift_bvar] at hstep
      simpa only [Expr.lift] using hstep

theorem FastTyped.instN {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs) {Γ₀ : List LocalDecl} {d₀ : LocalDecl} {e₀ : Expr}
    (h₀ : FastSubstFits ext pg E eqs U safety Γ₀ e₀ d₀)
    {Γ₁ : List LocalDecl} {e A : Expr}
    (h : FastTyped ext pg E eqs U safety Γ₁ e A) :
    ∀ {k : Nat} {Γ : List LocalDecl}, InstCtx Γ₀ d₀ e₀ k Γ₁ Γ →
      FastTyped ext pg E eqs U safety Γ (e.inst e₀ k) (A.inst e₀ k) := by
  have hs₀ := h₀.toSubstFits closed
  induction h with
  | bvar hl =>
    intro k Γ W
    exact instN_bvar_fast closed h₀ W hl
  | sort hl => intro _ _ _; exact .sort hl
  | const hc hall hwf hls hlen =>
    intro k Γ _
    rw [((closed.type_closed hc).instL _).inst_eq' e₀ k]
    exact .const hc hall hwf hls hlen
  | app _ _ ihf iha =>
    intro k Γ W
    rw [Expr.inst_inst_zero]
    exact .app (ihf W) (iha W)
  | lam _ _ ihA ihb => intro _ _ W; exact .lam (ihA W) (ihb W.succ)
  | forallE _ _ ihA ihB => intro _ _ W; exact .forallE (ihA W) (ihB W.succ)
  | letE hext _ _ _ ihA ihv ihb =>
    intro k Γ W
    rw [Expr.inst_inst_zero]
    exact .letE hext (ihA W) (ihv W) (ihb W.succ)
  | @natLit _ nLit hext hnat hctor =>
    intro k Γ W
    have hctor' := TypedDefEq.instN closed hs₀ hctor W
    rw [(natLitToConstructor_closed nLit 0).inst_eq' e₀ k] at hctor'
    exact .natLit hext hnat hctor'
  | @strLit _ sLit hext hstr hctor =>
    intro k Γ W
    have hctor' := TypedDefEq.instN closed hs₀ hctor W
    rw [(strLitToConstructor_closed sLit 0).inst_eq' e₀ k] at hctor'
    exact .strLit hext hstr hctor'
  | @proj _ tn r ls params indices s i lvls hext hr hi hp hind hls1 hls2 hlsScope hctorScope
      hnp formed htr hsort _ hfill ihs =>
    intro k Γ W
    obtain ⟨_, _, _, _, _, _, _, _, hΔC⟩ := Check.structRec?_sound hr
    have hlt_d : r.nP + i < (r.ΔC.map (·.instL ls)).length := by simp [hΔC]; omega
    have hcl_dom : (r.ΔC[r.nP + i]'(by omega)).ClosedN (r.nP + i) := by
      have := formed.domClosedN_nil closed hlt_d
      rw [List.getElem_map] at this
      exact closedN_of_instL this
    rw [projFieldType_inst hp (by omega) hcl_dom]
    have hsort' := TypedDefEq.instN closed hs₀ hsort W
    simp only [appN_inst, Expr.inst, List.map_append] at hsort'
    have ihs' := ihs W
    simp only [appN_inst, Expr.inst, List.map_append] at ihs'
    have hfill' := GeneralFilling.instN closed hs₀ W
      (FormedTelescope.prefixClosed closed formed (by simp [hΔC])) hfill
    rw [List.map_reverse] at hfill'
    exact .proj hext hr hi (by simpa using hp) (by simpa using hind) hls1 hls2 hlsScope hctorScope
      hnp formed htr hsort' ihs' hfill'
  | conv _ hs ihe =>
    intro _ _ W
    exact .conv (ihe W) (hs.instN closed hs₀ W)

theorem FastTyped.inst_cdecl {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs) {Γ : List LocalDecl} {A a b B : Expr}
    (hb : FastTyped ext pg E eqs U safety (.cdecl A :: Γ) b B)
    (ha : FastTyped ext pg E eqs U safety Γ a A) :
    FastTyped ext pg E eqs U safety Γ (b.inst a 0) (B.inst a 0) :=
  hb.instN closed (d₀ := .cdecl A) ha .zero

theorem FastTyped.inst_ldecl {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs) {Γ : List LocalDecl} {A v b B : Expr}
    (hb : FastTyped ext pg E eqs U safety (.ldecl A v :: Γ) b B)
    (hv : FastTyped ext pg E eqs U safety Γ v A) :
    FastTyped ext pg E eqs U safety Γ (b.inst v 0) (B.inst v 0) :=
  hb.instN closed (d₀ := .ldecl A v) ⟨hv, hv.toTyped closed⟩ .zero

theorem FastTyped.instL {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U U' : Nat} {safety : DefinitionSafety}
    {us : List VLevel} (hus : ∀ u ∈ us, u.WF U')
    (hpg : ext = true → ProjGuardStable pg us)
    {Γ : List LocalDecl} {e A : Expr}
    (h : FastTyped ext pg E eqs U safety Γ e A) :
    FastTyped ext pg E eqs U' safety (Γ.map (LocalDecl.instL us)) (e.instL us) (A.instL us) := by
  induction h with
  | bvar hl => exact .bvar (instL_bvar_lookup us hl)
  | sort _ => exact .sort (VLevel.WF.inst hus)
  | const hc hall hwf hls hlen =>
    rw [Expr.instL_instL]
    exact .const hc hall hwf
      (fun l hl => let ⟨l', _, heq⟩ := List.mem_map.mp hl; heq ▸ VLevel.WF.inst hus)
      (by simpa using hlen)
  | app _ _ ihf iha =>
    rw [Expr.instL_inst]
    exact .app ihf iha
  | lam _ _ ihA ihb => exact .lam ihA ihb
  | forallE _ _ ihA ihB => exact .forallE ihA ihB
  | letE hext _ _ _ ihA ihv ihb =>
    rw [Expr.instL_inst]
    exact .letE hext ihA ihv ihb
  | @natLit _ nLit hext hnat hctor =>
    have hctor' := TypedDefEq.instL hus hpg hctor
    rw [natLitToConstructor_instL] at hctor'
    exact .natLit hext hnat hctor'
  | @strLit _ sLit hext hstr hctor =>
    have hctor' := TypedDefEq.instL hus hpg hctor
    rw [strLitToConstructor_instL] at hctor'
    exact .strLit hext hstr hctor'
  | @proj _ tn r ls params indices s i lvls hext hr hi hp hind hls1 hls2 hlsScope hctorScope
      hnp formed htr hsort _ hfill ihs =>
    rw [projFieldType_instL]
    have hsort' := TypedDefEq.instL hus hpg hsort
    simp only [appN_instL, Expr.instL, List.map_append, VLevel.inst_inst] at hsort'
    have ihs' := ihs
    simp only [appN_instL, Expr.instL, List.map_append] at ihs'
    have hformed' : FormedTelescope ext pg E eqs U' safety []
        (r.ΔC.map (·.instL (ls.map (VLevel.inst us)))) (lvls.map (VLevel.inst us)) := by
      have hf := formed.instL hus hpg
      simp only [List.map_nil, List.map_map, Function.comp_def] at hf
      have hmap : (r.ΔC.map fun x => (x.instL ls).instL us) =
          r.ΔC.map (·.instL (ls.map (VLevel.inst us))) := by
        apply List.map_congr_left; intro x _; exact Expr.instL_instL x ls us
      rwa [hmap] at hf
    have hfill' := GeneralFilling.instL hus hpg hfill
    have hpre_map : (telescopePrefix (r.ΔC.map (·.instL ls)) r.nP).map (·.instL us) =
        telescopePrefix (r.ΔC.map (·.instL (ls.map (VLevel.inst us)))) r.nP := by
      simp only [telescopePrefix, ← List.map_reverse, ← List.map_take, List.map_map,
        Function.comp_def]
      congr 2; funext x; exact Expr.instL_instL x ls us
    rw [hpre_map, List.map_reverse] at hfill'
    exact .proj hext hr hi (by simpa using hp) (by simpa using hind)
      (by simpa using hls1) (by simpa using hls2)
      (fun l hl => let ⟨l', _, heq⟩ := List.mem_map.mp hl; heq ▸ VLevel.WF.inst hus)
      hctorScope (by rw [← VLevel.inst_inst]; exact hpg hext _ hnp)
      hformed' htr hsort' ihs' hfill'
  | conv _ hs ihe => exact .conv ihe (hs.instL hus hpg)
where
  instL_bvar_lookup (us : List VLevel) {Γ : List LocalDecl} {i : Nat} {A : Expr}
      (hl : LocalTyLookup Γ i A) : LocalTyLookup (Γ.map (LocalDecl.instL us)) i (A.instL us) := by
    induction hl with
    | zeroC => simpa [LocalDecl.instL, Expr.lift, Expr.instL_liftN] using LocalTyLookup.zeroC
    | zeroL => simpa [LocalDecl.instL, Expr.lift, Expr.instL_liftN] using LocalTyLookup.zeroL
    | succ _ ih => simpa [Expr.lift, Expr.instL_liftN] using LocalTyLookup.succ ih
  natLitToConstructor_instL (n : Nat) (us : List VLevel) :
      (natLitToConstructor n).instL us = natLitToConstructor n := by
    cases n <;> rfl
  strLitToConstructor_instL (s : String) (us : List VLevel) :
      (strLitToConstructor s).instL us = strLitToConstructor s := by
    have hchars : ∀ cs : List Char, (charListToConstructor cs).instL us = charListToConstructor cs := by
      intro cs
      induction cs with
      | nil => rfl
      | cons c cs ih =>
        simp only [charListToConstructor] at ih
        simp only [charListToConstructor, List.foldr_cons, Expr.instL, List.map_cons,
          List.map_nil, VLevel.inst, ih]
    simp [strLitToConstructor, Expr.instL, hchars]

/-- Simultaneous `FastTyped` filling of a `cdecl` telescope (newest binder first),
for substituting arguments into `RecFastRule` RHS bodies without unique typing. -/
inductive FastFilling (ext : Bool) (pg : ProjGuardPolicy) (E : Env)
    (eqs : Equation → Prop) (U : Nat) (safety : DefinitionSafety) (Γ : List LocalDecl) :
    List Expr → List Expr → Prop where
  | empty : FastFilling ext pg E eqs U safety Γ [] []
  | next {domain v : Expr} {types values : List Expr} :
      FastFilling ext pg E eqs U safety Γ types values →
      FastTyped ext pg E eqs U safety Γ v (domain.substAll values 0) →
      FastFilling ext pg E eqs U safety Γ (domain :: types) (v :: values)

theorem FastFilling.toGeneralFilling {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs) {Γ : List LocalDecl} {types values : List Expr}
    (f : FastFilling ext pg E eqs U safety Γ types values) :
    GeneralFilling ext pg E eqs U safety Γ types values := by
  induction f with
  | empty => exact .empty
  | next _ hv ih => exact .next ih (hv.toTyped closed)

theorem FastFilling.substitute {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs) {Γ : List LocalDecl} {localTypes values : List Expr}
    (assigned : FastFilling ext pg E eqs U safety Γ localTypes values)
    {before : List Expr} {e C : Expr}
    (judgment : FastTyped ext pg E eqs U safety
      ((before ++ localTypes).map .cdecl ++ Γ) e C) :
    FastTyped ext pg E eqs U safety
      ((ProductFormation.under values before).map .cdecl ++ Γ)
      (e.substAll values 0 before.length)
      (C.substAll values 0 before.length) := by
  induction assigned generalizing before with
  | empty =>
    simpa only [ProductFormation.under_empty, List.append_nil, Expr.substAll_nil,
      Expr.liftN_zero] using judgment
  | @next domain v types values _ typed ih =>
    have earlier := ih (before := before ++ [domain])
      (by simpa only [List.append_assoc, List.singleton_append] using judgment)
    have result := earlier.instN closed (d₀ := .cdecl (domain.substAll values 0))
      typed (single_general before Γ values domain v)
    simpa only [Expr.substAll_cons, List.length_append, List.length_cons, List.length_nil] using
      result

theorem FastFilling.substitute_top {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs) {Γ : List LocalDecl} {localTypes values : List Expr}
    (assigned : FastFilling ext pg E eqs U safety Γ localTypes values)
    {e C : Expr}
    (judgment : FastTyped ext pg E eqs U safety (localTypes.map .cdecl ++ Γ) e C) :
    FastTyped ext pg E eqs U safety Γ (e.substAll values 0) (C.substAll values 0) :=
  assigned.substitute closed (before := []) judgment

/-! ### Exact inversion lemmas for `FastTyped` (zero unique typing!) -/

theorem FastTyped.bvar_inv {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    {Γ : List LocalDecl} {i : Nat} {R : Expr}
    (h : FastTyped ext pg E eqs U safety Γ (.bvar i) R) :
    ∃ A, LocalTyLookup Γ i A ∧ StructConv ext pg E eqs U safety Γ A R := by
  generalize he : Expr.bvar i = e at h
  induction h with
  | bvar hl => cases he; exact ⟨_, hl, .refl _⟩
  | conv _ hs ih =>
    obtain ⟨A, hl, hc⟩ := ih he
    exact ⟨A, hl, hc.trans (.single hs)⟩
  | _ => cases he

theorem FastTyped.const_inv {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    {Γ : List LocalDecl} {c : Name} {ls : List VLevel} {R : Expr}
    (h : FastTyped ext pg E eqs U safety Γ (.const c ls) R) :
    ∃ ci, E.lookup c = some ci ∧ constAllowed safety ci ∧ ci.type.LevelWF ci.uvars ∧
      (∀ l ∈ ls, l.WF U) ∧ ls.length = ci.uvars ∧
      StructConv ext pg E eqs U safety Γ (ci.type.instL ls) R := by
  generalize he : Expr.const c ls = e at h
  induction h with
  | const hc hall hwf hls hlen =>
    cases he; exact ⟨_, hc, hall, hwf, hls, hlen, .refl _⟩
  | conv _ hs ih =>
    obtain ⟨ci, hc, hall, hwf, hls, hlen, conv⟩ := ih he
    exact ⟨ci, hc, hall, hwf, hls, hlen, conv.trans (.single hs)⟩
  | _ => cases he

theorem FastTyped.app_inv {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    {Γ : List LocalDecl} {f a R : Expr}
    (h : FastTyped ext pg E eqs U safety Γ (.app f a) R) :
    ∃ A B, FastTyped ext pg E eqs U safety Γ f (.forallE A B) ∧
      FastTyped ext pg E eqs U safety Γ a A ∧
      StructConv ext pg E eqs U safety Γ (B.inst a 0) R := by
  generalize he : Expr.app f a = e at h
  induction h with
  | app hf ha => cases he; exact ⟨_, _, hf, ha, .refl _⟩
  | conv _ hs ih =>
    obtain ⟨A, B, hf, ha, hc⟩ := ih he
    exact ⟨A, B, hf, ha, hc.trans (.single hs)⟩
  | _ => cases he

theorem FastTyped.lam_inv {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    {Γ : List LocalDecl} {A b R : Expr}
    (h : FastTyped ext pg E eqs U safety Γ (.lam A b) R) :
    ∃ u B, FastTyped ext pg E eqs U safety Γ A (.sort u) ∧
      FastTyped ext pg E eqs U safety (.cdecl A :: Γ) b B ∧
      StructConv ext pg E eqs U safety Γ (.forallE A B) R := by
  generalize he : Expr.lam A b = e at h
  induction h with
  | lam hA hb => cases he; exact ⟨_, _, hA, hb, .refl _⟩
  | conv _ hs ih =>
    obtain ⟨u, B, hA, hb, hc⟩ := ih he
    exact ⟨u, B, hA, hb, hc.trans (.single hs)⟩
  | _ => cases he

theorem FastTyped.letE_inv {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    {Γ : List LocalDecl} {A v b R : Expr}
    (h : FastTyped ext pg E eqs U safety Γ (.letE A v b) R) :
    ext = true ∧ ∃ u B, FastTyped ext pg E eqs U safety Γ A (.sort u) ∧
      FastTyped ext pg E eqs U safety Γ v A ∧
      FastTyped ext pg E eqs U safety (.ldecl A v :: Γ) b B ∧
      StructConv ext pg E eqs U safety Γ (B.inst v 0) R := by
  generalize he : Expr.letE A v b = e at h
  induction h with
  | letE hext hA hv hb => cases he; exact ⟨hext, _, _, hA, hv, hb, .refl _⟩
  | conv _ hs ih =>
    obtain ⟨hext, u, B, hA, hv, hb, hc⟩ := ih he
    exact ⟨hext, u, B, hA, hv, hb, hc.trans (.single hs)⟩
  | _ => cases he

theorem FastTyped.proj_inv {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    {Γ : List LocalDecl} {tn : Name} {i : Nat} {s R : Expr}
    (h : FastTyped ext pg E eqs U safety Γ (.proj tn i s) R) :
    ext = true ∧ ∃ r ls params indices lvls,
      Check.structRec? E tn = some r ∧
      i < r.nF ∧
      params.length = r.nP ∧
      indices.length = r.nI ∧
      ls.length = r.indU ∧
      ls.length = r.ctorU ∧
      (∀ l ∈ ls, l.WF U) ∧
      r.ctorTy.LevelWF r.ctorU ∧
      projStructNeverProp pg (r.lT.inst ls) ∧
      FormedTelescope ext pg E eqs U safety [] (r.ΔC.map (·.instL ls)) lvls ∧
      FieldTypeTransferable E r i ∧
      TypedHasType ext pg E eqs U safety Γ
        ((Expr.const tn ls).appN (params ++ indices)) (.sort (r.lT.inst ls)) ∧
      FastTyped ext pg E eqs U safety Γ s ((Expr.const tn ls).appN (params ++ indices)) ∧
      GeneralFilling ext pg E eqs U safety Γ
        (telescopePrefix (r.ΔC.map (·.instL ls)) r.nP) params.reverse ∧
      StructConv ext pg E eqs U safety Γ (projFieldType r ls params tn s i) R := by
  generalize he : Expr.proj tn i s = e at h
  induction h with
  | proj hext hr hi hp hind hls1 hls2 hlsScope hctorScope hnp formed htr hsort hs hfill =>
    cases he
    exact ⟨hext, _, _, _, _, _, hr, hi, hp, hind, hls1, hls2, hlsScope, hctorScope,
      hnp, formed, htr, hsort, hs, hfill, .refl _⟩
  | conv _ hs ih =>
    obtain ⟨hext, r, ls, params, indices, lvls, hr, hi, hp, hind, hls1, hls2, hlsScope, hctorScope,
      hnp, formed, htr, hsort, hs', hfill, hc⟩ := ih he
    exact ⟨hext, r, ls, params, indices, lvls, hr, hi, hp, hind, hls1, hls2, hlsScope, hctorScope,
      hnp, formed, htr, hsort, hs', hfill, hc.trans (.single hs)⟩
  | _ => cases he

/-- **Unified spine inversion (`FastTyped.appN_const_inv`):**
if `((.const c ls).appN args)` is `FastTyped` at `T` and `ci.type.instL ls`
is a telescope `Expr.forallTel doms body` with `doms.length = args.length`,
then `args.reverse` is a `FastFilling` of `telescopePrefix doms doms.length`
and `body.substAll args.reverse 0` structurally converts to `T`!

Simultaneously handles constructor peeling (`projBeta`), 2-argument `NatOp`
applications, and saturated `RecFastRule` applications — with zero unique
typing and zero Pi-injectivity! -/
theorem FastTyped.appN_const_inv {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs) {Γ : List LocalDecl}
    {c : Name} {ci : ConstInfo} {ls : List VLevel} {doms args : List Expr} {body T : Expr}
    (hlk : E.lookup c = some ci)
    (hty : ci.type.instL ls = Expr.forallTel doms body)
    (hlen : args.length = doms.length)
    (h : FastTyped ext pg E eqs U safety Γ ((Expr.const c ls).appN args) T) :
    FastFilling ext pg E eqs U safety Γ
      (telescopePrefix doms doms.length) args.reverse ∧
    StructConv ext pg E eqs U safety Γ (body.substAll args.reverse 0) T := by
  induction args using list_snoc_ind generalizing doms body T with
  | hnil =>
    cases doms with
    | cons _ _ => cases hlen
    | nil =>
      obtain ⟨ci', hlk', _, _, _, _, hconv⟩ := h.const_inv
      rw [hlk] at hlk'; cases Option.some.inj hlk'
      rw [hty, Expr.forallTel_nil] at hconv
      exact ⟨.empty, by simpa only [List.reverse_nil, Expr.substAll_nil, Expr.liftN_zero] using hconv⟩
  | hsnoc xs a ih =>
    rcases list_snoc_cases doms with rfl | ⟨doms', D, rfl⟩
    · simp at hlen
    · have hlen' : xs.length = doms'.length := by simp at hlen; exact hlen
      rw [Expr.appN_append, Expr.appN_cons, Expr.appN_nil] at h
      obtain ⟨A₁, B₁, hf, ha, hconvR⟩ := h.app_inv
      have hty' : ci.type.instL ls = Expr.forallTel doms' (.forallE D body) := by
        simpa [Expr.forallTel_append] using hty
      obtain ⟨hfill', hconvF⟩ := ih hty' hlen' hf
      simp only [Expr.substAll] at hconvF
      obtain ⟨hconvA, hconvB⟩ := hconvF.forallE_inv closed
      have ha' : FastTyped ext pg E eqs U safety Γ a (D.substAll xs.reverse 0) :=
        ha.conv_chain (hconvA.symm closed)
      have hconvB_inst : StructConv ext pg E eqs U safety Γ
          ((body.substAll xs.reverse 0 1).inst a 0) (B₁.inst a 0) :=
        hconvB.inst_cdecl closed (ha'.toTyped closed)
      refine ⟨?_, ?_⟩
      · have hpre : telescopePrefix (doms' ++ [D]) (doms' ++ [D]).length =
            D :: telescopePrefix doms' doms'.length := by
          simp only [telescopePrefix, List.take_length, List.reverse_append,
            List.reverse_singleton, List.singleton_append]
        rw [hpre, List.reverse_append, List.reverse_singleton, List.singleton_append]
        exact .next hfill' ha'
      · rw [List.reverse_append, List.reverse_singleton, List.singleton_append, Expr.substAll_cons]
        exact hconvB_inst.trans hconvR

end Layer2Foundations

/-! ## 7. Genuine Lean `Spec` admission predicates and fast-path typed soundness

Every fast-path reduction rule in `leanFastStep` is discharged into Lean `Spec`'s
`TypedDefEq` (and preserves `FastTyped`) under explicit, genuine Lean `Spec`
admission hypotheses — with **no unique-typing assumption**, **no Pi-injectivity
postulate**, **no type-constructor injectivity postulate**, and **no assumption
laundering**.

### Honest multi-step scope of dependent recursors
* **Firing a recursor rule** (`rec_dep_fire_typed_sound`) and **stepping the
  major premise for a single `TypedDefEq` step** (`rec_dep_major_step_typed_sound`)
  both hold for **arbitrary dependent motives**, with no restriction on `recRet`.
* **Multi-step reduction inside the major premise** while maintaining the
  unique-typing-free `FastTyped` invariant (`RecRuleAdmitted.ret_transferable`)
  covers every non-dependent recursor (`recRet.hasLooseBVar 0 = false`, including
  polymorphic eliminators like `Nat.recND : (T : Type) → T → (Nat → T → T) → Nat → T`
  and `Quot.lift`) and every dependent recursor into a rigid atomic family
  (`isRigidAtomicType E recRet`, e.g. `Vec A n`), while leaving multi-step
  major-premise transport under an arbitrary variable motive `motive : Nat → Sort u`
  (which could instantiate to a `∀`-family or 1-constructor structure) as an
  explicit, honest residual of the unique-typing-free `FastTyped` fragment. -/

section Layer2Soundness

/-! ### Additional `FastTyped` and `FastFilling` helpers -/

theorem FastTyped.forallE_inv {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    {Γ : List LocalDecl} {A B R : Expr}
    (h : FastTyped ext pg E eqs U safety Γ (.forallE A B) R) :
    ∃ u v, FastTyped ext pg E eqs U safety Γ A (.sort u) ∧
      FastTyped ext pg E eqs U safety (.cdecl A :: Γ) B (.sort v) ∧
      StructConv ext pg E eqs U safety Γ (.sort (.imax u v)) R := by
  generalize he : Expr.forallE A B = e at h
  induction h with
  | forallE hA hB => cases he; exact ⟨_, _, hA, hB, .refl _⟩
  | conv _ hs ih =>
    obtain ⟨u, v, hA, hB, hc⟩ := ih he
    exact ⟨u, v, hA, hB, hc.trans (.single hs)⟩
  | _ => cases he

private theorem FastFilling.drop {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    {Γ : List LocalDecl} :
    ∀ (m : Nat) {ts vs : List Expr},
      FastFilling ext pg E eqs U safety Γ ts vs →
      FastFilling ext pg E eqs U safety Γ (ts.drop m) (vs.drop m)
  | 0, _, _, hf => hf
  | _ + 1, _, _, .empty => .empty
  | m + 1, _, _, .next prev _ => FastFilling.drop m prev

private theorem FastFilling.prefix_take {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    {Γ : List LocalDecl} {doms args : List Expr}
    (hlen : args.length = doms.length)
    (hf : FastFilling ext pg E eqs U safety Γ (telescopePrefix doms doms.length) args.reverse)
    {k : Nat} (_hk : k ≤ doms.length) :
    FastFilling ext pg E eqs U safety Γ (telescopePrefix doms k) (args.take k).reverse := by
  have h1 := FastFilling.drop (doms.length - k) hf
  have hts : (telescopePrefix doms doms.length).drop (doms.length - k) =
      telescopePrefix doms k := by
    simp only [telescopePrefix, List.take_length, ← List.reverse_take]
  have hvs : args.reverse.drop (doms.length - k) = (args.take k).reverse := by
    rw [← hlen, ← List.reverse_take]
  rwa [hts, hvs] at h1

private theorem FastFilling.getElem_fast {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    {Γ : List LocalDecl} {doms args : List Expr}
    (hlen : args.length = doms.length)
    (hf : FastFilling ext pg E eqs U safety Γ (telescopePrefix doms doms.length) args.reverse)
    {k : Nat} (hk : k < doms.length) :
    FastTyped ext pg E eqs U safety Γ (args[k]'(hlen ▸ hk))
      (doms[k].substAll (args.take k).reverse 0) := by
  have hpre := hf.prefix_take hlen (Nat.succ_le_of_lt hk)
  have htake : args.take (k + 1) = args.take k ++ [args[k]'(hlen ▸ hk)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (hlen ▸ hk)]; rfl
  rw [telescopePrefix_succ hk, htake, List.reverse_append, List.reverse_singleton,
    List.singleton_append] at hpre
  cases hpre with
  | next _ ha => exact ha

private theorem FastTyped.appN_of_fastFilling {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    {Γ : List LocalDecl} {f body : Expr} {doms args : List Expr}
    (hf : FastTyped ext pg E eqs U safety Γ f (Expr.forallTel doms body))
    (hlen : args.length = doms.length)
    (hfill : FastFilling ext pg E eqs U safety Γ (telescopePrefix doms doms.length) args.reverse) :
    FastTyped ext pg E eqs U safety Γ (f.appN args) (body.substAll args.reverse 0) := by
  induction args using list_snoc_ind generalizing doms body with
  | hnil =>
    cases doms with
    | cons _ _ => cases hlen
    | nil =>
      simpa only [Expr.appN_nil, List.reverse_nil, Expr.substAll_nil, Expr.liftN_zero,
        Expr.forallTel_nil] using hf
  | hsnoc xs a ih =>
    rcases list_snoc_cases doms with rfl | ⟨doms', D, rfl⟩
    · simp at hlen
    · have hlen' : xs.length = doms'.length := by simp at hlen; exact hlen
      have hpre : telescopePrefix (doms' ++ [D]) (doms' ++ [D]).length =
          D :: telescopePrefix doms' doms'.length := by
        simp only [telescopePrefix, List.take_length, List.reverse_append,
          List.reverse_singleton, List.singleton_append]
      rw [hpre, List.reverse_append, List.reverse_singleton, List.singleton_append] at hfill
      cases hfill with
      | next hfill' ha =>
        have hf' : FastTyped ext pg E eqs U safety Γ f (Expr.forallTel doms' (.forallE D body)) := by
          simpa [Expr.forallTel_append] using hf
        have hstep := ih hf' hlen' hfill'
        simp only [Expr.substAll] at hstep
        rw [Expr.appN_append, Expr.appN_cons, Expr.appN_nil,
          List.reverse_append, List.reverse_singleton, List.singleton_append, Expr.substAll_cons]
        exact .app hstep ha

private theorem typedDefEq_appN_of_filling {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    {Γ : List LocalDecl} {f₁ f₂ body : Expr} {doms args : List Expr}
    (hf : TypedDefEq ext pg E eqs U safety Γ f₁ f₂ (Expr.forallTel doms body))
    (hlen : args.length = doms.length)
    (hfill : GeneralFilling ext pg E eqs U safety Γ (telescopePrefix doms doms.length) args.reverse) :
    TypedDefEq ext pg E eqs U safety Γ (f₁.appN args) (f₂.appN args) (body.substAll args.reverse 0) := by
  induction args using list_snoc_ind generalizing doms body with
  | hnil =>
    cases doms with
    | cons _ _ => cases hlen
    | nil =>
      simpa only [Expr.appN_nil, List.reverse_nil, Expr.substAll_nil, Expr.liftN_zero,
        Expr.forallTel_nil] using hf
  | hsnoc xs a ih =>
    rcases list_snoc_cases doms with rfl | ⟨doms', D, rfl⟩
    · simp at hlen
    · have hlen' : xs.length = doms'.length := by simp at hlen; exact hlen
      have hpre : telescopePrefix (doms' ++ [D]) (doms' ++ [D]).length =
          D :: telescopePrefix doms' doms'.length := by
        simp only [telescopePrefix, List.take_length, List.reverse_append,
          List.reverse_singleton, List.singleton_append]
      rw [hpre, List.reverse_append, List.reverse_singleton, List.singleton_append] at hfill
      cases hfill with
      | next hfill' ha =>
        have hf' : TypedDefEq ext pg E eqs U safety Γ f₁ f₂
            (Expr.forallTel doms' (.forallE D body)) := by
          simpa [Expr.forallTel_append] using hf
        have hstep := ih hf' hlen' hfill'
        simp only [Expr.substAll] at hstep
        rw [Expr.appN_append, Expr.appN_cons, Expr.appN_nil,
          Expr.appN_append, Expr.appN_cons, Expr.appN_nil,
          List.reverse_append, List.reverse_singleton, List.singleton_append, Expr.substAll_cons]
        exact .appDF hstep ha

private theorem nat_isRigidAtomicType {E : Env}
    (hnat : E.lookup natName = some natInductInfo) :
    isRigidAtomicType E (.const natName []) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ h; cases h
  · intro _ h; cases h
  · intro c ls h
    simp only [Check.spine, Expr.const.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨natInductInfo, hnat, by simp [natInductInfo]⟩

/-! ### Genuine Lean `Spec` admission predicates -/

/-- Structural constructor return-type shape for a 1-constructor structure `tn`:
instantiating `r.BC` at universe levels `ls` and saturated constructor arguments
`args` produces `(Expr.const tn ls).appN (args.take r.nP ++ ctorIdx)` with
`ctorIdx.length = r.nI`. Satisfied by every Lean inductive-block layout. -/
def StructCtorRetOk (tn : Name) (r : Check.StructRec) : Prop :=
  ∀ (ls : List VLevel) (args : List Expr),
    ls.length = r.ctorU → args.length = r.nP + r.nF →
    ∃ ctorIdx : List Expr, ctorIdx.length = r.nI ∧
      (r.BC.instL ls).substAll args.reverse 0 =
        (Expr.const tn ls).appN (args.take r.nP ++ ctorIdx)

/-- Genuine Lean `Spec` admission certificate for a 2-argument `NatOp`
(derivable directly from `NatLitArith.NatOp.family` via `NatOpAdmitted.of_claims`). -/
structure NatOpAdmitted (ext : Bool) (pg : ProjGuardPolicy) (E : Env)
    (eqs : Equation → Prop) (U : Nat) (safety : DefinitionSafety) (op : NatOp) : Prop where
  ext_eq : ext = true
  nat_decl : E.lookup natName = some natInductInfo
  op_decl : ∃ ci, E.lookup op.name = some ci ∧ constAllowed safety ci ∧
    ci.uvars = 0 ∧ ci.type = NatLitArith.binTy (.const op.ty [])
  zero_typed : TypedHasType ext pg E eqs U safety [] NatLitArith.zeroE NatLitArith.natE
  succ_typed : TypedHasType ext pg E eqs U safety [] NatLitArith.succC
    (.forallE NatLitArith.natE NatLitArith.natE)
  bool_decls : op.ty = `Bool →
    (∃ ciT, E.lookup `Bool.true = some ciT ∧ constAllowed safety ciT ∧
      ciT.uvars = 0 ∧ ciT.type = NatLitArith.boolE) ∧
    (∃ ciF, E.lookup `Bool.false = some ciF ∧ constAllowed safety ciF ∧
      ciF.uvars = 0 ∧ ciF.type = NatLitArith.boolE)
  family : op.Family ext pg E eqs U safety

/-- Construct `NatOpAdmitted` directly from `NatLitArith.NatOp.claims` via
`NatLitArith.NatOp.family`. -/
theorem NatOpAdmitted.of_claims {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety} {op : NatOp}
    (hext : ext = true)
    (hnat : E.lookup natName = some natInductInfo)
    (closed : EnvClosed E eqs)
    (hop : ∃ ci, E.lookup op.name = some ci ∧ constAllowed safety ci ∧
      ci.uvars = 0 ∧ ci.type = NatLitArith.binTy (.const op.ty []))
    (hbool : op.ty = `Bool →
      (∃ ciT, E.lookup `Bool.true = some ciT ∧ constAllowed safety ciT ∧
        ciT.uvars = 0 ∧ ciT.type = NatLitArith.boolE) ∧
      (∃ ciF, E.lookup `Bool.false = some ciF ∧ constAllowed safety ciF ∧
        ciF.uvars = 0 ∧ ciF.type = NatLitArith.boolE))
    (hclaims : ∀ c ∈ op.claims, c.Holds ext pg E eqs U safety) :
    NatOpAdmitted ext pg E eqs U safety op where
  ext_eq := hext
  nat_decl := hnat
  op_decl := hop
  zero_typed := hclaims ⟨[], NatLitArith.zeroE, NatLitArith.zeroE, NatLitArith.natE⟩
    (NatOp.litClaims_sub op (by simp [NatLitArith.litClaims]))
  succ_typed := hclaims ⟨[], NatLitArith.succC, NatLitArith.succC,
      .forallE NatLitArith.natE NatLitArith.natE⟩
    (NatOp.litClaims_sub op (by simp [NatLitArith.litClaims]))
  bool_decls := hbool
  family := NatOp.family hext hnat closed hclaims

/-- Core genuine Lean `Spec` admission certificate for a `RecFastRule`, backed
directly by an admitted `Spec.Equation` (`TypedDefEq.extra`) — **with NO
restriction on the recursor motive/return type `recRet`** (supports arbitrary
dependent motives for `rec_dep_fire_typed_sound` and `rec_dep_major_step_typed_sound`). -/
structure RecRuleCoreAdmitted (ext : Bool) (pg : ProjGuardPolicy) (E : Env)
    (eqs : Equation → Prop) (U : Nat) (safety : DefinitionSafety) (r : RecFastRule) where
  recPreDoms : List Expr
  majorDom : Expr
  recRet : Expr
  recLvls : List VLevel
  recRetLvl : VLevel
  recPreDoms_len : recPreDoms.length = r.preArity
  rec_decl : ∃ ci_rec, E.lookup r.recName = some ci_rec ∧ constAllowed safety ci_rec ∧
    ci_rec.type.LevelWF ci_rec.uvars ∧ (∀ l ∈ r.recLevels, l.WF U) ∧
    r.recLevels.length = ci_rec.uvars ∧
    ci_rec.type.instL r.recLevels = Expr.forallTel (recPreDoms ++ [majorDom]) recRet
  rec_formed : FormedTelescope ext pg E eqs U safety [] (recPreDoms ++ [majorDom]) recLvls
  recRet_formed : TypedHasType ext pg E eqs U safety
    (telescopePrefixCtx (recPreDoms ++ [majorDom]) (r.preArity + 1)) recRet (.sort recRetLvl)
  ctorDoms : List Expr
  ctorRet : Expr
  ctorDoms_len : ctorDoms.length = r.ctorParams + r.ctorFields
  ctor_decl : ∃ ci_ctor, E.lookup r.ctorName = some ci_ctor ∧ constAllowed safety ci_ctor ∧
    ci_ctor.type.LevelWF ci_ctor.uvars ∧ (∀ l ∈ r.ctorLevels, l.WF U) ∧
    r.ctorLevels.length = ci_ctor.uvars ∧
    ci_ctor.type.instL r.ctorLevels = Expr.forallTel ctorDoms ctorRet
  df : Equation
  ls_eq : List VLevel
  eq_mem : eqs df
  eq_allowed : eqAllowed safety df
  eq_lhs_wf : df.lhs.LevelWF df.uvars
  eq_rhs_wf : df.rhs.LevelWF df.uvars
  eq_ty_wf : df.type.LevelWF df.uvars
  eq_ls_wf : ∀ l ∈ ls_eq, l.WF U
  eq_ls_len : ls_eq.length = df.uvars
  eqDoms : List Expr
  eqLvls : List VLevel
  eqLhsBody : Expr
  eqRet : Expr
  eqDoms_len : eqDoms.length = r.preArity + r.ctorFields
  eq_formed : FormedTelescope ext pg E eqs U safety [] eqDoms eqLvls
  eq_lhs_eq : df.lhs.instL ls_eq = Expr.lamTel eqDoms eqLhsBody
  eq_rhs_eq : df.rhs.instL ls_eq = Expr.lamTel eqDoms r.rhsBody
  eq_ty_eq : df.type.instL ls_eq = Expr.forallTel eqDoms eqRet
  eq_lhs_typed : TypedHasType ext pg E eqs U safety
    (telescopePrefixCtx eqDoms eqDoms.length) eqLhsBody eqRet
  eq_rhs_fast : FastTyped ext pg E eqs U safety
    (telescopePrefixCtx eqDoms eqDoms.length) r.rhsBody eqRet
  eqDoms_pre : eqDoms.take r.preArity = recPreDoms
  ctorParams_le : r.ctorParams ≤ r.preArity
  eqDoms_fields_align : ∀ (preArgs ctorArgs : List Expr),
    preArgs.length = r.preArity →
    ctorArgs.length = r.ctorParams + r.ctorFields →
    ctorArgs.take r.ctorParams = preArgs.take r.ctorParams →
    ∀ (j : Nat) (hj : j < r.ctorFields),
      (eqDoms[r.preArity + j]'(by omega)).substAll
        (((ctorArgs.drop r.ctorParams).take j).reverse ++ preArgs.reverse) 0 =
      (ctorDoms[r.ctorParams + j]'(by omega)).substAll (ctorArgs.take (r.ctorParams + j)).reverse 0
  eq_lhs_subst : ∀ (preArgs ctorArgs : List Expr),
    preArgs.length = r.preArity →
    ctorArgs.length = r.ctorParams + r.ctorFields →
    ctorArgs.take r.ctorParams = preArgs.take r.ctorParams →
    eqLhsBody.substAll ((ctorArgs.drop r.ctorParams).reverse ++ preArgs.reverse) 0 =
      ((Expr.const r.recName r.recLevels).appN preArgs).app
        ((Expr.const r.ctorName r.ctorLevels).appN ctorArgs)
  eq_ret_subst : ∀ (preArgs ctorArgs : List Expr),
    preArgs.length = r.preArity →
    ctorArgs.length = r.ctorParams + r.ctorFields →
    ctorArgs.take r.ctorParams = preArgs.take r.ctorParams →
    eqRet.substAll ((ctorArgs.drop r.ctorParams).reverse ++ preArgs.reverse) 0 =
      recRet.substAll (((Expr.const r.ctorName r.ctorLevels).appN ctorArgs) :: preArgs.reverse) 0

/-- Multi-step admission certificate for a `RecFastRule`: extends
`RecRuleCoreAdmitted` with `ret_transferable`, ensuring `FastTyped` is preserved
across arbitrary multi-step reductions inside the major premise without unique
typing. -/
structure RecRuleAdmitted (ext : Bool) (pg : ProjGuardPolicy) (E : Env)
    (eqs : Equation → Prop) (U : Nat) (safety : DefinitionSafety) (r : RecFastRule)
    extends RecRuleCoreAdmitted ext pg E eqs U safety r where
  ret_transferable : recRet.hasLooseBVar 0 = false ∨ isRigidAtomicType E recRet

/-- Full genuine Lean `Spec` admission certificate for a `LeanFastCfg`:
* `closed`: environment closedness (`EnvClosed cfg.E eqs`)
* `ctx_typed`: every local `let`-binding in `cfg.Γ` is `FastTyped` at its declared type
* `delta_admitted`: every `deltaJ`-unfoldable constant's instantiated body is `FastTyped`
  at its declared instantiated type
* `struct_ctor_ret`: every single-constructor structure in `cfg.E` has standard
  constructor return-type shape (`StructCtorRetOk`)
* `arith_admitted`: every admitted `NatOp` in `cfg.arithL` satisfies `NatOpAdmitted`
* `rec_admitted`: every admitted `RecFastRule` in `cfg.recRules` satisfies `RecRuleAdmitted`. -/
structure CfgAdmitted (ext : Bool) (pg : ProjGuardPolicy) (cfg : LeanFastCfg ext)
    (eqs : Equation → Prop) : Prop where
  pg_eq : cfg.pg = pg
  closed : EnvClosed cfg.E eqs
  ctx_typed : CtxFastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
  delta_admitted : ∀ c ci val ls,
    cfg.E.lookup c = some ci →
    constAllowed cfg.safety ci →
    ci.deltaValue? = some val →
    ci.type.LevelWF ci.uvars →
    val.LevelWF ci.uvars →
    (∀ l ∈ ls, l.WF cfg.U) →
    ls.length = ci.uvars →
    FastTyped ext pg cfg.E eqs cfg.U cfg.safety [] (val.instL ls) (ci.type.instL ls)
  struct_ctor_ret : ∀ tn r, Check.structRec? cfg.E tn = some r → StructCtorRetOk tn r
  arith_admitted : ∀ op ∈ cfg.arithL,
    NatOpAdmitted ext pg cfg.E eqs cfg.U cfg.safety op
  rec_admitted : ∀ r ∈ cfg.recRules,
    Nonempty (RecRuleAdmitted ext pg cfg.E eqs cfg.U cfg.safety r)

/-! ### Per-rule soundness lemmas -/

/-- **Directly saturated non-`Prop` `projBeta` typed soundness (zero unique typing):**
given a well-typed projection `.proj tn i s` whose target is a directly saturated
constructor `(Expr.const r.ctorNm ls_c).appN args` passing `projBetaFast` (which
checks `Check.neverPropB cfg.pg (r.lT.inst ls_c) = true` and exact saturation),
`TypedDefEq` and `FastTyped` both hold for the projected field `val = args[r.nP + i]`. -/
theorem projBeta_typed_sound {ext : Bool} {pg : ProjGuardPolicy} {cfg : LeanFastCfg ext}
    {eqs : Equation → Prop} (hadm : CfgAdmitted ext pg cfg eqs)
    {tn : Name} {r : Check.StructRec} {i : Nat} {s val R : Expr}
    (hr : Check.structRec? cfg.E tn = some r)
    (hfast : projBetaFast cfg r i s = some val)
    (ht : FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ (.proj tn i s) R) :
    TypedDefEq ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ (.proj tn i s) val R ∧
    FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ val R := by
  have closed := hadm.closed
  obtain ⟨hext, r', ls, params, indices, lvls, hr', hi, hp, hind, hls1, hls2, hlsScope,
    hctorScope, hnp, formed, htr, hsort, hs, hfill, hconvR⟩ := ht.proj_inv
  rw [hr] at hr'; cases Option.some.inj hr'
  unfold projBetaFast at hfast
  rw [ite_eq_left hext] at hfast
  cases hsp : Check.spine s [] with
  | mk hd args =>
    rw [hsp] at hfast
    cases hd with
    | const c ls_c =>
      dsimp only at hfast
      split at hfast
      · rename_i hcond
        obtain ⟨hc, _, hargs_len, hls_c1, hls_c2, _, _⟩ := hcond
        have hc_eq : c = r.ctorNm := nameEqB_iff.mp hc
        subst hc_eq
        have hs_eq : s = (Expr.const r.ctorNm ls_c).appN args := by
          have h := Check.spine_appN s []
          rw [hsp] at h
          simpa using h.symm
        obtain ⟨nN, allNms, isRefl, uInd, uCtor, htn_lk, hctor_lk, _, hΔC⟩ :=
          Check.structRec?_sound hr
        -- Invert `hs` at the saturated constructor spine `(Expr.const r.ctorNm ls_c).appN args`
        rw [hs_eq] at hs
        have hctor_ty_inst : (Expr.forallTel r.ΔC r.BC).instL ls_c =
            Expr.forallTel (r.ΔC.map (·.instL ls_c)) (r.BC.instL ls_c) :=
          Expr.instL_forallTel ls_c r.ΔC r.BC
        obtain ⟨hargs_fill, hconv_ret⟩ :=
          hs.appN_const_inv closed hctor_lk hctor_ty_inst (by simp [hΔC, hargs_len])
        -- Use `StructCtorRetOk` + `StructConv.structApp_left` to prove `ls_c = ls` and `args.take r.nP = params`
        obtain ⟨ctorIdx, hctorIdx_len, hBC_eq⟩ :=
          hadm.struct_ctor_ret tn r hr ls_c args hls_c2 hargs_len
        rw [hBC_eq] at hconv_ret
        obtain ⟨idx₂, hidx₂_len, hstruct_eq⟩ :=
          hconv_ret.structApp_left hr (by simp [hargs_len]) hctorIdx_len rfl
        have hsp_eq := congrArg (fun e => Check.spine e []) hstruct_eq
        rw [spine_const_appN, spine_const_appN] at hsp_eq
        simp only [Prod.mk.injEq, Expr.const.injEq] at hsp_eq
        obtain ⟨⟨_, hls_eq⟩, happ_eq⟩ := hsp_eq
        subst hls_eq
        obtain ⟨hparams_eq, _⟩ := List.append_inj happ_eq (by simp [hp, hargs_len])
        -- Now `params = args.take r.nP` and `ls = ls_c`!
        let doms := r.ΔC.map (·.instL ls)
        have hdoms_len : doms.length = r.nP + r.nF := by simp [doms, hΔC]
        have hargs_fill' : FastFilling ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
            (telescopePrefix doms doms.length) args.reverse := hargs_fill
        have hargs_gen : GeneralFilling ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
            (telescopePrefix doms doms.length) args.reverse :=
          hargs_fill'.toGeneralFilling closed
        -- Telescope walk for `TypedDefEq.projBeta`
        obtain ⟨hl1, hl2, hl3, hr0, hsteps, hnext⟩ :=
          telWalk_specs doms (r.BC.instL ls) args (r.nP + r.nF) (by omega) (by omega)
        have hwalk_typed : ∀ k : Fin (r.nP + r.nF),
            TypedDefEq ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
              (args.getD k.val (.sort .zero)) (args.getD k.val (.sort .zero))
              ((telWalkDoms doms args (r.nP + r.nF)).getD k.val (.sort .zero)) := by
          intro k
          have hk_d : k.val < doms.length := by omega
          have hk_a : k.val < args.length := by omega
          have harg_k := (hargs_fill'.getElem_fast (by omega) hk_d).toTyped closed
          have hget_a : args.getD k.val (.sort .zero) = args[k.val]'hk_a := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_a]; rfl
          have hget_d : (telWalkDoms doms args (r.nP + r.nF)).getD k.val (.sort .zero) =
              doms[k.val].substAll (args.take k.val).reverse 0 := by
            rw [List.getD_eq_getElem?_getD]
            simp only [telWalkDoms, List.getElem?_map, List.getElem?_range k.isLt, Option.map_some,
              Option.getD_some]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_d, Option.getD_some]
          rw [hget_a, hget_d]
          exact harg_k
        -- Strong induction on `j < r.nF` proving `projBeta` + field-type conversion at every `j`
        have hind_proj : ∀ (j : Nat) (hj : j < r.nF),
            TypedDefEq ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
              (.proj tn j ((Expr.const r.ctorNm ls).appN args))
              (args[r.nP + j]'(by omega))
              (projFieldType r ls params tn ((Expr.const r.ctorNm ls).appN args) j) ∧
            TypedDefEq ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
              (projFieldType r ls params tn ((Expr.const r.ctorNm ls).appN args) j)
              ((doms[r.nP + j]'(by omega)).substAll (args.take (r.nP + j)).reverse 0)
              (.sort (lvls[r.nP + j]'(formed.length_eq ▸ (by omega : r.nP + j < doms.length)))) := by
          intro j
          induction j using Nat.strongRecOn with
          | ind j ih =>
            intro hj
            have hfin_lt : r.nP + j < doms.length := by omega
            -- Compare `as = params ++ [proj 0 s, ..., proj (j-1) s]` with `bs = args.take (r.nP + j)`
            let as := params ++ (List.range j).map fun k =>
              Expr.proj tn k ((Expr.const r.ctorNm ls).appN args)
            let bs := args.take (r.nP + j)
            have has_len : as.length = r.nP + j := by simp [as, hp]
            have hbs_len : bs.length = r.nP + j := by simp [bs, hargs_len]; omega
            have heq_ab : ∀ (k : Nat) (hk : k < r.nP + j),
                TypedDefEq ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
                  (as[k]'(by omega)) (bs[k]'(by omega))
                  (((doms.take (r.nP + j))[k]'(by simp [hdoms_len]; omega)).substAll (as.take k).reverse 0) := by
              intro k hk
              by_cases hkp : k < r.nP
              · have has_k : as[k]'(by omega) = params[k]'(by omega) := by
                  simp [as, List.getElem_append_left (by omega : k < params.length)]
                have hbs_k : bs[k]'(by omega) = params[k]'(by omega) := by
                  have h1 : bs[k]'(by omega) = args[k]'(by omega) := List.getElem_take
                  have h2 : params[k]'(by omega) = args[k]'(by omega) := by
                    simp [hparams_eq]
                  exact h1.trans h2.symm
                have htake_k : as.take k = args.take k := by
                  have h1 : as.take k = params.take k := by
                    simp [as, List.take_append_of_le_length (by omega : k ≤ params.length)]
                  rw [h1, hparams_eq, List.take_take, Nat.min_eq_left (Nat.le_of_lt hkp)]
                rw [has_k, hbs_k, htake_k, List.getElem_take]
                have harg_k := (hargs_fill'.getElem_fast (by omega) (by omega : k < doms.length)).toTyped closed
                have hp_eq_a : params[k]'(by omega) = args[k]'(by omega) := by
                  simp [hparams_eq]
                simpa [hp_eq_a] using harg_k
              · have hm : k - r.nP < j := by omega
                have hk_eq : r.nP + (k - r.nP) = k := by omega
                have has_k : as[k]'(by omega) =
                    Expr.proj tn (k - r.nP) ((Expr.const r.ctorNm ls).appN args) := by
                  simp [as, List.getElem_append_right (by omega : params.length ≤ k), hp]
                have hbs_k : bs[k]'(by omega) = args[r.nP + (k - r.nP)]'(by omega) := by
                  simp [bs, hk_eq]
                have htake_k : (as.take k).reverse =
                    projEnv params tn ((Expr.const r.ctorNm ls).appN args) (k - r.nP) := by
                  have h1 : as.take k = params ++
                      ((List.range j).map fun m =>
                        Expr.proj tn m ((Expr.const r.ctorNm ls).appN args)).take (k - r.nP) := by
                    rw [show as = params ++ (List.range j).map fun m =>
                        Expr.proj tn m ((Expr.const r.ctorNm ls).appN args) from rfl,
                      List.take_append, List.take_of_length_le (by omega), hp]
                  rw [h1, ← List.map_take, List.take_range, Nat.min_eq_left (Nat.le_of_lt hm)]
                  simp [projEnv, List.reverse_append]
                have hdom_k : ((doms.take (r.nP + j))[k]'(by simp [hdoms_len]; omega)).substAll
                    (as.take k).reverse 0 =
                    projFieldType r ls params tn ((Expr.const r.ctorNm ls).appN args) (k - r.nP) := by
                  rw [List.getElem_take, htake_k]
                  unfold projFieldType
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : r.nP + (k - r.nP) < r.ΔC.length),
                    Option.getD_some]
                  simp [doms, hk_eq]
                rw [has_k, hbs_k, hdom_k]
                exact (ih (k - r.nP) hm (by omega)).1
            have hformed_pre : FormedTelescope ext pg cfg.E eqs cfg.U cfg.safety []
                (doms.take (r.nP + j)) (lvls.take (r.nP + j)) :=
              { length_eq := by simp [doms, formed.length_eq]
                binder_formed := fun m hm => by
                  have hm' : m < r.nP + j := by simp [hdoms_len] at hm; omega
                  have hm_d : m < doms.length := by omega
                  have hctx : telescopePrefixCtx (doms.take (r.nP + j)) m =
                      telescopePrefixCtx doms m := by
                    simp [telescopePrefixCtx, telescopePrefix, List.take_take,
                      Nat.min_eq_left (Nat.le_of_lt hm')]
                  simpa [doms, hctx, List.getElem_take] using formed.binder_formed m hm_d }
            have hbody_dom : TypedHasType ext pg cfg.E eqs cfg.U cfg.safety
                (telescopePrefixCtx (doms.take (r.nP + j)) (doms.take (r.nP + j)).length)
                doms[r.nP + j] (.sort (lvls[r.nP + j]'(formed.length_eq ▸ hfin_lt))) := by
              have hlen_t : (doms.take (r.nP + j)).length = r.nP + j := by simp [hdoms_len]; omega
              have hctx : telescopePrefixCtx (doms.take (r.nP + j)) (doms.take (r.nP + j)).length =
                  telescopePrefixCtx doms (r.nP + j) := by
                rw [hlen_t]; simp [telescopePrefixCtx, telescopePrefix, List.take_take]
              rw [hctx]
              simpa only [List.append_nil] using formed.binder_formed (r.nP + j) hfin_lt
            have hconv_ty : TypedDefEq ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
                (projFieldType r ls params tn ((Expr.const r.ctorNm ls).appN args) j)
                (doms[r.nP + j].substAll (args.take (r.nP + j)).reverse 0)
                (.sort (lvls[r.nP + j]'(formed.length_eq ▸ hfin_lt))) := by
              have hcongr := typedDefEq_substAll_congr closed hformed_pre hbody_dom
                (as := as) (bs := bs)
                (by rw [has_len, List.length_take, hdoms_len]; omega)
                (by rw [hbs_len, List.length_take, hdoms_len]; omega)
                (fun k hk => heq_ab k (by simp [hdoms_len] at hk; omega))
              have hpf_eq : doms[r.nP + j].substAll as.reverse 0 =
                  projFieldType r ls params tn ((Expr.const r.ctorNm ls).appN args) j := by
                unfold projFieldType projEnv
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : r.nP + j < r.ΔC.length),
                  Option.getD_some]
                simp [doms, as, List.reverse_append]
              rwa [hpf_eq] at hcongr
            -- Now apply `TypedDefEq.projBeta`!
            have hproj_refl : TypedHasType ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
                (.proj tn j ((Expr.const r.ctorNm ls).appN args))
                (projFieldType r ls params tn ((Expr.const r.ctorNm ls).appN args) j) :=
              (projLiteral_of_formed closed hext hr hp hind hls1 hls2 hlsScope
                hctorScope hnp formed hsort (hs.toTyped closed) hfill j hj).2
            have hval_refl : TypedHasType ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
                (args[r.nP + j]'(by omega))
                (projFieldType r ls params tn ((Expr.const r.ctorNm ls).appN args) j) :=
              .defeqDF (.symm hconv_ty) ((hargs_fill'.getElem_fast (by omega) hfin_lt).toTyped closed)
            have hbeta := TypedDefEq.projBeta
              (ΔC := r.ΔC) (BC := r.BC)
              (aTys := telWalkTys doms (r.BC.instL ls) args (r.nP + r.nF))
              (aDoms := telWalkDoms doms args (r.nP + r.nF))
              (aBodies := telWalkBodies doms (r.BC.instL ls) args (r.nP + r.nF))
              hext htn_lk hctor_lk hΔC hls2 hj hargs_len
              (List.getElem?_eq_getElem (by omega : r.nP + j < args.length))
              hl1 hl2 hl3 (by simpa [doms, Expr.instL_forallTel] using hr0)
              hsteps hnext hwalk_typed hproj_refl hval_refl
            exact ⟨hbeta, hconv_ty⟩
        -- Extract at `j = i`
        have hval_eq : args[r.nP + i]'(by omega) = val := by
          rw [List.getElem?_eq_getElem (by omega : r.nP + i < args.length)] at hfast
          exact Option.some.inj hfast
        obtain ⟨hbeta_i, hconv_ty_i⟩ := hind_proj i hi
        rw [hval_eq] at hbeta_i
        have hval_fast_raw : FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ val
            ((doms[r.nP + i]'(by omega)).substAll (args.take (r.nP + i)).reverse 0) := by
          rw [← hval_eq]
          exact hargs_fill'.getElem_fast (by omega) (by omega : r.nP + i < doms.length)
        -- Transfer `FastTyped` along `FieldTypeTransferable`
        have hval_fast_pf : FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ val
            (projFieldType r ls params tn ((Expr.const r.ctorNm ls).appN args) i) := by
          rcases htr i (Nat.le_refl i) (by omega) with hno_loose | hrigid
          · have hpf_eq : (doms[r.nP + i]'(by omega)).substAll (args.take (r.nP + i)).reverse 0 =
                projFieldType r ls params tn ((Expr.const r.ctorNm ls).appN args) i := by
              unfold projFieldType projEnv
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : r.nP + i < r.ΔC.length),
                Option.getD_some]
              have h1 : args.take (r.nP + i) = params ++ (args.drop r.nP).take i := by
                rw [hparams_eq, ← List.take_add]
              rw [h1, List.reverse_append]
              simp only [doms, List.getElem_map]
              have hnl : ∀ m < i, ((r.ΔC[r.nP + i]'(by omega)).instL ls).hasLooseBVar m = false := by
                intro m hm
                simpa [hasLooseBVar_instL] using hno_loose m hm
              have hl1 : ((args.drop r.nP).take i).reverse.length = i := by simp [hargs_len]; omega
              have hl2 : ((List.range i).map fun k =>
                  Expr.proj tn k ((Expr.const r.ctorNm ls).appN args)).reverse.length = i := by simp
              have he1 := substAll_append_eq_of_no_loose
                ((args.drop r.nP).take i).reverse params.reverse
                (e := (r.ΔC[r.nP + i]'(by omega)).instL ls) (j := 0) (by simpa [hl1] using hnl)
              have he2 := substAll_append_eq_of_no_loose
                ((List.range i).map fun k => Expr.proj tn k ((Expr.const r.ctorNm ls).appN args)).reverse
                params.reverse
                (e := (r.ΔC[r.nP + i]'(by omega)).instL ls) (j := 0) (by simpa [hl2] using hnl)
              have hmap_eq : (((args.drop r.nP).take i).reverse.map fun _ => Expr.sort .zero) =
                  (((List.range i).map fun k => Expr.proj tn k ((Expr.const r.ctorNm ls).appN args)).reverse.map
                    fun _ => Expr.sort .zero) := by
                rw [List.map_const', List.map_const', hl1, hl2]
              rw [he1, he2, hmap_eq]
            rwa [hpf_eq] at hval_fast_raw
          · have hrig_raw : isRigidAtomicType cfg.E
                ((doms[r.nP + i]'(by omega)).substAll (args.take (r.nP + i)).reverse 0) := by
              simpa [doms] using (hrigid.instL ls).substAll (args.take (r.nP + i)).reverse 0
            have hrig_pf : isRigidAtomicType cfg.E
                (projFieldType r ls params tn ((Expr.const r.ctorNm ls).appN args) i) := by
              unfold projFieldType
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by omega : r.nP + i < r.ΔC.length), Option.getD_some]
              exact (hrigid.instL ls).substAll _ 0
            exact .conv hval_fast_raw (.atomic hrig_raw hrig_pf (.symm hconv_ty_i))
        rw [hs_eq] at hconvR ⊢
        exact ⟨hconvR.toLift _ _ hbeta_i, hval_fast_pf.conv_chain hconvR⟩
      · cases hfast
    | _ => cases hfast

/-- Stepping the target `s ↦ s'` of `.proj tn i s` preserves both `TypedDefEq`
and `FastTyped` (using `projLiteral_of_formed` + `FieldTypeTransferable`). -/
private theorem proj_step_typed_sound {ext : Bool} {pg : ProjGuardPolicy}
    {cfg : LeanFastCfg ext} {eqs : Equation → Prop} (closed : EnvClosed cfg.E eqs)
    {tn : Name} {i : Nat} {s s' R : Expr}
    (ht : FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ (.proj tn i s) R)
    (ihs : ∀ {T}, FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ s T →
      TypedDefEq ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ s s' T ∧
      FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ s' T) :
    TypedDefEq ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ (.proj tn i s) (.proj tn i s') R ∧
    FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ (.proj tn i s') R := by
  obtain ⟨hext, r, ls, params, indices, lvls, hr, hi, hp, hind, hls1, hls2, hlsScope,
    hctorScope, hnp, formed, htr, hsort, hs, hfill, hconvR⟩ := ht.proj_inv
  obtain ⟨hs_eq, hs'⟩ := ihs hs
  have hproj_eq := (projLiteral_of_formed closed hext hr hp hind hls1 hls2 hlsScope
    hctorScope hnp formed hsort hs_eq hfill i hi).2
  have hfast' : FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ (.proj tn i s')
      (projFieldType r ls params tn s' i) :=
    .proj hext hr hi hp hind hls1 hls2 hlsScope hctorScope hnp formed htr hsort hs' hfill
  have hfast_pf : FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ (.proj tn i s')
      (projFieldType r ls params tn s i) := by
    obtain ⟨_, _, _, _, _, _, _, _, hΔC⟩ := Check.structRec?_sound hr
    rcases htr i (Nat.le_refl i) (by omega) with hno_loose | hrigid
    · rw [projFieldType_eq_of_no_loose (by omega) hno_loose (s₂ := s)] at hfast'
      exact hfast'
    · let doms := r.ΔC.map (·.instL ls)
      have hdoms_len : doms.length = r.nP + r.nF := by simp [doms, hΔC]
      have hfin_lt : r.nP + i < doms.length := by omega
      let as' := params ++ (List.range i).map fun k => Expr.proj tn k s'
      let as := params ++ (List.range i).map fun k => Expr.proj tn k s
      have has'_len : as'.length = r.nP + i := by simp [as', hp]
      have has_len : as.length = r.nP + i := by simp [as, hp]
      have hfill_p : ∀ (k : Nat) (hk : k < r.nP),
          TypedHasType ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
            (params[k]'(by omega)) ((doms[k]'(by omega)).substAll (params.take k).reverse 0) := by
        intro k hk
        have hdrop : ∀ (m : Nat) {ts vs : List Expr},
            GeneralFilling ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ ts vs →
            GeneralFilling ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ (ts.drop m) (vs.drop m) := by
          intro m; induction m with
          | zero => intro _ _ h; exact h
          | succ m ihm => intro _ _ h; cases h with | empty => exact .empty | next p _ => exact ihm p
        have h1 := hdrop (r.nP - (k + 1)) hfill
        have hlen_p : (doms.take r.nP).length = r.nP := by simp [hdoms_len]
        have hts : (telescopePrefix doms r.nP).drop (r.nP - (k + 1)) =
            telescopePrefix doms (k + 1) := by
          have hr1 := (List.reverse_take (l := doms.take r.nP) (i := k + 1)).symm
          rw [hlen_p] at hr1
          simpa [telescopePrefix, List.take_take, Nat.min_eq_left (by omega : k + 1 ≤ r.nP)] using hr1
        have hvs : params.reverse.drop (r.nP - (k + 1)) = (params.take (k + 1)).reverse := by
          rw [← hp, ← List.reverse_take]
        rw [hts, hvs, telescopePrefix_succ (by omega : k < doms.length)] at h1
        have htk : params.take (k + 1) = params.take k ++ [params[k]'(by omega)] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
        rw [htk, List.reverse_append, List.reverse_singleton, List.singleton_append] at h1
        cases h1 with
        | next _ ha => exact ha
      have heq_aa : ∀ (k : Nat) (hk : k < r.nP + i),
          TypedDefEq ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
            (as'[k]'(by omega)) (as[k]'(by omega))
            (((doms.take (r.nP + i))[k]'(by simp [hdoms_len]; omega)).substAll (as'.take k).reverse 0) := by
        intro k hk
        by_cases hkp : k < r.nP
        · have h1 : as'[k]'(by omega) = params[k]'(by omega) := by
            simp [as', List.getElem_append_left (by omega : k < params.length)]
          have h2 : as[k]'(by omega) = params[k]'(by omega) := by
            simp [as, List.getElem_append_left (by omega : k < params.length)]
          have h3 : as'.take k = params.take k := by
            simp [as', List.take_append_of_le_length (by omega : k ≤ params.length)]
          rw [h1, h2, h3, List.getElem_take]
          exact hfill_p k hkp
        · have hm : k - r.nP < i := by omega
          have hk_eq : r.nP + (k - r.nP) = k := by omega
          have h1 : as'[k]'(by omega) = Expr.proj tn (k - r.nP) s' := by
            simp [as', List.getElem_append_right (by omega : params.length ≤ k), hp]
          have h2 : as[k]'(by omega) = Expr.proj tn (k - r.nP) s := by
            simp [as, List.getElem_append_right (by omega : params.length ≤ k), hp]
          have h3 : (as'.take k).reverse = projEnv params tn s' (k - r.nP) := by
            have htk : as'.take k = params ++
                ((List.range i).map fun m => Expr.proj tn m s').take (k - r.nP) := by
              rw [show as' = params ++ (List.range i).map fun m => Expr.proj tn m s' from rfl,
                List.take_append, List.take_of_length_le (by omega), hp]
            rw [htk, ← List.map_take, List.take_range, Nat.min_eq_left (Nat.le_of_lt hm)]
            simp [projEnv, List.reverse_append]
          have hdom_k : ((doms.take (r.nP + i))[k]'(by simp [hdoms_len]; omega)).substAll
              (as'.take k).reverse 0 = projFieldType r ls params tn s' (k - r.nP) := by
            rw [List.getElem_take, h3]
            unfold projFieldType
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : r.nP + (k - r.nP) < r.ΔC.length),
              Option.getD_some]
            simp [doms, hk_eq]
          rw [h1, h2, hdom_k]
          exact (projLiteral_of_formed closed hext hr hp hind hls1 hls2 hlsScope hctorScope
            hnp formed hsort (.symm hs_eq) hfill (k - r.nP) (by omega)).2
      have hformed_pre : FormedTelescope ext pg cfg.E eqs cfg.U cfg.safety []
          (doms.take (r.nP + i)) (lvls.take (r.nP + i)) :=
        { length_eq := by simp [doms, formed.length_eq]
          binder_formed := fun m hm => by
            have hm' : m < r.nP + i := by simp [hdoms_len] at hm; omega
            have hm_d : m < doms.length := by omega
            have hctx : telescopePrefixCtx (doms.take (r.nP + i)) m = telescopePrefixCtx doms m := by
              simp [telescopePrefixCtx, telescopePrefix, List.take_take,
                Nat.min_eq_left (Nat.le_of_lt hm')]
            simpa [doms, hctx, List.getElem_take] using formed.binder_formed m hm_d }
      have hbody_dom : TypedHasType ext pg cfg.E eqs cfg.U cfg.safety
          (telescopePrefixCtx (doms.take (r.nP + i)) (doms.take (r.nP + i)).length)
          doms[r.nP + i] (.sort (lvls[r.nP + i]'(formed.length_eq ▸ hfin_lt))) := by
        have hlen_t : (doms.take (r.nP + i)).length = r.nP + i := by simp [hdoms_len]; omega
        have hctx : telescopePrefixCtx (doms.take (r.nP + i)) (doms.take (r.nP + i)).length =
            telescopePrefixCtx doms (r.nP + i) := by
          rw [hlen_t]; simp [telescopePrefixCtx, telescopePrefix, List.take_take]
        rw [hctx]
        simpa only [List.append_nil] using formed.binder_formed (r.nP + i) hfin_lt
      have hcongr := typedDefEq_substAll_congr closed hformed_pre hbody_dom
        (as := as') (bs := as)
        (by rw [has'_len, List.length_take, hdoms_len]; omega)
        (by rw [has_len, List.length_take, hdoms_len]; omega)
        (fun k hk => heq_aa k (by simp [hdoms_len] at hk; omega))
      have hpf1 : doms[r.nP + i].substAll as'.reverse 0 = projFieldType r ls params tn s' i := by
        unfold projFieldType projEnv
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : r.nP + i < r.ΔC.length),
          Option.getD_some]
        simp [doms, as', List.reverse_append]
      have hpf2 : doms[r.nP + i].substAll as.reverse 0 = projFieldType r ls params tn s i := by
        unfold projFieldType projEnv
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : r.nP + i < r.ΔC.length),
          Option.getD_some]
        simp [doms, as, List.reverse_append]
      rw [hpf1, hpf2] at hcongr
      have hrig_pf : ∀ s₀, isRigidAtomicType cfg.E (projFieldType r ls params tn s₀ i) := by
        intro s₀
        unfold projFieldType
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : r.nP + i < r.ΔC.length), Option.getD_some]
        exact (hrigid.instL ls).substAll _ 0
      exact .conv hfast' (.atomic (hrig_pf s') (hrig_pf s) hcongr)
  exact ⟨hconvR.toLift _ _ hproj_eq, hfast_pf.conv_chain hconvR⟩

/-- **Standalone dependent-motive recursor firing soundness (`rec_dep_fire_typed_sound`):**
holds for **arbitrary dependent motives** (requires only `RecRuleCoreAdmitted`,
no `ret_transferable` restriction!), discharging directly saturated `ι` firing
into BOTH `TypedDefEq` (via `TypedDefEq.extra` + `lamTel_appN_beta`) AND
`FastTyped` (via `FastFilling.substitute_top`). -/
theorem rec_dep_fire_typed_sound {ext : Bool} {pg : ProjGuardPolicy}
    {E : Env} {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs) {Γ : List LocalDecl}
    {r : RecFastRule} (radm : RecRuleCoreAdmitted ext pg E eqs U safety r)
    {preArgs ctorArgs : List Expr} {R : Expr}
    (hpre_len : preArgs.length = r.preArity)
    (hctor_len : ctorArgs.length = r.ctorParams + r.ctorFields)
    (hparams : ctorArgs.take r.ctorParams = preArgs.take r.ctorParams)
    (ht : FastTyped ext pg E eqs U safety Γ
      (((Expr.const r.recName r.recLevels).appN preArgs).app
        ((Expr.const r.ctorName r.ctorLevels).appN ctorArgs)) R) :
    TypedDefEq ext pg E eqs U safety Γ
      (((Expr.const r.recName r.recLevels).appN preArgs).app
        ((Expr.const r.ctorName r.ctorLevels).appN ctorArgs))
      (r.rhsBody.substAll ((ctorArgs.drop r.ctorParams).reverse ++ preArgs.reverse) 0) R ∧
    FastTyped ext pg E eqs U safety Γ
      (r.rhsBody.substAll ((ctorArgs.drop r.ctorParams).reverse ++ preArgs.reverse) 0) R := by
  obtain ⟨ci_rec, hrec_lk, _, _, _, _, hrec_ty⟩ := radm.rec_decl
  obtain ⟨ci_ctor, hctor_lk, _, _, _, _, hctor_ty⟩ := radm.ctor_decl
  let major := (Expr.const r.ctorName r.ctorLevels).appN ctorArgs
  -- 1. Invert outer recursor application spine
  have ht_appN : FastTyped ext pg E eqs U safety Γ
      ((Expr.const r.recName r.recLevels).appN (preArgs ++ [major])) R := by
    simpa [Expr.appN_append, Expr.appN_cons, Expr.appN_nil, major] using ht
  obtain ⟨hfill_rec, hconvR⟩ := ht_appN.appN_const_inv closed hrec_lk hrec_ty
    (by simp [hpre_len, radm.recPreDoms_len])
  have hpre_tel : telescopePrefix (radm.recPreDoms ++ [radm.majorDom])
      (radm.recPreDoms ++ [radm.majorDom]).length =
      radm.majorDom :: telescopePrefix radm.recPreDoms radm.recPreDoms.length := by
    simp only [telescopePrefix, List.take_length, List.reverse_append,
      List.reverse_singleton, List.singleton_append]
  rw [hpre_tel, List.reverse_append, List.reverse_singleton, List.singleton_append] at hfill_rec
  cases hfill_rec with
  | next hpre_fill hmajor =>
    -- 2. Invert constructor major premise spine
    obtain ⟨hctor_fill, _⟩ := hmajor.appN_const_inv closed hctor_lk hctor_ty
      (by simp [hctor_len, radm.ctorDoms_len])
    -- 3. Assemble full `FastFilling` over `radm.eqDoms`
    let allArgs := preArgs ++ ctorArgs.drop r.ctorParams
    have hall_rev : allArgs.reverse = (ctorArgs.drop r.ctorParams).reverse ++ preArgs.reverse := by
      simp [allArgs, List.reverse_append]
    have hall_len : allArgs.length = radm.eqDoms.length := by
      simp [allArgs, hpre_len, hctor_len, radm.eqDoms_len]
    have hfill_k : ∀ k : Nat, k ≤ r.ctorFields →
        FastFilling ext pg E eqs U safety Γ
          (telescopePrefix radm.eqDoms (r.preArity + k))
          (((ctorArgs.drop r.ctorParams).take k).reverse ++ preArgs.reverse) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp only [Nat.add_zero, List.take_zero, List.reverse_nil, List.nil_append]
        have htp : telescopePrefix radm.eqDoms r.preArity =
            telescopePrefix radm.recPreDoms radm.recPreDoms.length := by
          simp only [telescopePrefix, List.take_length, radm.eqDoms_pre]
        rw [htp]; exact hpre_fill
      | succ k ih =>
        intro hk
        have hlt_f : k < r.ctorFields := Nat.lt_of_succ_le hk
        have hlt_eq : r.preArity + k < radm.eqDoms.length := by rw [radm.eqDoms_len]; omega
        have hprev := ih (Nat.le_of_lt hlt_f)
        rw [show r.preArity + (k + 1) = (r.preArity + k) + 1 by omega,
          telescopePrefix_succ hlt_eq]
        have htake_d : (ctorArgs.drop r.ctorParams).take (k + 1) =
            (ctorArgs.drop r.ctorParams).take k ++ [ctorArgs[r.ctorParams + k]'(by omega)] := by
          rw [List.take_add_one, List.getElem?_drop,
            List.getElem?_eq_getElem (by omega : r.ctorParams + k < ctorArgs.length)]; rfl
        rw [htake_d, List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.cons_append]
        refine .next hprev ?_
        rw [radm.eqDoms_fields_align preArgs ctorArgs hpre_len hctor_len hparams k hlt_f]
        have harg := hctor_fill.getElem_fast (by rw [hctor_len, radm.ctorDoms_len])
          (by rw [radm.ctorDoms_len]; omega : r.ctorParams + k < radm.ctorDoms.length)
        exact harg
    have hall_fill : FastFilling ext pg E eqs U safety Γ
        (telescopePrefix radm.eqDoms radm.eqDoms.length) allArgs.reverse := by
      have hfull := hfill_k r.ctorFields (Nat.le_refl _)
      have htd : (ctorArgs.drop r.ctorParams).take r.ctorFields = ctorArgs.drop r.ctorParams := by
        apply List.take_of_length_le; simp [hctor_len]
      rw [htd, ← radm.eqDoms_len, ← hall_rev] at hfull
      exact hfull
    -- 4. Derive `TypedDefEq` from `TypedDefEq.extra` + `lamTel_appN_beta`
    have hextra : TypedDefEq ext pg E eqs U safety Γ
        (Expr.lamTel radm.eqDoms radm.eqLhsBody)
        (Expr.lamTel radm.eqDoms r.rhsBody)
        (Expr.forallTel radm.eqDoms radm.eqRet) := by
      rw [← radm.eq_lhs_eq, ← radm.eq_rhs_eq, ← radm.eq_ty_eq]
      exact .extra radm.eq_mem radm.eq_allowed radm.eq_lhs_wf radm.eq_rhs_wf radm.eq_ty_wf
        radm.eq_ls_wf radm.eq_ls_len
    have heq_app := typedDefEq_appN_of_filling hextra hall_len (hall_fill.toGeneralFilling closed)
    have hbeta_lhs := lamTel_appN_beta closed radm.eq_formed radm.eq_lhs_typed
      (hall_fill.toGeneralFilling closed)
    have hbeta_rhs := lamTel_appN_beta closed radm.eq_formed (radm.eq_rhs_fast.toTyped closed)
      (hall_fill.toGeneralFilling closed)
    have hiota : TypedDefEq ext pg E eqs U safety Γ
        (radm.eqLhsBody.substAll allArgs.reverse 0)
        (r.rhsBody.substAll allArgs.reverse 0)
        (radm.eqRet.substAll allArgs.reverse 0) :=
      .trans (.symm hbeta_lhs) (.trans heq_app hbeta_rhs)
    rw [hall_rev, radm.eq_lhs_subst preArgs ctorArgs hpre_len hctor_len hparams,
      radm.eq_ret_subst preArgs ctorArgs hpre_len hctor_len hparams] at hiota
    -- 5. Derive `FastTyped` for the RHS by weakening `eq_rhs_fast` and applying `hall_fill.substitute_top`
    have hcl_eq_ctx := radm.eq_formed.ctxClosed_nil closed (Nat.le_refl _)
    have hrhs_w := radm.eq_rhs_fast.weakN closed (liftCtx_append_right Γ _ hcl_eq_ctx)
    obtain ⟨hcl_r, _, hcl_ty⟩ := TypedDefEq.closedN closed (radm.eq_rhs_fast.toTyped closed) hcl_eq_ctx
    rw [telescopePrefixCtx_length (Nat.le_refl _)] at hrhs_w hcl_r hcl_ty
    rw [hcl_r.liftN_eq (Nat.le_refl _), hcl_ty.liftN_eq (Nat.le_refl _)] at hrhs_w
    have hrhs_sub : FastTyped ext pg E eqs U safety Γ
        (r.rhsBody.substAll allArgs.reverse 0) (radm.eqRet.substAll allArgs.reverse 0) :=
      hall_fill.substitute_top closed (by simpa only [telescopePrefixCtx] using hrhs_w)
    rw [hall_rev, radm.eq_ret_subst preArgs ctorArgs hpre_len hctor_len hparams] at hrhs_sub
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at hconvR
    exact ⟨hconvR.toLift _ _ hiota, hrhs_sub.conv_chain hconvR⟩

/-- **Standalone single-step dependent-motive major-premise soundness
(`rec_dep_major_step_typed_sound`):** holds for **arbitrary dependent motives**
(no `ret_transferable` restriction!). Stepping `major ↦ major'` inside a
saturated recursor application yields `TypedDefEq` at the outer type `R`. -/
theorem rec_dep_major_step_typed_sound {ext : Bool} {pg : ProjGuardPolicy}
    {E : Env} {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs) {Γ : List LocalDecl}
    {r : RecFastRule} (radm : RecRuleCoreAdmitted ext pg E eqs U safety r)
    {preArgs : List Expr} {major major' R : Expr}
    (hpre_len : preArgs.length = r.preArity)
    (ht : FastTyped ext pg E eqs U safety Γ
      (((Expr.const r.recName r.recLevels).appN preArgs).app major) R)
    (hmajor_step : ∀ {T}, FastTyped ext pg E eqs U safety Γ major T →
      TypedDefEq ext pg E eqs U safety Γ major major' T) :
    TypedDefEq ext pg E eqs U safety Γ
      (((Expr.const r.recName r.recLevels).appN preArgs).app major)
      (((Expr.const r.recName r.recLevels).appN preArgs).app major') R := by
  obtain ⟨ci_rec, hrec_lk, hrec_all, hrec_wf, hrec_ls_wf, hrec_ls_len, hrec_ty⟩ := radm.rec_decl
  have ht_appN : FastTyped ext pg E eqs U safety Γ
      ((Expr.const r.recName r.recLevels).appN (preArgs ++ [major])) R := by
    simpa [Expr.appN_append, Expr.appN_cons, Expr.appN_nil] using ht
  obtain ⟨hfill_rec, hconvR⟩ := ht_appN.appN_const_inv closed hrec_lk hrec_ty
    (by simp [hpre_len, radm.recPreDoms_len])
  have hpre_tel : telescopePrefix (radm.recPreDoms ++ [radm.majorDom])
      (radm.recPreDoms ++ [radm.majorDom]).length =
      radm.majorDom :: telescopePrefix radm.recPreDoms radm.recPreDoms.length := by
    simp only [telescopePrefix, List.take_length, List.reverse_append,
      List.reverse_singleton, List.singleton_append]
  rw [hpre_tel, List.reverse_append, List.reverse_singleton, List.singleton_append] at hfill_rec
  cases hfill_rec with
  | next hpre_fill hmajor =>
    have hconst : FastTyped ext pg E eqs U safety Γ (.const r.recName r.recLevels)
        (Expr.forallTel radm.recPreDoms (.forallE radm.majorDom radm.recRet)) := by
      have h0 : FastTyped ext pg E eqs U safety Γ (.const r.recName r.recLevels)
          (ci_rec.type.instL r.recLevels) :=
        .const hrec_lk hrec_all hrec_wf hrec_ls_wf hrec_ls_len
      simpa [hrec_ty, Expr.forallTel_append] using h0
    have hfn := hconst.appN_of_fastFilling (by rw [hpre_len, radm.recPreDoms_len]) hpre_fill
    simp only [Expr.substAll] at hfn
    have hstep := TypedDefEq.appDF (hfn.toTyped closed) (hmajor_step hmajor)
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
      Expr.substAll_cons] at hconvR
    exact hconvR.toLift _ _ hstep

/-- Multi-step-preserving major-premise step for `RecRuleAdmitted` (preserves
BOTH `TypedDefEq` and `FastTyped` via `ret_transferable`). -/
private theorem rec_major_step_typed_sound {ext : Bool} {pg : ProjGuardPolicy}
    {E : Env} {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs) {Γ : List LocalDecl}
    {r : RecFastRule} (radm : RecRuleAdmitted ext pg E eqs U safety r)
    {preArgs : List Expr} {major major' R : Expr}
    (hpre_len : preArgs.length = r.preArity)
    (ht : FastTyped ext pg E eqs U safety Γ
      (((Expr.const r.recName r.recLevels).appN preArgs).app major) R)
    (ihm : ∀ {T}, FastTyped ext pg E eqs U safety Γ major T →
      TypedDefEq ext pg E eqs U safety Γ major major' T ∧
      FastTyped ext pg E eqs U safety Γ major' T) :
    TypedDefEq ext pg E eqs U safety Γ
      (((Expr.const r.recName r.recLevels).appN preArgs).app major)
      (((Expr.const r.recName r.recLevels).appN preArgs).app major') R ∧
    FastTyped ext pg E eqs U safety Γ
      (((Expr.const r.recName r.recLevels).appN preArgs).app major') R := by
  have hdeq := rec_dep_major_step_typed_sound closed radm.toRecRuleCoreAdmitted hpre_len ht
    (fun hm => (ihm hm).1)
  obtain ⟨ci_rec, hrec_lk, hrec_all, hrec_wf, hrec_ls_wf, hrec_ls_len, hrec_ty⟩ := radm.rec_decl
  have ht_appN : FastTyped ext pg E eqs U safety Γ
      ((Expr.const r.recName r.recLevels).appN (preArgs ++ [major])) R := by
    simpa [Expr.appN_append, Expr.appN_cons, Expr.appN_nil] using ht
  obtain ⟨hfill_rec, hconvR⟩ := ht_appN.appN_const_inv closed hrec_lk hrec_ty
    (by simp [hpre_len, radm.recPreDoms_len])
  have hpre_tel : telescopePrefix (radm.recPreDoms ++ [radm.majorDom])
      (radm.recPreDoms ++ [radm.majorDom]).length =
      radm.majorDom :: telescopePrefix radm.recPreDoms radm.recPreDoms.length := by
    simp only [telescopePrefix, List.take_length, List.reverse_append,
      List.reverse_singleton, List.singleton_append]
  rw [hpre_tel, List.reverse_append, List.reverse_singleton, List.singleton_append] at hfill_rec
  cases hfill_rec with
  | next hpre_fill hmajor =>
    obtain ⟨hmajor_eq, hmajor'⟩ := ihm hmajor
    have hconst : FastTyped ext pg E eqs U safety Γ (.const r.recName r.recLevels)
        (Expr.forallTel radm.recPreDoms (.forallE radm.majorDom radm.recRet)) := by
      have h0 : FastTyped ext pg E eqs U safety Γ (.const r.recName r.recLevels)
          (ci_rec.type.instL r.recLevels) :=
        .const hrec_lk hrec_all hrec_wf hrec_ls_wf hrec_ls_len
      simpa [hrec_ty, Expr.forallTel_append] using h0
    have hfn := hconst.appN_of_fastFilling (by rw [hpre_len, radm.recPreDoms_len]) hpre_fill
    simp only [Expr.substAll] at hfn
    have happ' : FastTyped ext pg E eqs U safety Γ
        (((Expr.const r.recName r.recLevels).appN preArgs).app major')
        (radm.recRet.substAll (major' :: preArgs.reverse) 0) := by
      rw [Expr.substAll_cons]
      exact .app hfn hmajor'
    have hfast_ret : FastTyped ext pg E eqs U safety Γ
        (((Expr.const r.recName r.recLevels).appN preArgs).app major')
        (radm.recRet.substAll (major :: preArgs.reverse) 0) := by
      rcases radm.ret_transferable with hno | hrig
      · have hnl : (radm.recRet.substAll preArgs.reverse 0 1).hasLooseBVar 0 = false :=
          hasLooseBVar_substAll_zero_of_false preArgs.reverse hno
        have heq_t : radm.recRet.substAll (major' :: preArgs.reverse) 0 =
            radm.recRet.substAll (major :: preArgs.reverse) 0 := by
          rw [Expr.substAll_cons, Expr.substAll_cons]
          exact inst_eq_of_hasLooseBVar_false hnl major' major
        rwa [heq_t] at happ'
      · -- Rigid atomic return type: prove `TypedDefEq` at `.sort radm.recRetLvl` and convert via `.atomic`
        have hcl_rec_ctx : CtxClosed (telescopePrefixCtx (radm.recPreDoms ++ [radm.majorDom]) (r.preArity + 1)) :=
          radm.rec_formed.ctxClosed_nil closed (by simp [radm.recPreDoms_len])
        have hret_w := TypedDefEq.weakN closed radm.recRet_formed (liftCtx_append_right Γ _ hcl_rec_ctx)
        obtain ⟨hcl_ret, _, _⟩ := TypedDefEq.closedN closed radm.recRet_formed hcl_rec_ctx
        rw [telescopePrefixCtx_length (by simp [radm.recPreDoms_len])] at hret_w hcl_ret
        rw [hcl_ret.liftN_eq (Nat.le_refl _)] at hret_w
        simp only [Expr.liftN] at hret_w
        have hctx_eq : telescopePrefixCtx (radm.recPreDoms ++ [radm.majorDom]) (r.preArity + 1) =
            ([radm.majorDom] ++ telescopePrefix radm.recPreDoms radm.recPreDoms.length).map .cdecl := by
          simp only [telescopePrefixCtx, ← radm.recPreDoms_len]
          congr 1
          rw [show radm.recPreDoms.length + 1 = (radm.recPreDoms ++ [radm.majorDom]).length by simp]
          exact hpre_tel
        rw [hctx_eq] at hret_w
        have hret_sub := (hpre_fill.toGeneralFilling closed).substitute closed
          (before := [radm.majorDom]) hret_w
        simp only [ProductFormation.under, List.map_cons, List.map_nil, List.singleton_append,
          List.length_singleton, Expr.substAll] at hret_sub
        -- Also get `majorDom.substAll preArgs.reverse 0 : .sort u_maj` from `radm.rec_formed`
        have hmaj_lt : r.preArity < (radm.recPreDoms ++ [radm.majorDom]).length := by
          simp [radm.recPreDoms_len]
        have hmaj_form : TypedHasType ext pg E eqs U safety
            (telescopePrefixCtx (radm.recPreDoms ++ [radm.majorDom]) r.preArity)
            radm.majorDom (.sort (radm.recLvls[r.preArity]'(radm.rec_formed.length_eq ▸ hmaj_lt))) := by
          have hb := radm.rec_formed.binder_formed r.preArity hmaj_lt
          simpa [radm.recPreDoms_len, List.append_nil] using hb
        have hcl_pre_ctx := radm.rec_formed.ctxClosed_nil closed (Nat.le_of_lt hmaj_lt)
        have hmaj_w := TypedDefEq.weakN closed hmaj_form (liftCtx_append_right Γ _ hcl_pre_ctx)
        have hcl_maj := radm.rec_formed.domClosedN_nil closed hmaj_lt
        simp only [← radm.recPreDoms_len, List.getElem_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem_cons_zero] at hcl_maj
        rw [radm.recPreDoms_len] at hcl_maj
        rw [telescopePrefixCtx_length (Nat.le_of_lt hmaj_lt)] at hmaj_w
        rw [hcl_maj.liftN_eq (Nat.le_refl _)] at hmaj_w
        simp only [Expr.liftN] at hmaj_w
        have hctx_pre : telescopePrefixCtx (radm.recPreDoms ++ [radm.majorDom]) r.preArity =
            (telescopePrefix radm.recPreDoms radm.recPreDoms.length).map .cdecl := by
          simp [telescopePrefixCtx, telescopePrefix, ← radm.recPreDoms_len,
            List.take_append_of_le_length (Nat.le_refl _)]
        rw [hctx_pre] at hmaj_w
        have hmaj_ty : TypedHasType ext pg E eqs U safety Γ
            (radm.majorDom.substAll preArgs.reverse 0)
            (.sort (radm.recLvls[r.preArity]'(radm.rec_formed.length_eq ▸ hmaj_lt))) := by
          simpa only [Expr.substAll] using (hpre_fill.toGeneralFilling closed).substitute_top closed hmaj_w
        have hret_conv := typedDefEq_inst_congr hmaj_ty hret_sub (.symm hmajor_eq)
        rw [← Expr.substAll_cons, ← Expr.substAll_cons] at hret_conv
        exact .conv happ' (.atomic (hrig.substAll _ 0) (hrig.substAll _ 0) hret_conv)
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at hconvR
    exact ⟨hdeq, hfast_ret.conv_chain hconvR⟩

private theorem recFast_typed_sound {ext : Bool} {pg : ProjGuardPolicy}
    {cfg : LeanFastCfg ext} {eqs : Equation → Prop} (hadm : CfgAdmitted ext pg cfg eqs)
    {c : Name} {ls : List VLevel} {preArgs : List Expr} {major w R : Expr}
    (hrec : recFast cfg c ls preArgs major = some w)
    (ht : FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (((Expr.const c ls).appN preArgs).app major) R) :
    TypedDefEq ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (((Expr.const c ls).appN preArgs).app major) w R ∧
    FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ w R := by
  unfold recFast at hrec
  cases hsp : Check.spine major [] with
  | mk hd ctorArgs =>
    rw [hsp] at hrec
    cases hd with
    | const ctorNm ctorLs =>
      dsimp only at hrec
      cases hfind : findRecRuleIdx cfg.recRules c ls preArgs.length ctorNm ctorLs ctorArgs.length
          (fun nP => exprListEqB (ctorArgs.take nP) (preArgs.take nP)) with
      | none => rw [hfind] at hrec; cases hrec
      | some res =>
        rcases res with ⟨idx, r⟩
        rw [hfind] at hrec
        cases hrec
        obtain ⟨hget, rfl, rfl, hpre_len, rfl, rfl, hctor_len, hparams_b⟩ := findRecRuleIdx_sound hfind
        have hmem : r ∈ cfg.recRules := List.mem_of_getElem? hget
        obtain ⟨radm⟩ := hadm.rec_admitted r hmem
        have hmajor_eq : major = (Expr.const r.ctorName r.ctorLevels).appN ctorArgs := by
          have h := Check.spine_appN major []
          rw [hsp] at h; simpa using h.symm
        rw [hmajor_eq] at ht ⊢
        exact rec_dep_fire_typed_sound hadm.closed radm.toRecRuleCoreAdmitted
          hpre_len.symm hctor_len.symm (exprListEqB_iff.mp hparams_b) ht
    | _ => cases hrec

/-- Helper extracting an admitted rule witness from `recPreArity? cfg.recRules c ls = some pre`. -/
private theorem recPreArity?_exists_rule {rules : List RecFastRule} {c : Name} {ls : List VLevel}
    {pre : Nat} (h : recPreArity? rules c ls = some pre) :
    ∃ r ∈ rules, r.recName = c ∧ r.recLevels = ls ∧ r.preArity = pre := by
  unfold recPreArity? at h
  obtain ⟨r, hfind, hpre⟩ := Option.map_eq_some_iff.mp h
  have hmem := List.mem_of_find?_eq_some hfind
  have hpred := List.find?_some hfind
  simp only [Bool.and_eq_true, nameEqB_iff, decide_eq_true_eq] at hpred
  exact ⟨r, hmem, hpred.1, hpred.2, hpre⟩

/-- Helper for 2-argument `NatOp` firing (`arithFast`). -/
private theorem arithFast_typed_sound {ext : Bool} {pg : ProjGuardPolicy}
    {cfg : LeanFastCfg ext} {eqs : Equation → Prop} (hadm : CfgAdmitted ext pg cfg eqs)
    {c : Name} {x y w R : Expr}
    (harith : arithFast cfg c x y = some w)
    (ht : FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (.app (.app (.const c []) x) y) R) :
    TypedDefEq ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (.app (.app (.const c []) x) y) w R ∧
    FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ w R := by
  unfold arithFast at harith
  split at harith
  · rename_i hext
    cases hfind : findArithOp cfg.arithL c with
    | none => rw [hfind] at harith; cases harith
    | some op =>
      rw [hfind] at harith
      unfold findArithOp at hfind
      have hop_mem : op ∈ cfg.arithL := List.mem_of_find?_eq_some hfind
      have hop_nm : op.name = c :=
        nameEqB_iff.mp (List.find?_some (p := fun op : NatOp => nameEqB op.name c) hfind)
      subst hop_nm
      have oadm := hadm.arith_admitted op hop_mem
      obtain ⟨ci, hci_lk, _, hci_u, hci_ty⟩ := oadm.op_decl
      cases x with
      | lit lx =>
        cases lx with
        | natVal m =>
          cases y with
          | lit ly =>
            cases ly with
            | natVal n =>
              cases harith
              have ht_appN : FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
                  ((Expr.const op.name []).appN [.lit (.natVal m), .lit (.natVal n)]) R := ht
              have hty_tel : ci.type.instL [] =
                  Expr.forallTel [NatLitArith.natE, NatLitArith.natE] (.const op.ty []) := by
                rw [hci_ty]; rfl
              obtain ⟨_, hconvR⟩ := ht_appN.appN_const_inv hadm.closed hci_lk hty_tel
                (by simp : ([Expr.lit (.natVal m), Expr.lit (.natVal n)] : List Expr).length =
                  ([NatLitArith.natE, NatLitArith.natE] : List Expr).length)
              have hfam := oadm.family cfg.Γ m n
              have hfast_val : FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
                  (op.eval m n) (.const op.ty []) := by
                have hlit_fast : ∀ k : Nat,
                    FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
                      (NatLitArith.litE k) NatLitArith.natE := by
                  intro k
                  have hc := NatLitArith.lit_ctor hext oadm.nat_decl
                    (TypedDefEq.weak0 hadm.closed oadm.zero_typed cfg.Γ)
                    (TypedDefEq.weak0 hadm.closed oadm.succ_typed cfg.Γ) k
                  exact .natLit hext oadm.nat_decl (.trans (.symm hc) hc)
                have hbool_fast : op.ty = `Bool → ∀ b : Bool,
                    FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
                      (NatLitArith.boolLit b) (.const `Bool []) := by
                  intro hty b
                  obtain ⟨⟨ciT, hT1, hT2, hT3, hT4⟩, ⟨ciF, hF1, hF2, hF3, hF4⟩⟩ :=
                    oadm.bool_decls hty
                  cases b with
                  | true =>
                    have hwf : ciT.type.LevelWF ciT.uvars := by
                      rw [hT4]; simp [NatLitArith.boolE, Expr.LevelWF]
                    simpa [NatLitArith.boolLit, NatLitArith.boolE, hT4, Expr.instL] using
                      FastTyped.const (ext := ext) (pg := pg) (eqs := eqs) (U := cfg.U)
                        (Γ := cfg.Γ) hT1 hT2 hwf (fun _ h => (List.not_mem_nil h).elim) (by simp [hT3])
                  | false =>
                    have hwf : ciF.type.LevelWF ciF.uvars := by
                      rw [hF4]; simp [NatLitArith.boolE, Expr.LevelWF]
                    simpa [NatLitArith.boolLit, NatLitArith.boolE, hF4, Expr.instL] using
                      FastTyped.const (ext := ext) (pg := pg) (eqs := eqs) (U := cfg.U)
                        (Γ := cfg.Γ) hF1 hF2 hwf (fun _ h => (List.not_mem_nil h).elim) (by simp [hF3])
                cases op with
                | add => exact hlit_fast (m + n)
                | sub => exact hlit_fast (m - n)
                | mul => exact hlit_fast (m * n)
                | pow => exact hlit_fast (Nat.pow m n)
                | shiftLeft => exact hlit_fast (Nat.shiftLeft m n)
                | beq => exact hbool_fast rfl (Nat.beq m n)
                | ble => exact hbool_fast rfl (Nat.ble m n)
              simp only [Expr.substAll] at hconvR
              exact ⟨hconvR.toLift _ _ hfam, hfast_val.conv_chain hconvR⟩
            | strVal _ => cases harith
          | _ => cases harith
        | strVal _ => cases harith
      | _ => cases harith
  · cases harith

private theorem leanFastStep_app_fallback {ext : Bool} (cfg : LeanFastCfg ext) (f a : Expr)
    (hnot_lam : ∀ dom body, f ≠ .lam dom body)
    (hnot_c2 : ∀ c x, f ≠ .app (.const c []) x) :
    leanFastStep cfg (.app f a) =
      match leanFastStep cfg f with
      | some f' => some (.app f' a)
      | none =>
        match Check.spine (.app f a) [] with
        | (.const c ls, args) =>
          if isArithHead cfg c ls then none
          else match recPreArity? cfg.recRules c ls with
            | some pre =>
              if args.length = pre + 1 then
                match leanFastStep cfg a with
                | some a' => some (.app f a')
                | none => recFast cfg c ls (args.take pre) a
              else none
            | none => none
        | _ => none := by
  cases f with
  | lam dom body => exact absurd rfl (hnot_lam dom body)
  | app f₁ x =>
    cases f₁ with
    | const c ls =>
      cases ls with
      | nil => exact absurd rfl (hnot_c2 c x)
      | cons _ _ => rfl
    | _ => rfl
  | _ => rfl

/-! ### Main 1-step, multi-step, and `runWhnf` typed soundness theorems -/

/-- **Single-step fast-path typed soundness (`leanFastStep_typed_sound`):**
under genuine Lean `Spec` admission (`CfgAdmitted`), every 1-step reduction
`leanFastStep cfg e = some w` of a `FastTyped` term `e : A` yields BOTH
`TypedDefEq ... cfg.Γ e w A` AND `FastTyped ... cfg.Γ w A` (hence typing
preservation `TypedHasType ... cfg.Γ w A` as well) — with **zero unique-typing
assumption**. -/
theorem leanFastStep_typed_sound {ext : Bool} {pg : ProjGuardPolicy}
    {cfg : LeanFastCfg ext} {eqs : Equation → Prop} (hadm : CfgAdmitted ext pg cfg eqs) :
    ∀ {e w A : Expr},
      FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ e A →
      leanFastStep cfg e = some w →
      TypedDefEq ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ e w A ∧
      FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ w A := by
  suffices ∀ n (e : Expr), sizeOf e = n → ∀ {w A : Expr},
      FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ e A →
      leanFastStep cfg e = some w →
      TypedDefEq ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ e w A ∧
      FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ w A from
    fun {e} => this (sizeOf e) e rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih_n =>
    intro e hsz w A ht hstep
    have ih : ∀ (e' : Expr), sizeOf e' < sizeOf e → ∀ {w' A' : Expr},
        FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ e' A' →
        leanFastStep cfg e' = some w' →
        TypedDefEq ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ e' w' A' ∧
        FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ w' A' :=
      fun e' hlt => ih_n (sizeOf e') (hsz ▸ hlt) e' rfl
    have closed := hadm.closed
    cases e with
    | bvar i =>
      unfold leanFastStep at hstep
      split at hstep
      · rename_i hext
        obtain ⟨⟨val, ty⟩, hlv_opt, rfl⟩ := Option.map_eq_some_iff.mp hstep
        have hlv := Check.localVal?_sound hlv_opt
        obtain ⟨ty', hlt, hconvR⟩ := ht.bvar_inv
        have hty_eq := localValLookup_ty_eq hlv hlt
        subst hty_eq
        exact ⟨hconvR.toLift _ _ (.bvarZeta hext hlv),
          (hadm.ctx_typed.lookupVal closed hlv).conv_chain hconvR⟩
      · cases hstep
    | const c ls =>
      unfold leanFastStep at hstep
      split at hstep
      · obtain ⟨⟨rhs, T⟩, hδ, rfl⟩ := Option.map_eq_some_iff.mp hstep
        have hδ_eq : TypedDefEq ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ (.const c ls) rhs T :=
          Check.deltaJ_sound hδ
        unfold Check.deltaJ at hδ
        cases hlk : cfg.E.lookup c with
        | none => rw [hlk] at hδ; cases hδ
        | some ci =>
          rw [hlk] at hδ
          dsimp only at hδ
          cases hdv : ci.deltaValue? with
          | none => rw [hdv] at hδ; cases hδ
          | some val =>
            rw [hdv] at hδ
            dsimp only at hδ
            split at hδ
            · rename_i hcond
              cases hδ
              obtain ⟨ci', hlk', _, _, _, _, hconvR⟩ := ht.const_inv
              rw [hlk] at hlk'; cases Option.some.inj hlk'
              have hval_fast := hadm.delta_admitted c ci val ls hlk
                hcond.1 hdv hcond.2.1 hcond.2.2.1 hcond.2.2.2.1 hcond.2.2.2.2
              exact ⟨hconvR.toLift _ _ hδ_eq,
                (hval_fast.weak0 closed cfg.Γ).conv_chain hconvR⟩
            · cases hδ
      · cases hstep
    | letE ty v b =>
      unfold leanFastStep at hstep
      split at hstep
      · cases hstep
        obtain ⟨hext, _, _, _, hv, hb, hconvR⟩ := ht.letE_inv
        exact ⟨hconvR.toLift _ _ (.zeta hext (hv.toTyped closed) (hb.toTyped closed)),
          (hb.inst_ldecl closed hv).conv_chain hconvR⟩
      · cases hstep
    | proj tn i s =>
      unfold leanFastStep at hstep
      split at hstep
      · cases hr : Check.structRec? cfg.E tn with
        | none => rw [hr] at hstep; cases hstep
        | some r =>
          rw [hr] at hstep
          dsimp only at hstep
          split at hstep
          · cases hs_step : leanFastStep cfg s with
            | some s' =>
              rw [hs_step] at hstep; cases hstep
              exact proj_step_typed_sound closed ht
                (fun hst => ih s (by simp; omega) hst hs_step)
            | none =>
              rw [hs_step] at hstep
              exact projBeta_typed_sound hadm hr hstep ht
          · cases hstep
      · cases hstep
    | sort _ | lam _ _ | forallE _ _ | lit _ => cases hstep
    | app f a =>
      by_cases hlam : ∃ dom body, f = .lam dom body
      · rcases hlam with ⟨dom, body, rfl⟩
        unfold leanFastStep at hstep
        cases hstep
        obtain ⟨A₁, B₁, hf, ha, hconvR⟩ := ht.app_inv
        obtain ⟨_, B, _, hb, hconvF⟩ := hf.lam_inv
        obtain ⟨hconvA, hconvB⟩ := hconvF.forallE_inv closed
        have ha' := ha.conv_chain (hconvA.symm closed)
        have hconvB_inst := hconvB.inst_cdecl closed (ha'.toTyped closed)
        have hbeta := TypedDefEq.beta (hb.toTyped closed) (ha'.toTyped closed)
        exact ⟨(hconvB_inst.trans hconvR).toLift _ _ hbeta,
          (hb.inst_cdecl closed ha').conv_chain (hconvB_inst.trans hconvR)⟩
      · by_cases hc2 : ∃ c x, f = .app (.const c []) x
        · rcases hc2 with ⟨c, x, rfl⟩
          unfold leanFastStep at hstep
          by_cases ha_hd : isArithHead cfg c [] = true
          · rw [ite_eq_left ha_hd] at hstep
            cases hx_step : leanFastStep cfg x with
            | some x' =>
              rw [hx_step] at hstep; cases hstep
              have hfind_some : (findArithOp cfg.arithL c).isSome = true := by
                simp [isArithHead] at ha_hd; exact ha_hd.2
              obtain ⟨op, hop⟩ := Option.isSome_iff_exists.mp hfind_some
              unfold findArithOp at hop
              have hop_nm : op.name = c :=
                nameEqB_iff.mp (List.find?_some (p := fun op : NatOp => nameEqB op.name c) hop)
              have oadm := hadm.arith_admitted op (List.mem_of_find?_eq_some hop)
              obtain ⟨ci, hci_lk, hci_all, hci_u, hci_ty⟩ := oadm.op_decl
              have ht_appN : FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
                  ((Expr.const op.name []).appN [x, a]) A := by simpa [hop_nm] using ht
              have hty_tel : ci.type.instL [] =
                  Expr.forallTel [NatLitArith.natE, NatLitArith.natE] (.const op.ty []) := by
                rw [hci_ty]; rfl
              obtain ⟨hfill_op, hconvOp⟩ := ht_appN.appN_const_inv closed hci_lk hty_tel
                (by simp : ([x, a] : List Expr).length =
                  ([NatLitArith.natE, NatLitArith.natE] : List Expr).length)
              cases hfill_op with
              | next hfill_x hy_op =>
                cases hfill_x with
                | next _ hx_op =>
                  simp only [Expr.substAll, Expr.substAll_nil, Expr.liftN_zero] at hx_op hy_op hconvOp
                  obtain ⟨hx_eq, hx_op'⟩ := ih x (by simp; omega) hx_op hx_step
                  have hwf_op : ci.type.LevelWF ci.uvars := by
                    rw [hci_ty]; simp [NatLitArith.binTy, NatLitArith.natE, Expr.LevelWF]
                  have hconst_op : FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
                      (.const op.name []) (NatLitArith.binTy (.const op.ty [])) := by
                    simpa [hci_ty, NatLitArith.binTy, NatLitArith.natE, Expr.instL] using
                      FastTyped.const (ext := ext) (pg := pg) (eqs := eqs) (U := cfg.U)
                        (Γ := cfg.Γ) hci_lk hci_all hwf_op
                        (fun _ h => (List.not_mem_nil h).elim) (by simp [hci_u])
                  rw [← hop_nm]
                  exact ⟨hconvOp.toLift _ _
                      (.appDF (.appDF (hconst_op.toTyped closed) hx_eq) (hy_op.toTyped closed)),
                    (FastTyped.app (FastTyped.app hconst_op hx_op') hy_op).conv_chain hconvOp⟩
            | none =>
              rw [hx_step] at hstep
              cases hy_step : leanFastStep cfg a with
              | some y' =>
                rw [hy_step] at hstep; cases hstep
                have hfind_some : (findArithOp cfg.arithL c).isSome = true := by
                  simp [isArithHead] at ha_hd; exact ha_hd.2
                obtain ⟨op, hop⟩ := Option.isSome_iff_exists.mp hfind_some
                unfold findArithOp at hop
                have hop_nm : op.name = c :=
                  nameEqB_iff.mp (List.find?_some (p := fun op : NatOp => nameEqB op.name c) hop)
                have oadm := hadm.arith_admitted op (List.mem_of_find?_eq_some hop)
                obtain ⟨ci, hci_lk, hci_all, hci_u, hci_ty⟩ := oadm.op_decl
                have ht_appN : FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
                    ((Expr.const op.name []).appN [x, a]) A := by simpa [hop_nm] using ht
                have hty_tel : ci.type.instL [] =
                    Expr.forallTel [NatLitArith.natE, NatLitArith.natE] (.const op.ty []) := by
                  rw [hci_ty]; rfl
                obtain ⟨hfill_op, hconvOp⟩ := ht_appN.appN_const_inv closed hci_lk hty_tel
                  (by simp : ([x, a] : List Expr).length =
                    ([NatLitArith.natE, NatLitArith.natE] : List Expr).length)
                cases hfill_op with
                | next hfill_x hy_op =>
                  cases hfill_x with
                  | next _ hx_op =>
                    simp only [Expr.substAll, Expr.substAll_nil, Expr.liftN_zero] at hx_op hy_op hconvOp
                    obtain ⟨hy_eq, hy_op'⟩ := ih a (by simp; omega) hy_op hy_step
                    have hwf_op : ci.type.LevelWF ci.uvars := by
                      rw [hci_ty]; simp [NatLitArith.binTy, NatLitArith.natE, Expr.LevelWF]
                    have hconst_op : FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
                        (.const op.name []) (NatLitArith.binTy (.const op.ty [])) := by
                      simpa [hci_ty, NatLitArith.binTy, NatLitArith.natE, Expr.instL] using
                        FastTyped.const (ext := ext) (pg := pg) (eqs := eqs) (U := cfg.U)
                          (Γ := cfg.Γ) hci_lk hci_all hwf_op
                          (fun _ h => (List.not_mem_nil h).elim) (by simp [hci_u])
                    rw [← hop_nm]
                    exact ⟨hconvOp.toLift _ _
                        (.appDF (.appDF (hconst_op.toTyped closed) (hx_op.toTyped closed)) hy_eq),
                      (FastTyped.app (FastTyped.app hconst_op hx_op) hy_op').conv_chain hconvOp⟩
              | none =>
                rw [hy_step] at hstep
                exact arithFast_typed_sound hadm hstep ht
          · rw [ite_eq_right ha_hd] at hstep
            cases hf_step : leanFastStep cfg (.app (.const c []) x) with
            | some f' =>
              rw [hf_step] at hstep; cases hstep
              obtain ⟨A₁, B₁, hf, ha, hconvR⟩ := ht.app_inv
              obtain ⟨hf_eq, hf'⟩ := ih (.app (.const c []) x) (by simp; omega) hf hf_step
              exact ⟨hconvR.toLift _ _ (.appDF hf_eq (ha.toTyped closed)),
                (FastTyped.app hf' ha).conv_chain hconvR⟩
            | none =>
              rw [hf_step] at hstep
              cases hpre : recPreArity? cfg.recRules c [] with
              | none => rw [hpre] at hstep; cases hstep
              | some pre =>
                rw [hpre] at hstep; dsimp only at hstep
                split at hstep
                · rename_i htwo
                  have hpre1 : pre = 1 := by omega
                  subst hpre1
                  obtain ⟨r, hr_mem, rfl, hr_ls, hr_pre⟩ := recPreArity?_exists_rule hpre
                  obtain ⟨radm⟩ := hadm.rec_admitted r hr_mem
                  cases hy_step : leanFastStep cfg a with
                  | some y' =>
                    rw [hy_step] at hstep; cases hstep
                    have ht' : FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
                        (((Expr.const r.recName r.recLevels).appN [x]).app a) A := by
                      simpa [hr_ls, Expr.appN] using ht
                    simpa [hr_ls, Expr.appN] using
                      rec_major_step_typed_sound closed radm (by simp [hr_pre]) ht'
                        (fun hm => ih a (by simp; omega) hm hy_step)
                  | none =>
                    rw [hy_step] at hstep
                    exact recFast_typed_sound hadm (preArgs := [x]) hstep ht
                · cases hstep
        · rw [leanFastStep_app_fallback cfg f a
              (fun dom body h => hlam ⟨dom, body, h⟩)
              (fun c x h => hc2 ⟨c, x, h⟩)] at hstep
          cases hf_step : leanFastStep cfg f with
          | some f' =>
            rw [hf_step] at hstep; cases hstep
            obtain ⟨A₁, B₁, hf, ha, hconvR⟩ := ht.app_inv
            obtain ⟨hf_eq, hf'⟩ := ih f (by simp; omega) hf hf_step
            exact ⟨hconvR.toLift _ _ (.appDF hf_eq (ha.toTyped closed)),
              (FastTyped.app hf' ha).conv_chain hconvR⟩
          | none =>
            rw [hf_step] at hstep
            cases hsp : Check.spine (.app f a) [] with
            | mk hd args =>
              rw [hsp] at hstep
              cases hd with
              | const c ls =>
                dsimp only at hstep
                split at hstep
                · cases hstep
                · cases hpre : recPreArity? cfg.recRules c ls with
                  | none => rw [hpre] at hstep; cases hstep
                  | some pre =>
                    rw [hpre] at hstep; dsimp only at hstep
                    split at hstep
                    · rename_i hlen_a
                      have hargs_split : args = args.take pre ++ [args[pre]'(by omega)] := by
                        have h := List.take_add_one (i := pre) (l := args)
                        rw [List.getElem?_eq_getElem (by omega : pre < args.length),
                          show pre + 1 = args.length by omega, List.take_length] at h
                        simpa using h
                      have hfa_eq : ((Expr.const c ls).appN (args.take pre)).app (args[pre]'(by omega)) =
                          .app f a := by
                        have h := Check.spine_appN (.app f a) []
                        rw [hsp] at h
                        rw [hargs_split, Expr.appN_append, Expr.appN_cons, Expr.appN_nil] at h
                        simpa using h
                      obtain ⟨hf_eq_spine, _⟩ := Expr.app.inj hfa_eq
                      obtain ⟨r, hr_mem, rfl, hr_ls, hr_pre⟩ := recPreArity?_exists_rule hpre
                      obtain ⟨radm⟩ := hadm.rec_admitted r hr_mem
                      cases ha_step : leanFastStep cfg a with
                      | some a' =>
                        rw [ha_step] at hstep; cases hstep
                        have ht' : FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
                            (((Expr.const r.recName r.recLevels).appN (args.take pre)).app a) A := by
                          simpa [hr_ls, hf_eq_spine] using ht
                        simpa [hr_ls, hf_eq_spine] using
                          rec_major_step_typed_sound closed radm
                            (by simp [hr_pre, hlen_a]) ht'
                            (fun hm => ih a (by simp; omega) hm ha_step)
                      | none =>
                        rw [ha_step] at hstep
                        have ht' : FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
                            (((Expr.const r.recName ls).appN (args.take pre)).app a) A := by
                          simpa [hf_eq_spine] using ht
                        simpa [hf_eq_spine] using recFast_typed_sound hadm hstep ht'
                    · cases hstep
              | _ => cases hstep

/-- **Multi-step fast-path typed soundness (`leanFastSteps_typed_sound`):**
lifts `leanFastStep_typed_sound` inductively across `Relation.ReflTransGen`. -/
theorem leanFastSteps_typed_sound {ext : Bool} {pg : ProjGuardPolicy}
    {cfg : LeanFastCfg ext} {eqs : Equation → Prop} (hadm : CfgAdmitted ext pg cfg eqs)
    {e w A : Expr}
    (ht : FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ e A)
    (hred : Relation.ReflTransGen (fun x y => leanFastStep cfg x = some y) e w) :
    TypedDefEq ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ e w A ∧
    FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ w A := by
  induction hred with
  | refl => exact ⟨ht.toTyped hadm.closed, ht⟩
  | tail _ hstep ih =>
    obtain ⟨hdeq1, hfast1⟩ := ih
    obtain ⟨hdeq2, hfast2⟩ := leanFastStep_typed_sound hadm hfast1 hstep
    exact ⟨.trans hdeq1 hdeq2, hfast2⟩

/-- **Full-machine typed soundness (`leanWhnfPlace_typed_sound`):**
for ANY backing `V` (in-memory `exprBacking` OR zero-materialization
`flatTableBacking`), whenever `runWhnf (leanHeadService V ext) s d fuel p = some w`,
the output `Place` `w` is valid, `TypedDefEq ... s.cfg.Γ (denoteAt p) (denoteAt w) A`
holds, `FastTyped ... s.cfg.Γ (denoteAt w) A` holds (so typing is preserved),
and `denoteAt w` is a `leanFastStep`-WHNF — with **zero unique-typing assumption**. -/
theorem leanWhnfPlace_typed_sound {B Node : Type} (V : Backing exprSyntax B Node)
    {ext : Bool} {pg : ProjGuardPolicy} {eqs : Equation → Prop}
    (s : LeanStore V ext) (hadm : CfgAdmitted ext pg s.cfg eqs)
    {d fuel : Nat} {p w : Place Node ExprHead} {A : Expr}
    (hp : p.Valid exprSyntax d)
    (ht : FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (Places.denoteAt (leanBacking V ext) s d p) A)
    (hrun : runWhnf (leanHeadService V ext) s d fuel p = some w) :
    w.Valid exprSyntax d ∧
    TypedDefEq ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (Places.denoteAt (leanBacking V ext) s d p)
      (Places.denoteAt (leanBacking V ext) s d w) A ∧
    FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (Places.denoteAt (leanBacking V ext) s d w) A ∧
    leanFastStep s.cfg (Places.denoteAt (leanBacking V ext) s d w) = none := by
  obtain ⟨hw, hred, hwhnf⟩ := whnfPlace_sound (leanHeadService V ext) s d fuel hp hrun
  obtain ⟨hdeq, hfast⟩ := leanFastSteps_typed_sound hadm ht hred
  exact ⟨hw, hdeq, hfast, hwhnf⟩

/-- Specialization of `leanWhnfPlace_typed_sound` to `leanExprHeadService`. -/
theorem leanExprWhnf_typed_sound {ext : Bool} {pg : ProjGuardPolicy} {eqs : Equation → Prop}
    (s : LeanStore exprBacking ext) (hadm : CfgAdmitted ext pg s.cfg eqs)
    {d fuel : Nat} {p w : Place Expr ExprHead} {A : Expr}
    (hp : p.Valid exprSyntax d)
    (ht : FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (Places.denoteAt (leanBacking exprBacking ext) s d p) A)
    (hrun : runWhnf (leanExprHeadService ext) s d fuel p = some w) :
    w.Valid exprSyntax d ∧
    TypedDefEq ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (Places.denoteAt (leanBacking exprBacking ext) s d p)
      (Places.denoteAt (leanBacking exprBacking ext) s d w) A ∧
    FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (Places.denoteAt (leanBacking exprBacking ext) s d w) A ∧
    leanFastStep s.cfg (Places.denoteAt (leanBacking exprBacking ext) s d w) = none :=
  leanWhnfPlace_typed_sound exprBacking s hadm hp ht hrun

/-- Specialization of `leanWhnfPlace_typed_sound` to zero-materialization
`leanFlatHeadService` on `FlatExprTable`. -/
theorem leanFlatWhnf_typed_sound {ext : Bool} {pg : ProjGuardPolicy} {eqs : Equation → Prop}
    (s : LeanStore flatTableBacking ext) (hadm : CfgAdmitted ext pg s.cfg eqs)
    {d fuel : Nat} {p w : Place Nat ExprHead} {A : Expr}
    (hp : p.Valid exprSyntax d)
    (ht : FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (Places.denoteAt (leanBacking flatTableBacking ext) s d p) A)
    (hrun : runWhnf (leanFlatHeadService ext) s d fuel p = some w) :
    w.Valid exprSyntax d ∧
    TypedDefEq ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (Places.denoteAt (leanBacking flatTableBacking ext) s d p)
      (Places.denoteAt (leanBacking flatTableBacking ext) s d w) A ∧
    FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (Places.denoteAt (leanBacking flatTableBacking ext) s d w) A ∧
    leanFastStep s.cfg (Places.denoteAt (leanBacking flatTableBacking ext) s d w) = none :=
  leanWhnfPlace_typed_sound flatTableBacking s hadm hp ht hrun

end Layer2Soundness

/-! ## 8. `DirectionalCast` (`Check.Lift`), zero-materialization cast, and revision soundness -/

section DirectionalCastAndRevision

/-- **Bridge into `DirectionalCast`'s `Check.Lift` (`leanWhnfPlace_checkLift_sound`):**
reducing a sort-typed type `Place` `p` to `w` via `runWhnf` produces bidirectional
`Check.Lift` witnesses between `denoteAt p` and `denoteAt w` — with zero unique
typing. -/
theorem leanWhnfPlace_checkLift_sound {B Node : Type} (V : Backing exprSyntax B Node)
    {ext : Bool} {pg : ProjGuardPolicy} {eqs : Equation → Prop}
    (s : LeanStore V ext) (hadm : CfgAdmitted ext pg s.cfg eqs)
    {d fuel : Nat} {p w : Place Node ExprHead} {u : VLevel}
    (hp : p.Valid exprSyntax d)
    (ht : FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (Places.denoteAt (leanBacking V ext) s d p) (.sort u))
    (hrun : runWhnf (leanHeadService V ext) s d fuel p = some w) :
    Check.Lift ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (Places.denoteAt (leanBacking V ext) s d p)
      (Places.denoteAt (leanBacking V ext) s d w) ∧
    Check.Lift ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (Places.denoteAt (leanBacking V ext) s d w)
      (Places.denoteAt (leanBacking V ext) s d p) := by
  obtain ⟨_, hdeq, _, _⟩ := leanWhnfPlace_typed_sound V s hadm hp ht hrun
  exact ⟨Check.Lift.of_sort hdeq, Check.Lift.of_sort (.symm hdeq)⟩

/-- Computable, zero-materialization WHNF-then-equality check on two `Place`s:
reduces both `p` and `q` with `runWhnf (leanHeadService V ext)` and compares the
resulting WHNF `Place`s structurally via `eqPlaceAt` (zero runtime `denoteAt`). -/
def whnfEqPlaceCheck {B Node : Type} (V : Backing exprSyntax B Node) (ext : Bool)
    (s : LeanStore V ext) (d fuel : Nat) (p q : Place Node ExprHead) : Bool :=
  match runWhnf (leanHeadService V ext) s d fuel p,
        runWhnf (leanHeadService V ext) s d fuel q with
  | some wp, some wq => eqPlaceAt (leanBacking V ext) s d wp d wq
  | _, _ => false

/-- **Soundness of `whnfEqPlaceCheck` into `Check.Lift` across possibly distinct
sorts `u, v` (ZERO unique typing!):**
even when `p : Sort u` and `q : Sort v` have different sort levels, composing
`Check.Lift.of_sort` on each side through the common WHNF denotation yields
`Check.Lift ... (denoteAt p) (denoteAt q)`. -/
theorem whnfEqPlaceCheck_sound {B Node : Type} (V : Backing exprSyntax B Node)
    {ext : Bool} {pg : ProjGuardPolicy} {eqs : Equation → Prop}
    (s : LeanStore V ext) (hadm : CfgAdmitted ext pg s.cfg eqs)
    {d fuel : Nat} {p q : Place Node ExprHead} {u v : VLevel}
    (hp : p.Valid exprSyntax d) (hq : q.Valid exprSyntax d)
    (htp : FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (Places.denoteAt (leanBacking V ext) s d p) (.sort u))
    (htq : FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (Places.denoteAt (leanBacking V ext) s d q) (.sort v))
    (hchk : whnfEqPlaceCheck V ext s d fuel p q = true) :
    Check.Lift ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (Places.denoteAt (leanBacking V ext) s d p)
      (Places.denoteAt (leanBacking V ext) s d q) := by
  unfold whnfEqPlaceCheck at hchk
  cases hrp : runWhnf (leanHeadService V ext) s d fuel p with
  | none => rw [hrp] at hchk; cases hchk
  | some wp =>
    rw [hrp] at hchk
    cases hrq : runWhnf (leanHeadService V ext) s d fuel q with
    | none => rw [hrq] at hchk; cases hchk
    | some wq =>
      rw [hrq] at hchk
      obtain ⟨hwp, hdeq_p, _, _⟩ := leanWhnfPlace_typed_sound V s hadm hp htp hrp
      obtain ⟨hwq, hdeq_q, _, _⟩ := leanWhnfPlace_typed_sound V s hadm hq htq hrq
      have hden_eq : Places.denoteAt (leanBacking V ext) s d wp =
          Places.denoteAt (leanBacking V ext) s d wq :=
        (eqPlaceAt_iff (leanBacking V ext) s hwp.1 hwp.2 hwq.1 hwq.2).mp hchk
      rw [hden_eq] at hdeq_p
      exact Check.Lift.trans (Check.Lift.of_sort hdeq_p) (Check.Lift.of_sort (.symm hdeq_q))

/-- **Direct plug-in into `DirectionalCast.place_cast_sound`:**
casts a typed term `x` from `denoteAt inferredPlace` to `denoteAt expectedPlace`
using `whnfEqPlaceCheck`, with zero `Expr` materialization. -/
theorem leanWhnfPlace_cast_sound {B Node : Type} (V : Backing exprSyntax B Node)
    {ext : Bool} {pg : ProjGuardPolicy} {eqs : Equation → Prop}
    (s : LeanStore V ext) (hadm : CfgAdmitted ext pg s.cfg eqs)
    {d fuel : Nat} {x : Expr} {inferredPlace expectedPlace : Place Node ExprHead} {u v : VLevel}
    (hinf : inferredPlace.Valid exprSyntax d) (hexp : expectedPlace.Valid exprSyntax d)
    (htInf : FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (Places.denoteAt (leanBacking V ext) s d inferredPlace) (.sort u))
    (htExp : FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (Places.denoteAt (leanBacking V ext) s d expectedPlace) (.sort v))
    (child : TypedHasType ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      x (Places.denoteAt (leanBacking V ext) s d inferredPlace))
    (hchk : whnfEqPlaceCheck V ext s d fuel inferredPlace expectedPlace = true) :
    TypedHasType ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      x (Places.denoteAt (leanBacking V ext) s d expectedPlace) := by
  let conv := fun p q =>
    eqPlaceAt (leanBacking V ext) s d p d inferredPlace &&
    eqPlaceAt (leanBacking V ext) s d q d expectedPlace &&
    whnfEqPlaceCheck V ext s d fuel p q
  refine place_cast_sound (V := leanBacking V ext) (b := s) (d := d) conv ?_
    hinf hexp child ?_
  · intro p q hp hq hc
    simp only [conv, Bool.and_eq_true] at hc
    obtain ⟨⟨hep, heq⟩, hwh⟩ := hc
    have hdp := (eqPlaceAt_iff (leanBacking V ext) s hp.1 hp.2 hinf.1 hinf.2).mp hep
    have hdq := (eqPlaceAt_iff (leanBacking V ext) s hq.1 hq.2 hexp.1 hexp.2).mp heq
    exact whnfEqPlaceCheck_sound V s hadm hp hq (hdp.symm ▸ htInf) (hdq.symm ▸ htExp) hwh
  · simp only [conv, Bool.and_eq_true]
    exact ⟨⟨(eqPlaceAt_iff (leanBacking V ext) s hinf.1 hinf.2 hinf.1 hinf.2).mpr rfl,
            (eqPlaceAt_iff (leanBacking V ext) s hexp.1 hexp.2 hexp.1 hexp.2).mpr rfl⟩, hchk⟩

/-- **Direct plug-in into `DirectionalCast.place_consume_cast_openLayer`:**
1. Reduces `piPlace` to `piWhnf` via `runWhnf (leanHeadService V ext)` (exposing
   `.forallE [(0, domPlace), (1, codPlace)]` through `openLayer`, with zero `Expr`
   materialization),
2. Automatically extracts domain sort-typing via `FastTyped.forallE_inv`,
3. Casts `parent` from `piPlace` to `piWhnf` via `leanWhnfPlace_checkLift_sound`,
4. Casts `child` from `inferredType` to `domPlace` via `whnfEqPlaceCheck` and
   consumes the argument in O(1) via `DirectionalCast.place_consume_cast_openLayer`. -/
theorem leanWhnfPlace_consume_cast_openLayer {B Node : Type} (V : Backing exprSyntax B Node)
    {ext : Bool} {pg : ProjGuardPolicy} {eqs : Equation → Prop}
    (s : LeanStore V ext) (hadm : CfgAdmitted ext pg s.cfg eqs)
    {d fuel : Nat} {a x : Expr}
    {piPlace piWhnf domPlace codPlace inferredType xPlace : Place Node ExprHead}
    {uPi uInf : VLevel}
    (hpiValid : piPlace.Valid exprSyntax d)
    (htPi : FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (Places.denoteAt (leanBacking V ext) s d piPlace) (.sort uPi))
    (hrunPi : runWhnf (leanHeadService V ext) s d fuel piPlace = some piWhnf)
    (hopen : openLayer (leanBacking V ext) s d piWhnf =
      .op .forallE [(0, domPlace), (1, codPlace)])
    (hinf : inferredType.Valid exprSyntax d)
    (htInf : FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (Places.denoteAt (leanBacking V ext) s d inferredType) (.sort uInf))
    (hx : Places.denoteAt (leanBacking V ext) s d xPlace = x)
    (parent : TypedHasType ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      a (Places.denoteAt (leanBacking V ext) s d piPlace))
    (child : TypedHasType ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      x (Places.denoteAt (leanBacking V ext) s d inferredType))
    (hchk : whnfEqPlaceCheck V ext s d fuel inferredType domPlace = true) :
    TypedHasType ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (.app a x) (Places.denoteAt (leanBacking V ext) s d (substBinder0 xPlace codPlace)) := by
  obtain ⟨hpiWValid, hdeqPi, hpiWFast, _⟩ :=
    leanWhnfPlace_typed_sound V s hadm hpiValid htPi hrunPi
  have hpiW_eq : Places.denoteAt (leanBacking V ext) s d piWhnf =
      .forallE (Places.denoteAt (leanBacking V ext) s d domPlace)
               (Places.denoteAt (leanBacking V ext) s (d + 1) codPlace) :=
    denoteAt_eq_forallE_of_openLayer hpiWValid hopen
  rw [hpiW_eq] at hpiWFast
  obtain ⟨uDom, _, htDom, _, _⟩ := hpiWFast.forallE_inv
  have hdomValid : domPlace.Valid exprSyntax d :=
    ⟨by simpa using openLayer_wf (leanBacking V ext) s d hpiWValid.1 (0, domPlace)
          (by rw [hopen, NodeForm.fields]; simp),
      openLayer_wellShaped (leanBacking V ext) s d hpiWValid.2 (0, domPlace)
          (by rw [hopen, NodeForm.fields]; simp)⟩
  have parentWhnf : TypedHasType ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      a (Places.denoteAt (leanBacking V ext) s d piWhnf) :=
    (Check.Lift.of_sort hdeqPi) a a parent
  let conv := fun p q =>
    eqPlaceAt (leanBacking V ext) s d p d inferredType &&
    eqPlaceAt (leanBacking V ext) s d q d domPlace &&
    whnfEqPlaceCheck V ext s d fuel p q
  refine place_consume_cast_openLayer (V := leanBacking V ext) (b := s) (d := d) conv ?_
    hpiWValid hopen hinf hx parentWhnf child ?_
  · intro p q hp hq hc
    simp only [conv, Bool.and_eq_true] at hc
    obtain ⟨⟨hep, heq⟩, hwh⟩ := hc
    have hdp := (eqPlaceAt_iff (leanBacking V ext) s hp.1 hp.2 hinf.1 hinf.2).mp hep
    have hdq := (eqPlaceAt_iff (leanBacking V ext) s hq.1 hq.2 hdomValid.1 hdomValid.2).mp heq
    exact whnfEqPlaceCheck_sound V s hadm hp hq (hdp.symm ▸ htInf) (hdq.symm ▸ htDom) hwh
  · simp only [conv, Bool.and_eq_true]
    exact ⟨⟨(eqPlaceAt_iff (leanBacking V ext) s hinf.1 hinf.2 hinf.1 hinf.2).mpr rfl,
            (eqPlaceAt_iff (leanBacking V ext) s hdomValid.1 hdomValid.2 hdomValid.1 hdomValid.2).mpr rfl⟩,
      hchk⟩

/-! ### Denotation invariance and combined revision soundness -/

/-- Helper: every child field in `exprSplit e` has strictly smaller `sizeOf` than `e`. -/
private theorem sizeOf_lt_of_mem_exprSplit {e : Expr} {h : ExprHead}
    {fs : List (Nat × Expr)} (hsp : exprSplit e = .op h fs) :
    ∀ p ∈ fs, sizeOf p.2 < sizeOf e := by
  cases e with
  | bvar _ => simp [exprSplit] at hsp
  | sort _ | const _ _ | lit _ =>
    simp [exprSplit] at hsp; rcases hsp with ⟨_, rfl⟩; intro _ hm; cases hm
  | app f a =>
    simp [exprSplit] at hsp; rcases hsp with ⟨_, rfl⟩
    intro p hp; simp at hp; rcases hp with rfl | rfl <;> simp <;> omega
  | lam A b | forallE A b =>
    simp [exprSplit] at hsp; rcases hsp with ⟨_, rfl⟩
    intro p hp; simp at hp; rcases hp with rfl | rfl <;> simp <;> omega
  | letE A v b =>
    simp [exprSplit] at hsp; rcases hsp with ⟨_, rfl⟩
    intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> simp <;> omega
  | proj _ _ s =>
    simp [exprSplit] at hsp; rcases hsp with ⟨_, rfl⟩
    intro p hp; simp at hp; rcases hp with rfl; simp; omega

/-- Under `StoreRevisionPreserves V D s₁ s₂`, every backing node `nd` in `D`
denotes the exact same `Expr` in `s₂` as in `s₁`. -/
theorem denoteNode_of_revision {B Node : Type} {V : Backing exprSyntax B Node}
    {ext : Bool} {D : Node → Prop} {s₁ s₂ : LeanStore V ext}
    (hrev : StoreRevisionPreserves V D s₁ s₂) :
    ∀ nd, D nd → V.denoteNode s₂.store nd = V.denoteNode s₁.store nd := by
  suffices ∀ n nd, sizeOf (V.denoteNode s₁.store nd) = n → D nd →
      V.denoteNode s₂.store nd = V.denoteNode s₁.store nd from
    fun nd hD => this _ nd rfl hD
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro nd hsz hD
    have hinsp := hrev.inspect_eq nd hD
    have hdom := hrev.domain_closed nd hD
    apply exprSyntax.split_injective
    rw [← V.inspect_sound s₂.store nd, ← V.inspect_sound s₁.store nd, hinsp]
    cases h1 : V.inspect s₁.store nd with
    | bvar _ => rfl
    | op hd fs =>
      rw [h1] at hdom
      simp only [NodeForm.map]
      congr 1
      apply List.map_congr_left
      intro kc hkc
      congr 1
      have hsp₁ : exprSplit (V.denoteNode s₁.store nd) =
          .op hd (fs.map fun p => (p.1, V.denoteNode s₁.store p.2)) := by
        have hs := V.inspect_sound s₁.store nd
        rw [h1, NodeForm.map] at hs
        exact hs.symm
      have hlt : sizeOf (V.denoteNode s₁.store kc.2) < n := by
        rw [← hsz]
        exact sizeOf_lt_of_mem_exprSplit hsp₁ (kc.1, V.denoteNode s₁.store kc.2)
          (List.mem_map.mpr ⟨kc, hkc, rfl⟩)
      exact ih _ hlt kc.2 rfl (hdom.2 kc hkc)

/-- Under `StoreRevisionPreserves V D s₁ s₂`, every `Place` in domain `D` has
the exact same denotation under `s₂` as under `s₁`. -/
theorem denoteAt_of_revision {B Node : Type} {V : Backing exprSyntax B Node}
    {ext : Bool} {D : Node → Prop} {s₁ s₂ : LeanStore V ext}
    (hrev : StoreRevisionPreserves V D s₁ s₂) :
    ∀ {d : Nat} {p : Place Node ExprHead},
      PlaceInDomain D p →
      Places.denoteAt (leanBacking V ext) s₂ d p =
        Places.denoteAt (leanBacking V ext) s₁ d p
  | _, .rigid _, _ => by simp only [Places.denoteAt]
  | d, .clos nd env orig, hD => by
    simp only [PlaceInDomain] at hD
    simp only [Places.denoteAt, leanBacking]
    rw [denoteNode_of_revision hrev nd hD.1]
    apply exprSyntax.subst_congr
    intro i
    split
    · rename_i hlt
      exact denoteAt_of_revision hrev (hD.2 env[i] (List.getElem_mem hlt))
    · rfl
  | d, .app hd args, hD => by
    simp only [PlaceInDomain] at hD
    rw [denoteAt_app, denoteAt_app]
    congr 1
    apply List.map_congr_left
    intro a ha
    congr 1
    exact denoteAt_of_revision hrev (hD a ha)
termination_by _ p _ => sizeOf p
decreasing_by
  · simp_wf
    have h1 := List.sizeOf_lt_of_mem (List.getElem_mem (by assumption))
    omega
  · simp_wf
    have h1 : sizeOf a < sizeOf args := List.sizeOf_lt_of_mem ha
    omega

private theorem runWhnfLoop_inDomain {B Node : Type} {V : Backing exprSyntax B Node}
    {ext : Bool} {D : Node → Prop} {s₁ s₂ : LeanStore V ext}
    (hrev : StoreRevisionPreserves V D s₁ s₂) (d : Nat)
    (hbool : ∀ b : Bool,
      (s₁.cfg.E.lookup (if b then `Bool.true else `Bool.false)).isSome = true ∨
      ∀ op ∈ s₁.cfg.arithL, op ≠ .beq ∧ op ≠ .ble) :
    ∀ (fuel : Nat) {st : WhnfState Node ExprHead} {w : Place Node ExprHead},
      StateInDomain s₁.cfg.E D st →
      runWhnfLoop (leanHeadService V ext) s₁ d fuel st = some w →
      PlaceInDomain D w := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; cases h
  | succ fuel ih =>
    intro st w hst hrun
    rw [runWhnfLoop] at hrun
    cases hstep : whnfStep (leanHeadService V ext) s₁ d st with
    | none =>
      rw [hstep] at hrun
      cases st with
      | mk ctrl frames =>
        cases ctrl with
        | ev _ => cases frames <;> cases hrun
        | ret w' =>
          cases frames with
          | nil => cases hrun; exact hst.2.1
          | cons _ _ => cases hrun
    | some st' =>
      rw [hstep] at hrun
      have hst' := (whnfStep_of_revision hrev d hst hbool).2 st' hstep
      exact ih hst' hrun

/-- **Combined revision invariance + typed soundness (`leanWhnfPlace_revision_sound`):**
under a conservative revision `StoreRevisionPreserves V D s₁ s₂` and monotone
equation set `eqs₁ ⊆ eqs₂`, any fast-path `runWhnf` reduction computed under `s₁`
produces the **exact same `Place` `w`** under `s₂`, preserves denotations of both
input and output, AND retains both `TypedDefEq` and `FastTyped` soundness under `s₂`! -/
theorem leanWhnfPlace_revision_sound {B Node : Type} {V : Backing exprSyntax B Node}
    {ext : Bool} {D : Node → Prop} {s₁ s₂ : LeanStore V ext}
    {eqs₁ eqs₂ : Equation → Prop}
    (hrev : StoreRevisionPreserves V D s₁ s₂)
    (heqs : ∀ df, eqs₁ df → eqs₂ df)
    (hadm₁ : CfgAdmitted ext s₁.cfg.pg s₁.cfg eqs₁)
    {d fuel : Nat} {p w : Place Node ExprHead} {A : Expr}
    (hp : p.Valid exprSyntax d)
    (hD : PlaceInDomain D p) (hN : PlaceAppNamesIn s₁.cfg.E p)
    (hbool : ∀ b : Bool,
      (s₁.cfg.E.lookup (if b then `Bool.true else `Bool.false)).isSome = true ∨
      ∀ op ∈ s₁.cfg.arithL, op ≠ .beq ∧ op ≠ .ble)
    (ht₁ : FastTyped ext s₁.cfg.pg s₁.cfg.E eqs₁ s₁.cfg.U s₁.cfg.safety s₁.cfg.Γ
      (Places.denoteAt (leanBacking V ext) s₁ d p) A)
    (hrun₁ : runWhnf (leanHeadService V ext) s₁ d fuel p = some w) :
    runWhnf (leanHeadService V ext) s₂ d fuel p = some w ∧
    Places.denoteAt (leanBacking V ext) s₂ d p =
      Places.denoteAt (leanBacking V ext) s₁ d p ∧
    Places.denoteAt (leanBacking V ext) s₂ d w =
      Places.denoteAt (leanBacking V ext) s₁ d w ∧
    TypedDefEq ext s₂.cfg.pg s₂.cfg.E eqs₂ s₂.cfg.U s₂.cfg.safety s₂.cfg.Γ
      (Places.denoteAt (leanBacking V ext) s₂ d p)
      (Places.denoteAt (leanBacking V ext) s₂ d w) A ∧
    FastTyped ext s₂.cfg.pg s₂.cfg.E eqs₂ s₂.cfg.U s₂.cfg.safety s₂.cfg.Γ
      (Places.denoteAt (leanBacking V ext) s₂ d w) A := by
  have hrun₂ : runWhnf (leanHeadService V ext) s₂ d fuel p = some w := by
    rw [leanWhnfPlace_of_revision hrev d fuel hD hN hbool, hrun₁]
  have hwD : PlaceInDomain D w :=
    runWhnfLoop_inDomain hrev d hbool fuel (st := WhnfState.init p)
      ⟨fun _ h => (List.not_mem_nil h).elim, hD, hN⟩ hrun₁
  have hdp : Places.denoteAt (leanBacking V ext) s₂ d p =
      Places.denoteAt (leanBacking V ext) s₁ d p :=
    denoteAt_of_revision hrev hD
  have hdw : Places.denoteAt (leanBacking V ext) s₂ d w =
      Places.denoteAt (leanBacking V ext) s₁ d w :=
    denoteAt_of_revision hrev hwD
  obtain ⟨_, hdeq₁, hfast₁, _⟩ := leanWhnfPlace_typed_sound V s₁ hadm₁ hp ht₁ hrun₁
  have hdeq₂ : TypedDefEq ext s₂.cfg.pg s₂.cfg.E eqs₂ s₂.cfg.U s₂.cfg.safety s₂.cfg.Γ
      (Places.denoteAt (leanBacking V ext) s₂ d p)
      (Places.denoteAt (leanBacking V ext) s₂ d w) A := by
    rw [hdp, hdw, ← hrev.cfg_rev.same_pg, ← hrev.cfg_rev.same_U,
      ← hrev.cfg_rev.same_safety, ← hrev.cfg_rev.same_Γ]
    exact hdeq₁.envMono (fun h => hrev.cfg_rev.env_le.lookup h) heqs
  have hfast₂ : FastTyped ext s₂.cfg.pg s₂.cfg.E eqs₂ s₂.cfg.U s₂.cfg.safety s₂.cfg.Γ
      (Places.denoteAt (leanBacking V ext) s₂ d w) A := by
    rw [hdw, ← hrev.cfg_rev.same_pg, ← hrev.cfg_rev.same_U,
      ← hrev.cfg_rev.same_safety, ← hrev.cfg_rev.same_Γ]
    exact hfast₁.envMono (fun h => hrev.cfg_rev.env_le.lookup h) heqs
  exact ⟨hrun₂, hdp, hdw, hdeq₂, hfast₂⟩

end DirectionalCastAndRevision

/-! ## 9. Concrete positive and negative / residual controls (`Controls`) -/

namespace Controls

/-! ### Checked `FlatExprTable` and `FlatTableExtends` constructors -/

def exprValidShapeB : ExprHead → List Nat → Bool
  | .sort _, ks => ks == []
  | .const _ _, ks => ks == []
  | .lit _, ks => ks == []
  | .app, ks => ks == [0, 0]
  | .lam, ks => ks == [0, 1]
  | .forallE, ks => ks == [0, 1]
  | .letE, ks => ks == [0, 0, 1]
  | .proj _ _, ks => ks == [0]

theorem exprValidShapeB_sound {h : ExprHead} {ks : List Nat}
    (hb : exprValidShapeB h ks = true) : exprValidShape h ks := by
  cases h <;> simpa [exprValidShapeB, exprValidShape] using hb

def entryWFB (i : Nat) : NodeForm ExprHead Nat → Bool
  | .bvar _ => true
  | .op head fs =>
    exprValidShapeB head (fs.map Prod.fst) && fs.all (fun p => decide (p.2 < i))

def entriesWFB (arr : Array (NodeForm ExprHead Nat)) : Bool :=
  (List.range arr.size).all fun i =>
    match arr[i]? with
    | some nf => entryWFB i nf
    | none => true

def mkFlatTable (arr : Array (NodeForm ExprHead Nat))
    (h : entriesWFB arr = true) : FlatExprTable where
  entries := arr
  wf := by
    intro i hi head fs hEntry
    unfold entriesWFB at h
    rw [List.all_eq_true] at h
    have hi_mem : i ∈ List.range arr.size := List.mem_range.mpr hi
    have hgi := h i hi_mem
    rw [Array.getElem?_eq_getElem hi, hEntry] at hgi
    simp only [entryWFB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hgi
    exact ⟨exprValidShapeB_sound hgi.1, hgi.2⟩

def nodeFormEqB : NodeForm ExprHead Nat → NodeForm ExprHead Nat → Bool
  | .bvar k₁, .bvar k₂ => k₁ == k₂
  | .op h₁ fs₁, .op h₂ fs₂ => h₁.eqB h₂ && decide (fs₁ = fs₂)
  | _, _ => false

theorem nodeFormEqB_sound {a b : NodeForm ExprHead Nat} (h : nodeFormEqB a b = true) : a = b := by
  cases a with
  | bvar k₁ =>
    cases b with
    | bvar k₂ => simp only [nodeFormEqB, beq_iff_eq] at h; rw [h]
    | op _ _ => cases h
  | op h₁ fs₁ =>
    cases b with
    | bvar _ => cases h
    | op h₂ fs₂ =>
      simp only [nodeFormEqB, Bool.and_eq_true, ExprHead.eqB_iff, decide_eq_true_eq] at h
      rw [h.1, h.2]

private theorem flatDenote_bvar {tbl : FlatExprTable} {i k : Nat} (hi : i < tbl.entries.size)
    (he : tbl.entries[i] = .bvar k) : tbl.denote i = .bvar k := by
  rw [FlatExprTable.denote]
  simp only [hi, ↓reduceDIte]
  split
  · rename_i k' h'; rw [he] at h'; cases h'; rfl
  · rename_i _ _ h'; rw [he] at h'; cases h'

def flatExtendsB (t₁ t₂ : FlatExprTable) : Bool :=
  decide (t₁.entries.size ≤ t₂.entries.size) &&
  (List.range t₁.entries.size).all fun i =>
    match t₁.entries[i]?, t₂.entries[i]? with
    | some e₁, some e₂ => nodeFormEqB e₁ e₂
    | _, _ => false

theorem flatExtendsB_sound {t₁ t₂ : FlatExprTable}
    (hb : flatExtendsB t₁ t₂ = true) : FlatTableExtends t₁ t₂ := by
  unfold flatExtendsB at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb
  refine ⟨hb.1, fun i hi => ?_⟩
  have hgi := hb.2 i (List.mem_range.mpr hi)
  have hi2 : i < t₂.entries.size := Nat.lt_of_lt_of_le hi hb.1
  rw [Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hi2] at hgi
  exact (nodeFormEqB_sound hgi).symm

/-! ### Shared authentic Lean `Spec` control environment (`ctrlEnv`) and equations (`ctrlEqs`) -/

def natZeroInfo : ConstInfo :=
  .ctorInfo natZeroName 0 natE natName 0 0 0 false

def natSuccInfo : ConstInfo :=
  .ctorInfo natSuccName 0 (.forallE natE natE) natName 1 0 1 false

def pairInductInfo : ConstInfo :=
  .inductInfo `Pair 0 (.sort (.succ .zero)) 0 0 0 [`Pair] [`Pair.mk] false false false

def pairMkInfo : ConstInfo :=
  .ctorInfo `Pair.mk 0 (.forallE natE (.forallE natE (.const `Pair []))) `Pair 0 0 2 false

def propPairInductInfo : ConstInfo :=
  .inductInfo `PropPair 0 (.sort .zero) 0 0 0 [`PropPair] [`PropPair.mk] false false false

def propPairMkInfo : ConstInfo :=
  .ctorInfo `PropPair.mk 0 (.forallE natE (.const `PropPair [])) `PropPair 0 0 1 false

def targetValInfo : ConstInfo :=
  .defnInfo `targetVal 0 natE (.lit (.natVal 7)) .safe

/-- Self-looping closed definition used as the unused second field of `Pair.mk`
in Positive Control 1: if WHNF ever eagerly evaluated field 1, it would diverge. -/
def omegaLoopInfo : ConstInfo :=
  .defnInfo `omegaLoop 0 natE (.const `omegaLoop []) .safe

def natStepTy : Expr := .forallE natE (.forallE natE natE)

def natRecNDInfo : ConstInfo :=
  .axiomInfo `Nat.recND 0
    (Expr.forallTel [natE, natStepTy, natE] natE) false

def natAddInfo : ConstInfo :=
  .axiomInfo `Nat.add 0 (NatLitArith.binTy natE) false

def freshDefInfo : ConstInfo :=
  .defnInfo `freshDef 0 natE (.lit (.natVal 99)) .safe

def targetValMutInfo : ConstInfo :=
  .defnInfo `targetVal 0 natE (.lit (.natVal 99)) .safe

def pairStructRec : Check.StructRec where
  indU := 0
  nP := 0
  nI := 0
  isRec := false
  ctorNm := `Pair.mk
  ctorU := 0
  nF := 2
  ΓT := []
  lT := .succ .zero
  ΔC := [natE, natE]
  BC := .const `Pair []

def propPairStructRec : Check.StructRec where
  indU := 0
  nP := 0
  nI := 0
  isRec := false
  ctorNm := `PropPair.mk
  ctorU := 0
  nF := 1
  ΓT := []
  lT := .zero
  ΔC := [natE]
  BC := .const `PropPair []

/-- Kernel-reducible lookup table for `ctrlEnv` (uses `nameEqB` so all concrete
lookups, `Check.structRec?`, `Check.deltaJ`, and `runWhnf` reduce cleanly by `rfl`). -/
def ctrlLookup (c : Name) : Option ConstInfo :=
  if nameEqB c natName then some natInductInfo
  else if nameEqB c natZeroName then some natZeroInfo
  else if nameEqB c natSuccName then some natSuccInfo
  else if nameEqB c `Pair then some pairInductInfo
  else if nameEqB c `Pair.mk then some pairMkInfo
  else if nameEqB c `PropPair then some propPairInductInfo
  else if nameEqB c `PropPair.mk then some propPairMkInfo
  else if nameEqB c `targetVal then some targetValInfo
  else if nameEqB c `omegaLoop then some omegaLoopInfo
  else if nameEqB c `Nat.recND then some natRecNDInfo
  else if nameEqB c `Nat.add then some natAddInfo
  else none

def ctrlEnv : Env := ⟨ctrlLookup, false⟩

/-- Conservative environment revision extending `ctrlEnv` with a fresh constant `freshDef`. -/
def ctrlEnvRev : Env :=
  ⟨fun c => if nameEqB c `freshDef then some freshDefInfo else ctrlLookup c, false⟩

/-- Non-conservative revision mutating the existing definition `targetVal` from `7` to `99`. -/
def ctrlEnvMut : Env :=
  ⟨fun c => if nameEqB c `targetVal then some targetValMutInfo else ctrlLookup c, false⟩

/-- Genuine `Spec.Equation`s for `Nat.recND` (both `Nat.zero` and `Nat.succ` rules)
and `Nat.add` (the two Prelude recurrences for `NatOp.claims .add`). -/
def natRecZeroEq : Equation where
  uvars := 0
  lhs := Expr.lamTel [natE, natStepTy]
    (.app (.app (.app (.const `Nat.recND []) (.bvar 1)) (.bvar 0)) zeroE)
  rhs := Expr.lamTel [natE, natStepTy] (.bvar 1)
  type := Expr.forallTel [natE, natStepTy] natE

def natRecSuccRhs : Expr :=
  .app (.app (.bvar 1) (.bvar 0))
    (.app (.app (.app (.const `Nat.recND []) (.bvar 2)) (.bvar 1)) (.bvar 0))

def natRecSuccEq : Equation where
  uvars := 0
  lhs := Expr.lamTel [natE, natStepTy, natE]
    (.app (.app (.app (.const `Nat.recND []) (.bvar 2)) (.bvar 1)) (succE (.bvar 0)))
  rhs := Expr.lamTel [natE, natStepTy, natE] natRecSuccRhs
  type := Expr.forallTel [natE, natStepTy, natE] natE

def natAddZeroEq : Equation where
  uvars := 0
  lhs := Expr.lamTel [natE] (NatLitArith.app2 `Nat.add (.bvar 0) zeroE)
  rhs := Expr.lamTel [natE] (.bvar 0)
  type := Expr.forallTel [natE] natE

def natAddSuccEq : Equation where
  uvars := 0
  lhs := Expr.lamTel [natE, natE] (NatLitArith.app2 `Nat.add (.bvar 1) (succE (.bvar 0)))
  rhs := Expr.lamTel [natE, natE] (succE (NatLitArith.app2 `Nat.add (.bvar 1) (.bvar 0)))
  type := Expr.forallTel [natE, natE] natE

def ctrlEqs (df : Equation) : Prop :=
  df = natRecZeroEq ∨ df = natRecSuccEq ∨ df = natAddZeroEq ∨ df = natAddSuccEq

/-- Directly saturated `RecFastRule`s for `Nat.recND` (`Nat.zero` and `Nat.succ`). -/
def natRecZeroRule : RecFastRule where
  recName := `Nat.recND
  recLevels := []
  preArity := 2
  ctorName := natZeroName
  ctorLevels := []
  ctorParams := 0
  ctorFields := 0
  rhsBody := .bvar 1

def natRecSuccRule : RecFastRule where
  recName := `Nat.recND
  recLevels := []
  preArity := 2
  ctorName := natSuccName
  ctorLevels := []
  ctorParams := 0
  ctorFields := 1
  rhsBody := natRecSuccRhs

/-! ### Lookup, closedness, and admission proofs for `ctrlEnv` -/

private theorem ctrlLookup_cases {c : Name} {ci : ConstInfo} (h : ctrlEnv.lookup c = some ci) :
    (c = natName ∧ ci = natInductInfo) ∨
    (c = natZeroName ∧ ci = natZeroInfo) ∨
    (c = natSuccName ∧ ci = natSuccInfo) ∨
    (c = `Pair ∧ ci = pairInductInfo) ∨
    (c = `Pair.mk ∧ ci = pairMkInfo) ∨
    (c = `PropPair ∧ ci = propPairInductInfo) ∨
    (c = `PropPair.mk ∧ ci = propPairMkInfo) ∨
    (c = `targetVal ∧ ci = targetValInfo) ∨
    (c = `omegaLoop ∧ ci = omegaLoopInfo) ∨
    (c = `Nat.recND ∧ ci = natRecNDInfo) ∨
    (c = `Nat.add ∧ ci = natAddInfo) := by
  change ctrlLookup c = some ci at h
  unfold ctrlLookup at h
  split at h
  · rename_i hc; cases h; exact Or.inl ⟨nameEqB_iff.mp hc, rfl⟩
  split at h
  · rename_i hc; cases h; exact Or.inr (Or.inl ⟨nameEqB_iff.mp hc, rfl⟩)
  split at h
  · rename_i hc; cases h; exact Or.inr (Or.inr (Or.inl ⟨nameEqB_iff.mp hc, rfl⟩))
  split at h
  · rename_i hc; cases h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨nameEqB_iff.mp hc, rfl⟩)))
  split at h
  · rename_i hc; cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨nameEqB_iff.mp hc, rfl⟩))))
  split at h
  · rename_i hc; cases h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨nameEqB_iff.mp hc, rfl⟩)))))
  split at h
  · rename_i hc; cases h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨nameEqB_iff.mp hc, rfl⟩))))))
  split at h
  · rename_i hc; cases h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨nameEqB_iff.mp hc, rfl⟩)))))))
  split at h
  · rename_i hc; cases h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨nameEqB_iff.mp hc, rfl⟩))))))))
  split at h
  · rename_i hc; cases h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨nameEqB_iff.mp hc, rfl⟩)))))))))
  split at h
  · rename_i hc; cases h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨nameEqB_iff.mp hc, rfl⟩)))))))))
  · cases h

private theorem ctrlEnv_lookup_nat : ctrlEnv.lookup natName = some natInductInfo := rfl
private theorem ctrlEnv_lookup_zero : ctrlEnv.lookup natZeroName = some natZeroInfo := rfl
private theorem ctrlEnv_lookup_succ : ctrlEnv.lookup natSuccName = some natSuccInfo := rfl
private theorem ctrlEnv_lookup_pair : ctrlEnv.lookup `Pair = some pairInductInfo := rfl
private theorem ctrlEnv_lookup_pairMk : ctrlEnv.lookup `Pair.mk = some pairMkInfo := rfl
private theorem ctrlEnv_lookup_propPair : ctrlEnv.lookup `PropPair = some propPairInductInfo := rfl
private theorem ctrlEnv_lookup_propPairMk : ctrlEnv.lookup `PropPair.mk = some propPairMkInfo := rfl
private theorem ctrlEnv_lookup_targetVal : ctrlEnv.lookup `targetVal = some targetValInfo := rfl
private theorem ctrlEnv_lookup_omegaLoop : ctrlEnv.lookup `omegaLoop = some omegaLoopInfo := rfl
private theorem ctrlEnv_lookup_recND : ctrlEnv.lookup `Nat.recND = some natRecNDInfo := rfl
private theorem ctrlEnv_lookup_add : ctrlEnv.lookup `Nat.add = some natAddInfo := rfl
private theorem ctrlEnv_lookup_freshDef : ctrlEnv.lookup `freshDef = none := rfl
private theorem ctrl_structRec_pair : Check.structRec? ctrlEnv `Pair = some pairStructRec := rfl
private theorem ctrl_structRec_propPair :
    Check.structRec? ctrlEnv `PropPair = some propPairStructRec := rfl
private theorem ctrl_structRec_pair_mut :
    Check.structRec? ctrlEnvMut `Pair = some pairStructRec := rfl

private theorem safe_constAllowed {ci : ConstInfo} (h1 : ci.isUnsafe = false)
    (h2 : ci.isPartial = false) : constAllowed .safe ci := by
  refine ⟨?_, ?_⟩
  · intro h; rw [h1] at h; cases h
  · intro h; rw [h2] at h; cases h

private theorem ctrlEnv_closed : EnvClosed ctrlEnv ctrlEqs where
  type_closed := by
    intro c ci h
    rcases ctrlLookup_cases h with
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [ConstInfo.type, Expr.ClosedN, Expr.forallTel, natInductInfo, natZeroInfo, natSuccInfo,
        pairInductInfo, pairMkInfo, propPairInductInfo, propPairMkInfo, targetValInfo,
        omegaLoopInfo, natRecNDInfo, natAddInfo, natE, natStepTy, NatLitArith.binTy]
  value_closed := by
    intro c ci val h hdv
    rcases ctrlLookup_cases h with
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp only [ConstInfo.deltaValue?, natInductInfo, natZeroInfo, natSuccInfo,
        pairInductInfo, pairMkInfo, propPairInductInfo, propPairMkInfo, targetValInfo,
        omegaLoopInfo, natRecNDInfo, natAddInfo] at hdv <;>
      cases hdv
    all_goals simp [Expr.ClosedN]
  eqn_closed := by
    intro df h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp [natRecZeroEq, natRecSuccEq, natRecSuccRhs, natAddZeroEq, natAddSuccEq,
        Expr.lamTel, Expr.forallTel, Expr.ClosedN, natE, natStepTy, zeroE, succE, succC,
        NatLitArith.app2]

private theorem ctrl_nat_sort {pg : ProjGuardPolicy} {Γ : List LocalDecl} :
    FastTyped true pg ctrlEnv ctrlEqs 0 .safe Γ natE (.sort (.succ .zero)) := by
  simpa [natE, natInductInfo, ConstInfo.type, Expr.instL, VLevel.inst] using
    FastTyped.const (ext := true) (pg := pg) (E := ctrlEnv) (eqs := ctrlEqs) (U := 0)
      (safety := .safe) (Γ := Γ) ctrlEnv_lookup_nat (safe_constAllowed rfl rfl)
      (by simp [natInductInfo, ConstInfo.type, ConstInfo.uvars, Expr.LevelWF, VLevel.WF])
      (fun _ h => (List.not_mem_nil h).elim) rfl

private theorem ctrl_zero_fast {pg : ProjGuardPolicy} {Γ : List LocalDecl} :
    FastTyped true pg ctrlEnv ctrlEqs 0 .safe Γ zeroE natE := by
  simpa [zeroE, natZeroInfo, natE, ConstInfo.type, Expr.instL] using
    FastTyped.const (ext := true) (pg := pg) (E := ctrlEnv) (eqs := ctrlEqs) (U := 0)
      (safety := .safe) (Γ := Γ) ctrlEnv_lookup_zero (safe_constAllowed rfl rfl)
      (by simp [natZeroInfo, ConstInfo.type, natE, Expr.LevelWF])
      (fun _ h => (List.not_mem_nil h).elim) rfl

private theorem ctrl_succ_fast {pg : ProjGuardPolicy} {Γ : List LocalDecl} :
    FastTyped true pg ctrlEnv ctrlEqs 0 .safe Γ succC (.forallE natE natE) := by
  simpa [succC, natSuccInfo, natE, ConstInfo.type, Expr.instL] using
    FastTyped.const (ext := true) (pg := pg) (E := ctrlEnv) (eqs := ctrlEqs) (U := 0)
      (safety := .safe) (Γ := Γ) ctrlEnv_lookup_succ (safe_constAllowed rfl rfl)
      (by simp [natSuccInfo, ConstInfo.type, natE, Expr.LevelWF])
      (fun _ h => (List.not_mem_nil h).elim) rfl

private theorem ctrl_natLit_fast {pg : ProjGuardPolicy} {Γ : List LocalDecl} (n : Nat) :
    FastTyped true pg ctrlEnv ctrlEqs 0 .safe Γ (.lit (.natVal n)) natE := by
  have hc := NatLitArith.lit_ctor rfl ctrlEnv_lookup_nat
    (ctrl_zero_fast (pg := pg) (Γ := Γ) |>.toTyped ctrlEnv_closed)
    (ctrl_succ_fast (pg := pg) (Γ := Γ) |>.toTyped ctrlEnv_closed) n
  exact .natLit rfl ctrlEnv_lookup_nat (.trans (.symm hc) hc)

private theorem ctrl_recND_fast {pg : ProjGuardPolicy} {Γ : List LocalDecl} :
    FastTyped true pg ctrlEnv ctrlEqs 0 .safe Γ (.const `Nat.recND [])
      (Expr.forallTel [natE, natStepTy, natE] natE) := by
  simpa [natRecNDInfo, natE, natStepTy, ConstInfo.type, Expr.forallTel, Expr.instL] using
    FastTyped.const (ext := true) (pg := pg) (E := ctrlEnv) (eqs := ctrlEqs) (U := 0)
      (safety := .safe) (Γ := Γ) ctrlEnv_lookup_recND (safe_constAllowed rfl rfl)
      (by simp [natRecNDInfo, ConstInfo.type, Expr.forallTel, natE, natStepTy, Expr.LevelWF])
      (fun _ h => (List.not_mem_nil h).elim) rfl

private theorem ctrl_add_fast {pg : ProjGuardPolicy} {Γ : List LocalDecl} :
    FastTyped true pg ctrlEnv ctrlEqs 0 .safe Γ (.const `Nat.add []) (NatLitArith.binTy natE) := by
  simpa [natAddInfo, NatLitArith.binTy, natE, ConstInfo.type, Expr.instL] using
    FastTyped.const (ext := true) (pg := pg) (E := ctrlEnv) (eqs := ctrlEqs) (U := 0)
      (safety := .safe) (Γ := Γ) ctrlEnv_lookup_add (safe_constAllowed rfl rfl)
      (by simp [natAddInfo, ConstInfo.type, NatLitArith.binTy, natE, Expr.LevelWF])
      (fun _ h => (List.not_mem_nil h).elim) rfl

private theorem ctrl_natStepTy_sort {pg : ProjGuardPolicy} {Γ : List LocalDecl} :
    FastTyped true pg ctrlEnv ctrlEqs 0 .safe Γ natStepTy
      (.sort (.imax (.succ .zero) (.imax (.succ .zero) (.succ .zero)))) :=
  .forallE ctrl_nat_sort (.forallE ctrl_nat_sort ctrl_nat_sort)

private theorem ctrl_add_admitted {pg : ProjGuardPolicy} :
    NatOpAdmitted true pg ctrlEnv ctrlEqs 0 .safe .add := by
  refine NatOpAdmitted.of_claims rfl ctrlEnv_lookup_nat ctrlEnv_closed
    ⟨natAddInfo, ctrlEnv_lookup_add, safe_constAllowed rfl rfl, rfl, rfl⟩
    (fun h => by simp [NatOp.ty, natName] at h) ?_
  intro c hc
  simp only [NatOp.claims, NatLitArith.litClaims, NatLitArith.addClaims, NatLitArith.recClaims,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact ctrl_zero_fast.toTyped ctrlEnv_closed
  · exact ctrl_succ_fast.toTyped ctrlEnv_closed
  · exact ctrl_add_fast.toTyped ctrlEnv_closed
  · -- `Nat.add x 0 ≡ x` derived from `natAddZeroEq` + `TypedDefEq.extra` + `beta`
    have hex : TypedDefEq true pg ctrlEnv ctrlEqs 0 .safe [.cdecl natE]
        (Expr.lam natE (NatLitArith.app2 `Nat.add (.bvar 0) zeroE))
        (Expr.lam natE (.bvar 0)) (.forallE natE natE) :=
      TypedDefEq.extra (df := natAddZeroEq) (ls := [])
        (Or.inr (Or.inr (Or.inl rfl))) (fun h => by cases h)
        (by simp [natAddZeroEq, Expr.lamTel, NatLitArith.app2, natE, zeroE, Expr.LevelWF])
        (by simp [natAddZeroEq, Expr.lamTel, natE, Expr.LevelWF])
        (by simp [natAddZeroEq, Expr.forallTel, natE, Expr.LevelWF])
        (fun _ h => (List.not_mem_nil h).elim) rfl
    have hbv : TypedHasType true pg ctrlEnv ctrlEqs 0 .safe [.cdecl natE] (.bvar 0) natE :=
      .bvar .zeroC
    have happ := TypedDefEq.appDF hex hbv
    have hL : TypedHasType true pg ctrlEnv ctrlEqs 0 .safe [.cdecl natE, .cdecl natE]
        (NatLitArith.app2 `Nat.add (.bvar 0) zeroE) natE :=
      .appDF (.appDF (ctrl_add_fast.toTyped ctrlEnv_closed) (.bvar .zeroC))
        (ctrl_zero_fast.toTyped ctrlEnv_closed)
    have hR : TypedHasType true pg ctrlEnv ctrlEqs 0 .safe [.cdecl natE, .cdecl natE]
        (.bvar 0) natE := .bvar .zeroC
    exact .trans (.symm (.beta hL hbv)) (.trans happ (.beta hR hbv))
  · -- `Nat.add x (succ y) ≡ succ (Nat.add x y)` derived from `natAddSuccEq` + `TypedDefEq.extra`
    let Γ2 : List LocalDecl := [.cdecl natE, .cdecl natE]
    have hex : TypedDefEq true pg ctrlEnv ctrlEqs 0 .safe Γ2
        (Expr.lamTel [natE, natE] (NatLitArith.app2 `Nat.add (.bvar 1) (succE (.bvar 0))))
        (Expr.lamTel [natE, natE] (succE (NatLitArith.app2 `Nat.add (.bvar 1) (.bvar 0))))
        (Expr.forallTel [natE, natE] natE) :=
      TypedDefEq.extra (df := natAddSuccEq) (ls := [])
        (Or.inr (Or.inr (Or.inr rfl))) (fun h => by cases h)
        (by simp [natAddSuccEq, Expr.lamTel, NatLitArith.app2, natE, succE, succC, Expr.LevelWF])
        (by simp [natAddSuccEq, Expr.lamTel, NatLitArith.app2, natE, succE, succC, Expr.LevelWF])
        (by simp [natAddSuccEq, Expr.forallTel, natE, Expr.LevelWF])
        (fun _ h => (List.not_mem_nil h).elim) rfl
    have hform : FormedTelescope true pg ctrlEnv ctrlEqs 0 .safe [] [natE, natE]
        [.succ .zero, .succ .zero] :=
      { length_eq := rfl
        binder_formed := fun j hj => by
          rcases j with _ | _ | j
          · exact ctrl_nat_sort.toTyped ctrlEnv_closed
          · exact ctrl_nat_sort.toTyped ctrlEnv_closed
          · simp at hj; omega }
    have hfill : GeneralFilling true pg ctrlEnv ctrlEqs 0 .safe Γ2
        (telescopePrefix [natE, natE] 2) [.bvar 0, .bvar 1] :=
      .next (.next .empty (.bvar (.succ .zeroC))) (.bvar .zeroC)
    have hL : TypedHasType true pg ctrlEnv ctrlEqs 0 .safe Γ2
        (NatLitArith.app2 `Nat.add (.bvar 1) (succE (.bvar 0))) natE :=
      .appDF (.appDF (ctrl_add_fast.toTyped ctrlEnv_closed) (.bvar (.succ .zeroC)))
        (.appDF (ctrl_succ_fast.toTyped ctrlEnv_closed) (.bvar .zeroC))
    have hR : TypedHasType true pg ctrlEnv ctrlEqs 0 .safe Γ2
        (succE (NatLitArith.app2 `Nat.add (.bvar 1) (.bvar 0))) natE :=
      .appDF (ctrl_succ_fast.toTyped ctrlEnv_closed)
        (.appDF (.appDF (ctrl_add_fast.toTyped ctrlEnv_closed) (.bvar (.succ .zeroC))) (.bvar .zeroC))
    have happ := typedDefEq_appN_of_filling (args := [.bvar 1, .bvar 0]) hex rfl hfill
    have hbl := lamTel_appN_beta ctrlEnv_closed hform (by simpa [telescopePrefixCtx, telescopePrefix] using hL)
      (args := [.bvar 1, .bvar 0]) hfill
    have hbr := lamTel_appN_beta ctrlEnv_closed hform (by simpa [telescopePrefixCtx, telescopePrefix] using hR)
      (args := [.bvar 1, .bvar 0]) hfill
    simpa [Γ2, OpClaim.Holds, NatLitArith.app2, succE, succC, natE, Expr.substAll,
      Expr.liftN_zero] using TypedDefEq.trans (.symm hbl) (.trans happ hbr)

private def ctrl_recZero_admitted {pg : ProjGuardPolicy} :
    RecRuleAdmitted true pg ctrlEnv ctrlEqs 0 .safe natRecZeroRule where
  recPreDoms := [natE, natStepTy]
  majorDom := natE
  recRet := natE
  recLvls := [.succ .zero, .imax (.succ .zero) (.imax (.succ .zero) (.succ .zero)), .succ .zero]
  recRetLvl := .succ .zero
  recPreDoms_len := rfl
  rec_decl := ⟨natRecNDInfo, ctrlEnv_lookup_recND, safe_constAllowed rfl rfl,
    by simp [natRecNDInfo, ConstInfo.type, Expr.forallTel, natE, natStepTy, Expr.LevelWF],
    fun _ h => (List.not_mem_nil h).elim, rfl, rfl⟩
  rec_formed :=
    { length_eq := rfl
      binder_formed := fun j hj => by
        rcases j with _ | _ | _ | j
        · exact ctrl_nat_sort.toTyped ctrlEnv_closed
        · exact ctrl_natStepTy_sort.toTyped ctrlEnv_closed
        · exact ctrl_nat_sort.toTyped ctrlEnv_closed
        · simp at hj; omega }
  recRet_formed := ctrl_nat_sort.toTyped ctrlEnv_closed
  ctorDoms := []
  ctorRet := natE
  ctorDoms_len := rfl
  ctor_decl := ⟨natZeroInfo, ctrlEnv_lookup_zero, safe_constAllowed rfl rfl,
    by simp [natZeroInfo, ConstInfo.type, natE, Expr.LevelWF],
    fun _ h => (List.not_mem_nil h).elim, rfl, rfl⟩
  df := natRecZeroEq
  ls_eq := []
  eq_mem := Or.inl rfl
  eq_allowed := fun h => by cases h
  eq_lhs_wf := by simp [natRecZeroEq, Expr.lamTel, natE, natStepTy, zeroE, Expr.LevelWF]
  eq_rhs_wf := by simp [natRecZeroEq, Expr.lamTel, natE, natStepTy, Expr.LevelWF]
  eq_ty_wf := by simp [natRecZeroEq, Expr.forallTel, natE, natStepTy, Expr.LevelWF]
  eq_ls_wf := fun _ h => (List.not_mem_nil h).elim
  eq_ls_len := rfl
  eqDoms := [natE, natStepTy]
  eqLvls := [.succ .zero, .imax (.succ .zero) (.imax (.succ .zero) (.succ .zero))]
  eqLhsBody := .app (.app (.app (.const `Nat.recND []) (.bvar 1)) (.bvar 0)) zeroE
  eqRet := natE
  eqDoms_len := rfl
  eq_formed :=
    { length_eq := rfl
      binder_formed := fun j hj => by
        rcases j with _ | _ | j
        · exact ctrl_nat_sort.toTyped ctrlEnv_closed
        · exact ctrl_natStepTy_sort.toTyped ctrlEnv_closed
        · simp at hj; omega }
  eq_lhs_eq := rfl
  eq_rhs_eq := rfl
  eq_ty_eq := rfl
  eq_lhs_typed :=
    .appDF (.appDF (.appDF (ctrl_recND_fast.toTyped ctrlEnv_closed)
      (.bvar (.succ .zeroC))) (.bvar .zeroC)) (ctrl_zero_fast.toTyped ctrlEnv_closed)
  eq_rhs_fast := .bvar (.succ .zeroC)
  eqDoms_pre := rfl
  ctorParams_le := Nat.zero_le _
  eqDoms_fields_align := fun _ _ _ _ _ _ hj => nomatch hj
  eq_lhs_subst := by
    intro preArgs ctorArgs hpre hctor _
    simp only [natRecZeroRule] at hpre hctor ⊢
    rcases preArgs with _ | ⟨z, _ | ⟨s, _ | _⟩⟩
    · simp at hpre
    · simp at hpre
    · rcases ctorArgs with _ | _
      · simp [Expr.substAll, Expr.appN, zeroE]
      · simp at hctor
    · simp at hpre
  eq_ret_subst := fun _ _ _ _ _ => rfl
  ret_transferable := Or.inl rfl

private def ctrl_recSucc_admitted {pg : ProjGuardPolicy} :
    RecRuleAdmitted true pg ctrlEnv ctrlEqs 0 .safe natRecSuccRule where
  recPreDoms := [natE, natStepTy]
  majorDom := natE
  recRet := natE
  recLvls := [.succ .zero, .imax (.succ .zero) (.imax (.succ .zero) (.succ .zero)), .succ .zero]
  recRetLvl := .succ .zero
  recPreDoms_len := rfl
  rec_decl := ⟨natRecNDInfo, ctrlEnv_lookup_recND, safe_constAllowed rfl rfl,
    by simp [natRecNDInfo, ConstInfo.type, Expr.forallTel, natE, natStepTy, Expr.LevelWF],
    fun _ h => (List.not_mem_nil h).elim, rfl, rfl⟩
  rec_formed :=
    { length_eq := rfl
      binder_formed := fun j hj => by
        rcases j with _ | _ | _ | j
        · exact ctrl_nat_sort.toTyped ctrlEnv_closed
        · exact ctrl_natStepTy_sort.toTyped ctrlEnv_closed
        · exact ctrl_nat_sort.toTyped ctrlEnv_closed
        · simp at hj; omega }
  recRet_formed := ctrl_nat_sort.toTyped ctrlEnv_closed
  ctorDoms := [natE]
  ctorRet := natE
  ctorDoms_len := rfl
  ctor_decl := ⟨natSuccInfo, ctrlEnv_lookup_succ, safe_constAllowed rfl rfl,
    by simp [natSuccInfo, ConstInfo.type, natE, Expr.LevelWF],
    fun _ h => (List.not_mem_nil h).elim, rfl, rfl⟩
  df := natRecSuccEq
  ls_eq := []
  eq_mem := Or.inr (Or.inl rfl)
  eq_allowed := fun h => by cases h
  eq_lhs_wf := by simp [natRecSuccEq, Expr.lamTel, natE, natStepTy, succE, succC, Expr.LevelWF]
  eq_rhs_wf := by simp [natRecSuccEq, natRecSuccRhs, Expr.lamTel, natE, natStepTy, Expr.LevelWF]
  eq_ty_wf := by simp [natRecSuccEq, Expr.forallTel, natE, natStepTy, Expr.LevelWF]
  eq_ls_wf := fun _ h => (List.not_mem_nil h).elim
  eq_ls_len := rfl
  eqDoms := [natE, natStepTy, natE]
  eqLvls := [.succ .zero, .imax (.succ .zero) (.imax (.succ .zero) (.succ .zero)), .succ .zero]
  eqLhsBody := .app (.app (.app (.const `Nat.recND []) (.bvar 2)) (.bvar 1)) (succE (.bvar 0))
  eqRet := natE
  eqDoms_len := rfl
  eq_formed :=
    { length_eq := rfl
      binder_formed := fun j hj => by
        rcases j with _ | _ | _ | j
        · exact ctrl_nat_sort.toTyped ctrlEnv_closed
        · exact ctrl_natStepTy_sort.toTyped ctrlEnv_closed
        · exact ctrl_nat_sort.toTyped ctrlEnv_closed
        · simp at hj; omega }
  eq_lhs_eq := rfl
  eq_rhs_eq := rfl
  eq_ty_eq := rfl
  eq_lhs_typed :=
    .appDF (.appDF (.appDF (ctrl_recND_fast.toTyped ctrlEnv_closed)
      (.bvar (.succ (.succ .zeroC)))) (.bvar (.succ .zeroC)))
      (.appDF (ctrl_succ_fast.toTyped ctrlEnv_closed) (.bvar .zeroC))
  eq_rhs_fast := by
    have hstep : FastTyped true pg ctrlEnv ctrlEqs 0 .safe
        (telescopePrefixCtx [natE, natStepTy, natE] 3) (.bvar 1) natStepTy :=
      .bvar (.succ .zeroC)
    have hrec : FastTyped true pg ctrlEnv ctrlEqs 0 .safe
        (telescopePrefixCtx [natE, natStepTy, natE] 3)
        (.app (.app (.app (.const `Nat.recND []) (.bvar 2)) (.bvar 1)) (.bvar 0)) natE :=
      .app (.app (.app ctrl_recND_fast (.bvar (.succ (.succ .zeroC)))) hstep) (.bvar .zeroC)
    exact .app (.app hstep (.bvar .zeroC)) hrec
  eqDoms_pre := rfl
  ctorParams_le := Nat.zero_le _
  eqDoms_fields_align := by
    intro _ _ _ _ _ j hj
    rcases j with _ | j
    · rfl
    · simp only [natRecSuccRule] at hj; omega
  eq_lhs_subst := by
    intro preArgs ctorArgs hpre hctor _
    simp only [natRecSuccRule] at hpre hctor ⊢
    rcases preArgs with _ | ⟨z, _ | ⟨s, _ | _⟩⟩
    · simp at hpre
    · simp at hpre
    · rcases ctorArgs with _ | ⟨k, _ | _⟩
      · simp at hctor
      · simp [Expr.substAll, Expr.appN, succE, succC]
      · simp at hctor
    · simp at hpre
  eq_ret_subst := fun _ _ _ _ _ => rfl
  ret_transferable := Or.inl rfl

private theorem ctrl_struct_ctor_ret :
    ∀ tn r, Check.structRec? ctrlEnv tn = some r → StructCtorRetOk tn r := by
  intro tn r hr
  have hr_orig := hr
  unfold Check.structRec? at hr
  cases hlk : ctrlEnv.lookup tn with
  | none => rw [hlk] at hr; cases hr
  | some ci =>
    rw [hlk] at hr
    rcases ctrlLookup_cases hlk with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [natInductInfo] at hr
    · simp [natZeroInfo] at hr
    · simp [natSuccInfo] at hr
    · have hpair : Check.structRec? ctrlEnv `Pair = some pairStructRec := rfl
      rw [hpair] at hr_orig; cases Option.some.inj hr_orig
      intro ls args hls _
      cases ls with
      | nil => exact ⟨[], rfl, rfl⟩
      | cons _ _ => cases hls
    · simp [pairMkInfo] at hr
    · have hpp : Check.structRec? ctrlEnv `PropPair = some propPairStructRec := rfl
      rw [hpp] at hr_orig; cases Option.some.inj hr_orig
      intro ls args hls _
      cases ls with
      | nil => exact ⟨[], rfl, rfl⟩
      | cons _ _ => cases hls
    · simp [propPairMkInfo] at hr
    · simp [targetValInfo] at hr
    · simp [omegaLoopInfo] at hr
    · simp [natRecNDInfo] at hr
    · simp [natAddInfo] at hr

private theorem ctrl_delta_admitted {pg : ProjGuardPolicy} :
    ∀ c ci val ls,
      ctrlEnv.lookup c = some ci →
      constAllowed .safe ci →
      ci.deltaValue? = some val →
      ci.type.LevelWF ci.uvars →
      val.LevelWF ci.uvars →
      (∀ l ∈ ls, l.WF 0) →
      ls.length = ci.uvars →
      FastTyped true pg ctrlEnv ctrlEqs 0 .safe [] (val.instL ls) (ci.type.instL ls) := by
  intro c ci val ls hlk _ hdv _ _ _ hlen
  rcases ctrlLookup_cases hlk with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases hdv
  · cases hdv
  · cases hdv
  · cases hdv
  · cases hdv
  · cases hdv
  · cases hdv
  · cases hdv
    cases ls with
    | nil => exact ctrl_natLit_fast 7
    | cons _ _ => cases hlen
  · cases hdv
    cases ls with
    | nil =>
      simpa [omegaLoopInfo, natE, ConstInfo.type, Expr.instL] using
        FastTyped.const (ext := true) (pg := pg) (E := ctrlEnv) (eqs := ctrlEqs) (U := 0)
          (safety := .safe) (Γ := []) ctrlEnv_lookup_omegaLoop (safe_constAllowed rfl rfl)
          (by simp [omegaLoopInfo, ConstInfo.type, natE, Expr.LevelWF])
          (fun _ h => (List.not_mem_nil h).elim) rfl
    | cons _ _ => cases hlen
  · cases hdv
  · cases hdv

/-! ### Control 1 (Positive): Full `FlatExprTable` fast path (`β` + `ζ` + `bvarZeta` + closed `δ` + non-`Prop` `projBeta` skipping divergent `omegaLoop`) + `DirectionalCast` -/

/-- Local context `x : Nat := targetVal` (depth `d = 1`) for Positive Control 1. -/
def ctrlΓ₁ : List LocalDecl := [.ldecl natE (.const `targetVal [])]

def ctrlCfg1 : LeanFastCfg true where
  pg := .strictNeverZero
  E := ctrlEnv
  U := 0
  safety := .safe
  Γ := ctrlΓ₁
  useDelta := true
  arithL := []
  recRules := []

def ctrlTbl1 : FlatExprTable :=
  mkFlatTable #[
    .op (.const natName []) [],              -- 0: Nat
    .op (.sort (.succ .zero)) [],            -- 1: Type 0
    .op (.lit (.natVal 7)) [],               -- 2: 7
    .op (.const `targetVal []) [],           -- 3: targetVal
    .op (.const `omegaLoop []) [],           -- 4: omegaLoop (self-looping!)
    .op (.const `Pair.mk []) [],             -- 5: Pair.mk
    .bvar 0,                                 -- 6: #0
    .op .app [(0, 5), (0, 6)],               -- 7: Pair.mk #0
    .op .app [(0, 7), (0, 4)],               -- 8: Pair.mk #0 omegaLoop
    .op .letE [(0, 0), (0, 6), (1, 8)],      -- 9: let _ : Nat := #0; Pair.mk #0 omegaLoop
    .op .lam [(0, 0), (1, 9)],               -- 10: fun _ : Nat => let ...
    .op .app [(0, 10), (0, 6)],              -- 11: (fun _ : Nat => let ...) #0
    .op (.proj `Pair 0) [(0, 11)],           -- 12: ((fun _ : Nat => let ...) #0).0
    .op .lam [(0, 1), (1, 6)],               -- 13: fun X : Type 0 => X
    .op .app [(0, 13), (0, 0)],              -- 14: (fun X : Type 0 => X) Nat
    .op .forallE [(0, 14), (1, 0)],          -- 15: ((fun X : Type 0 => X) Nat) → Nat
    .op .app [(0, 13), (0, 15)],             -- 16: (fun X : Type 0 => X) (((fun X : Type 0 => X) Nat) → Nat)
    .op (.lit (.natVal 42)) [],              -- 17: 42
    .op (.const `PropPair.mk []) [],         -- 18: PropPair.mk
    .op .app [(0, 18), (0, 17)],             -- 19: PropPair.mk 42
    .op (.proj `PropPair 0) [(0, 19)],       -- 20: (PropPair.mk 42).0 (Prop-sorted!)
    .op (.proj `Pair 0) [(0, 6)],            -- 21: (#0).0 (neutral projection target)
    .op (.lit (.natVal 99)) []               -- 22: 99
  ] (by decide)

private theorem tbl1_den_0 : ctrlTbl1.denote 0 = natE := by
  rw [ctrlTbl1.denote_op (by decide) rfl]; rfl
private theorem tbl1_den_1 : ctrlTbl1.denote 1 = .sort (.succ .zero) := by
  rw [ctrlTbl1.denote_op (by decide) rfl]; rfl
private theorem tbl1_den_2 : ctrlTbl1.denote 2 = .lit (.natVal 7) := by
  rw [ctrlTbl1.denote_op (by decide) rfl]; rfl
private theorem tbl1_den_3 : ctrlTbl1.denote 3 = .const `targetVal [] := by
  rw [ctrlTbl1.denote_op (by decide) rfl]; rfl
private theorem tbl1_den_4 : ctrlTbl1.denote 4 = .const `omegaLoop [] := by
  rw [ctrlTbl1.denote_op (by decide) rfl]; rfl
private theorem tbl1_den_5 : ctrlTbl1.denote 5 = .const `Pair.mk [] := by
  rw [ctrlTbl1.denote_op (by decide) rfl]; rfl
private theorem tbl1_den_6 : ctrlTbl1.denote 6 = .bvar 0 :=
  flatDenote_bvar (by decide) rfl
private theorem tbl1_den_7 : ctrlTbl1.denote 7 = .app (.const `Pair.mk []) (.bvar 0) := by
  rw [ctrlTbl1.denote_op (by decide) rfl]; simp [tbl1_den_5, tbl1_den_6, exprMkNode]
private theorem tbl1_den_8 :
    ctrlTbl1.denote 8 = .app (.app (.const `Pair.mk []) (.bvar 0)) (.const `omegaLoop []) := by
  rw [ctrlTbl1.denote_op (by decide) rfl]; simp [tbl1_den_7, tbl1_den_4, exprMkNode]
private theorem tbl1_den_9 : ctrlTbl1.denote 9 =
    .letE natE (.bvar 0) (.app (.app (.const `Pair.mk []) (.bvar 0)) (.const `omegaLoop [])) := by
  rw [ctrlTbl1.denote_op (by decide) rfl]; simp [tbl1_den_0, tbl1_den_6, tbl1_den_8, exprMkNode]
private theorem tbl1_den_10 : ctrlTbl1.denote 10 =
    .lam natE (.letE natE (.bvar 0)
      (.app (.app (.const `Pair.mk []) (.bvar 0)) (.const `omegaLoop []))) := by
  rw [ctrlTbl1.denote_op (by decide) rfl]; simp [tbl1_den_0, tbl1_den_9, exprMkNode]
private theorem tbl1_den_11 : ctrlTbl1.denote 11 =
    .app (.lam natE (.letE natE (.bvar 0)
      (.app (.app (.const `Pair.mk []) (.bvar 0)) (.const `omegaLoop [])))) (.bvar 0) := by
  rw [ctrlTbl1.denote_op (by decide) rfl]; simp [tbl1_den_10, tbl1_den_6, exprMkNode]
private theorem tbl1_den_12 : ctrlTbl1.denote 12 =
    .proj `Pair 0 (.app (.lam natE (.letE natE (.bvar 0)
      (.app (.app (.const `Pair.mk []) (.bvar 0)) (.const `omegaLoop [])))) (.bvar 0)) := by
  rw [ctrlTbl1.denote_op (by decide) rfl]; simp [tbl1_den_11, exprMkNode]
private theorem tbl1_den_13 : ctrlTbl1.denote 13 = .lam (.sort (.succ .zero)) (.bvar 0) := by
  rw [ctrlTbl1.denote_op (by decide) rfl]; simp [tbl1_den_1, tbl1_den_6, exprMkNode]
private theorem tbl1_den_14 :
    ctrlTbl1.denote 14 = .app (.lam (.sort (.succ .zero)) (.bvar 0)) natE := by
  rw [ctrlTbl1.denote_op (by decide) rfl]; simp [tbl1_den_13, tbl1_den_0, exprMkNode]
private theorem tbl1_den_15 :
    ctrlTbl1.denote 15 = .forallE (.app (.lam (.sort (.succ .zero)) (.bvar 0)) natE) natE := by
  rw [ctrlTbl1.denote_op (by decide) rfl]; simp [tbl1_den_14, tbl1_den_0, exprMkNode]
private theorem tbl1_den_16 : ctrlTbl1.denote 16 =
    .app (.lam (.sort (.succ .zero)) (.bvar 0))
      (.forallE (.app (.lam (.sort (.succ .zero)) (.bvar 0)) natE) natE) := by
  rw [ctrlTbl1.denote_op (by decide) rfl]; simp [tbl1_den_13, tbl1_den_15, exprMkNode]
private theorem tbl1_den_22 : ctrlTbl1.denote 22 = .lit (.natVal 99) := by
  rw [ctrlTbl1.denote_op (by decide) rfl]; rfl

def ctrlStore1 : LeanStore flatTableBacking true where
  cfg := ctrlCfg1
  store := ctrlTbl1
  localValNode := fun i => if i = 0 then some 3 else none
  deltaNode := fun c ls =>
    if ls.isEmpty then
      if nameEqB c `targetVal then some 2
      else if nameEqB c `omegaLoop then some 4
      else none
    else none
  recRhsNode := fun _ => none
  localValNode_sound := by
    intro i
    cases i with
    | zero =>
      simp only [flatTableBacking, ↓reduceIte, Option.map_some, tbl1_den_3,
        ctrlCfg1, ctrlΓ₁, Check.localVal?, Expr.lift, Expr.liftN]
    | succ j => cases j <;> rfl
  deltaNode_sound := by
    intro c ls
    cases ls with
    | cons l ls' =>
      have hnone : Check.deltaJ ctrlEnv 0 .safe c (l :: ls') = none := by
        unfold Check.deltaJ
        cases hlk : ctrlEnv.lookup c with
        | none => rfl
        | some ci =>
          rcases ctrlLookup_cases hlk with
            ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
            ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
            simp [ConstInfo.deltaValue?, ConstInfo.uvars, natInductInfo, natZeroInfo, natSuccInfo,
              pairInductInfo, pairMkInfo, propPairInductInfo, propPairMkInfo, targetValInfo,
              omegaLoopInfo, natRecNDInfo, natAddInfo]
      simp [ctrlCfg1, isDemandConst, isArithHead, recPreArity?, hnone]
    | nil =>
      by_cases h1 : c = `targetVal
      · subst h1
        have hδ : Check.deltaJ ctrlEnv 0 .safe `targetVal [] = some (.lit (.natVal 7), natE) := by
          simp [Check.deltaJ, ctrlEnv_lookup_targetVal, targetValInfo, ConstInfo.deltaValue?,
            ConstInfo.type, ConstInfo.uvars, constAllowed, ConstInfo.isUnsafe, ConstInfo.isPartial,
            Expr.LevelWF, Expr.instL, natE]
        simp [flatTableBacking, ctrlCfg1, isDemandConst, isArithHead, findArithOp, recPreArity?, hδ,
          tbl1_den_2, nameEqB]
      · by_cases h2 : c = `omegaLoop
        · subst h2
          have hδ : Check.deltaJ ctrlEnv 0 .safe `omegaLoop [] = some (.const `omegaLoop [], natE) := by
            simp [Check.deltaJ, ctrlEnv_lookup_omegaLoop, omegaLoopInfo, ConstInfo.deltaValue?,
              ConstInfo.type, ConstInfo.uvars, constAllowed, ConstInfo.isUnsafe, ConstInfo.isPartial,
              Expr.LevelWF, Expr.instL, natE]
          simp [flatTableBacking, ctrlCfg1, isDemandConst, isArithHead, findArithOp, recPreArity?,
            hδ, tbl1_den_4, nameEqB]
        · have hne1 : nameEqB c `targetVal = false :=
            Bool.eq_false_iff.mpr fun h => h1 (nameEqB_iff.mp h)
          have hne2 : nameEqB c `omegaLoop = false :=
            Bool.eq_false_iff.mpr fun h => h2 (nameEqB_iff.mp h)
          have hnone : Check.deltaJ ctrlEnv 0 .safe c [] = none := by
            unfold Check.deltaJ
            cases hlk : ctrlEnv.lookup c with
            | none => rfl
            | some ci =>
              rcases ctrlLookup_cases hlk with
                ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
                ⟨_, rfl⟩ | ⟨heq, rfl⟩ | ⟨heq, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
              · rfl
              · rfl
              · rfl
              · rfl
              · rfl
              · rfl
              · rfl
              · exact absurd heq h1
              · exact absurd heq h2
              · rfl
              · rfl
          simp [ctrlCfg1, isDemandConst, isArithHead, recPreArity?, hne1, hne2, hnone]
  recRhsNode_sound := fun _ _ h => by simp [ctrlCfg1] at h

private theorem ctrlCfg1_admitted : CfgAdmitted true .strictNeverZero ctrlCfg1 ctrlEqs where
  pg_eq := rfl
  closed := ctrlEnv_closed
  ctx_typed := ⟨by
      simpa [ctrlCfg1, targetValInfo, natE, ConstInfo.type, Expr.instL] using
        FastTyped.const (ext := true) (pg := .strictNeverZero) (E := ctrlEnv) (eqs := ctrlEqs)
          (U := 0) (safety := .safe) (Γ := []) ctrlEnv_lookup_targetVal (safe_constAllowed rfl rfl)
          (by simp [targetValInfo, ConstInfo.type, natE, Expr.LevelWF])
          (fun _ h => (List.not_mem_nil h).elim) rfl,
    trivial⟩
  delta_admitted := ctrl_delta_admitted
  struct_ctor_ret := ctrl_struct_ctor_ret
  arith_admitted := fun _ h => (List.not_mem_nil h).elim
  rec_admitted := fun _ h => (List.not_mem_nil h).elim

def fastPathPlace : Place Nat ExprHead := Place.clos 12 [] 1

def fastPathExpr : Expr :=
  .proj `Pair 0
    (.app (.lam natE (.letE natE (.bvar 0)
      (.app (.app (.const `Pair.mk []) (.bvar 0)) (.const `omegaLoop [])))) (.bvar 0))

theorem positive_flat_full_fastpath_denote :
    Places.denoteAt (leanBacking flatTableBacking true) ctrlStore1 1 fastPathPlace =
      fastPathExpr := by
  simp only [fastPathPlace, fastPathExpr, denoteAt_clos_eq_substAll, leanBacking, flatTableBacking,
    ctrlStore1, tbl1_den_12, List.map_nil, Expr.substAll_nil, Nat.sub_self, Expr.liftN_zero]

private theorem positive_flat_full_fastpath_res_denote :
    Places.denoteAt (leanBacking flatTableBacking true) ctrlStore1 1 (Place.clos 2 [] 1) =
      .lit (.natVal 7) := by
  simp only [denoteAt_clos_eq_substAll, leanBacking, flatTableBacking, ctrlStore1, tbl1_den_2,
    List.map_nil, Expr.substAll_nil, Nat.sub_self, Expr.liftN_zero]

/-- **Positive Control 1 (computable execution on `FlatExprTable`):**
reduces `β` + `ζ` + `bvarZeta` (in `.ldecl` context `d = 1`) + closed `δ` +
directly saturated non-`Prop` `projBeta` (leaving divergent `omegaLoop` untouched)
purely on `FlatExprTable` indices (`Place.clos 12 [] 1 ↦ Place.clos 2 [] 1`). -/
theorem positive_flat_full_fastpath_eval :
    runWhnf (leanFlatHeadService true) ctrlStore1 1 32 fastPathPlace =
      some (Place.clos 2 [] 1) := by
  simp [fastPathPlace, runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet,
    leanFlatHeadService, leanHeadService, leanBacking, flatTableBacking,
    leanHeadRoleOf, leanFireHead, leanDemand, leanFireStrict,
    peelExactArgsPlace, openLayer, Place.enterBinders, freshRigids,
    ctrlStore1, ctrlCfg1, ctrlTbl1, mkFlatTable, FlatExprTable.inspect,
    ctrl_structRec_pair, pairStructRec, isArithHead, findArithOp, recPreArity?,
    Check.neverPropB, nameEqB, VLevel.inst, levelNeverZero]

theorem positive_flat_full_fastpath_iff :
    SourceReduces (leanFlatHeadService true) ctrlStore1 1 fastPathExpr (.lit (.natVal 7)) ∧
    leanFastStep ctrlCfg1 (.lit (.natVal 7)) = none := by
  have h := (leanFlatWhnf_iff ctrlStore1 1 (p := fastPathPlace) (y := .lit (.natVal 7))
    ⟨by simp [fastPathPlace, Place.wf_clos], by simp [fastPathPlace, Place.wellShaped_clos]⟩).mp
    ⟨32, Place.clos 2 [] 1, positive_flat_full_fastpath_eval, positive_flat_full_fastpath_res_denote⟩
  rwa [positive_flat_full_fastpath_denote] at h

private theorem fastPathExpr_fastTyped :
    FastTyped true .strictNeverZero ctrlEnv ctrlEqs 0 .safe ctrlΓ₁ fastPathExpr natE := by
  have hr : Check.structRec? ctrlEnv `Pair = some pairStructRec := rfl
  have hpair_sort : FastTyped true .strictNeverZero ctrlEnv ctrlEqs 0 .safe ctrlΓ₁
      (.const `Pair []) (.sort (.succ .zero)) := by
    simpa [pairInductInfo, ConstInfo.type, Expr.instL, VLevel.inst] using
      FastTyped.const (ext := true) (pg := .strictNeverZero) (E := ctrlEnv) (eqs := ctrlEqs)
        (U := 0) (safety := .safe) (Γ := ctrlΓ₁) ctrlEnv_lookup_pair (safe_constAllowed rfl rfl)
        (by simp [pairInductInfo, ConstInfo.type, ConstInfo.uvars, Expr.LevelWF, VLevel.WF])
        (fun _ h => (List.not_mem_nil h).elim) rfl
  have hpairMk : ∀ Γ', FastTyped true .strictNeverZero ctrlEnv ctrlEqs 0 .safe Γ'
      (.const `Pair.mk []) (.forallE natE (.forallE natE (.const `Pair []))) := by
    intro Γ'
    simpa [pairMkInfo, natE, ConstInfo.type, Expr.instL] using
      FastTyped.const (ext := true) (pg := .strictNeverZero) (E := ctrlEnv) (eqs := ctrlEqs)
        (U := 0) (safety := .safe) (Γ := Γ') ctrlEnv_lookup_pairMk (safe_constAllowed rfl rfl)
        (by simp [pairMkInfo, ConstInfo.type, natE, Expr.LevelWF])
        (fun _ h => (List.not_mem_nil h).elim) rfl
  have homega : ∀ Γ', FastTyped true .strictNeverZero ctrlEnv ctrlEqs 0 .safe Γ'
      (.const `omegaLoop []) natE := by
    intro Γ'
    simpa [omegaLoopInfo, natE, ConstInfo.type, Expr.instL] using
      FastTyped.const (ext := true) (pg := .strictNeverZero) (E := ctrlEnv) (eqs := ctrlEqs)
        (U := 0) (safety := .safe) (Γ := Γ') ctrlEnv_lookup_omegaLoop (safe_constAllowed rfl rfl)
        (by simp [omegaLoopInfo, ConstInfo.type, natE, Expr.LevelWF])
        (fun _ h => (List.not_mem_nil h).elim) rfl
  have hbody : FastTyped true .strictNeverZero ctrlEnv ctrlEqs 0 .safe
      (.ldecl natE (.bvar 0) :: .cdecl natE :: ctrlΓ₁)
      (.app (.app (.const `Pair.mk []) (.bvar 0)) (.const `omegaLoop [])) (.const `Pair []) :=
    .app (.app (hpairMk _) (.bvar .zeroL)) (homega _)
  have hlet : FastTyped true .strictNeverZero ctrlEnv ctrlEqs 0 .safe
      (.cdecl natE :: ctrlΓ₁)
      (.letE natE (.bvar 0) (.app (.app (.const `Pair.mk []) (.bvar 0)) (.const `omegaLoop [])))
      (.const `Pair []) :=
    .letE rfl ctrl_nat_sort (.bvar .zeroC) hbody
  have htarget : FastTyped true .strictNeverZero ctrlEnv ctrlEqs 0 .safe ctrlΓ₁
      (.app (.lam natE (.letE natE (.bvar 0)
        (.app (.app (.const `Pair.mk []) (.bvar 0)) (.const `omegaLoop [])))) (.bvar 0))
      (.const `Pair []) :=
    .app (.lam ctrl_nat_sort hlet) (.bvar .zeroL)
  have hform : FormedTelescope true .strictNeverZero ctrlEnv ctrlEqs 0 .safe []
      (pairStructRec.ΔC.map (·.instL [])) [.succ .zero, .succ .zero] :=
    { length_eq := rfl
      binder_formed := fun j hj => by
        rcases j with _ | _ | j
        · exact ctrl_nat_sort.toTyped ctrlEnv_closed
        · exact ctrl_nat_sort.toTyped ctrlEnv_closed
        · simp [pairStructRec] at hj; omega }
  have htr : FieldTypeTransferable ctrlEnv pairStructRec 0 := by
    intro j hj _
    exact Or.inl fun k hk => by omega
  exact FastTyped.proj (r := pairStructRec) (ls := []) (params := []) (indices := [])
    (lvls := [.succ .zero, .succ .zero])
    rfl hr (by decide) rfl rfl rfl rfl (fun _ h => (List.not_mem_nil h).elim)
    (by simp [pairStructRec, Check.StructRec.ctorTy, Expr.forallTel, natE, Expr.LevelWF])
    (Check.neverPropB_sound (pg := .strictNeverZero) (l := .succ .zero) rfl)
    hform htr (hpair_sort.toTyped ctrlEnv_closed) htarget .empty

/-- **Positive Control 1 (typed soundness into `TypedDefEq`):**
discharges the full `FlatExprTable` fast-path reduction into `TypedDefEq`. -/
theorem positive_flat_full_fastpath_typed :
    TypedDefEq true .strictNeverZero ctrlEnv ctrlEqs 0 .safe ctrlΓ₁
      fastPathExpr (.lit (.natVal 7)) natE := by
  have h := (leanFlatWhnf_typed_sound ctrlStore1 ctrlCfg1_admitted
    (p := fastPathPlace) (w := Place.clos 2 [] 1) (A := natE)
    ⟨by simp [fastPathPlace, Place.wf_clos], by simp [fastPathPlace, Place.wellShaped_clos]⟩
    (by rw [positive_flat_full_fastpath_denote]; exact fastPathExpr_fastTyped)
    positive_flat_full_fastpath_eval).2.1
  rwa [positive_flat_full_fastpath_denote, positive_flat_full_fastpath_res_denote] at h

/-- **Positive Control 1 (`DirectionalCast` integration on `FlatExprTable`):**
reduces a β-redex Π-type `((fun X : Type => X) (((fun X : Type => X) Nat) → Nat))`
via `runWhnf`, opens the exposed `∀`-layer via `openLayer`, casts `fastPathExpr`
across `whnfEqPlaceCheck` (`Nat ≡ (fun X : Type => X) Nat`), and types
`Nat.succ fastPathExpr : Nat` with zero `Expr` materialization. -/
theorem positive_flat_consume_cast_openLayer :
    TypedHasType true .strictNeverZero ctrlEnv ctrlEqs 0 .safe ctrlΓ₁
      (.app succC fastPathExpr) natE := by
  let piPlace : Place Nat ExprHead := Place.clos 16 [] 1
  let piWhnf : Place Nat ExprHead := Place.clos 15 [] 1
  let domPlace : Place Nat ExprHead := Place.clos 14 [] 1
  let codPlace : Place Nat ExprHead := Place.clos 0 [.rigid 1] 1
  let infPlace : Place Nat ExprHead := Place.clos 0 [] 1
  let xPlace : Place Nat ExprHead := fastPathPlace
  have hrunPi : runWhnf (leanFlatHeadService true) ctrlStore1 1 16 piPlace = some piWhnf := by
    simp [piPlace, piWhnf, runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet,
      leanFlatHeadService, leanHeadService, leanBacking, flatTableBacking,
      leanHeadRoleOf, leanFireHead, leanDemand, openLayer, Place.enterBinders, freshRigids,
      ctrlStore1, ctrlCfg1, ctrlTbl1, mkFlatTable, FlatExprTable.inspect]
  have hopen : openLayer (leanBacking flatTableBacking true) ctrlStore1 1 piWhnf =
      .op .forallE [(0, domPlace), (1, codPlace)] := by
    simp [piWhnf, domPlace, codPlace, openLayer, Place.enterBinders, freshRigids,
      leanBacking, flatTableBacking, ctrlStore1, ctrlTbl1, mkFlatTable, FlatExprTable.inspect]
  have hchk : whnfEqPlaceCheck flatTableBacking true ctrlStore1 1 16 infPlace domPlace = true := by
    unfold whnfEqPlaceCheck
    have hr1 : runWhnf (leanFlatHeadService true) ctrlStore1 1 16 infPlace = some infPlace := by
      simp [infPlace, runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet,
        leanFlatHeadService, leanHeadService, leanBacking, flatTableBacking,
        leanHeadRoleOf, leanFireHead, leanDemand, openLayer,
        ctrlStore1, ctrlCfg1, ctrlTbl1, mkFlatTable, FlatExprTable.inspect,
        isArithHead, findArithOp, recPreArity?, natName, nameEqB]
    have hr2 : runWhnf (leanFlatHeadService true) ctrlStore1 1 16 domPlace = some infPlace := by
      simp [domPlace, infPlace, runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet,
        leanFlatHeadService, leanHeadService, leanBacking, flatTableBacking,
        leanHeadRoleOf, leanFireHead, leanDemand, openLayer, Place.enterBinders,
        ctrlStore1, ctrlCfg1, ctrlTbl1, mkFlatTable, FlatExprTable.inspect,
        isArithHead, findArithOp, recPreArity?, natName, nameEqB]
    rw [hr1, hr2]
    exact (eqPlaceAt_iff (leanBacking flatTableBacking true) ctrlStore1
      (by simp [infPlace, Place.wf_clos]) (by simp [infPlace, Place.wellShaped_clos])
      (by simp [infPlace, Place.wf_clos]) (by simp [infPlace, Place.wellShaped_clos])).mpr rfl
  have hsort_rig : ∀ u, isRigidAtomicType ctrlEnv (.sort u) := by
    intro u
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ h; cases h
    · intro _ h; simp [Check.spine] at h
    · intro _ _ h; simp [Check.spine] at h
  have hsort_conv : StructConvStep true .strictNeverZero ctrlEnv ctrlEqs 0 .safe ctrlΓ₁
      (.sort (.imax (.succ .zero) (.succ .zero))) (.sort (.succ .zero))
      (.succ (.imax (.succ .zero) (.succ .zero))) :=
    .atomic (hsort_rig _) (hsort_rig _)
      (.sortDF (l := .imax (.succ .zero) (.succ .zero)) (l' := .succ .zero)
        (by simp [VLevel.WF]) (by simp [VLevel.WF]) (by decide))
  have htId : FastTyped true .strictNeverZero ctrlEnv ctrlEqs 0 .safe ctrlΓ₁
      (.lam (.sort (.succ .zero)) (.bvar 0))
      (.forallE (.sort (.succ .zero)) (.sort (.succ .zero))) :=
    .lam (.sort (by simp [VLevel.WF])) (.bvar .zeroC)
  have htDom : FastTyped true .strictNeverZero ctrlEnv ctrlEqs 0 .safe ctrlΓ₁
      (.app (.lam (.sort (.succ .zero)) (.bvar 0)) natE) (.sort (.succ .zero)) :=
    .app htId ctrl_nat_sort
  have htPiW : FastTyped true .strictNeverZero ctrlEnv ctrlEqs 0 .safe ctrlΓ₁
      (.forallE (.app (.lam (.sort (.succ .zero)) (.bvar 0)) natE) natE) (.sort (.succ .zero)) :=
    .conv (.forallE htDom ctrl_nat_sort) hsort_conv
  have hpiDen : Places.denoteAt (leanBacking flatTableBacking true) ctrlStore1 1 piPlace =
      .app (.lam (.sort (.succ .zero)) (.bvar 0))
        (.forallE (.app (.lam (.sort (.succ .zero)) (.bvar 0)) natE) natE) := by
    simp only [piPlace, denoteAt_clos_eq_substAll, leanBacking, flatTableBacking, ctrlStore1,
      tbl1_den_16, List.map_nil, Expr.substAll_nil, Nat.sub_self, Expr.liftN_zero]
  have hpiWDen : Places.denoteAt (leanBacking flatTableBacking true) ctrlStore1 1 piWhnf =
      .forallE (.app (.lam (.sort (.succ .zero)) (.bvar 0)) natE) natE := by
    simp only [piWhnf, denoteAt_clos_eq_substAll, leanBacking, flatTableBacking, ctrlStore1,
      tbl1_den_15, List.map_nil, Expr.substAll_nil, Nat.sub_self, Expr.liftN_zero]
  have hinfDen : Places.denoteAt (leanBacking flatTableBacking true) ctrlStore1 1 infPlace = natE := by
    simp only [infPlace, denoteAt_clos_eq_substAll, leanBacking, flatTableBacking, ctrlStore1,
      tbl1_den_0, List.map_nil, Expr.substAll_nil, Nat.sub_self, Expr.liftN_zero]
  have hcodDen : Places.denoteAt (leanBacking flatTableBacking true) ctrlStore1 1
      (substBinder0 xPlace codPlace) = natE := by
    simp only [codPlace, substBinder0, denoteAt_clos_eq_substAll, leanBacking, flatTableBacking,
      ctrlStore1, tbl1_den_0, List.map_cons, List.map_nil, natE, Expr.substAll]
  have htPi : FastTyped true .strictNeverZero ctrlEnv ctrlEqs 0 .safe ctrlΓ₁
      (Places.denoteAt (leanBacking flatTableBacking true) ctrlStore1 1 piPlace)
      (.sort (.succ .zero)) := by
    rw [hpiDen]; exact .app htId htPiW
  have hparent : TypedHasType true .strictNeverZero ctrlEnv ctrlEqs 0 .safe ctrlΓ₁
      succC (Places.denoteAt (leanBacking flatTableBacking true) ctrlStore1 1 piPlace) := by
    have hpi_l : Check.Lift true .strictNeverZero ctrlEnv ctrlEqs 0 .safe ctrlΓ₁
        (Places.denoteAt (leanBacking flatTableBacking true) ctrlStore1 1 piWhnf)
        (Places.denoteAt (leanBacking flatTableBacking true) ctrlStore1 1 piPlace) :=
      (leanWhnfPlace_checkLift_sound flatTableBacking ctrlStore1 ctrlCfg1_admitted
        ⟨by simp [piPlace, Place.wf_clos], by simp [piPlace, Place.wellShaped_clos]⟩
        htPi hrunPi).2
    have hdom_eq : TypedDefEq true .strictNeverZero ctrlEnv ctrlEqs 0 .safe ctrlΓ₁
        natE (.app (.lam (.sort (.succ .zero)) (.bvar 0)) natE) (.sort (.succ .zero)) :=
      .symm (.beta (.bvar .zeroC) (ctrl_nat_sort.toTyped ctrlEnv_closed))
    have hfor_eq : TypedDefEq true .strictNeverZero ctrlEnv ctrlEqs 0 .safe ctrlΓ₁
        (.forallE natE natE)
        (.forallE (.app (.lam (.sort (.succ .zero)) (.bvar 0)) natE) natE)
        (.sort (.imax (.succ .zero) (.succ .zero))) :=
      .forallEDF hdom_eq (ctrl_nat_sort.toTyped ctrlEnv_closed)
    rw [hpiWDen] at hpi_l
    exact hpi_l _ _ (.defeqDF hfor_eq (ctrl_succ_fast.toTyped ctrlEnv_closed))
  have hres := leanWhnfPlace_consume_cast_openLayer flatTableBacking ctrlStore1 ctrlCfg1_admitted
    (piPlace := piPlace) (piWhnf := piWhnf) (domPlace := domPlace) (codPlace := codPlace)
    (inferredType := infPlace) (xPlace := xPlace)
    ⟨by simp [piPlace, Place.wf_clos], by simp [piPlace, Place.wellShaped_clos]⟩
    htPi hrunPi hopen
    ⟨by simp [infPlace, Place.wf_clos], by simp [infPlace, Place.wellShaped_clos]⟩
    (by rw [hinfDen]; exact ctrl_nat_sort) positive_flat_full_fastpath_denote hparent
    (by rw [hinfDen]; exact fastPathExpr_fastTyped.toTyped ctrlEnv_closed) hchk
  rwa [hcodDen] at hres

/-! ### Control 2 (Positive): Directly saturated curried `ι` (`Nat.recND`) + 2-arg `NatOp` (`Nat.add`) on `FlatExprTable` -/

def ctrlCfg2 : LeanFastCfg true where
  pg := .strictNeverZero
  E := ctrlEnv
  U := 0
  safety := .safe
  Γ := []
  useDelta := false
  arithL := [.add]
  recRules := [natRecZeroRule, natRecSuccRule]

def ctrlTbl2 : FlatExprTable :=
  mkFlatTable #[
    .op (.const natName []) [],              -- 0: Nat
    .bvar 0,                                 -- 1: #0
    .bvar 1,                                 -- 2: #1 (natRecZeroRule.rhsBody)
    .bvar 2,                                 -- 3: #2
    .op (.const `Nat.recND []) [],           -- 4: Nat.recND
    .op .app [(0, 4), (0, 3)],               -- 5: Nat.recND #2
    .op .app [(0, 5), (0, 2)],               -- 6: Nat.recND #2 #1
    .op .app [(0, 6), (0, 1)],               -- 7: Nat.recND #2 #1 #0
    .op .app [(0, 2), (0, 1)],               -- 8: #1 #0
    .op .app [(0, 8), (0, 7)],               -- 9: (#1 #0) (Nat.recND #2 #1 #0) (natRecSuccRule.rhsBody)
    .op (.const `Nat.add []) [],             -- 10: Nat.add
    .op (.lit (.natVal 3)) [],               -- 11: 3
    .op .app [(0, 10), (0, 1)],              -- 12: Nat.add #0
    .op .app [(0, 12), (0, 11)],             -- 13: Nat.add #0 3
    .op .lam [(0, 0), (1, 13)],              -- 14: fun acc : Nat => Nat.add acc 3
    .op .lam [(0, 0), (1, 14)],              -- 15: stepFn := fun _ acc : Nat => Nat.add acc 3
    .op (.lit (.natVal 10)) [],              -- 16: 10
    .op (.const natZeroName []) [],          -- 17: Nat.zero
    .op (.const natSuccName []) [],          -- 18: Nat.succ
    .op .app [(0, 18), (0, 17)],             -- 19: Nat.succ Nat.zero
    .op .app [(0, 4), (0, 16)],              -- 20: Nat.recND 10
    .op .app [(0, 20), (0, 15)],             -- 21: Nat.recND 10 stepFn
    .op .app [(0, 21), (0, 19)],             -- 22: Nat.recND 10 stepFn (Nat.succ Nat.zero)
    .op .app [(0, 21), (0, 1)],              -- 23: Nat.recND 10 stepFn #0 (stuck neutral major)
    .op (.lit (.natVal 2)) [],               -- 24: 2
    .op .app [(0, 10), (0, 24)]              -- 25: Nat.add 2 (unsaturated 1-arg NatOp)
  ] (by decide)

private theorem tbl2_den_0 : ctrlTbl2.denote 0 = natE := by
  rw [ctrlTbl2.denote_op (by decide) rfl]; rfl
private theorem tbl2_den_1 : ctrlTbl2.denote 1 = .bvar 0 :=
  flatDenote_bvar (by decide) rfl
private theorem tbl2_den_2 : ctrlTbl2.denote 2 = .bvar 1 :=
  flatDenote_bvar (by decide) rfl
private theorem tbl2_den_3 : ctrlTbl2.denote 3 = .bvar 2 :=
  flatDenote_bvar (by decide) rfl
private theorem tbl2_den_4 : ctrlTbl2.denote 4 = .const `Nat.recND [] := by
  rw [ctrlTbl2.denote_op (by decide) rfl]; rfl
private theorem tbl2_den_5 : ctrlTbl2.denote 5 = .app (.const `Nat.recND []) (.bvar 2) := by
  rw [ctrlTbl2.denote_op (by decide) rfl]; simp [tbl2_den_4, tbl2_den_3, exprMkNode]
private theorem tbl2_den_6 :
    ctrlTbl2.denote 6 = .app (.app (.const `Nat.recND []) (.bvar 2)) (.bvar 1) := by
  rw [ctrlTbl2.denote_op (by decide) rfl]; simp [tbl2_den_5, tbl2_den_2, exprMkNode]
private theorem tbl2_den_7 :
    ctrlTbl2.denote 7 = .app (.app (.app (.const `Nat.recND []) (.bvar 2)) (.bvar 1)) (.bvar 0) := by
  rw [ctrlTbl2.denote_op (by decide) rfl]; simp [tbl2_den_6, tbl2_den_1, exprMkNode]
private theorem tbl2_den_8 : ctrlTbl2.denote 8 = .app (.bvar 1) (.bvar 0) := by
  rw [ctrlTbl2.denote_op (by decide) rfl]; simp [tbl2_den_2, tbl2_den_1, exprMkNode]
private theorem tbl2_den_9 : ctrlTbl2.denote 9 = natRecSuccRhs := by
  rw [ctrlTbl2.denote_op (by decide) rfl]; simp [tbl2_den_8, tbl2_den_7, exprMkNode, natRecSuccRhs]
private theorem tbl2_den_10 : ctrlTbl2.denote 10 = .const `Nat.add [] := by
  rw [ctrlTbl2.denote_op (by decide) rfl]; rfl
private theorem tbl2_den_11 : ctrlTbl2.denote 11 = .lit (.natVal 3) := by
  rw [ctrlTbl2.denote_op (by decide) rfl]; rfl
private theorem tbl2_den_12 : ctrlTbl2.denote 12 = .app (.const `Nat.add []) (.bvar 0) := by
  rw [ctrlTbl2.denote_op (by decide) rfl]; simp [tbl2_den_10, tbl2_den_1, exprMkNode]
private theorem tbl2_den_13 :
    ctrlTbl2.denote 13 = NatLitArith.app2 `Nat.add (.bvar 0) (.lit (.natVal 3)) := by
  rw [ctrlTbl2.denote_op (by decide) rfl]
  simp [tbl2_den_12, tbl2_den_11, exprMkNode, NatLitArith.app2]
private theorem tbl2_den_14 :
    ctrlTbl2.denote 14 = .lam natE (NatLitArith.app2 `Nat.add (.bvar 0) (.lit (.natVal 3))) := by
  rw [ctrlTbl2.denote_op (by decide) rfl]; simp [tbl2_den_0, tbl2_den_13, exprMkNode]
private theorem tbl2_den_15 : ctrlTbl2.denote 15 =
    .lam natE (.lam natE (NatLitArith.app2 `Nat.add (.bvar 0) (.lit (.natVal 3)))) := by
  rw [ctrlTbl2.denote_op (by decide) rfl]; simp [tbl2_den_0, tbl2_den_14, exprMkNode]
private theorem tbl2_den_16 : ctrlTbl2.denote 16 = .lit (.natVal 10) := by
  rw [ctrlTbl2.denote_op (by decide) rfl]; rfl
private theorem tbl2_den_17 : ctrlTbl2.denote 17 = zeroE := by
  rw [ctrlTbl2.denote_op (by decide) rfl]; rfl
private theorem tbl2_den_18 : ctrlTbl2.denote 18 = succC := by
  rw [ctrlTbl2.denote_op (by decide) rfl]; rfl
private theorem tbl2_den_19 : ctrlTbl2.denote 19 = succE zeroE := by
  rw [ctrlTbl2.denote_op (by decide) rfl]; simp [tbl2_den_18, tbl2_den_17, exprMkNode, succE]
private theorem tbl2_den_20 :
    ctrlTbl2.denote 20 = .app (.const `Nat.recND []) (.lit (.natVal 10)) := by
  rw [ctrlTbl2.denote_op (by decide) rfl]; simp [tbl2_den_4, tbl2_den_16, exprMkNode]
private theorem tbl2_den_21 : ctrlTbl2.denote 21 =
    .app (.app (.const `Nat.recND []) (.lit (.natVal 10)))
      (.lam natE (.lam natE (NatLitArith.app2 `Nat.add (.bvar 0) (.lit (.natVal 3))))) := by
  rw [ctrlTbl2.denote_op (by decide) rfl]; simp [tbl2_den_20, tbl2_den_15, exprMkNode]
private theorem tbl2_den_22 : ctrlTbl2.denote 22 =
    .app (.app (.app (.const `Nat.recND []) (.lit (.natVal 10)))
      (.lam natE (.lam natE (NatLitArith.app2 `Nat.add (.bvar 0) (.lit (.natVal 3))))))
      (succE zeroE) := by
  rw [ctrlTbl2.denote_op (by decide) rfl]; simp [tbl2_den_21, tbl2_den_19, exprMkNode]

def ctrlStore2 : LeanStore flatTableBacking true where
  cfg := ctrlCfg2
  store := ctrlTbl2
  localValNode := fun _ => none
  deltaNode := fun _ _ => none
  recRhsNode := fun idx =>
    match idx with
    | 0 => some 2
    | 1 => some 9
    | _ => none
  localValNode_sound := fun i => by cases i <;> rfl
  deltaNode_sound := fun _ _ => rfl
  recRhsNode_sound := by
    intro idx r h
    rcases idx with _ | _ | idx
    · cases h
      exact ⟨2, rfl, tbl2_den_2, by simp [natRecZeroRule, Expr.ClosedN]⟩
    · cases h
      exact ⟨9, rfl, tbl2_den_9, by simp [natRecSuccRule, natRecSuccRhs, Expr.ClosedN]⟩
    · simp [ctrlCfg2] at h

private theorem ctrlCfg2_admitted : CfgAdmitted true .strictNeverZero ctrlCfg2 ctrlEqs where
  pg_eq := rfl
  closed := ctrlEnv_closed
  ctx_typed := trivial
  delta_admitted := ctrl_delta_admitted
  struct_ctor_ret := ctrl_struct_ctor_ret
  arith_admitted := fun op h => by
    simp only [ctrlCfg2, List.mem_singleton] at h
    subst h
    exact ctrl_add_admitted
  rec_admitted := fun r h => by
    simp only [ctrlCfg2, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨ctrl_recZero_admitted⟩
    · exact ⟨ctrl_recSucc_admitted⟩

def iotaArithPlace : Place Nat ExprHead := Place.clos 22 [] 0

def iotaStepFn : Expr :=
  .lam natE (.lam natE (NatLitArith.app2 `Nat.add (.bvar 0) (.lit (.natVal 3))))

def iotaArithExpr : Expr :=
  .app (.app (.app (.const `Nat.recND []) (.lit (.natVal 10))) iotaStepFn) (succE zeroE)

theorem positive_flat_iota_and_natop_denote :
    Places.denoteAt (leanBacking flatTableBacking true) ctrlStore2 0 iotaArithPlace =
      iotaArithExpr := by
  simp only [iotaArithPlace, iotaArithExpr, iotaStepFn, denoteAt_clos_eq_substAll, leanBacking,
    flatTableBacking, ctrlStore2, tbl2_den_22, List.map_nil, Expr.substAll_nil,
    Nat.sub_self, Expr.liftN_zero]

private theorem positive_flat_iota_and_natop_res_denote :
    Places.denoteAt (leanBacking flatTableBacking true) ctrlStore2 0
      (Place.app (.lit (.natVal 13)) []) = .lit (.natVal 13) := by
  simp [denoteAt_app, exprSyntax_mkNode, exprMkNode]

/-- **Positive Control 2 (computable execution on `FlatExprTable`):**
fires curried `Nat.recND` on `Nat.succ Nat.zero` (`ctorFields = 1`), β-reduces
the step function, fires curried `Nat.recND` on `Nat.zero` (`ctorFields = 0`)
inside the strict left argument of `Nat.add`, and fires 2-arg `NatOp.add` to `13`. -/
theorem positive_flat_iota_and_natop_eval :
    runWhnf (leanFlatHeadService true) ctrlStore2 0 40 iotaArithPlace =
      some (Place.app (.lit (.natVal 13)) []) := by
  simp [iotaArithPlace, runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet,
    leanFlatHeadService, leanHeadService, leanBacking, flatTableBacking,
    leanHeadRoleOf, leanFireHead, leanDemand, leanFireStrict,
    peelExactArgsPlace, findRecRulePlace, findRecRulePlace.go,
    placeListEqAt, openLayer, Place.enterBinders, popArgFrames,
    natOpEvalHead, ctrlStore2, ctrlCfg2, ctrlTbl2, mkFlatTable, FlatExprTable.inspect,
    natRecZeroRule, natRecSuccRule, isArithHead, findArithOp, recPreArity?,
    NatOp.name, nameEqB, natZeroName, natSuccName]

theorem positive_flat_iota_and_natop_iff :
    SourceReduces (leanFlatHeadService true) ctrlStore2 0 iotaArithExpr (.lit (.natVal 13)) ∧
    leanFastStep ctrlCfg2 (.lit (.natVal 13)) = none := by
  have h := (leanFlatWhnf_iff ctrlStore2 0 (p := iotaArithPlace) (y := .lit (.natVal 13))
    ⟨by simp [iotaArithPlace, Place.wf_clos], by simp [iotaArithPlace, Place.wellShaped_clos]⟩).mp
    ⟨40, Place.app (.lit (.natVal 13)) [], positive_flat_iota_and_natop_eval,
      positive_flat_iota_and_natop_res_denote⟩
  rwa [positive_flat_iota_and_natop_denote] at h

/-- **Positive Control 2 (typed soundness into `TypedDefEq`):**
discharges the combined `ι` (`Nat.recND`) + `β` + `NatOp` (`Nat.add`) reduction
into `TypedDefEq` from genuine `Spec.Equation`s and `NatOp.family`. -/
theorem positive_flat_iota_and_natop_typed :
    TypedDefEq true .strictNeverZero ctrlEnv ctrlEqs 0 .safe []
      iotaArithExpr (.lit (.natVal 13)) natE := by
  have hstep : FastTyped true .strictNeverZero ctrlEnv ctrlEqs 0 .safe [] iotaStepFn natStepTy :=
    .lam ctrl_nat_sort (.lam ctrl_nat_sort
      (.app (.app ctrl_add_fast (.bvar .zeroC)) (ctrl_natLit_fast 3)))
  have ht : FastTyped true .strictNeverZero ctrlEnv ctrlEqs 0 .safe [] iotaArithExpr natE :=
    .app (.app (.app ctrl_recND_fast (ctrl_natLit_fast 10)) hstep)
      (.app ctrl_succ_fast ctrl_zero_fast)
  have h := (leanFlatWhnf_typed_sound ctrlStore2 ctrlCfg2_admitted
    (p := iotaArithPlace) (w := Place.app (.lit (.natVal 13)) []) (A := natE)
    ⟨by simp [iotaArithPlace, Place.wf_clos], by simp [iotaArithPlace, Place.wellShaped_clos]⟩
    (by rwa [positive_flat_iota_and_natop_denote]) positive_flat_iota_and_natop_eval).2.1
  rwa [positive_flat_iota_and_natop_denote, positive_flat_iota_and_natop_res_denote] at h

/-! ### Control 3 (Positive): Conservative environment + arena revision preservation -/

def ctrlCfg1Rev : LeanFastCfg true := { ctrlCfg1 with E := ctrlEnvRev }

def ctrlTbl1Rev : FlatExprTable :=
  mkFlatTable (ctrlTbl1.entries.push (.op (.const `freshDef []) [])) (by decide)

private theorem ctrlTbl1_extends : FlatTableExtends ctrlTbl1 ctrlTbl1Rev :=
  flatExtendsB_sound (by decide)

private theorem ctrlEnv_le_rev : ctrlEnv.LE ctrlEnvRev where
  lookup := by
    intro c ci h
    change (if nameEqB c `freshDef then some freshDefInfo else ctrlLookup c) = some ci
    by_cases hf : nameEqB c `freshDef = true
    · have hnm : c = `freshDef := nameEqB_iff.mp hf
      subst hnm; rw [ctrlEnv_lookup_freshDef] at h; cases h
    · rw [ite_eq_right hf]; exact h
  quotInit := id

theorem positive_revision_cfg_preserves : RevisionPreserves ctrlCfg1 ctrlCfg1Rev :=
  RevisionPreserves.of_envLE rfl rfl rfl rfl rfl rfl rfl ctrlEnv_le_rev
    (fun tn tn' indU indTy nP nI nN allNms ctorNm isRec isRefl uInd h => by
      rcases ctrlLookup_cases h with
        ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ |
        ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
      · cases heq
      · cases heq
      · cases heq
      · cases heq; rfl
      · cases heq
      · cases heq; rfl
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq)

def ctrlStore1Rev : LeanStore flatTableBacking true where
  cfg := ctrlCfg1Rev
  store := ctrlTbl1Rev
  localValNode := ctrlStore1.localValNode
  deltaNode := fun c ls =>
    if ls.isEmpty && nameEqB c `freshDef then some 22
    else ctrlStore1.deltaNode c ls
  recRhsNode := fun _ => none
  localValNode_sound := by
    intro i
    cases i with
    | zero =>
      simp only [flatTableBacking, ctrlStore1, ↓reduceIte, Option.map_some,
        ctrlTbl1_extends.denote_eq (by decide : 3 < ctrlTbl1.entries.size), tbl1_den_3,
        ctrlCfg1Rev, ctrlCfg1, ctrlΓ₁, Check.localVal?, Expr.lift, Expr.liftN]
    | succ j => cases j <;> rfl
  deltaNode_sound := by
    intro c ls
    by_cases hf : c = `freshDef ∧ ls = []
    · obtain ⟨rfl, rfl⟩ := hf
      have hδ : Check.deltaJ ctrlEnvRev 0 .safe `freshDef [] = some (.lit (.natVal 99), natE) := by
        have hlk : ctrlEnvRev.lookup `freshDef = some freshDefInfo := rfl
        simp [Check.deltaJ, hlk, freshDefInfo, ConstInfo.deltaValue?, ConstInfo.type,
          ConstInfo.uvars, constAllowed, ConstInfo.isUnsafe, ConstInfo.isPartial,
          Expr.LevelWF, Expr.instL, natE]
      simp [flatTableBacking, ctrlCfg1Rev, ctrlCfg1, isDemandConst, isArithHead, findArithOp,
        recPreArity?, hδ, ctrlTbl1_extends.denote_eq (by decide : 22 < ctrlTbl1.entries.size),
        tbl1_den_22, nameEqB]
    · have hcond : (ls.isEmpty && nameEqB c `freshDef) = false := by
        cases ls with
        | cons _ _ => rfl
        | nil =>
          simp only [List.isEmpty_nil, Bool.true_and]
          exact Bool.eq_false_iff.mpr fun h => hf ⟨nameEqB_iff.mp h, rfl⟩
      simp only [flatTableBacking, hcond, Bool.false_eq_true, ↓reduceIte]
      have hden_eq : (ctrlStore1.deltaNode c ls).map ctrlTbl1Rev.denote =
          (ctrlStore1.deltaNode c ls).map ctrlTbl1.denote := by
        cases hd : ctrlStore1.deltaNode c ls with
        | none => rfl
        | some nd =>
          have hlt : nd < ctrlTbl1.entries.size := by
            unfold ctrlStore1 at hd
            dsimp only at hd
            split at hd
            · split at hd
              · cases hd; decide
              · split at hd
                · cases hd; decide
                · cases hd
            · cases hd
          simp [ctrlTbl1_extends.denote_eq hlt]
      rw [hden_eq]
      have hs1 := ctrlStore1.deltaNode_sound c ls
      change (ctrlStore1.deltaNode c ls).map ctrlTbl1.denote = _ at hs1
      rw [hs1]
      have hne_delta : Check.deltaJ ctrlEnvRev 0 .safe c ls = Check.deltaJ ctrlEnv 0 .safe c ls := by
        unfold Check.deltaJ
        by_cases hcn : c = `freshDef
        · subst hcn
          rw [ctrlEnv_lookup_freshDef]
          have hls_ne : ls ≠ [] := fun h => hf ⟨rfl, h⟩
          cases ls with
          | nil => exact absurd rfl hls_ne
          | cons _ _ =>
            have hlk : ctrlEnvRev.lookup `freshDef = some freshDefInfo := rfl
            rw [hlk]; simp [freshDefInfo, ConstInfo.deltaValue?, ConstInfo.uvars]
        · have hneB : nameEqB c `freshDef = false :=
            Bool.eq_false_iff.mpr fun h => hcn (nameEqB_iff.mp h)
          have hlk_eq : ctrlEnvRev.lookup c = ctrlEnv.lookup c := by
            change (if nameEqB c `freshDef then some freshDefInfo else ctrlLookup c) = ctrlLookup c
            simp [hneB]
          rw [hlk_eq]
      simp [ctrlStore1, ctrlCfg1Rev, ctrlCfg1, isDemandConst, isArithHead, recPreArity?, hne_delta]
  recRhsNode_sound := fun _ _ h => by simp [ctrlCfg1Rev, ctrlCfg1] at h

theorem positive_revision_store_preserves :
    StoreRevisionPreserves flatTableBacking (· < ctrlTbl1.entries.size) ctrlStore1 ctrlStore1Rev where
  cfg_rev := positive_revision_cfg_preserves
  inspect_eq := fun _ hlt => ctrlTbl1_extends.inspect_eq hlt
  domain_closed := by
    intro nd hlt
    have hdec : (List.range ctrlTbl1.entries.size).all (fun i =>
        match ctrlTbl1.inspect i with
        | .bvar _ => true
        | .op h fs =>
          (match h with
           | .const c _ => (ctrlEnv.lookup c).isSome
           | .proj tn _ => (ctrlEnv.lookup tn).isSome
           | _ => true) &&
          fs.all (fun kc => decide (kc.2 < ctrlTbl1.entries.size))) = true := by decide
    rw [List.all_eq_true] at hdec
    have hnd := hdec nd (List.mem_range.mpr hlt)
    change NodeFormInDomain ctrlEnv (· < ctrlTbl1.entries.size) (ctrlTbl1.inspect nd)
    cases hi : ctrlTbl1.inspect nd with
    | bvar _ => trivial
    | op h fs =>
      rw [hi] at hnd
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hnd
      refine ⟨?_, hnd.2⟩
      cases h with
      | const _ _ => exact hnd.1
      | proj _ _ => exact hnd.1
      | _ => trivial
  localVal_eq := fun i => ⟨rfl, fun nd h => by
    unfold ctrlStore1 at h; dsimp only at h
    split at h <;> cases h; decide⟩
  delta_eq := by
    intro c ls hlk
    have hne : c ≠ `freshDef := by
      intro heq; subst heq
      change (ctrlEnv.lookup `freshDef).isSome = true at hlk
      rw [ctrlEnv_lookup_freshDef] at hlk; cases hlk
    have hcond : (ls.isEmpty && nameEqB c `freshDef) = false := by
      cases ls with
      | cons _ _ => rfl
      | nil =>
        simp only [List.isEmpty_nil, Bool.true_and]
        exact Bool.eq_false_iff.mpr fun h => hne (nameEqB_iff.mp h)
    refine ⟨by simp only [ctrlStore1Rev, hcond, Bool.false_eq_true, ↓reduceIte], fun nd h => ?_⟩
    unfold ctrlStore1 at h; dsimp only at h
    split at h
    · split at h
      · cases h; decide
      · split at h
        · cases h; decide
        · cases h
    · cases h
  recRhs_eq := fun _ => ⟨rfl, fun _ h => by cases h⟩

/-- **Positive Control 3 (conservative revision preserves both exact `Place` and `TypedDefEq`):**
extending `ctrlEnv` with `freshDef` and appending a node to `ctrlTbl1` produces
the **exact same WHNF `Place`** (`Place.clos 2 [] 1`) AND retains `TypedDefEq`
soundness under `ctrlEnvRev`, derived directly from `leanWhnfPlace_revision_sound`. -/
theorem positive_revision_preserved :
    runWhnf (leanFlatHeadService true) ctrlStore1Rev 1 32 fastPathPlace =
      some (Place.clos 2 [] 1) ∧
    TypedDefEq true .strictNeverZero ctrlEnvRev ctrlEqs 0 .safe ctrlΓ₁
      fastPathExpr (.lit (.natVal 7)) natE := by
  have hrev := leanWhnfPlace_revision_sound positive_revision_store_preserves
    (fun _ h => h) ctrlCfg1_admitted
    (d := 1) (fuel := 32) (p := fastPathPlace) (w := Place.clos 2 [] 1) (A := natE)
    ⟨by simp [fastPathPlace, Place.wf_clos], by simp [fastPathPlace, Place.wellShaped_clos]⟩
    (by simp [fastPathPlace, PlaceInDomain]; decide)
    (by simp [fastPathPlace, PlaceAppNamesIn])
    (fun _ => Or.inr fun _ h => (List.not_mem_nil h).elim)
    (by rw [positive_flat_full_fastpath_denote]; exact fastPathExpr_fastTyped)
    positive_flat_full_fastpath_eval
  have hdeq := hrev.2.2.2.1
  rw [hrev.2.1, hrev.2.2.1, positive_flat_full_fastpath_denote,
    positive_flat_full_fastpath_res_denote] at hdeq
  exact ⟨hrev.1, hdeq⟩

/-! ### Control 4 (Negative / Residual): `Prop`-projection is strictly refused -/

def propProjPlace : Place Nat ExprHead := Place.clos 20 [] 0

def propProjExpr : Expr :=
  .proj `PropPair 0 (.app (.const `PropPair.mk []) (.lit (.natVal 42)))

/-- **Negative Control 1 (`Prop`-projection refused under BOTH policies):**
`PropPair` lives in `Prop` (`lT = .zero`), so `Check.neverPropB pg .zero = false`
for both `.strictNeverZero` and `.semEqZero`. Both `leanFastStep` and
`runWhnf (leanFlatHeadService true)` refuse to project through `Prop` and return
the neutral `.proj` `Place` unchanged (honest residual handoff). -/
theorem negative_prop_proj_refused :
    Check.neverPropB .strictNeverZero .zero = false ∧
    Check.neverPropB .semEqZero .zero = false ∧
    leanFastStep ctrlCfg1 propProjExpr = none ∧
    leanFastStep ({ ctrlCfg1 with pg := .semEqZero } : LeanFastCfg true) propProjExpr = none ∧
    runWhnf (leanFlatHeadService true) ctrlStore1 1 20 propProjPlace =
      some (Place.app (.proj `PropPair 0)
        [Place.app .app [Place.clos 18 [] 0, Place.clos 17 [] 0]]) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  simp [propProjPlace, runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet,
    leanFlatHeadService, leanHeadService, leanBacking, flatTableBacking,
    leanHeadRoleOf, leanIsCurried, leanFireHead, leanDemand, leanFireStrict,
    peelExactArgsPlace, openLayer, Place.enterBinders, freshRigids, rebuildStrictPlace,
    ctrlStore1, ctrlCfg1, ctrlTbl1, mkFlatTable, FlatExprTable.inspect,
    ctrl_structRec_propPair, propPairStructRec, isArithHead, findArithOp, recPreArity?,
    Check.neverPropB, nameEqB, VLevel.inst, levelNeverZero]

/-! ### Control 5 (Negative / Residual): Neutral targets & unsaturated operators stay neutral -/

def neutralProjPlace : Place Nat ExprHead := Place.clos 21 [] 1
def neutralRecPlace : Place Nat ExprHead := Place.clos 23 [] 1
def unsatArithPlace : Place Nat ExprHead := Place.clos 25 [] 0

def neutralCtx : List LocalDecl := [.cdecl (.const `Pair [])]
def neutralNatCtx : List LocalDecl := [.cdecl natE]

def ctrlCfg1Neutral : LeanFastCfg true := { ctrlCfg1 with Γ := neutralCtx }
def ctrlCfg2Neutral : LeanFastCfg true := { ctrlCfg2 with Γ := neutralNatCtx }

def ctrlStore1Neutral : LeanStore flatTableBacking true :=
  { ctrlStore1 with
    cfg := ctrlCfg1Neutral
    localValNode := fun _ => none
    localValNode_sound := fun i => by cases i with | zero => rfl | succ j => cases j <;> rfl }

def ctrlStore2Neutral : LeanStore flatTableBacking true :=
  { ctrlStore2 with
    cfg := ctrlCfg2Neutral
    localValNode := fun _ => none
    localValNode_sound := fun i => by cases i with | zero => rfl | succ j => cases j <;> rfl }

/-- **Negative Control 2 (honest neutral / unsaturated residuals):**
* `.proj `Pair 0 (.bvar 0)` on a neutral variable (where `structEta`/`ctorFor`
  would be needed) stays neutral,
* `Nat.recND 10 stepFn (.bvar 0)` on a neutral major premise stays neutral,
* unsaturated `Nat.add 2` stays neutral (disjoint from closed `δ`). -/
theorem negative_neutral_residual_stays_neutral :
    leanFastStep ctrlCfg1Neutral (.proj `Pair 0 (.bvar 0)) = none ∧
    runWhnf (leanFlatHeadService true) ctrlStore1Neutral 1 20 neutralProjPlace =
      some (Place.app (.proj `Pair 0) [Place.clos 6 [] 1]) ∧
    leanFastStep ctrlCfg2Neutral
      (.app (.app (.app (.const `Nat.recND []) (.lit (.natVal 10))) iotaStepFn) (.bvar 0)) = none ∧
    runWhnf (leanFlatHeadService true) ctrlStore2Neutral 1 20 neutralRecPlace =
      some (applySpinePlace .app (.app (.const `Nat.recND []) [])
        [Place.clos 16 [] 1, Place.clos 15 [] 1, Place.clos 1 [] 1]) ∧
    leanFastStep ctrlCfg2 (.app (.const `Nat.add []) (.lit (.natVal 2))) = none ∧
    runWhnf (leanFlatHeadService true) ctrlStore2 0 20 unsatArithPlace =
      some (Place.app .app [Place.clos 10 [] 0, Place.clos 24 [] 0]) := by
  refine ⟨rfl, ?_, rfl, ?_, rfl, ?_⟩
  · simp [neutralProjPlace, runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet,
      leanFlatHeadService, leanHeadService, leanBacking, flatTableBacking,
      leanHeadRoleOf, leanIsCurried, leanFireHead, leanDemand, leanFireStrict,
      peelExactArgsPlace, openLayer, Place.enterBinders, freshRigids, rebuildStrictPlace,
      ctrlStore1Neutral, ctrlStore1, ctrlCfg1Neutral, ctrlCfg1, ctrlTbl1, mkFlatTable,
      FlatExprTable.inspect, ctrl_structRec_pair, pairStructRec]
  · simp [neutralRecPlace, runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet,
      leanFlatHeadService, leanHeadService, leanBacking, flatTableBacking,
      leanHeadRoleOf, leanIsCurried, leanFireHead, leanDemand, leanFireStrict,
      peelExactArgsPlace, findRecRulePlace, findRecRulePlace.go, openLayer, Place.enterBinders,
      popArgFrames, rebuildStrictPlace, applySpinePlace,
      ctrlStore2Neutral, ctrlStore2, ctrlCfg2Neutral, ctrlCfg2, ctrlTbl2, mkFlatTable,
      FlatExprTable.inspect, natRecZeroRule, natRecSuccRule, isArithHead,
      findArithOp, recPreArity?, NatOp.name, nameEqB]
  · simp [unsatArithPlace, runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet,
      leanFlatHeadService, leanHeadService, leanBacking, flatTableBacking,
      leanHeadRoleOf, leanFireHead, leanDemand, openLayer, Place.enterBinders,
      ctrlStore2, ctrlCfg2, ctrlTbl2, mkFlatTable, FlatExprTable.inspect,
      isArithHead, findArithOp, NatOp.name, nameEqB]

/-! ### Control 6 (Negative / Residual): Mutating a consulted definition breaks the revision guard -/

def ctrlCfg1Mut : LeanFastCfg true := { ctrlCfg1 with E := ctrlEnvMut }

def ctrlStore1Mut : LeanStore flatTableBacking true where
  cfg := ctrlCfg1Mut
  store := ctrlTbl1
  localValNode := ctrlStore1.localValNode
  deltaNode := fun c ls =>
    if ls.isEmpty then
      if nameEqB c `targetVal then some 22
      else if nameEqB c `omegaLoop then some 4
      else none
    else none
  recRhsNode := fun _ => none
  localValNode_sound := ctrlStore1.localValNode_sound
  deltaNode_sound := by
    intro c ls
    cases ls with
    | cons l ls' =>
      have hnone : Check.deltaJ ctrlEnvMut 0 .safe c (l :: ls') = none := by
        unfold Check.deltaJ
        by_cases ht : nameEqB c `targetVal = true
        · have hlk : ctrlEnvMut.lookup c = some targetValMutInfo := by
            change (if nameEqB c `targetVal then some targetValMutInfo else ctrlLookup c) = _
            simp [ht]
          rw [hlk]; simp [targetValMutInfo, ConstInfo.deltaValue?, ConstInfo.uvars]
        · have hlk_eq : ctrlEnvMut.lookup c = ctrlEnv.lookup c := by
            change (if nameEqB c `targetVal then some targetValMutInfo else ctrlLookup c) = ctrlLookup c
            simp [ht]
          rw [hlk_eq]
          cases hlk : ctrlEnv.lookup c with
          | none => rfl
          | some ci =>
            rcases ctrlLookup_cases hlk with
              ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
              ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
              simp [ConstInfo.deltaValue?, ConstInfo.uvars, natInductInfo, natZeroInfo, natSuccInfo,
                pairInductInfo, pairMkInfo, propPairInductInfo, propPairMkInfo, targetValInfo,
                omegaLoopInfo, natRecNDInfo, natAddInfo]
      simp [ctrlCfg1Mut, ctrlCfg1, isDemandConst, isArithHead, recPreArity?, hnone]
    | nil =>
      by_cases h1 : c = `targetVal
      · subst h1
        have hδ : Check.deltaJ ctrlEnvMut 0 .safe `targetVal [] = some (.lit (.natVal 99), natE) := by
          have hlk : ctrlEnvMut.lookup `targetVal = some targetValMutInfo := rfl
          simp [Check.deltaJ, hlk, targetValMutInfo, ConstInfo.deltaValue?, ConstInfo.type,
            ConstInfo.uvars, constAllowed, ConstInfo.isUnsafe, ConstInfo.isPartial,
            Expr.LevelWF, Expr.instL, natE]
        simp [flatTableBacking, ctrlCfg1Mut, ctrlCfg1, isDemandConst, isArithHead, findArithOp,
          recPreArity?, hδ, tbl1_den_22, nameEqB]
      · by_cases h2 : c = `omegaLoop
        · subst h2
          have hδ : Check.deltaJ ctrlEnvMut 0 .safe `omegaLoop [] = some (.const `omegaLoop [], natE) := by
            have hlk : ctrlEnvMut.lookup `omegaLoop = some omegaLoopInfo := rfl
            simp [Check.deltaJ, hlk, omegaLoopInfo, ConstInfo.deltaValue?, ConstInfo.type,
              ConstInfo.uvars, constAllowed, ConstInfo.isUnsafe, ConstInfo.isPartial,
              Expr.LevelWF, Expr.instL, natE]
          simp [flatTableBacking, ctrlCfg1Mut, ctrlCfg1, isDemandConst, isArithHead, findArithOp,
            recPreArity?, hδ, tbl1_den_4, nameEqB]
        · have hne1 : nameEqB c `targetVal = false :=
            Bool.eq_false_iff.mpr fun h => h1 (nameEqB_iff.mp h)
          have hne2 : nameEqB c `omegaLoop = false :=
            Bool.eq_false_iff.mpr fun h => h2 (nameEqB_iff.mp h)
          have hnone : Check.deltaJ ctrlEnvMut 0 .safe c [] = none := by
            unfold Check.deltaJ
            have hlk_eq : ctrlEnvMut.lookup c = ctrlEnv.lookup c := by
              change (if nameEqB c `targetVal then some targetValMutInfo else ctrlLookup c) = ctrlLookup c
              simp [hne1]
            rw [hlk_eq]
            cases hlk : ctrlEnv.lookup c with
            | none => rfl
            | some ci =>
              rcases ctrlLookup_cases hlk with
                ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
                ⟨_, rfl⟩ | ⟨heq, rfl⟩ | ⟨heq, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
              · rfl
              · rfl
              · rfl
              · rfl
              · rfl
              · rfl
              · rfl
              · exact absurd heq h1
              · exact absurd heq h2
              · rfl
              · rfl
          simp [ctrlCfg1Mut, ctrlCfg1, isDemandConst, isArithHead, recPreArity?, hne1, hne2, hnone]
  recRhsNode_sound := fun _ _ h => by simp [ctrlCfg1Mut, ctrlCfg1] at h

/-- **Negative Control 3 (revision guard detects stale-environment mutation):**
mutating `targetVal` from `7` to `99` violates `RevisionPreserves ctrlCfg1 ctrlCfg1Mut`
AND changes the `runWhnf` output from `Place.clos 2 [] 1` (`7`) to `Place.clos 22 [] 1` (`99`). -/
theorem negative_revision_break_detected :
    ¬ RevisionPreserves ctrlCfg1 ctrlCfg1Mut ∧
    runWhnf (leanFlatHeadService true) ctrlStore1Mut 1 32 fastPathPlace =
      some (Place.clos 22 [] 1) ∧
    Places.denoteAt (leanBacking flatTableBacking true) ctrlStore1Mut 1 (Place.clos 22 [] 1) ≠
      Places.denoteAt (leanBacking flatTableBacking true) ctrlStore1 1 (Place.clos 2 [] 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hrev
    have h1 := hrev.env_le.lookup ctrlEnv_lookup_targetVal
    change ctrlEnvMut.lookup `targetVal = some targetValInfo at h1
    have h2 : ctrlEnvMut.lookup `targetVal = some targetValMutInfo := rfl
    rw [h2] at h1
    cases h1
  · simp [fastPathPlace, runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet,
      leanFlatHeadService, leanHeadService, leanBacking, flatTableBacking,
      leanHeadRoleOf, leanFireHead, leanDemand, leanFireStrict,
      peelExactArgsPlace, openLayer, Place.enterBinders, freshRigids,
      ctrlStore1Mut, ctrlStore1, ctrlCfg1Mut, ctrlCfg1, ctrlTbl1, mkFlatTable,
      FlatExprTable.inspect, ctrl_structRec_pair_mut, pairStructRec,
      isArithHead, findArithOp, recPreArity?, Check.neverPropB,
      nameEqB, VLevel.inst, levelNeverZero]
  · intro h
    have h22 : Places.denoteAt (leanBacking flatTableBacking true) ctrlStore1Mut 1
        (Place.clos 22 [] 1) = .lit (.natVal 99) := by
      simp only [denoteAt_clos_eq_substAll, leanBacking, flatTableBacking, ctrlStore1Mut,
        tbl1_den_22, List.map_nil, Expr.substAll_nil, Nat.sub_self, Expr.liftN_zero]
    rw [h22, positive_flat_full_fastpath_res_denote] at h
    cases h

end Controls

end Mettapedia.Machines.Places.LeanHeadService
