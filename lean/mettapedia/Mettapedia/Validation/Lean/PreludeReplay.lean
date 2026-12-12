module

public import Mettapedia.Validation.Lean.PreludeRun
public import Mettapedia.Languages.Lean.Spec.Admission
public meta import Mettapedia.Validation.Lean.PreludeRun

/-!
# `Init.Prelude`'s first declarations, admitted by the kernel's evaluation

The first declarations of `Init.Prelude` in the run's order, as Lean's kernel received them,
quoted (`prelude_decls%`), read by the kernel's evaluation of the reader, checked in order by
the kernel's evaluation of `checkDecls`, and so admitted by the specification
(`checkDecls_sound`): a replay of the run's verdicts as theorems.

The declarations a constant rests on are quoted likewise (`prelude_closure%`). In the environment
a replay builds (`envsOf`, whose records and equations are `stateOf`'s), a comparison the checker
decides holds (`checkIn_sound`), also when it is decided in links through points that need not be
trusted (`links_sound`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PreludeReplay

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Tools.Formats.Lean Mettapedia.Tools.Formats.Lean.KernelRead

/-- The quotient's declaration, read. -/
def quotRead : Except String Check.Decl := .ok .quotDecl

/-- The groups `gs` of `env`, quoted and read: a term listing each group's declaration as the
kernel's evaluation of the reader reads it. -/
meta def quoteGroups (env : _root_.Lean.Environment) (gs : List PreludeRun.Group) :
    _root_.Lean.Meta.MetaM _root_.Lean.Expr := do
  let quoted ← gs.mapM fun g => do
    match g with
    | .const n =>
      let some ci := env.find? n | _root_.Lean.throwError "{n} not found"
      match KernelEnv.quoteConst ci with
      | .ok e => return _root_.Lean.mkApp (_root_.Lean.mkConst ``readDecl) e
      | .error m => _root_.Lean.throwError m
    | .quot => return _root_.Lean.mkConst ``PreludeReplay.quotRead
    | .defns n =>
      let qs ← (PreludeRun.defnsOf env n).mapM fun ci =>
        match KernelEnv.quoteConst ci with
        | .ok e => pure e
        | .error m => _root_.Lean.throwError m
      return _root_.Lean.mkApp (_root_.Lean.mkConst ``readDefns)
        (KernelEnv.quoteList (_root_.Lean.mkConst ``_root_.Lean.ConstantInfo) qs)
    | .block n =>
      let b ← _root_.Lean.withEnv env (KernelEnv.blockInput n)
      match KernelEnv.quoteBlock b with
      | .ok e => return _root_.Lean.mkApp (_root_.Lean.mkConst ``readBlock) e
      | .error m => _root_.Lean.throwError m
  let ty := _root_.Lean.mkApp2 (_root_.Lean.mkConst ``Except [.zero, .zero])
    (_root_.Lean.mkConst ``String) (_root_.Lean.mkConst ``Check.Decl)
  return KernelEnv.quoteList ty quoted

/-- The groups `gs` of `env`, read by the reader where the module is elaborated. -/
meta def readGroups (env : _root_.Lean.Environment) (gs : List PreludeRun.Group) :
    _root_.Lean.Meta.MetaM (List (Except String Check.Decl)) :=
  gs.mapM fun g => do
    match g with
    | .const n => return (match env.find? n with
      | some ci => readDecl ci
      | none => .error s!"{n} not found")
    | .quot => return .ok .quotDecl
    | .defns n => return readDefns (PreludeRun.defnsOf env n)
    | .block n => return readBlock (← _root_.Lean.withEnv env (KernelEnv.blockInput n))

/-- The first `k` declarations of `Init.Prelude` in the run's order, quoted and read. -/
scoped elab "prelude_decls% " k:num : term => do
  let env ← PreludeRun.preludeEnv
  let (order, _) := PreludeRun.kernelOrder env `Init.Prelude
  quoteGroups env (order.toList.take k.getNat)

/-- The declarations of `Init.Prelude` that the given constants rest on, in the run's order,
quoted and read. -/
scoped elab "prelude_closure% " ns:ident+ : term => do
  let env ← PreludeRun.preludeEnv
  quoteGroups env (PreludeRun.closure env `Init.Prelude (ns.toList.map (·.getId))).toList

/-- The policy of Lean's kernel: unsafe and partial declarations and every axiom admitted. -/
def policy : AxiomPolicy := { allowUnsafe := true, allowPartial := true }

/-- The declarations read, or the first error. -/
def readAll (rs : List (Except String Check.Decl)) : Except String (List Check.Decl) := allR id rs

/-- The declarations read and checked in order from the empty environment. -/
def replayB (fuel : Nat) (rs : List (Except String Check.Decl)) : Bool :=
  match readAll rs with
  | .ok ds => Check.checkDecls true .semEqZero policy fuel [] false [] ds
  | .error _ => false

theorem admitted_of_replayB {fuel : Nat} {rs : List (Except String Check.Decl)}
    (h : replayB fuel rs = true) :
    ∃ ds, readAll rs = .ok ds ∧ TypedEnvExt true .semEqZero policy
      (Check.envOf [] false, fun _ => False)
      (Check.Decl.envs ds (Check.envOf [] false, fun _ => False)) := by
  unfold replayB at h
  split at h
  · next ds hds => exact ⟨ds, hds, Check.checkDecls_sound (fun _ h => by cases h) h⟩
  · cases h

/-- **`Init.Prelude`'s first forty declarations are admitted**, from `Add` and `Nat` through
`eq_of_heq`, the `noConfusion` constructions of `Add` and `AndOp`, and `And` with its projections,
at fuel 128. -/
theorem prelude_prefix_admitted :
    ∃ ds, readAll (prelude_decls% 40) = .ok ds ∧ TypedEnvExt true .semEqZero policy
      (Check.envOf [] false, fun _ => False)
      (Check.Decl.envs ds (Check.envOf [] false, fun _ => False)) :=
  admitted_of_replayB (fuel := 128) (by decide +kernel)

/-! ## The environment a replay builds, and comparisons checked there -/

/-- The declarations read, or none when one of them is not read. -/
def declsOf (rs : List (Except String Check.Decl)) : List Check.Decl :=
  match readAll rs with
  | .ok ds => ds
  | .error _ => []

/-- The environment and the equations the declarations read build from the empty environment. -/
def envsOf (rs : List (Except String Check.Decl)) : Env × (Equation → Prop) :=
  Check.Decl.envs (declsOf rs) (Check.envOf [] false, fun _ => False)

/-- The records, the quotient flag and the equations behind `envsOf`, as the checker reads them. -/
def stateOf (rs : List (Except String Check.Decl)) : List ConstInfo × Bool × List Equation :=
  Check.Decl.state (declsOf rs) ([], false, [])

theorem envsOf_state (rs : List (Except String Check.Decl)) :
    (envsOf rs).1 = Check.envOf (stateOf rs).1 (stateOf rs).2.1 ∧
      ∀ df ∈ (stateOf rs).2.2, (envsOf rs).2 df :=
  Check.Decl.envs_state _ (fun _ h => by cases h)

/-- A replayed environment's stored terms are closed. -/
theorem envClosed_of_replayB {fuel : Nat} {rs : List (Except String Check.Decl)}
    (h : replayB fuel rs = true) : EnvClosed (envsOf rs).1 (envsOf rs).2 := by
  obtain ⟨ds, hds, hT⟩ := admitted_of_replayB h
  have hd : declsOf rs = ds := by unfold declsOf; rw [hds]
  unfold envsOf
  rw [hd]
  exact hT.envClosed (st := (Check.envOf [] false, fun _ => False)) envClosed_empty

/-- `Γ ⊢ e₁ ≡ e₂ : A`, checked without arithmetic in the environment the declarations read
build. -/
def checkIn (rs : List (Except String Check.Decl)) (fuel : Nat) (Γ : List LocalDecl)
    (e₁ e₂ A : Expr) : Bool :=
  Check.check true .semEqZero (Check.envOf (stateOf rs).1 (stateOf rs).2.1) (stateOf rs).2.2 [] 0
    .safe fuel Γ e₁ e₂ A

theorem checkIn_sound {rs : List (Except String Check.Decl)} {fuel : Nat} {Γ : List LocalDecl}
    {e₁ e₂ A : Expr} (h : checkIn rs fuel Γ e₁ e₂ A = true) :
    TypedDefEq true .semEqZero (envsOf rs).1 (envsOf rs).2 0 .safe Γ e₁ e₂ A := by
  rw [(envsOf_state rs).1]
  exact Check.check_sound (arithL := []) (envsOf_state rs).2 (fun _ h => nomatch h) h

/-- `P` along a chain from `a` through the points `ws` to `b`. -/
def Links (P : Expr → Expr → Prop) : Expr → List Expr → Expr → Prop
  | a, [], b => P a b
  | a, w :: ws, b => P a w ∧ Links P w ws b

/-- **A comparison checked in links** through points holds, by transitivity: the points are any
terms, so a certificate need not be trusted. -/
theorem links_sound {rs : List (Except String Check.Decl)} {fuel : Nat} {Γ : List LocalDecl}
    {A : Expr} : ∀ {a : Expr} {ws : List Expr} {b : Expr},
    Links (fun x y => checkIn rs fuel Γ x y A = true) a ws b →
    TypedDefEq true .semEqZero (envsOf rs).1 (envsOf rs).2 0 .safe Γ a b A
  | _, [], _, h => checkIn_sound h
  | _, _ :: _, _, h => .trans (checkIn_sound h.1) (links_sound h.2)

end Mettapedia.Validation.Lean.PreludeReplay
