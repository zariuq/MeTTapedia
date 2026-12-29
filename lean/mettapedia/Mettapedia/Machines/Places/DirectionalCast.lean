module

public import Mettapedia.Machines.Places.Core
public import Mettapedia.Languages.Lean.Spec.Versions.SuspendedEvidence

/-!
# Typed directional cast and under-binder lift on `Expr` places

This module instantiates the generic binding-aware `Place` theory from
`Mettapedia.Machines.Places.Core` onto Lean's specification syntax
`Mettapedia.Languages.Lean.Spec.Expr` and typed definitional equality
`Mettapedia.Languages.Lean.Spec.TypedDefEq`:

* `exprSyntax`: `BindingSyntax ExprHead Expr` reusing `Expr.liftN` and
  `Expr.Extent.count`.
* Three concrete `Backing` instances:
  - `exprBacking`: direct in-memory `Expr` trees.
  - `flatTableBacking`: flat `Array (NodeForm ExprHead Nat)` DAG / arena /
    file-offset tables with O(1) layer inspection and `Nat` handles.
  - `fnTableBacking`: function-backed indexed tables `Nat → NodeForm ExprHead Nat`.
* Exact bridges between `Place.clos`, `Expr.substAll`, `Expr.inst`, `Expr.liftN`,
  and `HeadMachine.Demand.instantiate` / `HeadMachine.Products.Suspended.Image`.
* Under-binder lift (`place_weaken_under_binder`, `place_enter_binder_typed`,
  `place_lamDF`, `place_forallEDF`): zero-shift weakening and binder entry on
  typed `Place` judgments.
* Typed directional cast (`place_cast_sound`, `place_consume_cast_openLayer`,
  `place_consume_cast_backing`, `place_consume_cast`, `place_pending_child_cast`):
  parameterized by `Check.Lift` (`Check.conv_sound`, `Check.Lift.refl`, and
  `Check.Lift.of_sort`), uniformly supporting syntactic `eqPlaceAt`, kernel
  `Check.conv`, their disjunction `eqOrCheckConvPlace`, and sort-typed
  definitional equality (`_defeq` wrappers), including `env`-indirected Π-types
  exposed through `openLayer` with O(1) `substBinder0` and zero materialization.
* Concrete positive and negative controls demonstrating a β-conversion
  directional cast (in-memory, on a flat `Array` table, through an `env`-indirected
  Π-type via `place_consume_cast_openLayer`, and via `eqOrCheckConvPlace` /
  `Check.conv`) that `SuspendedEvidence.Image.consistent` rejects for every budget.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.LeanExpr

open Lean4Lean
open _root_.Lean (DefinitionSafety)
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Expr
open Mettapedia.Languages.Lean.Spec.Expr.Extent
open Mettapedia.Languages.Lean.Spec.HeadMachine
open Mettapedia.Languages.Lean.Spec.HeadMachine.Products
open Mettapedia.Machines.Places

/-! ## 1. `BindingSyntax` for `Spec.Expr` -/

/-- Operator heads of `Mettapedia.Languages.Lean.Spec.Expr`.
Bound variables are handled directly by `NodeForm.bvar`. -/
inductive ExprHead where
  | sort (u : VLevel)
  | const (c : Name) (us : List VLevel)
  | lit (l : _root_.Lean.Literal)
  | app
  | lam
  | forallE
  | letE
  | proj (typeName : Name) (field : Nat)

/-- Computable structural equality on `ExprHead`. -/
def ExprHead.eqB : ExprHead → ExprHead → Bool
  | .sort u, .sort v => decide (u = v)
  | .const c us, .const d vs => nameEqB c d && decide (us = vs)
  | .lit l, .lit l' => litEqB l l'
  | .app, .app => true
  | .lam, .lam => true
  | .forallE, .forallE => true
  | .letE, .letE => true
  | .proj t i, .proj t' i' => nameEqB t t' && decide (i = i')
  | _, _ => false

theorem ExprHead.eqB_iff : ∀ {a b : ExprHead}, a.eqB b = true ↔ a = b
  | .sort _, .sort _ => by simp [eqB]
  | .const _ _, .const _ _ => by simp [eqB, nameEqB_iff]
  | .lit _, .lit _ => by simp [eqB, litEqB_iff]
  | .app, .app | .lam, .lam | .forallE, .forallE | .letE, .letE => by simp [eqB]
  | .proj _ _, .proj _ _ => by simp [eqB, nameEqB_iff]
  | .sort _, .const _ _ | .sort _, .lit _ | .sort _, .app | .sort _, .lam
  | .sort _, .forallE | .sort _, .letE | .sort _, .proj _ _
  | .const _ _, .sort _ | .const _ _, .lit _ | .const _ _, .app | .const _ _, .lam
  | .const _ _, .forallE | .const _ _, .letE | .const _ _, .proj _ _
  | .lit _, .sort _ | .lit _, .const _ _ | .lit _, .app | .lit _, .lam
  | .lit _, .forallE | .lit _, .letE | .lit _, .proj _ _
  | .app, .sort _ | .app, .const _ _ | .app, .lit _ | .app, .lam
  | .app, .forallE | .app, .letE | .app, .proj _ _
  | .lam, .sort _ | .lam, .const _ _ | .lam, .lit _ | .lam, .app
  | .lam, .forallE | .lam, .letE | .lam, .proj _ _
  | .forallE, .sort _ | .forallE, .const _ _ | .forallE, .lit _ | .forallE, .app
  | .forallE, .lam | .forallE, .letE | .forallE, .proj _ _
  | .letE, .sort _ | .letE, .const _ _ | .letE, .lit _ | .letE, .app
  | .letE, .lam | .letE, .forallE | .letE, .proj _ _
  | .proj _ _, .sort _ | .proj _ _, .const _ _ | .proj _ _, .lit _ | .proj _ _, .app
  | .proj _ _, .lam | .proj _ _, .forallE | .proj _ _, .letE => by simp [eqB]

instance : DecidableEq ExprHead := fun _ _ => decidable_of_iff _ ExprHead.eqB_iff

/-- Exact binder-count arity of each `ExprHead`. -/
def exprValidShape : ExprHead → List Nat → Prop
  | .sort _, bs => bs = []
  | .const _ _, bs => bs = []
  | .lit _, bs => bs = []
  | .app, bs => bs = [0, 0]
  | .lam, bs => bs = [0, 1]
  | .forallE, bs => bs = [0, 1]
  | .letE, bs => bs = [0, 0, 1]
  | .proj _ _, bs => bs = [0]

/-- Split an `Expr` into one `NodeForm ExprHead Expr` layer. -/
def exprSplit : Expr → NodeForm ExprHead Expr
  | .bvar i => .bvar i
  | .sort u => .op (.sort u) []
  | .const c us => .op (.const c us) []
  | .lit l => .op (.lit l) []
  | .app f a => .op .app [(0, f), (0, a)]
  | .lam A b => .op .lam [(0, A), (1, b)]
  | .forallE A B => .op .forallE [(0, A), (1, B)]
  | .letE A v b => .op .letE [(0, A), (0, v), (1, b)]
  | .proj t i s => .op (.proj t i) [(0, s)]

/-- Reconstruct an `Expr` from an `ExprHead` and its `(binderCount, child)` fields. -/
def exprMkNode : ExprHead → List (Nat × Expr) → Expr
  | .sort u, [] => .sort u
  | .const c us, [] => .const c us
  | .lit l, [] => .lit l
  | .app, [(0, f), (0, a)] => .app f a
  | .lam, [(0, A), (1, b)] => .lam A b
  | .forallE, [(0, A), (1, B)] => .forallE A B
  | .letE, [(0, A), (0, v), (1, b)] => .letE A v b
  | .proj t i, [(0, s)] => .proj t i s
  | _, _ => .sort .zero

/-- Lift function in `(cutoff, shift, expr)` argument order matching `BindingSyntax.lift`. -/
def exprLift (c n : Nat) (e : Expr) : Expr := e.liftN n c

/-- Parallel de Bruijn substitution on `Spec.Expr`. -/
def exprSubst (σ : Nat → Expr) : Expr → Expr
  | .bvar i => σ i
  | .sort u => .sort u
  | .const c us => .const c us
  | .lit l => .lit l
  | .app f a => .app (exprSubst σ f) (exprSubst σ a)
  | .lam A b => .lam (exprSubst σ A) (exprSubst (upN exprLift Expr.bvar 1 σ) b)
  | .forallE A B => .forallE (exprSubst σ A) (exprSubst (upN exprLift Expr.bvar 1 σ) B)
  | .letE A v b =>
    .letE (exprSubst σ A) (exprSubst σ v) (exprSubst (upN exprLift Expr.bvar 1 σ) b)
  | .proj t i s => .proj t i (exprSubst σ s)

theorem exprMkNode_exprSplit (e : Expr) :
    match exprSplit e with
    | .bvar i => Expr.bvar i = e
    | .op h fs => exprMkNode h fs = e := by
  cases e <;> rfl

/-- `BindingSyntax` instance for `Mettapedia.Languages.Lean.Spec.Expr`. -/
def exprSyntax : BindingSyntax ExprHead Expr where
  validShape := exprValidShape
  mkVar := Expr.bvar
  mkNode := exprMkNode
  split := exprSplit
  split_injective := by
    intro x y h
    have hx := exprMkNode_exprSplit x
    have hy := exprMkNode_exprSplit y
    cases hsx : exprSplit x with
    | bvar i =>
      rw [hsx] at h hx
      rw [← h] at hy
      exact hx.symm.trans hy
    | op hd fs =>
      rw [hsx] at h hx
      rw [← h] at hy
      exact hx.symm.trans hy
  split_valid := by
    intro t h fs hs
    cases t <;> simp [exprSplit] at hs
    all_goals
      obtain ⟨rfl, rfl⟩ := hs
      rfl
  split_mkVar _ := rfl
  split_mkNode := by
    intro h fs hv
    cases h <;> simp only [exprValidShape] at hv
    · cases fs with
      | nil => rfl
      | cons _ _ => cases hv
    · cases fs with
      | nil => rfl
      | cons _ _ => cases hv
    · cases fs with
      | nil => rfl
      | cons _ _ => cases hv
    · rcases fs with _ | ⟨⟨k₁, f⟩, _ | ⟨⟨k₂, a⟩, _ | _⟩⟩ <;> simp at hv
      obtain ⟨rfl, rfl⟩ := hv; rfl
    · rcases fs with _ | ⟨⟨k₁, A⟩, _ | ⟨⟨k₂, b⟩, _ | _⟩⟩ <;> simp at hv
      obtain ⟨rfl, rfl⟩ := hv; rfl
    · rcases fs with _ | ⟨⟨k₁, A⟩, _ | ⟨⟨k₂, B⟩, _ | _⟩⟩ <;> simp at hv
      obtain ⟨rfl, rfl⟩ := hv; rfl
    · rcases fs with _ | ⟨⟨k₁, A⟩, _ | ⟨⟨k₂, v⟩, _ | ⟨⟨k₃, b⟩, _ | _⟩⟩⟩ <;> simp at hv
      obtain ⟨rfl, rfl, rfl⟩ := hv; rfl
    · rcases fs with _ | ⟨⟨k₁, s⟩, _ | _⟩ <;> simp at hv
      subst hv; rfl
  nodes := count
  nodes_lt := by
    intro t
    cases t <;> simp [exprSplit, NodeForm.fields, count, Nat.add_assoc]
  lift := exprLift
  subst := exprSubst
  split_lift := by
    intro c n t
    cases t with
    | bvar i =>
      simp only [exprLift, Expr.liftN_bvar, exprSplit]
    | _ => rfl
  split_subst := by
    intro σ t
    cases t <;> rfl

/-! ## 2. Backing stores: in-memory `Expr`, flat `Array` tables, and `Nat →` tables -/

/-- Direct in-memory `Backing` for `Spec.Expr`. -/
def exprBacking : Backing exprSyntax Unit Expr := Backing.identity exprSyntax

/-- A flat indexed expression table (modeling an in-memory DAG arena or a
topologically ordered file-offset table), where every child handle is a strictly
smaller table index. -/
structure FlatExprTable where
  entries : Array (NodeForm ExprHead Nat)
  wf : ∀ (i : Nat) (h : i < entries.size) (head : ExprHead) (fs : List (Nat × Nat)),
    entries[i] = .op head fs →
      exprValidShape head (fs.map Prod.fst) ∧ ∀ p ∈ fs, p.2 < i

private theorem map_attach_snd {α β : Type} (f : α → β) (xs : List (Nat × α)) :
    xs.attach.map (fun x => (x.1.1, f x.1.2)) = xs.map (fun p => (p.1, f p.2)) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp [List.attach_cons, List.map_map, Function.comp_def, ih]

namespace FlatExprTable

/-- O(1) layer inspection at table index `i` (out-of-bounds defaults to `Prop`). -/
def inspect (tbl : FlatExprTable) (i : Nat) : NodeForm ExprHead Nat :=
  if h : i < tbl.entries.size then tbl.entries[i] else .op (.sort .zero) []

/-- Denotation of table index `i` into `Spec.Expr` by well-founded recursion on `i`. -/
def denote (tbl : FlatExprTable) (i : Nat) : Expr :=
  if h : i < tbl.entries.size then
    match hEntry : tbl.entries[i] with
    | .bvar k => .bvar k
    | .op head fs =>
      exprMkNode head (fs.attach.map fun ⟨kc, hmem⟩ =>
        have _hlt : kc.2 < i := (tbl.wf i h head fs hEntry).2 kc hmem
        (kc.1, tbl.denote kc.2))
  else .sort .zero
termination_by i

theorem inspect_sound (tbl : FlatExprTable) (i : Nat) :
    (tbl.inspect i).map tbl.denote = exprSplit (tbl.denote i) := by
  unfold inspect
  rw [denote]
  by_cases h : i < tbl.entries.size
  · rw [dite_eq_left h, dite_eq_left h]
    split
    · rename_i k hEntry
      conv_lhs => rw [hEntry]
      rfl
    · rename_i head fs hEntry
      conv_lhs => rw [hEntry]
      dsimp only [NodeForm.map]
      change NodeForm.op head (fs.map fun p => (p.1, tbl.denote p.2)) =
        exprSplit (exprMkNode head (fs.attach.map fun x : { x // x ∈ fs } =>
          (x.1.1, tbl.denote x.1.2)))
      rw [map_attach_snd]
      have hv : exprValidShape head ((fs.map fun p => (p.1, tbl.denote p.2)).map Prod.fst) := by
        simpa [List.map_map, Function.comp_def] using (tbl.wf i h head fs hEntry).1
      exact (exprSyntax.split_mkNode head _ hv).symm
  · rw [dite_eq_right h, dite_eq_right h]
    rfl

theorem denote_op (tbl : FlatExprTable) {i : Nat} (hi : i < tbl.entries.size)
    {head : ExprHead} {fs : List (Nat × Nat)} (hEntry : tbl.entries[i] = .op head fs) :
    tbl.denote i = exprMkNode head (fs.map fun p => (p.1, tbl.denote p.2)) := by
  apply exprSyntax.split_injective
  have hs := tbl.inspect_sound i
  unfold inspect at hs
  rw [dite_eq_left hi, hEntry, NodeForm.map] at hs
  have hv : exprValidShape head ((fs.map fun p => (p.1, tbl.denote p.2)).map Prod.fst) := by
    simpa [List.map_map, Function.comp_def] using (tbl.wf i hi head fs hEntry).1
  exact hs.symm.trans (exprSyntax.split_mkNode head _ hv).symm

end FlatExprTable

/-- `Backing` instance for flat `Array`-based expression tables / offset stores. -/
def flatTableBacking : Backing exprSyntax FlatExprTable Nat where
  denoteNode := FlatExprTable.denote
  inspect := FlatExprTable.inspect
  inspect_sound := FlatExprTable.inspect_sound

/-- A function-backed indexed expression table (`Nat → NodeForm ExprHead Nat`),
modeling unbounded offset tables or persistent functional arenas. -/
structure FnExprTable where
  entry : Nat → NodeForm ExprHead Nat
  wf : ∀ (i : Nat) (head : ExprHead) (fs : List (Nat × Nat)),
    entry i = .op head fs →
      exprValidShape head (fs.map Prod.fst) ∧ ∀ p ∈ fs, p.2 < i

namespace FnExprTable

/-- Denotation of index `i` in a function-backed table into `Spec.Expr`. -/
def denote (tbl : FnExprTable) (i : Nat) : Expr :=
  match hEntry : tbl.entry i with
  | .bvar k => .bvar k
  | .op head fs =>
    exprMkNode head (fs.attach.map fun ⟨kc, hmem⟩ =>
      have _hlt : kc.2 < i := (tbl.wf i head fs hEntry).2 kc hmem
      (kc.1, tbl.denote kc.2))
termination_by i

theorem inspect_sound (tbl : FnExprTable) (i : Nat) :
    (tbl.entry i).map tbl.denote = exprSplit (tbl.denote i) := by
  rw [denote]
  split
  · rename_i k hEntry
    conv_lhs => rw [hEntry]
    rfl
  · rename_i head fs hEntry
    conv_lhs => rw [hEntry]
    dsimp only [NodeForm.map]
    change NodeForm.op head (fs.map fun p => (p.1, tbl.denote p.2)) =
      exprSplit (exprMkNode head (fs.attach.map fun x : { x // x ∈ fs } =>
        (x.1.1, tbl.denote x.1.2)))
    rw [map_attach_snd]
    have hv : exprValidShape head ((fs.map fun p => (p.1, tbl.denote p.2)).map Prod.fst) := by
      simpa [List.map_map, Function.comp_def] using (tbl.wf i head fs hEntry).1
    exact (exprSyntax.split_mkNode head _ hv).symm

end FnExprTable

/-- `Backing` instance for function-backed indexed expression tables. -/
def fnTableBacking : Backing exprSyntax FnExprTable Nat where
  denoteNode := FnExprTable.denote
  inspect := FnExprTable.entry
  inspect_sound := FnExprTable.inspect_sound

/-! ## 3. Bridge to `Expr.inst`, `Expr.substAll`, `Expr.liftN`, and `Demand.instantiate` -/

/-- Substitution environment corresponding to `Expr.inst a k`. -/
def instEnv (a : Expr) (k : Nat) : Nat → Expr :=
  fun i => if i < k then .bvar i else if i = k then a.liftN k 0 else .bvar (i - 1)

private theorem up_instEnv (a : Expr) (k i : Nat) :
    upN exprLift Expr.bvar 1 (instEnv a k) i = instEnv a (k + 1) i := by
  cases i with
  | zero =>
    simp [upN, instEnv]
  | succ j =>
    simp only [upN, Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le j)), ite_false,
      Nat.add_sub_cancel, exprLift, instEnv]
    by_cases hlt : j < k
    · rw [ite_eq_left hlt, ite_eq_left (by omega : j + 1 < k + 1), liftN_bvar,
        ite_eq_right (Nat.not_lt_zero _)]
    · rw [ite_eq_right hlt, ite_eq_right (by omega : ¬ j + 1 < k + 1)]
      by_cases heq : j = k
      · subst heq
        rw [ite_eq_left rfl, ite_eq_left rfl]
        exact Expr.liftN_liftN_merge a j 1 0 0 (Nat.le_refl 0) (Nat.zero_le _)
      · rw [ite_eq_right heq, ite_eq_right (by omega : ¬ j + 1 = k + 1), liftN_bvar,
          ite_eq_right (Nat.not_lt_zero _)]
        congr 1
        omega

theorem exprSubst_instEnv (a : Expr) (e : Expr) (k : Nat) :
    exprSubst (instEnv a k) e = e.inst a k := by
  induction e generalizing k with
  | bvar i =>
    simp only [exprSubst, instEnv, Expr.inst, Expr.instVar]
  | sort _ | const _ _ | lit _ => rfl
  | app f x ihf ihx => simp only [exprSubst, Expr.inst, ihf, ihx]
  | lam A b ihA ihb | forallE A b ihA ihb =>
    simp only [exprSubst, Expr.inst, ihA]
    congr 1
    exact (exprSyntax.subst_congr (up_instEnv a k) b).trans (ihb (k + 1))
  | letE A v b ihA ihv ihb =>
    simp only [exprSubst, Expr.inst, ihA, ihv]
    congr 1
    exact (exprSyntax.subst_congr (up_instEnv a k) b).trans (ihb (k + 1))
  | proj _ _ s ihs => simp only [exprSubst, Expr.inst, ihs]

/-- `exprSyntax.inst0` coincides with `Expr.inst` at cutoff `0`. -/
theorem exprSyntax_inst0_eq_inst (e a : Expr) :
    exprSyntax.inst0 e a = e.inst a 0 := by
  rw [BindingSyntax.inst0]
  have hcongr : ∀ i, exprSyntax.singleSubst a i = instEnv a 0 i := by
    intro i
    cases i with
    | zero => simp [BindingSyntax.singleSubst, instEnv, Expr.liftN_zero]
    | succ j => simp [BindingSyntax.singleSubst, instEnv, exprSyntax]
  exact (exprSyntax.subst_congr hcongr e).trans (exprSubst_instEnv a e 0)

/-- Substitution environment corresponding to `Expr.substAll σ k j`. -/
def substAllEnv (σ : List Expr) (k j : Nat) : Nat → Expr :=
  fun i =>
    if i < j then .bvar i
    else match σ[i - j]? with
      | some a => a.liftN j 0
      | none => .bvar (i - σ.length + k)

private theorem up_substAllEnv (σ : List Expr) (k j i : Nat) :
    upN exprLift Expr.bvar 1 (substAllEnv σ k j) i = substAllEnv σ k (j + 1) i := by
  cases i with
  | zero =>
    simp [upN, substAllEnv]
  | succ m =>
    simp only [upN, Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le m)), ite_false,
      Nat.add_sub_cancel, exprLift, substAllEnv]
    by_cases hlt : m < j
    · rw [ite_eq_left hlt, ite_eq_left (by omega : m + 1 < j + 1), liftN_bvar,
        ite_eq_right (Nat.not_lt_zero _)]
    · rw [ite_eq_right hlt, ite_eq_right (by omega : ¬ m + 1 < j + 1),
        show m + 1 - (j + 1) = m - j by omega]
      cases hget : σ[m - j]? with
      | some a =>
        exact Expr.liftN_liftN_merge a j 1 0 0 (Nat.le_refl 0) (Nat.zero_le _)
      | none =>
        have hge : σ.length ≤ m - j := List.getElem?_eq_none_iff.mp hget
        rw [liftN_bvar, ite_eq_right (Nat.not_lt_zero _)]
        congr 1
        omega

theorem exprSubst_substAllEnv (σ : List Expr) (k : Nat) (e : Expr) (j : Nat) :
    exprSubst (substAllEnv σ k j) e = e.substAll σ k j := by
  induction e generalizing j with
  | bvar i =>
    rw [exprSubst, substAllEnv, Expr.substAll_bvar]
    split
    · rfl
    · cases σ[i - j]? <;> rfl
  | sort _ | const _ _ | lit _ => rfl
  | app f x ihf ihx => simp only [exprSubst, Expr.substAll, ihf, ihx]
  | lam A b ihA ihb | forallE A b ihA ihb =>
    simp only [exprSubst, Expr.substAll, ihA]
    congr 1
    exact (exprSyntax.subst_congr (up_substAllEnv σ k j) b).trans (ihb (j + 1))
  | letE A v b ihA ihv ihb =>
    simp only [exprSubst, Expr.substAll, ihA, ihv]
    congr 1
    exact (exprSyntax.subst_congr (up_substAllEnv σ k j) b).trans (ihb (j + 1))
  | proj _ _ s ihs => simp only [exprSubst, Expr.substAll, ihs]

/-- **Closure denotation = `Expr.substAll`:** for any backing store `V`,
denoting a closure `.clos node env orig` at ambient depth `d` equals
simultaneous substitution with `env.map (denoteAt V b d)` and outer shift
`d - orig`. -/
theorem denoteAt_clos_eq_substAll {B Node : Type} (V : Backing exprSyntax B Node)
    (b : B) (d : Nat) (node : Node) (env : List (Place Node ExprHead)) (orig : Nat) :
    denoteAt V b d (.clos node env orig) =
      (V.denoteNode b node).substAll (env.map (denoteAt V b d)) (d - orig) 0 := by
  rw [denoteAt_clos]
  refine (exprSyntax.subst_congr ?_ (V.denoteNode b node)).trans
    (exprSubst_substAllEnv (env.map (denoteAt V b d)) (d - orig) (V.denoteNode b node) 0)
  intro i
  simp only [substAllEnv, Nat.not_lt_zero, ite_false, Nat.sub_zero,
    List.getElem?_map, List.length_map]
  cases env[i]? with
  | some q =>
    simp only [Option.map_some, Expr.liftN_zero]
  | none => rfl

/-- At `origin = 0`, outer variables of `node` are shifted by `d`. -/
theorem denoteAt_clos_zero_eq_substAll {B Node : Type} (V : Backing exprSyntax B Node)
    (b : B) (d : Nat) (node : Node) (env : List (Place Node ExprHead)) :
    denoteAt V b d (.clos node env 0) =
      (V.denoteNode b node).substAll (env.map (denoteAt V b d)) d 0 := by
  simpa using denoteAt_clos_eq_substAll V b d node env 0

/-- When `origin = d` and `env` denotes `args.toList.reverse`, closure denotation
coincides exactly with `Demand.instantiate`. -/
theorem denoteAt_clos_eq_instantiate {B Node : Type} (V : Backing exprSyntax B Node)
    (b : B) (d : Nat) (node : Node) (env : List (Place Node ExprHead)) (args : Array Expr)
    (henv : env.map (denoteAt V b d) = args.toList.reverse) :
    denoteAt V b d (.clos node env d) = Demand.instantiate (V.denoteNode b node) args := by
  rw [denoteAt_clos_eq_substAll, henv, Nat.sub_self, Demand.instantiate_eq]

/-- Embed a `Suspended.Image` directly as a depth-`d` `Place` over `exprBacking`. -/
def placeOfImage (img : Suspended.Image) (d : Nat) : Place Expr ExprHead :=
  .clos img.body (img.arguments.toList.reverse.map fun a => .clos a [] d) d

theorem placeOfImage_wf (img : Suspended.Image) (d : Nat) :
    (placeOfImage img d).WF d := by
  rw [placeOfImage, Place.wf_clos]
  refine ⟨Nat.le_refl d, fun q hq => ?_⟩
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hq
  rw [Place.wf_clos]
  exact ⟨Nat.le_refl d, fun _ h => nomatch h⟩

theorem placeOfImage_wellShaped (img : Suspended.Image) (d : Nat) :
    (placeOfImage img d).WellShaped exprSyntax := by
  rw [placeOfImage, Place.wellShaped_clos]
  intro q hq
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hq
  rw [Place.wellShaped_clos]
  intro _ h; cases h

theorem denoteAt_placeOfImage (img : Suspended.Image) (d : Nat) :
    denoteAt exprBacking () d (placeOfImage img d) = img.value := by
  rw [placeOfImage, Suspended.Image.value]
  apply denoteAt_clos_eq_instantiate exprBacking () d img.body _ img.arguments
  rw [List.map_map]
  have hfn : (fun a => denoteAt exprBacking () d (.clos a [] d)) = id := by
    funext a
    rw [denoteAt_clos_eq_substAll]
    simp [exprBacking, Backing.identity, Expr.substAll_nil, Expr.liftN_zero]
  exact (List.map_congr_left (fun a _ => congrFun hfn a)).trans (List.map_id _)

/-! ## 4. Under-binder lift and typed binder entry on `Expr` places -/

section Typing

variable {B Node : Type} {V : Backing exprSyntax B Node} {b : B}
variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
variable {U : Nat} {safety : DefinitionSafety} {Γ : List LocalDecl}

local notation "J" => TypedDefEq ext pg E eqs U safety
local notation "L" => Check.Lift ext pg E eqs U safety

/-- **Under-binder lift on `Expr` places:** raising ambient depth from `d` to
`d'` lifts the denoted `Expr` by `d' - d` at cutoff `0` without walking `env`. -/
theorem place_weaken_under_binder {d d' : Nat} (hle : d ≤ d')
    {p : Place Node ExprHead} (hwf : p.WF d) (hsh : p.WellShaped exprSyntax) :
    denoteAt V b d' p = (denoteAt V b d p).liftN (d' - d) 0 :=
  denoteAt_weaken V b hle hwf hsh

/-- Single-binder corollary of `place_weaken_under_binder`: moving under one
binder coincides with `Expr.lift`. -/
theorem place_weaken_succ {d : Nat} {p : Place Node ExprHead}
    (hwf : p.WF d) (hsh : p.WellShaped exprSyntax) :
    denoteAt V b (d + 1) p = (denoteAt V b d p).lift := by
  simpa [Expr.lift] using place_weaken_under_binder (V := V) (b := b) (Nat.le_succ d) hwf hsh

/-- **Typed under-binder lift:** weakening a `TypedDefEq` judgment across `As`
additional binders leaves all `Place`s completely untouched (zero shifting). -/
theorem place_enter_binder_typed (henv : EnvClosed E eqs) {d : Nat}
    {p₁ p₂ pT : Place Node ExprHead}
    (hwf₁ : p₁.WF d) (hsh₁ : p₁.WellShaped exprSyntax)
    (hwf₂ : p₂.WF d) (hsh₂ : p₂.WellShaped exprSyntax)
    (hwfT : pT.WF d) (hshT : pT.WellShaped exprSyntax)
    (H : J Γ (denoteAt V b d p₁) (denoteAt V b d p₂) (denoteAt V b d pT))
    (As : List LocalDecl) :
    J (As ++ Γ)
      (denoteAt V b (d + As.length) p₁)
      (denoteAt V b (d + As.length) p₂)
      (denoteAt V b (d + As.length) pT) := by
  have hw := TypedDefEq.weakN henv H (LiftCtx.zero As rfl)
  rw [place_weaken_under_binder (V := V) (b := b) (Nat.le_add_right d As.length) hwf₁ hsh₁,
      place_weaken_under_binder (V := V) (b := b) (Nat.le_add_right d As.length) hwf₂ hsh₂,
      place_weaken_under_binder (V := V) (b := b) (Nat.le_add_right d As.length) hwfT hshT]
  simpa [Nat.add_sub_cancel_left] using hw

/-- Single-binder corollary of `place_enter_binder_typed`. -/
theorem place_enter_one_binder_typed (henv : EnvClosed E eqs) {d : Nat}
    {p₁ p₂ pT : Place Node ExprHead}
    (hwf₁ : p₁.WF d) (hsh₁ : p₁.WellShaped exprSyntax)
    (hwf₂ : p₂.WF d) (hsh₂ : p₂.WellShaped exprSyntax)
    (hwfT : pT.WF d) (hshT : pT.WellShaped exprSyntax)
    (H : J Γ (denoteAt V b d p₁) (denoteAt V b d p₂) (denoteAt V b d pT))
    (decl : LocalDecl) :
    J (decl :: Γ)
      (denoteAt V b (d + 1) p₁)
      (denoteAt V b (d + 1) p₂)
      (denoteAt V b (d + 1) pT) :=
  place_enter_binder_typed henv hwf₁ hsh₁ hwf₂ hsh₂ hwfT hshT H [decl]

/-- O(1) beta substitution on `Expr` closures matches `Expr.inst`. -/
theorem place_clos_beta (d : Nat) (body : Node) (env : List (Place Node ExprHead))
    (orig : Nat) (a : Place Node ExprHead)
    (horig : orig ≤ d) (henv : ∀ q ∈ env, q.WF d)
    (hsh : ∀ q ∈ env, q.WellShaped exprSyntax) :
    (denoteAt V b (d + 1) (Place.enterBinders d 1 body env orig)).inst (denoteAt V b d a) 0 =
      denoteAt V b d (.clos body (a :: env) orig) := by
  rw [← exprSyntax_inst0_eq_inst]
  exact clos_beta_denote V b d body env orig a horig henv hsh

/-- Exposing a `.lam` closure agrees with `Place.enterBinders d 1` on its body. -/
theorem denoteAt_clos_lam (d : Nat) {lamNode domNode bodyNode : Node}
    {env : List (Place Node ExprHead)} {orig : Nat}
    (hlam : V.denoteNode b lamNode = .lam (V.denoteNode b domNode) (V.denoteNode b bodyNode))
    (horig : orig ≤ d) (henv : ∀ q ∈ env, q.WF d)
    (hsh : ∀ q ∈ env, q.WellShaped exprSyntax) :
    denoteAt V b d (.clos lamNode env orig) =
      .lam (denoteAt V b d (.clos domNode env orig))
        (denoteAt V b (d + 1) (Place.enterBinders d 1 bodyNode env orig)) := by
  rw [denoteAt_clos_eq_substAll, hlam, Expr.substAll, denoteAt_clos_eq_substAll]
  congr 1
  have hbody :
      denoteAt V b (d + 1) (Place.enterBinders d 1 bodyNode env orig) =
        (V.denoteNode b bodyNode).substAll (env.map (denoteAt V b d)) (d - orig) 1 := by
    simp only [Place.enterBinders, freshRigids, Nat.add_zero, List.singleton_append]
    rw [denoteAt_clos]
    refine (exprSyntax.subst_congr ?_ (V.denoteNode b bodyNode)).trans
      (exprSubst_substAllEnv (env.map (denoteAt V b d)) (d - orig) (V.denoteNode b bodyNode) 1)
    intro i
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, substAllEnv, Nat.zero_lt_one, ite_true]
      rw [denoteAt_rigid]
      simp [exprSyntax]
    | succ j =>
      simp only [List.getElem?_cons_succ, substAllEnv,
        Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le j)), ite_false,
        Nat.add_sub_cancel, List.getElem?_map, List.length_cons, List.length_map]
      cases hj : env[j]? with
      | some q =>
        dsimp only
        have hmem := List.mem_of_getElem? hj
        simpa [Expr.lift] using place_weaken_succ (V := V) (b := b) (henv q hmem) (hsh q hmem)
      | none =>
        have hge : env.length ≤ j := List.getElem?_eq_none_iff.mp hj
        dsimp only [Option.map_none, exprSyntax]
        congr 1
        omega
  exact hbody.symm

/-- Exposing a `.forallE` closure agrees with `Place.enterBinders d 1` on its body. -/
theorem denoteAt_clos_forallE (d : Nat) {piNode domNode bodyNode : Node}
    {env : List (Place Node ExprHead)} {orig : Nat}
    (hpi : V.denoteNode b piNode = .forallE (V.denoteNode b domNode) (V.denoteNode b bodyNode))
    (horig : orig ≤ d) (henv : ∀ q ∈ env, q.WF d)
    (hsh : ∀ q ∈ env, q.WellShaped exprSyntax) :
    denoteAt V b d (.clos piNode env orig) =
      .forallE (denoteAt V b d (.clos domNode env orig))
        (denoteAt V b (d + 1) (Place.enterBinders d 1 bodyNode env orig)) := by
  rw [denoteAt_clos_eq_substAll, hpi, Expr.substAll, denoteAt_clos_eq_substAll]
  congr 1
  have hbody :
      denoteAt V b (d + 1) (Place.enterBinders d 1 bodyNode env orig) =
        (V.denoteNode b bodyNode).substAll (env.map (denoteAt V b d)) (d - orig) 1 := by
    simp only [Place.enterBinders, freshRigids, Nat.add_zero, List.singleton_append]
    rw [denoteAt_clos]
    refine (exprSyntax.subst_congr ?_ (V.denoteNode b bodyNode)).trans
      (exprSubst_substAllEnv (env.map (denoteAt V b d)) (d - orig) (V.denoteNode b bodyNode) 1)
    intro i
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, substAllEnv, Nat.zero_lt_one, ite_true]
      rw [denoteAt_rigid]
      simp [exprSyntax]
    | succ j =>
      simp only [List.getElem?_cons_succ, substAllEnv,
        Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le j)), ite_false,
        Nat.add_sub_cancel, List.getElem?_map, List.length_cons, List.length_map]
      cases hj : env[j]? with
      | some q =>
        dsimp only
        have hmem := List.mem_of_getElem? hj
        simpa [Expr.lift] using place_weaken_succ (V := V) (b := b) (henv q hmem) (hsh q hmem)
      | none =>
        have hge : env.length ≤ j := List.getElem?_eq_none_iff.mp hj
        dsimp only [Option.map_none, exprSyntax]
        congr 1
        omega
  exact hbody.symm

/-- Typed λ-formation directly on `Place.enterBinders` (zero env shifting).
Supports distinct domain handles `dom₁` and `piDom` (e.g. in non-hash-consed
flat tables) whenever their closures denote the same domain type. -/
theorem place_lamDF {d : Nat} {lam₁ lam₂ dom₁ dom₂ body₁ body₂ piNode piDom piBody : Node}
    {env₁ env₂ envT : List (Place Node ExprHead)} {orig₁ orig₂ origT : Nat} {u : VLevel}
    (hlam₁ : V.denoteNode b lam₁ = .lam (V.denoteNode b dom₁) (V.denoteNode b body₁))
    (hlam₂ : V.denoteNode b lam₂ = .lam (V.denoteNode b dom₂) (V.denoteNode b body₂))
    (hpi : V.denoteNode b piNode = .forallE (V.denoteNode b piDom) (V.denoteNode b piBody))
    (heqDom : denoteAt V b d (.clos piDom envT origT) = denoteAt V b d (.clos dom₁ env₁ orig₁))
    (ho₁ : orig₁ ≤ d) (he₁ : ∀ q ∈ env₁, q.WF d) (hs₁ : ∀ q ∈ env₁, q.WellShaped exprSyntax)
    (ho₂ : orig₂ ≤ d) (he₂ : ∀ q ∈ env₂, q.WF d) (hs₂ : ∀ q ∈ env₂, q.WellShaped exprSyntax)
    (hoT : origT ≤ d) (heT : ∀ q ∈ envT, q.WF d) (hsT : ∀ q ∈ envT, q.WellShaped exprSyntax)
    (hdom : J Γ (denoteAt V b d (.clos dom₁ env₁ orig₁))
      (denoteAt V b d (.clos dom₂ env₂ orig₂)) (.sort u))
    (hbody : J (.cdecl (denoteAt V b d (.clos dom₁ env₁ orig₁)) :: Γ)
      (denoteAt V b (d + 1) (Place.enterBinders d 1 body₁ env₁ orig₁))
      (denoteAt V b (d + 1) (Place.enterBinders d 1 body₂ env₂ orig₂))
      (denoteAt V b (d + 1) (Place.enterBinders d 1 piBody envT origT))) :
    J Γ (denoteAt V b d (.clos lam₁ env₁ orig₁))
      (denoteAt V b d (.clos lam₂ env₂ orig₂))
      (denoteAt V b d (.clos piNode envT origT)) := by
  rw [denoteAt_clos_lam (V := V) (b := b) d hlam₁ ho₁ he₁ hs₁,
      denoteAt_clos_lam (V := V) (b := b) d hlam₂ ho₂ he₂ hs₂,
      denoteAt_clos_forallE (V := V) (b := b) d hpi hoT heT hsT,
      heqDom]
  exact .lamDF hdom hbody

/-- Typed Π-formation directly on `Place.enterBinders` (zero env shifting). -/
theorem place_forallEDF {d : Nat} {pi₁ pi₂ dom₁ dom₂ body₁ body₂ : Node}
    {env₁ env₂ : List (Place Node ExprHead)} {orig₁ orig₂ : Nat} {u v : VLevel}
    (hpi₁ : V.denoteNode b pi₁ = .forallE (V.denoteNode b dom₁) (V.denoteNode b body₁))
    (hpi₂ : V.denoteNode b pi₂ = .forallE (V.denoteNode b dom₂) (V.denoteNode b body₂))
    (ho₁ : orig₁ ≤ d) (he₁ : ∀ q ∈ env₁, q.WF d) (hs₁ : ∀ q ∈ env₁, q.WellShaped exprSyntax)
    (ho₂ : orig₂ ≤ d) (he₂ : ∀ q ∈ env₂, q.WF d) (hs₂ : ∀ q ∈ env₂, q.WellShaped exprSyntax)
    (hdom : J Γ (denoteAt V b d (.clos dom₁ env₁ orig₁))
      (denoteAt V b d (.clos dom₂ env₂ orig₂)) (.sort u))
    (hbody : J (.cdecl (denoteAt V b d (.clos dom₁ env₁ orig₁)) :: Γ)
      (denoteAt V b (d + 1) (Place.enterBinders d 1 body₁ env₁ orig₁))
      (denoteAt V b (d + 1) (Place.enterBinders d 1 body₂ env₂ orig₂))
      (.sort v)) :
    J Γ (denoteAt V b d (.clos pi₁ env₁ orig₁))
      (denoteAt V b d (.clos pi₂ env₂ orig₂))
      (.sort (.imax u v)) := by
  rw [denoteAt_clos_forallE (V := V) (b := b) d hpi₁ ho₁ he₁ hs₁,
      denoteAt_clos_forallE (V := V) (b := b) d hpi₂ ho₂ he₂ hs₂]
  exact .forallEDF hdom hbody

/-! ## 5. O(1) binder substitution and `openLayer` Π-inversion -/

/-- Replace the innermost entered binder slot (`env[0]`) of a 1-binder closure
place with `xPlace` in O(1), without walking or materializing the body. -/
def substBinder0 {Node H : Type} (xPlace : Place Node H) : Place Node H → Place Node H
  | .clos body (_ :: env) orig => .clos body (xPlace :: env) orig
  | p => p

@[simp] theorem substBinder0_enterBinders_one {Node H : Type} (d : Nat) (body : Node)
    (env : List (Place Node H)) (orig : Nat) (xPlace : Place Node H) :
    substBinder0 xPlace (Place.enterBinders d 1 body env orig) =
      .clos body (xPlace :: env) orig := rfl

/-- Inversion on `openLayer`: any 1-binder child `(1, cod)` exposed from a valid
place `p` at depth `d` — even after chasing arbitrary `env` indirections — must
be of the form `Place.enterBinders d 1 body env orig` with `orig ≤ d` and `env`
valid at depth `d`. -/
theorem openLayer_mem_binder1 {d : Nat} {p : Place Node ExprHead}
    (hp : p.Valid exprSyntax d)
    {head : ExprHead} {fs : List (Nat × Place Node ExprHead)}
    (hopen : openLayer V b d p = .op head fs)
    {cod : Place Node ExprHead} (hmem : (1, cod) ∈ fs) :
    ∃ (body : Node) (env : List (Place Node ExprHead)) (orig : Nat),
      orig ≤ d ∧ (∀ q ∈ env, q.Valid exprSyntax d) ∧
      cod = Place.enterBinders d 1 body env orig := by
  induction hn : sizeOf p using Nat.strongRecOn generalizing p fs with
  | ind n ih =>
    cases p with
    | rigid _ =>
      rw [openLayer] at hopen
      cases hopen
    | app h args =>
      rw [openLayer] at hopen
      cases hopen
      obtain ⟨a, _, heq⟩ := List.mem_map.mp hmem
      cases heq
    | clos node env orig =>
      have hwf : orig ≤ d ∧ ∀ q ∈ env, q.WF d := by
        simpa only [Place.Valid, Place.wf_clos] using hp.1
      have hsh : ∀ q ∈ env, q.WellShaped exprSyntax := by
        simpa only [Place.Valid, Place.wellShaped_clos] using hp.2
      rw [openLayer] at hopen
      cases hV : V.inspect b node with
      | bvar i =>
        rw [hV] at hopen
        dsimp only at hopen
        by_cases hi : i < env.length
        · rw [dite_eq_left hi] at hopen
          have hmem_env := List.getElem_mem hi
          have hlt : sizeOf env[i] < n := by
            have := List.sizeOf_lt_of_mem hmem_env
            simp only [Place.clos.sizeOf_spec] at hn
            omega
          exact ih _ hlt ⟨hwf.2 env[i] hmem_env, hsh env[i] hmem_env⟩ hopen hmem rfl
        · rw [dite_eq_right hi] at hopen
          cases hopen
      | op h fields =>
        rw [hV] at hopen
        cases hopen
        obtain ⟨⟨k, body⟩, _, heq⟩ := List.mem_map.mp hmem
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        exact ⟨body, env, orig, hwf.1, fun q hq => ⟨hwf.2 q hq, hsh q hq⟩, rfl⟩

/-- Beta instantiation of any 1-binder child exposed by `openLayer` coincides with
O(1) `substBinder0`. -/
theorem denoteAt_substBinder0_of_openLayer {d : Nat} {p : Place Node ExprHead}
    (hp : p.Valid exprSyntax d)
    {head : ExprHead} {fs : List (Nat × Place Node ExprHead)}
    (hopen : openLayer V b d p = .op head fs)
    {cod : Place Node ExprHead} (hmem : (1, cod) ∈ fs)
    (xPlace : Place Node ExprHead) :
    (denoteAt V b (d + 1) cod).inst (denoteAt V b d xPlace) 0 =
      denoteAt V b d (substBinder0 xPlace cod) := by
  obtain ⟨body, env, orig, horig, henv, rfl⟩ := openLayer_mem_binder1 hp hopen hmem
  rw [substBinder0_enterBinders_one]
  exact place_clos_beta d body env orig xPlace horig
    (fun q hq => (henv q hq).1) (fun q hq => (henv q hq).2)

/-- `substBinder0` preserves `Place.Valid` when substituting a valid argument
into a 1-binder child exposed by `openLayer` (enabling chained spine checking). -/
theorem substBinder0_valid_of_openLayer {d : Nat} {p : Place Node ExprHead}
    (hp : p.Valid exprSyntax d)
    {head : ExprHead} {fs : List (Nat × Place Node ExprHead)}
    (hopen : openLayer V b d p = .op head fs)
    {cod : Place Node ExprHead} (hmem : (1, cod) ∈ fs)
    {xPlace : Place Node ExprHead} (hxValid : xPlace.Valid exprSyntax d) :
    (substBinder0 xPlace cod).Valid exprSyntax d := by
  obtain ⟨body, env, orig, horig, henv, rfl⟩ := openLayer_mem_binder1 hp hopen hmem
  rw [substBinder0_enterBinders_one]
  refine ⟨?_, ?_⟩
  · rw [Place.wf_clos]
    refine ⟨horig, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | htail
    · exact hxValid.1
    · exact (henv q htail).1
  · rw [Place.wellShaped_clos]
    intro q hq
    rcases List.mem_cons.mp hq with rfl | htail
    · exact hxValid.2
    · exact (henv q htail).2

/-- Denotation of a valid place whose exposed layer is `.forallE`. -/
theorem denoteAt_eq_forallE_of_openLayer {d : Nat}
    {piPlace domPlace codPlace : Place Node ExprHead}
    (hpiValid : piPlace.Valid exprSyntax d)
    (hopen : openLayer V b d piPlace = .op .forallE [(0, domPlace), (1, codPlace)]) :
    denoteAt V b d piPlace =
      .forallE (denoteAt V b d domPlace) (denoteAt V b (d + 1) codPlace) := by
  apply exprSyntax.split_injective
  rw [← openLayer_denoteAt V b d hpiValid.1 hpiValid.2, hopen]
  rfl

/-! ## 6. Typed directional cast on `Place`s (`Check.Lift`-parameterized) -/

/-- **Typed directional cast on places (`Check.Lift` contract):**
Given a typing of `x` at `inferredPlace` and any `Place`-level conversion
checker `convCheck` sound for `Check.Lift` (satisfied uniformly by `eqPlaceAt`,
`Check.conv`, their disjunction `eqOrCheckConvPlace`, and sort-typed
definitional equality via `Check.Lift.of_sort`), `convCheck inferredPlace
expectedPlace = true` casts `x` to `expectedPlace` without materializing either
place. -/
theorem place_cast_sound {d : Nat}
    (convCheck : Place Node ExprHead → Place Node ExprHead → Bool)
    (convSound : ∀ p q, p.Valid exprSyntax d → q.Valid exprSyntax d →
      convCheck p q = true → L Γ (denoteAt V b d p) (denoteAt V b d q))
    {x : Expr} {inferredPlace expectedPlace : Place Node ExprHead}
    (hinf : inferredPlace.Valid exprSyntax d)
    (hexp : expectedPlace.Valid exprSyntax d)
    (child : J Γ x x (denoteAt V b d inferredPlace))
    (hconv : convCheck inferredPlace expectedPlace = true) :
    J Γ x x (denoteAt V b d expectedPlace) :=
  convSound inferredPlace expectedPlace hinf hexp hconv x x child

/-- Unconditional-oracle variant of `place_cast_sound` (for checkers whose
`Check.Lift` soundness needs no validity preconditions). -/
theorem place_cast_sound_uncond {d : Nat}
    (convCheck : Place Node ExprHead → Place Node ExprHead → Bool)
    (convSound : ∀ p q, convCheck p q = true →
      L Γ (denoteAt V b d p) (denoteAt V b d q))
    {x : Expr} {inferredPlace expectedPlace : Place Node ExprHead}
    (child : J Γ x x (denoteAt V b d inferredPlace))
    (hconv : convCheck inferredPlace expectedPlace = true) :
    J Γ x x (denoteAt V b d expectedPlace) :=
  convSound inferredPlace expectedPlace hconv x x child

/-- Sort-typed definitional-equality wrapper around `place_cast_sound` (via
`Check.Lift.of_sort`). -/
theorem place_cast_sound_defeq {d : Nat}
    (convCheck : Place Node ExprHead → Place Node ExprHead → Bool)
    (convSound : ∀ p q, p.Valid exprSyntax d → q.Valid exprSyntax d →
      convCheck p q = true →
        ∃ u, J Γ (denoteAt V b d p) (denoteAt V b d q) (.sort u))
    {x : Expr} {inferredPlace expectedPlace : Place Node ExprHead}
    (hinf : inferredPlace.Valid exprSyntax d)
    (hexp : expectedPlace.Valid exprSyntax d)
    (child : J Γ x x (denoteAt V b d inferredPlace))
    (hconv : convCheck inferredPlace expectedPlace = true) :
    J Γ x x (denoteAt V b d expectedPlace) :=
  place_cast_sound convCheck
    (fun p q hp hq hc => let ⟨_, hdeq⟩ := convSound p q hp hq hc; Check.Lift.of_sort hdeq)
    hinf hexp child hconv

/-- Fixed-universe specialization of `place_cast_sound_defeq`. -/
theorem place_cast_sound_at {d : Nat} {u : VLevel}
    (convCheck : Place Node ExprHead → Place Node ExprHead → Bool)
    (convSound : ∀ p q, p.Valid exprSyntax d → q.Valid exprSyntax d →
      convCheck p q = true →
        J Γ (denoteAt V b d p) (denoteAt V b d q) (.sort u))
    {x : Expr} {inferredPlace expectedPlace : Place Node ExprHead}
    (hinf : inferredPlace.Valid exprSyntax d)
    (hexp : expectedPlace.Valid exprSyntax d)
    (child : J Γ x x (denoteAt V b d inferredPlace))
    (hconv : convCheck inferredPlace expectedPlace = true) :
    J Γ x x (denoteAt V b d expectedPlace) :=
  place_cast_sound_defeq convCheck (fun p q hp hq hc => ⟨u, convSound p q hp hq hc⟩)
    hinf hexp child hconv

/-- **Typed directional cast on dependent application through `openLayer`:**
Handles arbitrary valid Π-places `piPlace` — including polymorphic Π-types
revealed through arbitrary `env` indirections — exposing `(domPlace, codPlace)`
via `openLayer`, casting the child via `Check.Lift`, and extending the codomain
closure environment in O(1) via `substBinder0 xPlace codPlace`. -/
theorem place_consume_cast_openLayer {d : Nat}
    (convCheck : Place Node ExprHead → Place Node ExprHead → Bool)
    (convSound : ∀ p q, p.Valid exprSyntax d → q.Valid exprSyntax d →
      convCheck p q = true → L Γ (denoteAt V b d p) (denoteAt V b d q))
    {a x : Expr} {piPlace domPlace codPlace inferredType xPlace : Place Node ExprHead}
    (hpiValid : piPlace.Valid exprSyntax d)
    (hopen : openLayer V b d piPlace = .op .forallE [(0, domPlace), (1, codPlace)])
    (hinf : inferredType.Valid exprSyntax d)
    (hx : denoteAt V b d xPlace = x)
    (parent : J Γ a a (denoteAt V b d piPlace))
    (child : J Γ x x (denoteAt V b d inferredType))
    (hconv : convCheck inferredType domPlace = true) :
    J Γ (.app a x) (.app a x) (denoteAt V b d (substBinder0 xPlace codPlace)) := by
  have hdomValid : domPlace.Valid exprSyntax d :=
    ⟨by simpa using openLayer_wf V b d hpiValid.1 (0, domPlace) (by rw [hopen, NodeForm.fields]; simp),
      openLayer_wellShaped V b d hpiValid.2 (0, domPlace) (by rw [hopen, NodeForm.fields]; simp)⟩
  have childCast : J Γ x x (denoteAt V b d domPlace) :=
    place_cast_sound convCheck convSound hinf hdomValid child hconv
  rw [denoteAt_eq_forallE_of_openLayer hpiValid hopen] at parent
  have happ := TypedDefEq.appDF parent childCast
  have hcod : (denoteAt V b (d + 1) codPlace).inst x 0 =
      denoteAt V b d (substBinder0 xPlace codPlace) := by
    rw [← hx]
    exact denoteAt_substBinder0_of_openLayer hpiValid hopen (by simp) xPlace
  rw [hcod] at happ
  exact happ

/-- Sort-typed definitional-equality wrapper around `place_consume_cast_openLayer`. -/
theorem place_consume_cast_openLayer_defeq {d : Nat}
    (convCheck : Place Node ExprHead → Place Node ExprHead → Bool)
    (convSound : ∀ p q, p.Valid exprSyntax d → q.Valid exprSyntax d →
      convCheck p q = true →
        ∃ u, J Γ (denoteAt V b d p) (denoteAt V b d q) (.sort u))
    {a x : Expr} {piPlace domPlace codPlace inferredType xPlace : Place Node ExprHead}
    (hpiValid : piPlace.Valid exprSyntax d)
    (hopen : openLayer V b d piPlace = .op .forallE [(0, domPlace), (1, codPlace)])
    (hinf : inferredType.Valid exprSyntax d)
    (hx : denoteAt V b d xPlace = x)
    (parent : J Γ a a (denoteAt V b d piPlace))
    (child : J Γ x x (denoteAt V b d inferredType))
    (hconv : convCheck inferredType domPlace = true) :
    J Γ (.app a x) (.app a x) (denoteAt V b d (substBinder0 xPlace codPlace)) :=
  place_consume_cast_openLayer convCheck
    (fun p q hp hq hc => let ⟨_, hdeq⟩ := convSound p q hp hq hc; Check.Lift.of_sort hdeq)
    hpiValid hopen hinf hx parent child hconv

/-- **Typed directional cast on dependent application (generic backing):**
Strictly generalizes `SuspendedEvidence.consume` to arbitrary `Backing exprSyntax B Node`
(including flat `Array` / file-offset tables), arbitrary nested `Place` environments,
and any `Check.Lift`-sound `Place`-level conversion check, extending the codomain
closure environment in O(1) (`xPlace :: env`) without instantiating `nodeB`. -/
theorem place_consume_cast_backing {d : Nat}
    (convCheck : Place Node ExprHead → Place Node ExprHead → Bool)
    (convSound : ∀ p q, p.Valid exprSyntax d → q.Valid exprSyntax d →
      convCheck p q = true → L Γ (denoteAt V b d p) (denoteAt V b d q))
    {a x : Expr} {piNode nodeA nodeB : Node}
    {env : List (Place Node ExprHead)} {orig : Nat}
    {inferredType xPlace : Place Node ExprHead}
    (hpi : V.denoteNode b piNode = .forallE (V.denoteNode b nodeA) (V.denoteNode b nodeB))
    (hinf : inferredType.Valid exprSyntax d)
    (hdomValid : (Place.clos nodeA env orig).Valid exprSyntax d)
    (hx : denoteAt V b d xPlace = x)
    (parent : J Γ a a (denoteAt V b d (.clos piNode env orig)))
    (child : J Γ x x (denoteAt V b d inferredType))
    (hconv : convCheck inferredType (.clos nodeA env orig) = true) :
    J Γ (.app a x) (.app a x) (denoteAt V b d (.clos nodeB (xPlace :: env) orig)) := by
  have childCast : J Γ x x (denoteAt V b d (.clos nodeA env orig)) :=
    place_cast_sound convCheck convSound hinf hdomValid child hconv
  rw [denoteAt_clos_eq_substAll, hpi, Expr.substAll] at parent
  rw [denoteAt_clos_eq_substAll] at childCast
  have happ := TypedDefEq.appDF parent childCast
  rw [denoteAt_clos_eq_substAll, List.map_cons, hx, Expr.substAll_cons]
  exact happ

/-- Sort-typed definitional-equality wrapper around `place_consume_cast_backing`. -/
theorem place_consume_cast_backing_defeq {d : Nat}
    (convCheck : Place Node ExprHead → Place Node ExprHead → Bool)
    (convSound : ∀ p q, p.Valid exprSyntax d → q.Valid exprSyntax d →
      convCheck p q = true →
        ∃ u, J Γ (denoteAt V b d p) (denoteAt V b d q) (.sort u))
    {a x : Expr} {piNode nodeA nodeB : Node}
    {env : List (Place Node ExprHead)} {orig : Nat}
    {inferredType xPlace : Place Node ExprHead}
    (hpi : V.denoteNode b piNode = .forallE (V.denoteNode b nodeA) (V.denoteNode b nodeB))
    (hinf : inferredType.Valid exprSyntax d)
    (hdomValid : (Place.clos nodeA env orig).Valid exprSyntax d)
    (hx : denoteAt V b d xPlace = x)
    (parent : J Γ a a (denoteAt V b d (.clos piNode env orig)))
    (child : J Γ x x (denoteAt V b d inferredType))
    (hconv : convCheck inferredType (.clos nodeA env orig) = true) :
    J Γ (.app a x) (.app a x) (denoteAt V b d (.clos nodeB (xPlace :: env) orig)) :=
  place_consume_cast_backing convCheck
    (fun p q hp hq hc => let ⟨_, hdeq⟩ := convSound p q hp hq hc; Check.Lift.of_sort hdeq)
    hpi hinf hdomValid hx parent child hconv

/-- Backing-inspection variant of `place_consume_cast_backing`: reads the Π-node
components directly through `V.inspect b piNode` without decoding `piNode`. -/
theorem place_consume_cast_inspect {d : Nat}
    (convCheck : Place Node ExprHead → Place Node ExprHead → Bool)
    (convSound : ∀ p q, p.Valid exprSyntax d → q.Valid exprSyntax d →
      convCheck p q = true → L Γ (denoteAt V b d p) (denoteAt V b d q))
    {a x : Expr} {piNode nodeA nodeB : Node}
    {env : List (Place Node ExprHead)} {orig : Nat}
    {inferredType xPlace : Place Node ExprHead}
    (hinsp : V.inspect b piNode = .op .forallE [(0, nodeA), (1, nodeB)])
    (hinf : inferredType.Valid exprSyntax d)
    (hdomValid : (Place.clos nodeA env orig).Valid exprSyntax d)
    (hx : denoteAt V b d xPlace = x)
    (parent : J Γ a a (denoteAt V b d (.clos piNode env orig)))
    (child : J Γ x x (denoteAt V b d inferredType))
    (hconv : convCheck inferredType (.clos nodeA env orig) = true) :
    J Γ (.app a x) (.app a x) (denoteAt V b d (.clos nodeB (xPlace :: env) orig)) := by
  have hpi : V.denoteNode b piNode = .forallE (V.denoteNode b nodeA) (V.denoteNode b nodeB) := by
    apply exprSyntax.split_injective
    have hs := V.inspect_sound b piNode
    rw [hinsp] at hs
    exact hs.symm
  exact place_consume_cast_backing convCheck convSound hpi hinf hdomValid hx parent child hconv

/-- Sort-typed definitional-equality wrapper around `place_consume_cast_inspect`. -/
theorem place_consume_cast_inspect_defeq {d : Nat}
    (convCheck : Place Node ExprHead → Place Node ExprHead → Bool)
    (convSound : ∀ p q, p.Valid exprSyntax d → q.Valid exprSyntax d →
      convCheck p q = true →
        ∃ u, J Γ (denoteAt V b d p) (denoteAt V b d q) (.sort u))
    {a x : Expr} {piNode nodeA nodeB : Node}
    {env : List (Place Node ExprHead)} {orig : Nat}
    {inferredType xPlace : Place Node ExprHead}
    (hinsp : V.inspect b piNode = .op .forallE [(0, nodeA), (1, nodeB)])
    (hinf : inferredType.Valid exprSyntax d)
    (hdomValid : (Place.clos nodeA env orig).Valid exprSyntax d)
    (hx : denoteAt V b d xPlace = x)
    (parent : J Γ a a (denoteAt V b d (.clos piNode env orig)))
    (child : J Γ x x (denoteAt V b d inferredType))
    (hconv : convCheck inferredType (.clos nodeA env orig) = true) :
    J Γ (.app a x) (.app a x) (denoteAt V b d (.clos nodeB (xPlace :: env) orig)) :=
  place_consume_cast_inspect convCheck
    (fun p q hp hq hc => let ⟨_, hdeq⟩ := convSound p q hp hq hc; Check.Lift.of_sort hdeq)
    hinsp hinf hdomValid hx parent child hconv

/-- **Typed directional cast on `Expr` closures (`place_consume_cast`):**
Direct generalization of `SuspendedEvidence.consume` from syntactic
`Image.consistent` to any `Check.Lift`-sound `Place`-level conversion check,
extending the closure environment in O(1) (`xPlace :: env`) without instantiating `B`. -/
theorem place_consume_cast {d : Nat}
    (convCheck : Place Expr ExprHead → Place Expr ExprHead → Bool)
    (convSound : ∀ p q, p.Valid exprSyntax d → q.Valid exprSyntax d →
      convCheck p q = true →
        L Γ (denoteAt exprBacking () d p) (denoteAt exprBacking () d q))
    {a x A B : Expr} {env : List (Place Expr ExprHead)} {orig : Nat}
    {inferredType xPlace : Place Expr ExprHead}
    (hinf : inferredType.Valid exprSyntax d)
    (hdomValid : (Place.clos A env orig).Valid exprSyntax d)
    (hx : denoteAt exprBacking () d xPlace = x)
    (parent : J Γ a a (denoteAt exprBacking () d (.clos (.forallE A B) env orig)))
    (child : J Γ x x (denoteAt exprBacking () d inferredType))
    (hconv : convCheck inferredType (.clos A env orig) = true) :
    J Γ (.app a x) (.app a x) (denoteAt exprBacking () d (.clos B (xPlace :: env) orig)) :=
  place_consume_cast_backing (V := exprBacking) (b := ())
    convCheck convSound rfl hinf hdomValid hx parent child hconv

/-- Sort-typed definitional-equality wrapper around `place_consume_cast`. -/
theorem place_consume_cast_defeq {d : Nat}
    (convCheck : Place Expr ExprHead → Place Expr ExprHead → Bool)
    (convSound : ∀ p q, p.Valid exprSyntax d → q.Valid exprSyntax d →
      convCheck p q = true →
        ∃ u, J Γ (denoteAt exprBacking () d p) (denoteAt exprBacking () d q) (.sort u))
    {a x A B : Expr} {env : List (Place Expr ExprHead)} {orig : Nat}
    {inferredType xPlace : Place Expr ExprHead}
    (hinf : inferredType.Valid exprSyntax d)
    (hdomValid : (Place.clos A env orig).Valid exprSyntax d)
    (hx : denoteAt exprBacking () d xPlace = x)
    (parent : J Γ a a (denoteAt exprBacking () d (.clos (.forallE A B) env orig)))
    (child : J Γ x x (denoteAt exprBacking () d inferredType))
    (hconv : convCheck inferredType (.clos A env orig) = true) :
    J Γ (.app a x) (.app a x) (denoteAt exprBacking () d (.clos B (xPlace :: env) orig)) :=
  place_consume_cast convCheck
    (fun p q hp hq hc => let ⟨_, hdeq⟩ := convSound p q hp hq hc; Check.Lift.of_sort hdeq)
    hinf hdomValid hx parent child hconv

/-- **Lift of `SuspendedEvidence.pending_child` to directional `Place` cast:**
A checked suspended application evidence node (`Suspended.issue`) can be consumed
by a parent Π-closure across any `Check.Lift`-sound `Place`-level conversion,
rather than only syntactic `Images.machine.agrees`. -/
theorem place_pending_child_cast {d arity budget : Nat}
    (convCheck : Place Expr ExprHead → Place Expr ExprHead → Bool)
    (convSound : ∀ p q, p.Valid exprSyntax d → q.Valid exprSyntax d →
      convCheck p q = true →
        L Γ (denoteAt exprBacking () d p) (denoteAt exprBacking () d q))
    {a f T x R A B : Expr} {xs : Suspended.Premises} {type : Suspended.Image}
    {env : List (Place Expr ExprHead)} {orig : Nat} {xPlace : Place Expr ExprHead}
    (hdomValid : (Place.clos A env orig).Valid exprSyntax d)
    (hx : denoteAt exprBacking () d xPlace = x)
    (parent : J Γ a a (denoteAt exprBacking () d (.clos (.forallE A B) env orig)))
    (fn : J Γ f f T)
    (args : ∀ p ∈ xs, J Γ p.1 p.1 p.2.value)
    (accepted : Suspended.issue arity budget f T xs x R = some type)
    (hconv : convCheck (placeOfImage type d) (.clos A env orig) = true) :
    J Γ (.app a x) (.app a x) (denoteAt exprBacking () d (.clos B (xPlace :: env) orig)) := by
  have hchild : J Γ x x (denoteAt exprBacking () d (placeOfImage type d)) := by
    rw [denoteAt_placeOfImage]
    exact Suspended.typed fn args accepted
  exact place_consume_cast convCheck convSound
    ⟨placeOfImage_wf type d, placeOfImage_wellShaped type d⟩
    hdomValid hx parent hchild hconv

/-- Sort-typed definitional-equality wrapper around `place_pending_child_cast`. -/
theorem place_pending_child_cast_defeq {d arity budget : Nat}
    (convCheck : Place Expr ExprHead → Place Expr ExprHead → Bool)
    (convSound : ∀ p q, p.Valid exprSyntax d → q.Valid exprSyntax d →
      convCheck p q = true →
        ∃ u, J Γ (denoteAt exprBacking () d p) (denoteAt exprBacking () d q) (.sort u))
    {a f T x R A B : Expr} {xs : Suspended.Premises} {type : Suspended.Image}
    {env : List (Place Expr ExprHead)} {orig : Nat} {xPlace : Place Expr ExprHead}
    (hdomValid : (Place.clos A env orig).Valid exprSyntax d)
    (hx : denoteAt exprBacking () d xPlace = x)
    (parent : J Γ a a (denoteAt exprBacking () d (.clos (.forallE A B) env orig)))
    (fn : J Γ f f T)
    (args : ∀ p ∈ xs, J Γ p.1 p.1 p.2.value)
    (accepted : Suspended.issue arity budget f T xs x R = some type)
    (hconv : convCheck (placeOfImage type d) (.clos A env orig) = true) :
    J Γ (.app a x) (.app a x) (denoteAt exprBacking () d (.clos B (xPlace :: env) orig)) :=
  place_pending_child_cast convCheck
    (fun p q hp hq hc => let ⟨_, hdeq⟩ := convSound p q hp hq hc; Check.Lift.of_sort hdeq)
    hdomValid hx parent fn args accepted hconv

/-- Syntactic `eqPlaceAt` is a genuine specialization of `place_consume_cast_backing`
via `eqPlaceAt_iff` and `Check.Lift.refl`. -/
theorem place_consume_eqPlaceAt {d : Nat}
    {a x : Expr} {piNode nodeA nodeB : Node}
    {env : List (Place Node ExprHead)} {orig : Nat}
    {inferredType xPlace : Place Node ExprHead}
    (hpi : V.denoteNode b piNode = .forallE (V.denoteNode b nodeA) (V.denoteNode b nodeB))
    (hinf : inferredType.Valid exprSyntax d)
    (hdomValid : (Place.clos nodeA env orig).Valid exprSyntax d)
    (hx : denoteAt V b d xPlace = x)
    (parent : J Γ a a (denoteAt V b d (.clos piNode env orig)))
    (child : J Γ x x (denoteAt V b d inferredType))
    (heq : eqPlaceAt V b d inferredType d (.clos nodeA env orig) = true) :
    J Γ (.app a x) (.app a x) (denoteAt V b d (.clos nodeB (xPlace :: env) orig)) :=
  place_consume_cast_backing
    (fun p q => eqPlaceAt V b d p d q)
    (fun p q hp hq h => by
      rw [(eqPlaceAt_iff V b hp.1 hp.2 hq.1 hq.2).mp h]
      exact Check.Lift.refl _)
    hpi hinf hdomValid hx parent child heq

/-- Adapter exposing `Check.conv` on `Place` denotations as a boolean oracle. -/
def checkConvPlace (V : Backing exprSyntax B Node) (b : B) (d : Nat)
    (rec : Check.Task → Check.Res Expr) (Γ : List LocalDecl)
    (p q : Place Node ExprHead) : Bool :=
  match Check.conv rec Γ (denoteAt V b d p) (denoteAt V b d q) with
  | .ok () => true
  | _ => false

/-- Fast-path syntactic `eqPlaceAt` disjoined with kernel `Check.conv`. -/
def eqOrCheckConvPlace (V : Backing exprSyntax B Node) (b : B) (d : Nat)
    (rec : Check.Task → Check.Res Expr) (Γ : List LocalDecl)
    (p q : Place Node ExprHead) : Bool :=
  eqPlaceAt V b d p d q || checkConvPlace V b d rec Γ p q

theorem checkConvPlace_sound (rec : Check.Task → Check.Res Expr)
    (hrec : Check.ResSound ext pg E eqs U safety rec) {d : Nat}
    (p q : Place Node ExprHead) (h : checkConvPlace V b d rec Γ p q = true) :
    L Γ (denoteAt V b d p) (denoteAt V b d q) := by
  unfold checkConvPlace at h
  cases hc : Check.conv rec Γ (denoteAt V b d p) (denoteAt V b d q) with
  | ok u =>
    cases u
    exact Check.conv_sound hrec hc
  | no => rw [hc] at h; cases h
  | out => rw [hc] at h; cases h

/-- Both `eqPlaceAt` and `Check.conv` — and their disjunction `eqOrCheckConvPlace` —
satisfy the `Check.Lift` contract of `place_cast_sound` and `place_consume_cast_*`. -/
theorem eqOrCheckConvPlace_sound (rec : Check.Task → Check.Res Expr)
    (hrec : Check.ResSound ext pg E eqs U safety rec) {d : Nat}
    (p q : Place Node ExprHead) (hp : p.Valid exprSyntax d) (hq : q.Valid exprSyntax d)
    (h : eqOrCheckConvPlace V b d rec Γ p q = true) :
    L Γ (denoteAt V b d p) (denoteAt V b d q) := by
  rcases Bool.or_eq_true_iff.mp h with heq | hconv
  · rw [(eqPlaceAt_iff V b hp.1 hp.2 hq.1 hq.2).mp heq]
    exact Check.Lift.refl _
  · exact checkConvPlace_sound rec hrec p q hconv

end Typing

/-! ## 6. Concrete positive and negative controls -/

namespace Controls

/-- `(fun (X : Type) => X) Prop` — β-convertible to `Prop`, but syntactically
distinct from `Prop`. -/
def betaPropExpr : Expr :=
  .app (.lam (.sort (.succ .zero)) (.bvar 0)) (.sort .zero)

/-- `Prop`. -/
def propExpr : Expr := .sort .zero

/-- Polymorphic identity on proofs: `fun (p : Prop) (h : p) => h : (p : Prop) → p → p`. -/
def propIdFn : Expr := .lam (.sort .zero) (.lam (.bvar 0) (.bvar 0))

/-- Open context with one proposition hypothesis `P : Prop` (depth `d = 1`). -/
def onePropCtx : List LocalDecl := [.cdecl (.sort .zero)]

/-- A concrete, zero-materialization `Place`-level conversion check recognizing
the β-redex `(fun (X : Type) => X) Prop ≡ Prop` purely via `openLayer`
(works uniformly over every `Backing exprSyntax B Node`). -/
def betaIdPropCheck {B Node : Type} (V : Backing exprSyntax B Node) (b : B) (d : Nat)
    (p q : Place Node ExprHead) : Bool :=
  match openLayer V b d p, openLayer V b d q with
  | .op .app [(0, f), (0, a)], .op (.sort uq) [] =>
    if uq == .zero then
      match openLayer V b d f, openLayer V b d a with
      | .op .lam [(0, dom), (1, body)], .op (.sort ua) [] =>
        if ua == .zero then
          match openLayer V b d dom, openLayer V b (d + 1) body with
          | .op (.sort ud) [], .bvar 0 => ud == .succ .zero
          | _, _ => false
        else false
      | _, _ => false
    else false
  | _, _ => false

private theorem denoteAt_eq_of_openLayer {B Node : Type} (V : Backing exprSyntax B Node)
    (b : B) {d : Nat} {p : Place Node ExprHead} (hv : p.Valid exprSyntax d)
    {e : Expr} (h : (openLayer V b d p).mapWithBinders (fun k c => denoteAt V b (d + k) c) =
      exprSplit e) :
    denoteAt V b d p = e := by
  apply exprSyntax.split_injective
  rw [← openLayer_denoteAt V b d hv.1 hv.2]
  exact h

/-- `betaIdPropCheck` is sound for `TypedDefEq` in every environment, context,
and backing store, without ever materializing either `Place`. -/
theorem betaIdPropCheck_sound {B Node : Type} (V : Backing exprSyntax B Node) (b : B) (d : Nat)
    {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {Γ : List LocalDecl}
    (p q : Place Node ExprHead) (hp : p.Valid exprSyntax d) (hq : q.Valid exprSyntax d)
    (hchk : betaIdPropCheck V b d p q = true) :
    ∃ u, TypedDefEq ext pg E eqs U safety Γ
      (denoteAt V b d p) (denoteAt V b d q) (.sort u) := by
  unfold betaIdPropCheck at hchk
  split at hchk
  · rename_i f a uq hlp hlq
    split at hchk
    · rename_i huq
      have huq' : uq = .zero := by simpa [beq_iff_eq] using huq
      subst huq'
      have hfValid : f.Valid exprSyntax d :=
        ⟨by simpa using openLayer_wf V b d hp.1 (0, f) (by rw [hlp, NodeForm.fields]; simp),
          openLayer_wellShaped V b d hp.2 (0, f) (by rw [hlp, NodeForm.fields]; simp)⟩
      have haValid : a.Valid exprSyntax d :=
        ⟨by simpa using openLayer_wf V b d hp.1 (0, a) (by rw [hlp, NodeForm.fields]; simp),
          openLayer_wellShaped V b d hp.2 (0, a) (by rw [hlp, NodeForm.fields]; simp)⟩
      split at hchk
      · rename_i dom body ua hlf hla
        split at hchk
        · rename_i hua
          have hua' : ua = .zero := by simpa [beq_iff_eq] using hua
          subst hua'
          have hdomValid : dom.Valid exprSyntax d :=
            ⟨by simpa using openLayer_wf V b d hfValid.1 (0, dom) (by rw [hlf, NodeForm.fields]; simp),
              openLayer_wellShaped V b d hfValid.2 (0, dom) (by rw [hlf, NodeForm.fields]; simp)⟩
          have hbodValid : body.Valid exprSyntax (d + 1) :=
            ⟨openLayer_wf V b d hfValid.1 (1, body) (by rw [hlf, NodeForm.fields]; simp),
              openLayer_wellShaped V b d hfValid.2 (1, body) (by rw [hlf, NodeForm.fields]; simp)⟩
          split at hchk
          · rename_i ud hldom hlbod
            have hud : ud = .succ .zero := by simpa [beq_iff_eq] using hchk
            subst hud
            have hqDen : denoteAt V b d q = .sort .zero :=
              denoteAt_eq_of_openLayer V b hq (by rw [hlq]; rfl)
            have haDen : denoteAt V b d a = .sort .zero :=
              denoteAt_eq_of_openLayer V b haValid (by rw [hla]; rfl)
            have hdomDen : denoteAt V b d dom = .sort (.succ .zero) :=
              denoteAt_eq_of_openLayer V b hdomValid (by rw [hldom]; rfl)
            have hbodDen : denoteAt V b (d + 1) body = .bvar 0 :=
              denoteAt_eq_of_openLayer V b hbodValid (by rw [hlbod]; rfl)
            have hfDen : denoteAt V b d f = .lam (.sort (.succ .zero)) (.bvar 0) :=
              denoteAt_eq_of_openLayer V b hfValid (by
                rw [hlf, NodeForm.mapWithBinders]
                simp [hdomDen, hbodDen, exprSplit])
            have hpDen : denoteAt V b d p = betaPropExpr :=
              denoteAt_eq_of_openLayer V b hp (by
                rw [hlp, NodeForm.mapWithBinders]
                simp [hfDen, haDen, betaPropExpr, exprSplit])
            rw [hpDen, hqDen]
            exact ⟨.succ .zero, TypedDefEq.beta (.bvar .zeroC) (.sortDF trivial trivial rfl)⟩
          · cases hchk
        · cases hchk
      · cases hchk
    · cases hchk
  · cases hchk

/-- **Negative control:** `SuspendedEvidence.Image.consistent` rejects the
β-convertible pair `(fun X : Type => X) Prop` vs `Prop` for **every** budget,
because it only checks syntactic equality. -/
theorem negative_suspended_consistent_fails (budget : Nat) :
    Suspended.Image.consistent ⟨betaPropExpr, #[]⟩ ⟨propExpr, #[]⟩ budget = false := by
  cases h : Suspended.Image.consistent ⟨betaPropExpr, #[]⟩ ⟨propExpr, #[]⟩ budget with
  | false => rfl
  | true =>
    have heq := (Suspended.Image.agreement ⟨betaPropExpr, #[]⟩ ⟨propExpr, #[]⟩ budget).mp h
    simp only [Suspended.Image.value, Demand.instantiate_eq, List.reverse_nil,
      Expr.substAll_nil, Expr.liftN_zero, betaPropExpr, propExpr] at heq
    cases heq

/-- **Positive control 1 (in-memory `exprBacking`):** `place_consume_cast` with
`betaIdPropCheck` casts `x = bvar 0 : (fun X : Type => X) Prop` into domain
`Prop` of `propIdFn : (p : Prop) → p → p` at open depth `d = 1`, extending the
closure environment in O(1) to `[.rigid 0]` and concluding `propIdFn P : P → P`. -/
theorem positive_place_consume_cast_succeeds (pg : ProjGuardPolicy) :
    TypedDefEq false pg Env.empty (fun _ => False) 0 .safe onePropCtx
      (.app propIdFn (.bvar 0)) (.app propIdFn (.bvar 0))
      (denoteAt exprBacking () 1 (.clos (.forallE (.bvar 0) (.bvar 1)) [.rigid 0] 1)) ∧
    denoteAt exprBacking () 1 (.clos (.forallE (.bvar 0) (.bvar 1)) [.rigid 0] 1) =
      .forallE (.bvar 0) (.bvar 1) := by
  have hfn : TypedDefEq false pg Env.empty (fun _ => False) 0 .safe onePropCtx
      propIdFn propIdFn
      (denoteAt exprBacking () 1 (.clos (.forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))) [] 1)) := by
    have hden :
        denoteAt exprBacking () 1 (.clos (.forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))) [] 1) =
          .forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1)) := by
      rw [denoteAt_clos_eq_substAll]
      simp [exprBacking, Backing.identity, Expr.substAll_nil, Expr.liftN_zero]
    rw [hden]
    exact .lamDF (.sortDF trivial trivial rfl) (.lamDF (.bvar .zeroC) (.bvar .zeroC))
  have hbeta : TypedDefEq false pg Env.empty (fun _ => False) 0 .safe onePropCtx
      betaPropExpr propExpr (.sort (.succ .zero)) :=
    TypedDefEq.beta (.bvar .zeroC) (.sortDF trivial trivial rfl)
  have harg : TypedDefEq false pg Env.empty (fun _ => False) 0 .safe onePropCtx
      (.bvar 0) (.bvar 0) (denoteAt exprBacking () 1 (.clos betaPropExpr [] 1)) := by
    have hden : denoteAt exprBacking () 1 (.clos betaPropExpr [] 1) = betaPropExpr := by
      rw [denoteAt_clos_eq_substAll]
      simp [exprBacking, Backing.identity, Expr.substAll_nil, Expr.liftN_zero]
    rw [hden]
    exact .defeqDF (.symm hbeta) (.bvar .zeroC)
  have hchk : betaIdPropCheck exprBacking () 1 (.clos betaPropExpr [] 1) (.clos propExpr [] 1) = true := by
    have ho1 : openLayer exprBacking () 1 (.clos betaPropExpr [] 1) =
        .op .app [(0, .clos (.lam (.sort (.succ .zero)) (.bvar 0)) [] 1),
          (0, .clos (.sort .zero) [] 1)] := by
      rw [openLayer]; rfl
    have ho2 : openLayer exprBacking () 1 (.clos propExpr [] 1) = .op (.sort .zero) [] := by
      rw [openLayer]; rfl
    have ho3 : openLayer exprBacking () 1 (.clos (.lam (.sort (.succ .zero)) (.bvar 0)) [] 1) =
        .op .lam [(0, .clos (.sort (.succ .zero)) [] 1),
          (1, Place.enterBinders 1 1 (.bvar 0) [] 1)] := by
      rw [openLayer]; rfl
    have ho4 : openLayer exprBacking () 1 (.clos (.sort .zero) [] 1) = .op (.sort .zero) [] := by
      rw [openLayer]; rfl
    have ho5 : openLayer exprBacking () 1 (.clos (.sort (.succ .zero)) [] 1) =
        .op (.sort (.succ .zero)) [] := by
      rw [openLayer]; rfl
    have ho6 : openLayer exprBacking () 2 (Place.enterBinders 1 1 (.bvar 0) [] 1) = .bvar 0 := by
      simp only [Place.enterBinders, freshRigids, Nat.add_zero, List.singleton_append]
      rw [openLayer]
      have hins : exprBacking.inspect () (.bvar 0) = .bvar 0 := rfl
      rw [hins]
      dsimp only
      rw [dite_eq_left (by simp : 0 < [Place.rigid 1].length)]
      simp only [List.getElem_cons_zero]
      rw [openLayer]
    simp only [betaIdPropCheck, ho1, ho2, ho3, ho4, ho5, ho6]
    rfl
  have htyped :=
    place_consume_cast_defeq (d := 1)
      (betaIdPropCheck exprBacking () 1)
      (betaIdPropCheck_sound exprBacking () 1)
      (hinf := ⟨by rw [Place.wf_clos]; exact ⟨Nat.le_refl 1, fun _ h => nomatch h⟩,
        by rw [Place.wellShaped_clos]; intro _ h; cases h⟩)
      (hdomValid := ⟨by rw [Place.wf_clos]; exact ⟨Nat.le_refl 1, fun _ h => nomatch h⟩,
        by rw [Place.wellShaped_clos]; intro _ h; cases h⟩)
      (xPlace := .rigid 0)
      (hx := by rw [denoteAt_rigid]; rfl)
      hfn harg hchk
  have hres :
      denoteAt exprBacking () 1 (.clos (.forallE (.bvar 0) (.bvar 1)) [.rigid 0] 1) =
        .forallE (.bvar 0) (.bvar 1) := by
    rw [denoteAt_clos_eq_substAll]
    simp [exprBacking, Backing.identity, denoteAt_rigid, exprSyntax, Expr.substAll, Expr.liftN_bvar]
  exact ⟨htyped, hres⟩

/-- Concrete flat `Array`-backed node table encoding:
* `0`: `Sort 0` (`Prop`)
* `1`: `Sort 1` (`Type`)
* `2`: `bvar 0`
* `3`: `bvar 1`
* `4`: `lam (Sort 1) (bvar 0)` (`fun X : Type => X`)
* `5`: `app #4 #0` (`(fun X : Type => X) Prop`)
* `6`: `forallE (bvar 0) (bvar 1)` (`p → p`)
* `7`: `forallE #0 #6` (`(p : Prop) → p → p`) -/
def exampleFlatTable : FlatExprTable where
  entries := #[
    .op (.sort .zero) [],
    .op (.sort (.succ .zero)) [],
    .bvar 0,
    .bvar 1,
    .op .lam [(0, 1), (1, 2)],
    .op .app [(0, 4), (0, 0)],
    .op .forallE [(0, 2), (1, 3)],
    .op .forallE [(0, 0), (1, 6)]
  ]
  wf := by
    intro i hi head fs hEntry
    have hlt : i < 8 := hi
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
    · cases hEntry; exact ⟨rfl, fun _ h => nomatch h⟩
    · cases hEntry; exact ⟨rfl, fun _ h => nomatch h⟩
    · cases hEntry
    · cases hEntry
    · cases hEntry
      refine ⟨rfl, fun p hp => ?_⟩
      simp at hp
      rcases hp with rfl | rfl <;> decide
    · cases hEntry
      refine ⟨rfl, fun p hp => ?_⟩
      simp at hp
      rcases hp with rfl | rfl <;> decide
    · cases hEntry
      refine ⟨rfl, fun p hp => ?_⟩
      simp at hp
      rcases hp with rfl | rfl <;> decide
    · cases hEntry
      refine ⟨rfl, fun p hp => ?_⟩
      simp at hp
      rcases hp with rfl | rfl <;> decide
    · omega

/-- **Positive control 2 (flat `Array` node table):** the exact same directional
cast succeeds on `Nat` table handles (`piNode = 7`, `domNode = 0`, `bodyNode = 6`,
`inferredNode = 5`) via `place_consume_cast_inspect`, with zero materialization. -/
theorem positive_flat_table_consume_cast (pg : ProjGuardPolicy) :
    TypedDefEq false pg Env.empty (fun _ => False) 0 .safe onePropCtx
      (.app propIdFn (.bvar 0)) (.app propIdFn (.bvar 0))
      (denoteAt flatTableBacking exampleFlatTable 1 (.clos 6 [.rigid 0] 1)) ∧
    denoteAt flatTableBacking exampleFlatTable 1 (.clos 6 [.rigid 0] 1) =
      .forallE (.bvar 0) (.bvar 1) := by
  have hd0 : exampleFlatTable.denote 0 = .sort .zero := by
    rw [exampleFlatTable.denote_op (by decide) rfl]; rfl
  have hd1 : exampleFlatTable.denote 1 = .sort (.succ .zero) := by
    rw [exampleFlatTable.denote_op (by decide) rfl]; rfl
  have hd2 : exampleFlatTable.denote 2 = .bvar 0 := by
    rw [FlatExprTable.denote]; rfl
  have hd3 : exampleFlatTable.denote 3 = .bvar 1 := by
    rw [FlatExprTable.denote]; rfl
  have hd4 : exampleFlatTable.denote 4 = .lam (.sort (.succ .zero)) (.bvar 0) := by
    rw [exampleFlatTable.denote_op (by decide) rfl]
    simp [hd1, hd2, exprMkNode]
  have hd5 : exampleFlatTable.denote 5 = betaPropExpr := by
    rw [exampleFlatTable.denote_op (by decide) rfl]
    simp [hd4, hd0, exprMkNode, betaPropExpr]
  have hd6 : exampleFlatTable.denote 6 = .forallE (.bvar 0) (.bvar 1) := by
    rw [exampleFlatTable.denote_op (by decide) rfl]
    simp [hd2, hd3, exprMkNode]
  have hd7 : exampleFlatTable.denote 7 = .forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1)) := by
    rw [exampleFlatTable.denote_op (by decide) rfl]
    simp [hd0, hd6, exprMkNode]
  have hfn : TypedDefEq false pg Env.empty (fun _ => False) 0 .safe onePropCtx
      propIdFn propIdFn
      (denoteAt flatTableBacking exampleFlatTable 1 (.clos 7 [] 1)) := by
    rw [denoteAt_clos_eq_substAll]
    simp only [flatTableBacking, hd7, List.map_nil, Nat.sub_self, Expr.substAll_nil, Expr.liftN_zero]
    exact .lamDF (.sortDF trivial trivial rfl) (.lamDF (.bvar .zeroC) (.bvar .zeroC))
  have hbeta : TypedDefEq false pg Env.empty (fun _ => False) 0 .safe onePropCtx
      betaPropExpr propExpr (.sort (.succ .zero)) :=
    TypedDefEq.beta (.bvar .zeroC) (.sortDF trivial trivial rfl)
  have harg : TypedDefEq false pg Env.empty (fun _ => False) 0 .safe onePropCtx
      (.bvar 0) (.bvar 0) (denoteAt flatTableBacking exampleFlatTable 1 (.clos 5 [] 1)) := by
    rw [denoteAt_clos_eq_substAll]
    simp only [flatTableBacking, hd5, List.map_nil, Nat.sub_self, Expr.substAll_nil, Expr.liftN_zero]
    exact .defeqDF (.symm hbeta) (.bvar .zeroC)
  have hchk : betaIdPropCheck flatTableBacking exampleFlatTable 1 (.clos 5 [] 1) (.clos 0 [] 1) = true := by
    have ho5 : openLayer flatTableBacking exampleFlatTable 1 (.clos 5 [] 1) =
        .op .app [(0, .clos 4 [] 1), (0, .clos 0 [] 1)] := by
      rw [openLayer]; rfl
    have ho0 : openLayer flatTableBacking exampleFlatTable 1 (.clos 0 [] 1) =
        .op (.sort .zero) [] := by
      rw [openLayer]; rfl
    have ho4 : openLayer flatTableBacking exampleFlatTable 1 (.clos 4 [] 1) =
        .op .lam [(0, .clos 1 [] 1), (1, Place.enterBinders 1 1 2 [] 1)] := by
      rw [openLayer]; rfl
    have ho1 : openLayer flatTableBacking exampleFlatTable 1 (.clos 1 [] 1) =
        .op (.sort (.succ .zero)) [] := by
      rw [openLayer]; rfl
    have ho2 : openLayer flatTableBacking exampleFlatTable 2 (Place.enterBinders 1 1 2 [] 1) =
        .bvar 0 := by
      simp only [Place.enterBinders, freshRigids, Nat.add_zero, List.singleton_append]
      rw [openLayer]
      have hins2 : flatTableBacking.inspect exampleFlatTable 2 = .bvar 0 := rfl
      rw [hins2]
      dsimp only
      rw [dite_eq_left (by simp : 0 < [Place.rigid 1].length)]
      simp only [List.getElem_cons_zero]
      rw [openLayer]
    simp only [betaIdPropCheck, ho5, ho0, ho4, ho1, ho2]
    rfl
  have htyped :=
    place_consume_cast_inspect_defeq (V := flatTableBacking) (b := exampleFlatTable) (d := 1)
      (betaIdPropCheck flatTableBacking exampleFlatTable 1)
      (betaIdPropCheck_sound flatTableBacking exampleFlatTable 1)
      (piNode := 7) (nodeA := 0) (nodeB := 6)
      (hinsp := rfl)
      (hinf := ⟨by rw [Place.wf_clos]; exact ⟨Nat.le_refl 1, fun _ h => nomatch h⟩,
        by rw [Place.wellShaped_clos]; intro _ h; cases h⟩)
      (hdomValid := ⟨by rw [Place.wf_clos]; exact ⟨Nat.le_refl 1, fun _ h => nomatch h⟩,
        by rw [Place.wellShaped_clos]; intro _ h; cases h⟩)
      (xPlace := .rigid 0)
      (hx := by rw [denoteAt_rigid]; rfl)
      hfn harg hchk
  have hres :
      denoteAt flatTableBacking exampleFlatTable 1 (.clos 6 [.rigid 0] 1) =
        .forallE (.bvar 0) (.bvar 1) := by
    rw [denoteAt_clos_eq_substAll]
    simp [flatTableBacking, hd6, denoteAt_rigid, exprSyntax, Expr.substAll, Expr.liftN_bvar]
  exact ⟨htyped, hres⟩

/-- **Positive control 3 (`env`-indirected Π-type via `place_consume_cast_openLayer`):**
The function's type is stored behind an environment lookup
`Place.clos (.bvar 0) [.clos (.forallE Prop (bvar 0 → bvar 1)) [] 1] 1` rather
than a syntactic `.forallE` at the closure's head node. `openLayer` chases `env`,
exposes `(domPlace, codPlace)`, casts via `betaIdPropCheck`, and instantiates the
codomain in O(1) via `substBinder0 (.rigid 0) codPlace`. -/
theorem positive_openLayer_env_indirected_consume_cast (pg : ProjGuardPolicy) :
    let codPlace : Place Expr ExprHead := Place.enterBinders 1 1 (.forallE (.bvar 0) (.bvar 1)) [] 1
    TypedDefEq false pg Env.empty (fun _ => False) 0 .safe onePropCtx
      (.app propIdFn (.bvar 0)) (.app propIdFn (.bvar 0))
      (denoteAt exprBacking () 1 (substBinder0 (.rigid 0) codPlace)) ∧
    denoteAt exprBacking () 1 (substBinder0 (.rigid 0) codPlace) =
      .forallE (.bvar 0) (.bvar 1) := by
  let piInner : Place Expr ExprHead :=
    .clos (.forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))) [] 1
  let piPlace : Place Expr ExprHead := .clos (.bvar 0) [piInner] 1
  let domPlace : Place Expr ExprHead := .clos (.sort .zero) [] 1
  let codPlace : Place Expr ExprHead := Place.enterBinders 1 1 (.forallE (.bvar 0) (.bvar 1)) [] 1
  have hpiValid : piPlace.Valid exprSyntax 1 := by
    refine ⟨?_, ?_⟩
    · rw [Place.wf_clos]
      refine ⟨Nat.le_refl 1, fun q hq => ?_⟩
      simp only [List.mem_singleton] at hq
      subst hq
      rw [Place.wf_clos]
      exact ⟨Nat.le_refl 1, fun _ h => nomatch h⟩
    · rw [Place.wellShaped_clos]
      intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      rw [Place.wellShaped_clos]
      intro _ h; cases h
  have hopen : openLayer exprBacking () 1 piPlace = .op .forallE [(0, domPlace), (1, codPlace)] := by
    show openLayer exprBacking () 1 (.clos (.bvar 0) [piInner] 1) = _
    rw [openLayer]
    have hins : exprBacking.inspect () (.bvar 0) = .bvar 0 := rfl
    rw [hins]
    dsimp only
    rw [dite_eq_left (by simp : 0 < [piInner].length)]
    simp only [List.getElem_cons_zero]
    rw [openLayer]
    rfl
  have hfn : TypedDefEq false pg Env.empty (fun _ => False) 0 .safe onePropCtx
      propIdFn propIdFn (denoteAt exprBacking () 1 piPlace) := by
    have hden : denoteAt exprBacking () 1 piPlace =
        .forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1)) := by
      show denoteAt exprBacking () 1 (.clos (.bvar 0) [piInner] 1) = _
      rw [denoteAt_clos_eq_substAll]
      simp only [exprBacking, Backing.identity, List.map_cons, List.map_nil, Nat.sub_self,
        Expr.substAll, Nat.not_lt_zero, ite_false, List.getElem?_cons_zero, ite_true]
      show denoteAt exprBacking () 1 (.clos (.forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))) [] 1) = _
      rw [denoteAt_clos_eq_substAll]
      simp [exprBacking, Backing.identity, Expr.substAll_nil, Expr.liftN_zero]
    rw [hden]
    exact .lamDF (.sortDF trivial trivial rfl) (.lamDF (.bvar .zeroC) (.bvar .zeroC))
  have hbeta : TypedDefEq false pg Env.empty (fun _ => False) 0 .safe onePropCtx
      betaPropExpr propExpr (.sort (.succ .zero)) :=
    TypedDefEq.beta (.bvar .zeroC) (.sortDF trivial trivial rfl)
  have harg : TypedDefEq false pg Env.empty (fun _ => False) 0 .safe onePropCtx
      (.bvar 0) (.bvar 0) (denoteAt exprBacking () 1 (.clos betaPropExpr [] 1)) := by
    have hden : denoteAt exprBacking () 1 (.clos betaPropExpr [] 1) = betaPropExpr := by
      rw [denoteAt_clos_eq_substAll]
      simp [exprBacking, Backing.identity, Expr.substAll_nil, Expr.liftN_zero]
    rw [hden]
    exact .defeqDF (.symm hbeta) (.bvar .zeroC)
  have hchk : betaIdPropCheck exprBacking () 1 (.clos betaPropExpr [] 1) domPlace = true := by
    have ho1 : openLayer exprBacking () 1 (.clos betaPropExpr [] 1) =
        .op .app [(0, .clos (.lam (.sort (.succ .zero)) (.bvar 0)) [] 1),
          (0, .clos (.sort .zero) [] 1)] := by
      rw [openLayer]; rfl
    have ho2 : openLayer exprBacking () 1 domPlace = .op (.sort .zero) [] := by
      show openLayer exprBacking () 1 (.clos (.sort .zero) [] 1) = _
      rw [openLayer]; rfl
    have ho3 : openLayer exprBacking () 1 (.clos (.lam (.sort (.succ .zero)) (.bvar 0)) [] 1) =
        .op .lam [(0, .clos (.sort (.succ .zero)) [] 1),
          (1, Place.enterBinders 1 1 (.bvar 0) [] 1)] := by
      rw [openLayer]; rfl
    have ho4 : openLayer exprBacking () 1 (.clos (.sort .zero) [] 1) = .op (.sort .zero) [] := by
      rw [openLayer]; rfl
    have ho5 : openLayer exprBacking () 1 (.clos (.sort (.succ .zero)) [] 1) =
        .op (.sort (.succ .zero)) [] := by
      rw [openLayer]; rfl
    have ho6 : openLayer exprBacking () 2 (Place.enterBinders 1 1 (.bvar 0) [] 1) = .bvar 0 := by
      simp only [Place.enterBinders, freshRigids, Nat.add_zero, List.singleton_append]
      rw [openLayer]
      have hins : exprBacking.inspect () (.bvar 0) = .bvar 0 := rfl
      rw [hins]
      dsimp only
      rw [dite_eq_left (by simp : 0 < [Place.rigid 1].length)]
      simp only [List.getElem_cons_zero]
      rw [openLayer]
    simp only [betaIdPropCheck, ho1, ho2, ho3, ho4, ho5, ho6]
    rfl
  have htyped :=
    place_consume_cast_openLayer_defeq (V := exprBacking) (b := ()) (d := 1)
      (betaIdPropCheck exprBacking () 1)
      (betaIdPropCheck_sound exprBacking () 1)
      hpiValid hopen
      (hinf := ⟨by rw [Place.wf_clos]; exact ⟨Nat.le_refl 1, fun _ h => nomatch h⟩,
        by rw [Place.wellShaped_clos]; intro _ h; cases h⟩)
      (xPlace := .rigid 0)
      (hx := by rw [denoteAt_rigid]; rfl)
      hfn harg hchk
  have hres :
      denoteAt exprBacking () 1 (substBinder0 (.rigid 0) codPlace) =
        .forallE (.bvar 0) (.bvar 1) := by
    rw [substBinder0_enterBinders_one, denoteAt_clos_eq_substAll]
    simp [exprBacking, Backing.identity, denoteAt_rigid, exprSyntax, Expr.substAll, Expr.liftN_bvar]
  exact ⟨htyped, hres⟩

/-- **Positive control 4 (`Check.Lift` contract with `eqOrCheckConvPlace` / `Check.conv`):**
Demonstrates that:
1. Even on an untyped open place `bad := .clos (.bvar 0) [] 0` in the empty
   context `[]`, `eqOrCheckConvPlace` (with `Check.conv` backed by a `ResSound`
   oracle) returns `true` and satisfies `Check.Lift` via `eqOrCheckConvPlace_sound`.
2. `place_consume_cast_openLayer` instantiates directly with `eqOrCheckConvPlace`
   (combining `eqPlaceAt` and `Check.conv`) on an `env`-indirected Π-type. -/
theorem positive_checkLift_eqOrCheckConv_contract (pg : ProjGuardPolicy) :
    let bad : Place Expr ExprHead := .clos (.bvar 0) [] 0
    let emptyRec : Check.Task → Check.Res Expr := fun _ => .no
    let codPlace : Place Expr ExprHead :=
      Place.enterBinders 1 1 (.forallE (.bvar 0) (.bvar 1)) [] 1
    (eqOrCheckConvPlace exprBacking () 0 emptyRec [] bad bad = true ∧
      Check.Lift false pg Env.empty (fun _ => False) 0 .safe []
        (denoteAt exprBacking () 0 bad) (denoteAt exprBacking () 0 bad)) ∧
    TypedDefEq false pg Env.empty (fun _ => False) 0 .safe onePropCtx
      (.app propIdFn (.bvar 0)) (.app propIdFn (.bvar 0))
      (denoteAt exprBacking () 1 (substBinder0 (.rigid 0) codPlace)) := by
  let bad : Place Expr ExprHead := .clos (.bvar 0) [] 0
  let emptyRec : Check.Task → Check.Res Expr := fun _ => .no
  have hrecSound : Check.ResSound false pg Env.empty (fun _ => False) 0 .safe emptyRec :=
    fun _ _ h => nomatch h
  have hbadValid : bad.Valid exprSyntax 0 :=
    ⟨by rw [Place.wf_clos]; exact ⟨Nat.le_refl 0, fun _ h => nomatch h⟩,
      by rw [Place.wellShaped_clos]; intro _ h; cases h⟩
  have hbadEq : eqPlaceAt exprBacking () 0 bad 0 bad = true :=
    (eqPlaceAt_iff exprBacking () hbadValid.1 hbadValid.2 hbadValid.1 hbadValid.2).mpr rfl
  have hbadChk : eqOrCheckConvPlace exprBacking () 0 emptyRec [] bad bad = true := by
    simp [eqOrCheckConvPlace, hbadEq]
  have hbadLift := eqOrCheckConvPlace_sound (V := exprBacking) (b := ()) emptyRec hrecSound
    bad bad hbadValid hbadValid hbadChk
  refine ⟨⟨hbadChk, hbadLift⟩, ?_⟩
  let piInner : Place Expr ExprHead :=
    .clos (.forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))) [] 1
  let piPlace : Place Expr ExprHead := .clos (.bvar 0) [piInner] 1
  let domPlace : Place Expr ExprHead := .clos (.sort .zero) [] 1
  let codPlace : Place Expr ExprHead := Place.enterBinders 1 1 (.forallE (.bvar 0) (.bvar 1)) [] 1
  have hpiValid : piPlace.Valid exprSyntax 1 := by
    refine ⟨?_, ?_⟩
    · rw [Place.wf_clos]
      refine ⟨Nat.le_refl 1, fun q hq => ?_⟩
      simp only [List.mem_singleton] at hq
      subst hq
      rw [Place.wf_clos]
      exact ⟨Nat.le_refl 1, fun _ h => nomatch h⟩
    · rw [Place.wellShaped_clos]
      intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      rw [Place.wellShaped_clos]
      intro _ h; cases h
  have hopen : openLayer exprBacking () 1 piPlace = .op .forallE [(0, domPlace), (1, codPlace)] := by
    show openLayer exprBacking () 1 (.clos (.bvar 0) [piInner] 1) = _
    rw [openLayer]
    have hins : exprBacking.inspect () (.bvar 0) = .bvar 0 := rfl
    rw [hins]
    dsimp only
    rw [dite_eq_left (by simp : 0 < [piInner].length)]
    simp only [List.getElem_cons_zero]
    rw [openLayer]
    rfl
  have hfn : TypedDefEq false pg Env.empty (fun _ => False) 0 .safe onePropCtx
      propIdFn propIdFn (denoteAt exprBacking () 1 piPlace) := by
    have hden : denoteAt exprBacking () 1 piPlace =
        .forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1)) := by
      show denoteAt exprBacking () 1 (.clos (.bvar 0) [piInner] 1) = _
      rw [denoteAt_clos_eq_substAll]
      simp only [exprBacking, Backing.identity, List.map_cons, List.map_nil, Nat.sub_self,
        Expr.substAll, Nat.not_lt_zero, ite_false, List.getElem?_cons_zero, ite_true]
      show denoteAt exprBacking () 1 (.clos (.forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))) [] 1) = _
      rw [denoteAt_clos_eq_substAll]
      simp [exprBacking, Backing.identity, Expr.substAll_nil, Expr.liftN_zero]
    rw [hden]
    exact .lamDF (.sortDF trivial trivial rfl) (.lamDF (.bvar .zeroC) (.bvar .zeroC))
  have hdomValid : domPlace.Valid exprSyntax 1 :=
    ⟨by rw [Place.wf_clos]; exact ⟨Nat.le_refl 1, fun _ h => nomatch h⟩,
      by rw [Place.wellShaped_clos]; intro _ h; cases h⟩
  have harg : TypedDefEq false pg Env.empty (fun _ => False) 0 .safe onePropCtx
      (.bvar 0) (.bvar 0) (denoteAt exprBacking () 1 domPlace) := by
    have hden : denoteAt exprBacking () 1 domPlace = .sort .zero := by
      show denoteAt exprBacking () 1 (.clos (.sort .zero) [] 1) = _
      rw [denoteAt_clos_eq_substAll]
      simp [exprBacking, Backing.identity, Expr.substAll_nil, Expr.liftN_zero]
    rw [hden]
    exact .bvar .zeroC
  have hchk : eqOrCheckConvPlace exprBacking () 1 emptyRec onePropCtx domPlace domPlace = true := by
    have heq : eqPlaceAt exprBacking () 1 domPlace 1 domPlace = true :=
      (eqPlaceAt_iff exprBacking () hdomValid.1 hdomValid.2 hdomValid.1 hdomValid.2).mpr rfl
    simp [eqOrCheckConvPlace, heq]
  exact place_consume_cast_openLayer (V := exprBacking) (b := ()) (d := 1)
    (eqOrCheckConvPlace exprBacking () 1 emptyRec onePropCtx)
    (eqOrCheckConvPlace_sound emptyRec hrecSound)
    hpiValid hopen hdomValid
    (xPlace := .rigid 0)
    (hx := by rw [denoteAt_rigid]; rfl)
    hfn harg hchk

/-- **Positive control 5 (live `Check.conv` β-conversion through `place_cast_sound`):**
Exercises the non-syntactic `Check.conv` branch of `eqOrCheckConvPlace` (where
`eqPlaceAt = false` and `Check.conv` reduces `(fun X : Type => X) Prop` to `Prop`)
directly via `place_cast_sound`. -/
theorem positive_checkConv_beta_through_place_cast (pg : ProjGuardPolicy) :
    let betaRec : Check.Task → Check.Res Expr := fun t =>
      match t with
      | .synth _ e₁ e₂ =>
        if e₁.eqB betaPropExpr && e₂.eqB propExpr then .ok (.sort (.succ .zero)) else .no
      | _ => .no
    TypedDefEq false pg Env.empty (fun _ => False) 0 .safe onePropCtx
      (.bvar 0) (.bvar 0) (denoteAt exprBacking () 1 (.clos propExpr [] 1)) ∧
    eqPlaceAt exprBacking () 1 (.clos betaPropExpr [] 1) 1 (.clos propExpr [] 1) = false ∧
    eqOrCheckConvPlace exprBacking () 1 betaRec onePropCtx
      (.clos betaPropExpr [] 1) (.clos propExpr [] 1) = true := by
  let betaRec : Check.Task → Check.Res Expr := fun t =>
    match t with
    | .synth _ e₁ e₂ =>
      if e₁.eqB betaPropExpr && e₂.eqB propExpr then .ok (.sort (.succ .zero)) else .no
    | _ => .no
  have hrecSound : Check.ResSound false pg Env.empty (fun _ => False) 0 .safe betaRec := by
    intro t r ht
    cases t with
    | synth Γ e₁ e₂ =>
      dsimp only [betaRec] at ht
      split at ht
      · rename_i hcond
        cases ht
        simp only [Bool.and_eq_true, Expr.eqB_iff] at hcond
        rw [hcond.1, hcond.2]
        exact TypedDefEq.beta (.bvar .zeroC) (.sortDF trivial trivial rfl)
      · cases ht
    | whnfTy _ _ => cases ht
  have hbetaValid : (Place.clos betaPropExpr [] 1).Valid exprSyntax 1 :=
    ⟨by rw [Place.wf_clos]; exact ⟨Nat.le_refl 1, fun _ h => nomatch h⟩,
      by rw [Place.wellShaped_clos]; intro _ h; cases h⟩
  have hpropValid : (Place.clos propExpr [] 1).Valid exprSyntax 1 :=
    ⟨by rw [Place.wf_clos]; exact ⟨Nat.le_refl 1, fun _ h => nomatch h⟩,
      by rw [Place.wellShaped_clos]; intro _ h; cases h⟩
  have hdenBeta : denoteAt exprBacking () 1 (.clos betaPropExpr [] 1) = betaPropExpr := by
    rw [denoteAt_clos_eq_substAll]
    simp [exprBacking, Backing.identity, Expr.substAll_nil, Expr.liftN_zero]
  have hdenProp : denoteAt exprBacking () 1 (.clos propExpr [] 1) = propExpr := by
    rw [denoteAt_clos_eq_substAll]
    simp [exprBacking, Backing.identity, Expr.substAll_nil, Expr.liftN_zero]
  have heqFalse : eqPlaceAt exprBacking () 1 (.clos betaPropExpr [] 1) 1 (.clos propExpr [] 1) = false := by
    cases hb : eqPlaceAt exprBacking () 1 (.clos betaPropExpr [] 1) 1 (.clos propExpr [] 1) with
    | false => rfl
    | true =>
      have heq := (eqPlaceAt_iff exprBacking () hbetaValid.1 hbetaValid.2 hpropValid.1 hpropValid.2).mp hb
      rw [hdenBeta, hdenProp] at heq
      cases heq
  have hconvTrue : eqOrCheckConvPlace exprBacking () 1 betaRec onePropCtx
      (.clos betaPropExpr [] 1) (.clos propExpr [] 1) = true := by
    simp only [eqOrCheckConvPlace, heqFalse, Bool.false_or, checkConvPlace, hdenBeta, hdenProp]
    have hneq : betaPropExpr.eqB propExpr = false := rfl
    have heq1 : betaPropExpr.eqB betaPropExpr = true := Expr.eqB_iff.mpr rfl
    have heq2 : propExpr.eqB propExpr = true := Expr.eqB_iff.mpr rfl
    simp [Check.conv, hneq, betaRec, heq1, heq2, Check.toSort, Check.Res.bind, Check.Res.map]
  have hbeta : TypedDefEq false pg Env.empty (fun _ => False) 0 .safe onePropCtx
      betaPropExpr propExpr (.sort (.succ .zero)) :=
    TypedDefEq.beta (.bvar .zeroC) (.sortDF trivial trivial rfl)
  have harg : TypedDefEq false pg Env.empty (fun _ => False) 0 .safe onePropCtx
      (.bvar 0) (.bvar 0) (denoteAt exprBacking () 1 (.clos betaPropExpr [] 1)) := by
    rw [hdenBeta]
    exact .defeqDF (.symm hbeta) (.bvar .zeroC)
  have hcast := place_cast_sound (V := exprBacking) (b := ()) (d := 1)
    (eqOrCheckConvPlace exprBacking () 1 betaRec onePropCtx)
    (eqOrCheckConvPlace_sound betaRec hrecSound)
    hbetaValid hpropValid harg hconvTrue
  exact ⟨hcast, heqFalse, hconvTrue⟩

end Controls

end Mettapedia.Machines.Places.LeanExpr
