module

public import Mettapedia.Languages.Lean.Spec.NestedAdmission
import all Init.Meta.Defs
import all Init.Data.Repr

/-!
# Controls for kernel-aligned nested realization

Positive controls covering the three kernel behaviors in `NestedRealization`:
1. Stripping kernel type annotations (`optParam` / `autoParam` / `outParam` / `semiOutParam`),
   matching `consume_type_annotations` in `src/kernel/inductive.cpp` (`AnnRose`, mirroring
   `Lean.Compiler.LCNF.FunDecl`).
2. Delta-aware field sort inference via `Check.sortOf`, matching `ensure_type` (`infer` +
   `ensure_sort` with `whnf`) in `src/kernel/inductive.cpp` (`DeltaRose`, mirroring `Lean.Html`
   and `Lean.Parser.Tactic.MCasesPat`).
3. Weak-head reduction before classifying recursive occurrences via `Check.run` (`.whnfTy`),
   matching `check_positivity` / `mk_rec_infos` in `src/kernel/inductive.cpp` (`MapTree` over
   dependent container `DBox α (β : α → Type)` instantiated with `fun _ => MapTree`, mirroring
   `Std.DTreeMap.Raw` in `Lean.Json` and `Lean.PrefixTreeNode`).

Negative control:
4. A non-positive occurrence hidden beneath a head beta-redex (`DBox Bool (fun _ => BadMap → Bool)`)
   is refused with `Error.positivity` at every larger fuel bound.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.RealizationControls

open Lean4Lean Expr Block Check

def type0 : Expr := .sort (.succ .zero)
def boolT : Expr := .const `Bool []
def boolFalse : Expr := .const `Bool.false []

/-- Minimal `Bool : Type` declaration. -/
def boolDecl : InductDecl where
  uvars := 0
  params := []
  types := [{
    name := `Bool
    type := type0
    indices := []
    level := .succ .zero
    ctors := [
      ⟨`Bool.false, [], [], []⟩,
      ⟨`Bool.true, [], [], []⟩
    ]
    container := none
  }]

/-- Minimal monomorphic `ListT (α : Type) : Type` container. -/
def listDecl : InductDecl where
  uvars := 0
  params := [type0]
  types := [{
    name := `ListT
    type := .forallE type0 type0
    indices := []
    level := .succ .zero
    ctors := [
      ⟨`ListT.nil, [type0], [], []⟩,
      ⟨`ListT.cons, [type0], [
        ⟨.bvar 0, .bvar 0, .succ .zero, .nonrecursive⟩,
        ⟨.app (.const `ListT []) (.bvar 1), .app (.const `ListT []) (.bvar 1),
          .succ .zero, .recursive [] 0 []⟩
      ], []⟩
    ]
    container := none
  }]

/-- Dependent map-like container `DBox (α : Type) (β : α → Type) : Type | mk (k : α) (v : β k)`. -/
def dboxDecl : InductDecl where
  uvars := 0
  params := [type0, .forallE (.bvar 0) type0]
  types := [{
    name := `DBox
    type := .forallE type0 (.forallE (.forallE (.bvar 0) type0) type0)
    indices := []
    level := .succ .zero
    ctors := [
      ⟨`DBox.mk, [type0, .forallE (.bvar 0) type0], [
        ⟨.bvar 1, .bvar 1, .succ .zero, .nonrecursive⟩,
        ⟨.app (.bvar 1) (.bvar 0), .app (.bvar 1) (.bvar 0), .succ .zero, .nonrecursive⟩
      ], []⟩
    ]
    container := none
  }]

/-- `optParam.{u} (α : Sort u) (_ : α) : Sort u := α`. -/
def optParamInfo : ConstInfo :=
  .defnInfo ``optParam 1
    (.forallE (.sort (.param 0)) (.forallE (.bvar 0) (.sort (.param 0))))
    (.lam (.sort (.param 0)) (.lam (.bvar 0) (.bvar 1)))
    .safe

/-- `Tag : Type := Bool` and `Wrap (_ : Tag) : Type := Bool`. -/
def tagInfo : ConstInfo := .defnInfo `Tag 0 type0 boolT .safe
def wrapInfo : ConstInfo :=
  .defnInfo `Wrap 0 (.forallE (.const `Tag []) type0) (.lam (.const `Tag []) boolT) .safe

def extendBlock (E : Env) (d : InductDecl) : Env :=
  (blockInfos d false).foldl Check.extendN E

/-! ## Control 1: `optParam` annotation stripping (`consume_type_annotations`) -/

def annEnv : Env :=
  Check.extendN (extendBlock (extendBlock Env.empty boolDecl) listDecl) optParamInfo

def annEqs : List Equation :=
  blockEqns boolDecl false ++ blockEqns listDecl false

def optBool : Expr :=
  .app (.app (.const ``optParam [.succ .zero]) boolT) boolFalse

def annRoseSrc : InductDecl where
  uvars := 0
  params := []
  types := [{
    name := `AnnRose
    type := type0
    indices := []
    level := .succ .zero
    ctors := [
      ⟨`AnnRose.mk, [], [
        ⟨optBool, boolT, .succ .zero, .nonrecursive⟩,
        ⟨.app (.const `ListT []) (.const `AnnRose []),
         .app (.const `ListT []) (.const `AnnRose []), .succ .zero, .nonrecursive⟩
      ], []⟩
    ]
    container := none
  }]

/-- Positive control 1: `AnnRose` with an `optParam` field is admitted by `Nested.check`;
its constructor retains `optParam` in `Field.dom` while its recursor strips it in `Field.type`. -/
theorem annRose_admitted :
    ∃ p, Nested.check annEnv annEqs [boolDecl, listDecl] annRoseSrc 24 = .ok (.ok p) ∧
      ((Nested.restore p).types[0]?.bind fun t => t.ctors[0]?.bind fun c => c.fields[0]?.map
        fun f => (f.dom, f.type)) = some (optBool, boolT) := by
  have hok : (match Nested.check annEnv annEqs [boolDecl, listDecl] annRoseSrc 24 with
    | .ok (.ok p) =>
        ((Nested.restore p).types[0]?.bind fun t => t.ctors[0]?.bind fun c => c.fields[0]?.map
          fun f => f.dom.eqB optBool && f.type.eqB boolT) == some true
    | _ => false) = true := by decide +kernel
  cases hc : Nested.check annEnv annEqs [boolDecl, listDecl] annRoseSrc 24 with
  | error _ => rw [hc] at hok; cases hok
  | ok r =>
    cases r with
    | out | no => rw [hc] at hok; cases hok
    | ok p =>
      rw [hc] at hok
      refine ⟨p, rfl, ?_⟩
      cases h0 : (Nested.restore p).types[0]? with
      | none => simp [h0] at hok
      | some t =>
        cases h1 : t.ctors[0]? with
        | none => simp [h0, h1] at hok
        | some c =>
          cases h2 : c.fields[0]? with
          | none => simp [h0, h1, h2] at hok
          | some f =>
            simp only [h0, h1, h2, Option.bind_some, Option.map_some, beq_iff_eq,
              Option.some.injEq, Bool.and_eq_true] at hok ⊢
            exact Prod.ext (Expr.eqB_iff.mp hok.1) (Expr.eqB_iff.mp hok.2)

/-! ## Control 2: Delta-aware field sort inference (`Check.sortOf`) -/

def deltaEnv : Env :=
  Check.extendN (Check.extendN (extendBlock (extendBlock Env.empty boolDecl) listDecl) tagInfo) wrapInfo

def deltaEqs : List Equation := annEqs

def wrapFalse : Expr := .app (.const `Wrap []) boolFalse

def deltaRoseSrc : InductDecl where
  uvars := 0
  params := []
  types := [{
    name := `DeltaRose
    type := type0
    indices := []
    level := .succ .zero
    ctors := [
      ⟨`DeltaRose.mk, [], [
        ⟨wrapFalse, wrapFalse, .succ .zero, .nonrecursive⟩,
        ⟨.app (.const `ListT []) (.const `DeltaRose []),
         .app (.const `ListT []) (.const `DeltaRose []), .succ .zero, .nonrecursive⟩
      ], []⟩
    ]
    container := none
  }]

/-- Syntactic `inferSort` cannot sort `Wrap Bool.false` because `Tag` must be unfolded. -/
theorem deltaRose_syntactic_inferSort_fails :
    (inferSort true deltaEnv .safe 24 0 [] wrapFalse).isOk = false := by
  decide +kernel

/-- Positive control 2: `DeltaRose` is admitted by `Nested.check` using `Check.sortOf`. -/
theorem deltaRose_admitted :
    ∃ p, Nested.check deltaEnv deltaEqs [boolDecl, listDecl] deltaRoseSrc 24 = .ok (.ok p) := by
  have hok : (match Nested.check deltaEnv deltaEqs [boolDecl, listDecl] deltaRoseSrc 24 with
    | .ok r => r.isOk
    | .error _ => false) = true := by decide +kernel
  cases hc : Nested.check deltaEnv deltaEqs [boolDecl, listDecl] deltaRoseSrc 24 with
  | error _ => rw [hc] at hok; cases hok
  | ok r =>
    rw [hc] at hok
    obtain ⟨p, hp⟩ := Check.Res.isOk_eq_true hok
    exact ⟨p, hp ▸ rfl⟩

/-! ## Control 3: Head-beta (`whnf`) before classifying nested occurrences (`DBox` / `DTreeMap`) -/

def mapEnv : Env :=
  extendBlock (extendBlock Env.empty boolDecl) dboxDecl

def mapEqs : List Equation :=
  blockEqns boolDecl false ++ blockEqns dboxDecl false

def mapTreeSrc : InductDecl where
  uvars := 0
  params := []
  types := [{
    name := `MapTree
    type := type0
    indices := []
    level := .succ .zero
    ctors := [
      ⟨`MapTree.leaf, [], [], []⟩,
      ⟨`MapTree.node, [], [
        ⟨.app (.app (.const `DBox []) boolT) (.lam boolT (.const `MapTree [])),
         .app (.app (.const `DBox []) boolT) (.lam boolT (.const `MapTree [])),
         .succ .zero, .nonrecursive⟩
      ], []⟩
    ]
    container := none
  }]

/-- Positive control 3: `MapTree` nested in `DBox Bool (fun _ => MapTree)` is admitted by
`Nested.check`; in the copied `DBox.mk` constructor, field 1 keeps the unreduced beta-redex
`((fun _ : Bool => MapTree) #0)` in `Field.dom` and `Field.type` while `classify` reduces it
via `whnf` to `.recursive [] 0 []`. -/
theorem mapTree_admitted :
    ∃ p, Nested.check mapEnv mapEqs [boolDecl, dboxDecl] mapTreeSrc 24 = .ok (.ok p) ∧
      ((Nested.restore p).types[1]?.bind fun t => t.ctors[0]?.bind fun c => c.fields[1]?.map
        fun f => f.kind) = some (FieldKind.recursive [] 0 []) := by
  have hok : (match Nested.check mapEnv mapEqs [boolDecl, dboxDecl] mapTreeSrc 24 with
    | .ok (.ok p) =>
        match (Nested.restore p).types[1]?.bind fun t => t.ctors[0]?.bind fun c => c.fields[1]?.map
          fun f => f.kind with
        | some (FieldKind.recursive [] 0 []) => true
        | _ => false
    | _ => false) = true := by decide +kernel
  cases hc : Nested.check mapEnv mapEqs [boolDecl, dboxDecl] mapTreeSrc 24 with
  | error _ => rw [hc] at hok; cases hok
  | ok r =>
    cases r with
    | out | no => rw [hc] at hok; cases hok
    | ok p =>
      rw [hc] at hok
      dsimp only at hok
      refine ⟨p, rfl, ?_⟩
      cases hq : ((Nested.restore p).types[1]?.bind fun t => t.ctors[0]?.bind fun c => c.fields[1]?.map
        fun f => f.kind) with
      | none => simp [hq] at hok
      | some k =>
        rw [hq] at hok
        cases k with
        | nonrecursive => cases hok
        | recursive xs j is =>
          cases xs <;> cases j <;> cases is <;> first | rfl | cases hok

/-! ## Control 4 (Negative): Non-positive occurrence hidden beneath a head beta-redex -/

def badBetaMapSrc : InductDecl where
  uvars := 0
  params := []
  types := [{
    name := `BadMap
    type := type0
    indices := []
    level := .succ .zero
    ctors := [
      ⟨`BadMap.mk, [], [
        ⟨.app (.app (.const `DBox []) boolT)
          (.lam boolT (.forallE (.const `BadMap []) boolT)),
         .app (.app (.const `DBox []) boolT)
          (.lam boolT (.forallE (.const `BadMap []) boolT)),
         .succ .zero, .nonrecursive⟩
      ], []⟩
    ]
    container := none
  }]

/-- Negative control 4: `DBox Bool (fun _ => BadMap → Bool)` is refused with `Error.positivity`
after head-beta, and remains refused at every larger fuel bound. -/
theorem badBetaMap_refused (g : Nat) (hge : 24 ≤ g) :
    Nested.check mapEnv mapEqs [boolDecl, dboxDecl] badBetaMapSrc g = .error .positivity := by
  have hok : (match Nested.check mapEnv mapEqs [boolDecl, dboxDecl] badBetaMapSrc 24 with
    | .error .positivity => true
    | _ => false) = true := by decide +kernel
  have hbase : Nested.check mapEnv mapEqs [boolDecl, dboxDecl] badBetaMapSrc 24 = .error .positivity := by
    cases hc : Nested.check mapEnv mapEqs [boolDecl, dboxDecl] badBetaMapSrc 24 with
    | ok _ => rw [hc] at hok; cases hok
    | error e =>
      rw [hc] at hok
      cases e <;> first | rfl | cases hok
  exact Nested.check_mono hge hbase (by simp [Nested.Settled])

#print axioms annRose_admitted
#print axioms deltaRose_syntactic_inferSort_fails
#print axioms deltaRose_admitted
#print axioms mapTree_admitted
#print axioms badBetaMap_refused

end Mettapedia.Languages.Lean.Spec.Nested.RealizationControls
