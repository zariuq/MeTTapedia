module

public import Mettapedia.Languages.Lean.ConLecheModel.Upstream.Clauses
public import Mettapedia.Languages.Lean.ConLecheModel.SpecSoundness
public import Mettapedia.Languages.Lean.ConLecheModel.SpecBlocks
public import Mettapedia.Languages.Lean.Spec.AdmissionErasure

/-!
# A con-leche model read in the specification's set semantics

con-leche reads its terms as sets (`ConLeche.Expr.eval`), and so does the specification's set
semantics (`SModel.evalS`): a sort is `univ`, a product `piV`, an abstraction `lamV`, an
application `app`, a `let` its body at the value of its definition, a natural-number literal
`Nat.succ` applied to `Nat.zero`, a string literal its expansion (`String.ofList` of its
characters, each `Char.ofNat` of its code, which is how the translation gives it to con-leche),
and a projection con-leche's reading of the field. So a con-leche model, read as a model of the
specification (`toSModel`), gives every term of the specification the same set under both
readings (`eval_exprAt_evalS`).

* **The clauses** (`memS_of_modelOf`, `valueS_of_modelOf`): a constant whose con-leche clause
  holds is a member of what its type denotes, and a definition is what its value denotes.
* **The two readings of a model** (`Models.toV`): a model of an environment, read on the erasure
  of its terms, is a model of the erased environment in lean4lean's reading.
* **Typing read back** (`typedCore_of_isDefEq`, `facts_of_isType`, `facts_of_defEqWF`): a judgment
  of an environment's erasure is a judgment of the core over the environment, so it holds in
  every model of the environment (`SModel.holds_core`): what lean4lean types is well denoted in
  the specification's semantics, and a type denotes a type.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel.Upstream

open Lean4Lean
open ConLeche ConLeche.SetTheory ConLeche.SetModel
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.ConLecheModel

universe u

variable {V : Type u} [SetTheory V]

/-- **A con-leche model as a model of the specification**: a constant is the model's value at
its translated name, and field `i` of a value is con-leche's component `i + 1` of it, as
con-leche reads a projection. -/
noncomputable def toSModel (model : ConLeche.Name → List Nat → V) : SModel V where
  const c ls := model (name c) ls
  proj _ i x := ConLeche.field (i + 1) x

theorem toSModel_toV (model : ConLeche.Name → List Nat → V) :
    (toSModel model).toV = toVModel model := rfl

/-! ## The two readings of a term -/

/-- The literal `n` alike: `Nat.succ` applied `n` times to `Nat.zero`. -/
theorem natLitVal_eq (model : ConLeche.Name → List Nat → V) :
    ∀ n : Nat, ConLeche.natLitVal model n = (toSModel model).natVal n
  | 0 => rfl
  | n + 1 => by
    simp only [ConLeche.natLitVal, SModel.natVal, natLitVal_eq model n]
    rfl

/-- The characters of a string literal alike. -/
theorem eval_charListExpr (model : ConLeche.Name → List Nat → V) (φ : ConLeche.LevelParam → Nat)
    (σ : Nat → V) (ρ : ConLeche.BVarIdx → V) :
    ∀ cs : List Char, ConLeche.Expr.eval model φ σ ρ (charListExpr cs) =
      (toSModel model).charListVal cs
  | [] => rfl
  | c :: cs => by
    simp only [charListExpr, ConLeche.Expr.eval, SModel.charListVal,
      eval_charListExpr model φ σ ρ cs, natLitVal_eq]
    rfl

/-- **A string literal alike**: `String.ofList` of its characters. -/
theorem eval_strExpr (model : ConLeche.Name → List Nat → V) (φ : ConLeche.LevelParam → Nat)
    (σ : Nat → V) (ρ : ConLeche.BVarIdx → V) (s : String) :
    ConLeche.Expr.eval model φ σ ρ (strExpr s) = (toSModel model).strVal s := by
  simp only [strExpr, ConLeche.Expr.eval, SModel.strVal, eval_charListExpr]
  rfl

/-- **The two readings agree** on every term, its universe parameters named from position `k`
on. -/
theorem eval_exprAt_evalS (model : ConLeche.Name → List Nat → V) {k n : Nat} {ns : List Nat}
    (hn : ns.length = n) (σ : Nat → V) :
    ∀ (e : Spec.Expr) (ρ : List V),
      ConLeche.Expr.eval model (assignAt k n ns) σ (env ρ) (exprAt k e) =
        (toSModel model).evalS ns ρ e
  | .bvar i, ρ => rfl
  | .sort l, ρ => by
    simp [exprAt, ConLeche.Expr.eval, SModel.evalS, levelAt_eval hn]
  | .const c us, ρ => by
    simp only [exprAt, ConLeche.Expr.eval, SModel.evalS, toSModel]
    rw [levelsAt_eval hn]
  | .app f a, ρ => by
    simp only [exprAt, ConLeche.Expr.eval, SModel.evalS]
    rw [eval_exprAt_evalS model hn σ f ρ, eval_exprAt_evalS model hn σ a ρ]
  | .lam A b, ρ => by
    simp only [exprAt, ConLeche.Expr.eval, SModel.evalS]
    rw [eval_exprAt_evalS model hn σ A ρ]
    congr 1
    funext x
    rw [push_env, eval_exprAt_evalS model hn σ b (x :: ρ)]
  | .forallE A b, ρ => by
    simp only [exprAt, ConLeche.Expr.eval, SModel.evalS]
    rw [eval_exprAt_evalS model hn σ A ρ]
    congr 1
    funext x
    rw [push_env, eval_exprAt_evalS model hn σ b (x :: ρ)]
  | .letE A v b, ρ => by
    simp only [exprAt, ConLeche.Expr.eval, SModel.evalS]
    rw [eval_exprAt_evalS model hn σ v ρ, push_env,
      eval_exprAt_evalS model hn σ b (_ :: ρ)]
  | .lit (.natVal m), ρ => by
    simp only [exprAt, ConLeche.Expr.eval, SModel.evalS]
    exact natLitVal_eq model m
  | .lit (.strVal s), ρ => by
    simp only [exprAt, SModel.evalS]
    exact eval_strExpr model _ σ (env ρ) s
  | .proj s i e, ρ => by
    simp only [exprAt, ConLeche.Expr.eval, SModel.evalS]
    rw [eval_exprAt_evalS model hn σ e ρ]
    rfl

/-- A closed term read at no bound variable, its universe parameters named from position `k`. -/
theorem eval_exprAt_evalS_closed (model : ConLeche.Name → List Nat → V) {k n : Nat}
    {ns : List Nat} (hn : ns.length = n) (e : Spec.Expr) :
    ConLeche.Expr.eval model (assignAt k n ns) σ₀ ρ₀ (exprAt k e) =
      (toSModel model).evalS ns [] e := by
  have : (ρ₀ : ConLeche.BVarIdx → V) = env [] := by
    funext i
    simp [ρ₀, env]
  rw [this]
  exact eval_exprAt_evalS model hn σ₀ e []

/-- **The two readings agree** on every term. -/
theorem eval_expr_evalS (model : ConLeche.Name → List Nat → V) {n : Nat} {ns : List Nat}
    (hn : ns.length = n) (σ : Nat → V) (e : Spec.Expr) (ρ : List V) :
    ConLeche.Expr.eval model (assign n ns) σ (env ρ) (expr e) = (toSModel model).evalS ns ρ e := by
  rw [← exprAt_zero]; exact eval_exprAt_evalS (k := 0) model hn σ e ρ

/-- A closed term read at no bound variable. -/
theorem eval_expr_evalS_closed (model : ConLeche.Name → List Nat → V) {n : Nat} {ns : List Nat}
    (hn : ns.length = n) (e : Spec.Expr) :
    ConLeche.Expr.eval model (assign n ns) σ₀ ρ₀ (expr e) = (toSModel model).evalS ns [] e := by
  rw [← exprAt_zero]; exact eval_exprAt_evalS_closed (k := 0) model hn e

/-! ## The clauses -/

/-- **The membership clause, read in the specification**: a constant whose con-leche clause
holds, with the translated name, universe parameters (named from position `k` on) and type of a
record, is a member of what the type denotes. -/
theorem memS_of_modelOf_at {model : ConLeche.Name → List Nat → V} {c : ConLeche.ConstantInfo}
    (hc : ConLeche.ModelOf model c) {k : Nat} {n : Lean.Name} {U : Nat} {ty : Spec.Expr}
    (hcv : c.toConstantVal = constValAt k n U ty) (ns : List Nat) (hns : ns.length = U) :
    (toSModel model).const n ns ∈ˢ (toSModel model).evalS ns [] ty := by
  have h := (hc ns (by rw [hcv]; simp [constValAt, paramNamesAt_length, hns])).1
  have hname : c.name = name n := by
    simp only [ConLeche.ConstantInfo.name, hcv, constValAt]
  rw [hname, hcv] at h
  simp only [constValAt] at h
  rw [eval_exprAt_evalS_closed model hns ty] at h
  exact h

/-- **The membership clause, read in the specification.** -/
theorem memS_of_modelOf {model : ConLeche.Name → List Nat → V} {c : ConLeche.ConstantInfo}
    (hc : ConLeche.ModelOf model c) {n : Lean.Name} {U : Nat} {ty : Spec.Expr}
    (hcv : c.toConstantVal = constVal n U ty) (ns : List Nat) (hns : ns.length = U) :
    (toSModel model).const n ns ∈ˢ (toSModel model).evalS ns [] ty :=
  memS_of_modelOf_at hc (k := 0) (by rw [hcv, constValAt_zero]) ns hns

/-- **The value clause of a definition, read in the specification.** -/
theorem valueS_of_modelOf {model : ConLeche.Name → List Nat → V} {n : Lean.Name} {U : Nat}
    {ty v : Spec.Expr} {hint : ConLeche.ReducibilityHint}
    (hc : ConLeche.ModelOf model (.defnInfo (constVal n U ty) (expr v) hint))
    (ns : List Nat) (hns : ns.length = U) :
    (toSModel model).const n ns = (toSModel model).evalS ns [] v := by
  have h := (hc ns (by
    simp only [ConLeche.ConstantInfo.toConstantVal, constVal, paramNames_length, hns])).2
  simp only [ConLeche.ConstantInfo.name, ConLeche.ConstantInfo.toConstantVal, constVal] at h
  rw [eval_expr_evalS_closed model hns v] at h
  exact h

/-! ## The two readings of a model -/

/-- **A model of an environment is a model of its erasure** in lean4lean's reading: every
constant and equation of the erasure comes from the environment (`EnvReadBack`), and the two
readings agree on erased terms (`evalS_ofV`). -/
theorem Models.toV {M : SModel V} {E : Spec.Env} {eqs : Equation → Prop}
    {s : Lean.DefinitionSafety} {venv : VEnv} (he : IsErasure E eqs s venv)
    (hM : M.Models E eqs s) : M.toV.Models venv where
  const_mem {c vci} hc ns hns := by
    obtain ⟨ci, hl, ha, hu, ht⟩ := he.2.2.const_back hc
    obtain ⟨-, -, hm⟩ := hM.const hl ha ns (by rw [hns, hu])
    rw [toV_eq_some.mp ht, evalS_ofV] at hm
    exact hm
  defeq_eq {vdf} hd ns hns := by
    rcases he.2.2.defeq_back hd with ⟨c, ci, val, hl, ha, hv, hu, hlhs, hrhs, -⟩ |
        ⟨df, hdf, ha, hu, hl, hr, -⟩
    · rw [hlhs, eval_const_params _ (by rw [hns, hu])]
      obtain ⟨-, hval⟩ := hM.delta hl ha hv ns (by rw [hns, hu])
      show M.const c ns = _
      rw [hval, toV_eq_some.mp hrhs, evalS_ofV]
    · obtain ⟨-, -, -, -, heq, -⟩ := hM.eqn hdf ha ns (by rw [hns, hu])
      rw [toV_eq_some.mp hl, toV_eq_some.mp hr, evalS_ofV, evalS_ofV] at heq
      exact heq

/-! ## Typing read back -/

/-- **A judgment of an environment's erasure is a judgment of the core** over the environment. -/
theorem typedCore_of_isDefEq {pg : ProjGuardPolicy} {E : Spec.Env} {eqs : Equation → Prop}
    {s : Lean.DefinitionSafety} {venv : VEnv} (he : IsErasure E eqs s venv) {U : Nat}
    {e₁ e₂ A : VExpr} (H : venv.IsDefEq U [] e₁ e₂ A) :
    TypedDefEq false pg E eqs U s [] (ofV e₁) (ofV e₂) (ofV A) :=
  (typedDefEq_core_iff (Γ := []) he.1 he.2.1 he.2.2).mpr H

/-- **A type of the core denotes a type**, well denoted, in every model of a closed environment. -/
theorem facts_of_typedType {pg : ProjGuardPolicy} {M : SModel V} {E : Spec.Env}
    {eqs : Equation → Prop} {s : Lean.DefinitionSafety} (hM : M.Models E eqs s)
    (hE : EnvClosed E eqs) {U : Nat} {A : Spec.Expr} {u : Lean4Lean.VLevel}
    (H : TypedDefEq false pg E eqs U s [] A A (.sort u)) (ns : List Nat) :
    M.WD ns [] A ∧ IsTy (M.evalS ns [] A) := by
  obtain ⟨hwd, -, -, -, -, hmem⟩ := SModel.holds_core hM hE ns H [] .nil
  exact ⟨hwd, IsTy_of_mem_univ hmem⟩

/-- **What lean4lean types as a type denotes a type**, well denoted, in every model of an
environment it erases. -/
theorem facts_of_isType {M : SModel V} {E : Spec.Env} {eqs : Equation → Prop}
    {s : Lean.DefinitionSafety} {venv : VEnv} (he : IsErasure E eqs s venv)
    (hM : M.Models E eqs s) (hE : EnvClosed E eqs) {U : Nat} {A : VExpr}
    (h : venv.IsType U [] A) (ns : List Nat) :
    M.WD ns [] (ofV A) ∧ IsTy (M.evalS ns [] (ofV A)) := by
  obtain ⟨u, hu⟩ := h
  exact facts_of_typedType (pg := .semEqZero) hM hE (typedCore_of_isDefEq he hu) ns

/-- **The sides of an equation lean4lean types are well denoted members of its type**, a type, in
every model of an environment it erases. -/
theorem facts_of_defEqWF {M : SModel V} {E : Spec.Env} {eqs : Equation → Prop}
    {s : Lean.DefinitionSafety} {venv : VEnv} (he : IsErasure E eqs s venv)
    (hM : M.Models E eqs s) (hE : EnvClosed E eqs) {df : VDefEq} (h : df.WF venv)
    (ns : List Nat) :
    M.WD ns [] (ofV df.lhs) ∧ M.WD ns [] (ofV df.rhs) ∧ M.WD ns [] (ofV df.type) ∧
      IsTy (M.evalS ns [] (ofV df.type)) ∧ M.evalS ns [] (ofV df.lhs) ∈ˢ M.evalS ns [] (ofV df.type) := by
  obtain ⟨hl, hr⟩ := h
  obtain ⟨h1, -, h3, h4, -, h6⟩ :=
    SModel.holds_core hM hE ns (typedCore_of_isDefEq (pg := .semEqZero) he hl) [] .nil
  obtain ⟨h1', -, -, -, -, -⟩ :=
    SModel.holds_core hM hE ns (typedCore_of_isDefEq (pg := .semEqZero) he hr) [] .nil
  exact ⟨h1, h1', h3, h4, h6⟩

end Mettapedia.Languages.Lean.ConLecheModel.Upstream
