module

public import Mettapedia.Languages.Lean.Spec.TypedDefEq
public import Lean4Lean.Theory.Typing.Strong

/-!
# Lean's typed definitional equality and lean4lean's judgment

On the terms without `let`, literals and projections, the core of `Spec.TypedDefEq` is lean4lean's
`VEnv.IsDefEq`: every core derivation erases to lean4lean (`TypedDefEq.toLean4Lean`), and every
lean4lean derivation is a core derivation of the embedded terms (`TypedDefEq.ofLean4Lean`), in an
environment whose allowed part erases to exactly an `Ordered` lean4lean environment.

* **Converse erasure** (`TypedDefEq.ofLean4Lean`): a lean4lean derivation, in an `Ordered`
  environment whose constants and equations all come from `E` (`EnvReadBack`), is a core
  derivation of the embedded terms (`ofV`), below any outer context. It is a homomorphism: each
  of lean4lean's thirteen rules is the constructor of the same name, its unfoldings are `delta`
  and its other equations `extra`.
* **The core is lean4lean's judgment** (`typedDefEq_core_iff`): with `EnvSim` as well, over a
  context of hypotheses, the core judgment on embedded terms holds exactly when lean4lean's does.
* **Level-equivalent instances convert** (`instL_upToLevels_conv`): in such an environment, a
  closed typed term instantiated at scoped levels converts with every scoped term equal to it up
  to level equivalence. Its instances are the types and values of constants (`instType_conv`,
  `instValue_conv`, bundled as `PolyInstConv`) and the sides and types of equations
  (`eqnSide_conv`, `eqnType_conv`, bundled as `PolyInstEq`).
* **Controls.** Positive: the polymorphic identity at `Sort (max u u)`, whose level-simplified
  instance at `u := 0` converts with the plain one (`PolyInstControl.idd_type_conv`,
  `PolyInstControl.idd_value_conv`). Negative: an environment declaring `c.{u} : d.{max u u} Prop` without
  `d` is simulated by an `Ordered` lean4lean environment, yet level-equivalent instances do not
  convert (`PolyInstControl.polyInstConv_fails_without_readBack`), so `EnvReadBack` cannot be
      dropped.
-/

open Lean (DefinitionSafety QuotKind)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean Expr

/-! ## 1. Contexts of lean4lean's terms -/

theorem ctxToV_ctxOfV : ∀ Γ : List VExpr, ctxToV (ctxOfV Γ) = some Γ
  | [] => rfl
  | A :: Γ => ctxToV_cons (toV_ofV A) (ctxToV_ctxOfV Γ)

/-- lean4lean's lookup is a lookup in the embedded context. -/
theorem lookup_ofV {Γ : List VExpr} {i : Nat} {A : VExpr} (h : Lookup Γ i A) :
    LocalTyLookup (ctxOfV Γ) i (ofV A) := by
  induction h with
  | zero => rw [ofV_lift]; exact .zeroC
  | succ _ ih => rw [ofV_lift]; exact .succ ih

/-! ## 2. Converse erasure -/

section Converse

variable {venv : VEnv} {E : Env} {eqs : Equation → Prop} {safety : DefinitionSafety}
  {pg : ProjGuardPolicy} {U : Nat}

/-- **Converse erasure.** In an `Ordered` lean4lean environment whose objects all come from `E`,
a lean4lean derivation is a core derivation of the embedded terms, in the embedded context below
any outer context `Δ₀`. -/
theorem TypedDefEq.ofLean4Lean (henv : venv.Ordered) (hback : EnvReadBack E eqs safety venv)
    {Γ : List VExpr} {e₁ e₂ A : VExpr} (H : venv.IsDefEq U Γ e₁ e₂ A) (Δ₀ : List LocalDecl) :
    TypedDefEq false pg E eqs U safety (ctxOfV Γ ++ Δ₀) (ofV e₁) (ofV e₂) (ofV A) := by
  induction H with
  | bvar h => exact .bvar ((lookup_ofV h).append Δ₀)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 h3 => exact .sortDF h1 h2 h3
  | constDF h1 h2 h3 h4 h5 =>
    obtain ⟨ci', hlk, hall, huv, hty⟩ := hback.const_back h1
    have hty' := eq_ofV_of_toV hty
    obtain ⟨v, hv⟩ := henv.constWF h1
    have hscT : ci'.type.LevelWF ci'.uvars := by
      rw [hty', levelWF_ofV, ← huv]; exact (hv.levelWF trivial).1
    rw [ofV_instL, ← hty']
    exact .constDF hlk hall hscT h2 h3 (h4.trans huv) h5
  | appDF _ _ ih1 ih2 =>
    rw [ofV_inst]
    exact .appDF ih1 ih2
  | lamDF _ _ ih1 ih2 => exact .lamDF ih1 ih2
  | forallEDF _ _ ih1 ih2 => exact .forallEDF ih1 ih2
  | defeqDF _ _ ih1 ih2 => exact .defeqDF ih1 ih2
  | beta _ _ ih1 ih2 =>
    rw [ofV_inst, ofV_inst]
    exact .beta ih1 ih2
  | eta _ ih =>
    show TypedDefEq false pg E eqs U safety _ (.lam (ofV _) (.app (ofV (VExpr.lift _)) (.bvar
        0))) _ _
    rw [ofV_lift]
    exact .eta ih
  | proofIrrel _ _ _ ih1 ih2 ih3 => exact .proofIrrel ih1 ih2 ih3
  | @extra df ls _ h1 h2 h3 =>
    obtain ⟨hl, hr⟩ := henv.defEqWF h1
    have hwl := hl.levelWF trivial
    have hwr := hr.levelWF trivial
    rcases hback.defeq_back h1 with
      ⟨c, ci, val, hlk, hall, hdv, huv, hlhs, hrhs, htype⟩ |
        ⟨dr, hdr, hal, huv, hlhs, hrhs, htype⟩
    · have hval := eq_ofV_of_toV hrhs
      have htyp := eq_ofV_of_toV htype
      have hscV : val.LevelWF ci.uvars := by rw [hval, levelWF_ofV, ← huv]; exact hwr.1
      have hscT : ci.type.LevelWF ci.uvars := by rw [htyp, levelWF_ofV, ← huv]; exact hwr.2.2
      have hlen : ls.length = ci.uvars := h3.trans huv
      have hlhs' : df.lhs.instL ls = .const c ls := by
        rw [hlhs]
        simp only [VExpr.instL]
        rw [VLevel.inst_map_id hlen]
      rw [hlhs', ofV_instL, ofV_instL, ← hval, ← htyp]
      exact .delta hlk hall hdv hscT hscV h2 hlen
    · have hL := eq_ofV_of_toV hlhs
      have hR := eq_ofV_of_toV hrhs
      have hT := eq_ofV_of_toV htype
      rw [ofV_instL, ofV_instL, ofV_instL, ← hL, ← hR, ← hT]
      exact .extra hdr hal (by rw [hL, levelWF_ofV, ← huv]; exact hwl.1)
        (by rw [hR, levelWF_ofV, ← huv]; exact hwr.1) (by rw [hT, levelWF_ofV, ← huv]; exact
            hwl.2.2)
        h2 (h3.trans huv)

/-- A closed lean4lean judgment is a judgment of the embedded terms in every context, for both
values of `ext`. -/
theorem TypedDefEq.ofLean4Lean_closed {ext : Bool} (henv : venv.Ordered)
    (hback : EnvReadBack E eqs safety venv) {e₁ e₂ A : VExpr} (H : venv.IsDefEq U [] e₁ e₂ A)
    (Γ : List LocalDecl) : TypedDefEq ext pg E eqs U safety Γ (ofV e₁) (ofV e₂) (ofV A) := by
  have h : TypedDefEq false pg E eqs U safety Γ (ofV e₁) (ofV e₂) (ofV A) :=
    TypedDefEq.ofLean4Lean henv hback H Γ
  cases ext
  · exact h
  · exact h.toExt

/-- **The core judgment is lean4lean's.** In an environment whose allowed part erases to exactly
an `Ordered` lean4lean environment, over a context of hypotheses, the core judgment on lean4lean's
terms holds exactly when lean4lean's judgment does. -/
theorem typedDefEq_core_iff (henv : venv.Ordered) (hsim : EnvSim E eqs safety venv)
    (hback : EnvReadBack E eqs safety venv) {Γ : List VExpr} {e₁ e₂ A : VExpr} :
    TypedDefEq false pg E eqs U safety (ctxOfV Γ) (ofV e₁) (ofV e₂) (ofV A) ↔
      venv.IsDefEq U Γ e₁ e₂ A := by
  constructor
  · intro H
    obtain ⟨v₁, v₂, vA, h₁, h₂, hA, hd⟩ := H.toLean4Lean hsim (ctxToV_ctxOfV Γ)
    rw [toV_ofV] at h₁ h₂ hA
    cases h₁; cases h₂; cases hA
    exact hd
  · intro H
    simpa using TypedDefEq.ofLean4Lean (pg := pg) henv hback H []

end Converse

/-! ## 3. Level-equivalent instances convert in well-formed environments -/

/-- Level-equivalent scoped terms erase to terms lean4lean regards as equal up to levels. -/
theorem EqUpToLevels.toV {U : Nat} :
    ∀ {R₁ R₂ : Expr}, EqUpToLevels R₁ R₂ → R₁.LevelWF U → R₂.LevelWF U →
      ∀ {v₁ : VExpr}, Spec.toV R₁ = some v₁ →
        ∃ v₂, Spec.toV R₂ = some v₂ ∧ VEnv.EqUpToLevels U v₁ v₂
  | _, _, .bvar i, _, _, _, h => by
    simp only [Spec.toV, Option.some.injEq] at h; subst h
    exact ⟨_, rfl, .bvar⟩
  | _, _, .sort huv, h₁, h₂, _, h => by
    simp only [Spec.toV, Option.some.injEq] at h; subst h
    exact ⟨_, rfl, .sort h₁ h₂ huv⟩
  | _, _, .const c huv, h₁, h₂, _, h => by
    simp only [Spec.toV, Option.some.injEq] at h; subst h
    exact ⟨_, rfl, .const h₁ h₂ huv⟩
  | _, _, .app hf ha, h₁, h₂, _, h => by
    obtain ⟨vx, vy, hvx, hvy, rfl⟩ := toV_bind2 h
    obtain ⟨vx', hvx', ex⟩ := EqUpToLevels.toV hf h₁.1 h₂.1 hvx
    obtain ⟨vy', hvy', ey⟩ := EqUpToLevels.toV ha h₁.2 h₂.2 hvy
    exact ⟨.app vx' vy', by simp [Spec.toV, hvx', hvy'], .app ex ey⟩
  | _, _, .lam hA hb, h₁, h₂, _, h => by
    obtain ⟨vx, vy, hvx, hvy, rfl⟩ := toV_bind2 h
    obtain ⟨vx', hvx', ex⟩ := EqUpToLevels.toV hA h₁.1 h₂.1 hvx
    obtain ⟨vy', hvy', ey⟩ := EqUpToLevels.toV hb h₁.2 h₂.2 hvy
    exact ⟨.lam vx' vy', by simp [Spec.toV, hvx', hvy'], .lam ex ey⟩
  | _, _, .forallE hA hb, h₁, h₂, _, h => by
    obtain ⟨vx, vy, hvx, hvy, rfl⟩ := toV_bind2 h
    obtain ⟨vx', hvx', ex⟩ := EqUpToLevels.toV hA h₁.1 h₂.1 hvx
    obtain ⟨vy', hvy', ey⟩ := EqUpToLevels.toV hb h₁.2 h₂.2 hvy
    exact ⟨.forallE vx' vy', by simp [Spec.toV, hvx', hvy'], .forallE ex ey⟩
  | _, _, .letE .., _, _, _, h | _, _, .lit _, _, _, _, h | _, _, .proj .., _, _, _, h => by
    simp [Spec.toV] at h

section WellFormed

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop} {U : Nat}
  {safety : DefinitionSafety} {venv : VEnv}

/-- **Level-equivalent instances convert.** In an `Ordered` lean4lean environment whose objects
come from `E`, a closed term `S` typed at `T` with `n` universe parameters, instantiated at levels
scoped by `U`, converts with every scoped term equal to the instance up to level equivalence, at
the instantiated type, in every context. -/
theorem instL_upToLevels_conv (henv : venv.Ordered) (hback : EnvReadBack E eqs safety venv)
    {n : Nat} {S T : VExpr} (hS : venv.HasType n [] S T) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF U) {X : Expr} (hX : EqUpToLevels X ((ofV S).instL ls))
    (hXs : X.LevelWF U) (Γ : List LocalDecl) :
    TypedDefEq ext pg E eqs U safety Γ ((ofV S).instL ls) X ((ofV T).instL ls) := by
  have hi := hS.instL hls
  have hSl : Spec.toV ((ofV S).instL ls) = some (S.instL ls) := by rw [← ofV_instL, toV_ofV]
  obtain ⟨vX, hvX, hEq⟩ := EqUpToLevels.toV hX.symm (LevelWF.instL hls _) hXs hSl
  have hd := VEnv.IsDefEq.eqUpToLevels (Γ := []) henv trivial hi hEq
  have h := TypedDefEq.ofLean4Lean_closed (ext := ext) (pg := pg) henv hback hd Γ
  rwa [ofV_instL, ofV_instL, ← eq_ofV_of_toV hvX] at h

/-- The type of an allowed constant, instantiated plainly and up to level equivalence, converts
at a sort. -/
theorem instType_conv (henv : venv.Ordered) (hsim : EnvSim E eqs safety venv)
    (hback : EnvReadBack E eqs safety venv) {Γ : List LocalDecl} {c : Name} {ci : ConstInfo}
    {ls : List VLevel} {T : Expr} (hc : E.lookup c = some ci) (ha : constAllowed safety ci)
    (hls : ∀ l ∈ ls, l.WF U) (hal : EqUpToLevels T (ci.type.instL ls)) (hT : T.LevelWF U) :
    ∃ u, TypedDefEq ext pg E eqs U safety Γ (ci.type.instL ls) T (.sort u) := by
  obtain ⟨vty, hvty, hvc⟩ := hsim.const_sim hc ha
  obtain ⟨v, hv⟩ := henv.constWF hvc
  rw [eq_ofV_of_toV hvty] at hal ⊢
  exact ⟨v.inst ls, instL_upToLevels_conv henv hback hv hls hal hT Γ⟩

/-- The value of an allowed definition, instantiated plainly and up to level equivalence,
converts at the plainly instantiated type. -/
theorem instValue_conv (henv : venv.Ordered) (hsim : EnvSim E eqs safety venv)
    (hback : EnvReadBack E eqs safety venv) {Γ : List LocalDecl} {c : Name} {ci : ConstInfo}
    {val : Expr} {ls : List VLevel} {V : Expr} (hc : E.lookup c = some ci)
    (ha : constAllowed safety ci) (hdv : ci.deltaValue? = some val) (hls : ∀ l ∈ ls, l.WF U)
    (hal : EqUpToLevels V (val.instL ls)) (hV : V.LevelWF U) :
    TypedDefEq ext pg E eqs U safety Γ (val.instL ls) V (ci.type.instL ls) := by
  obtain ⟨vty, vval, hvty, hvval, hvdf⟩ := hsim.delta_sim hc ha hdv
  obtain ⟨_, hr⟩ := henv.defEqWF hvdf
  rw [eq_ofV_of_toV hvval] at hal ⊢
  rw [eq_ofV_of_toV hvty]
  exact instL_upToLevels_conv henv hback hr hls hal hV Γ

/-- A side of an equation (`side = true`: the left side), instantiated plainly and up to level
equivalence, converts at the plainly instantiated type. -/
theorem eqnSide_conv (henv : venv.Ordered) (hsim : EnvSim E eqs safety venv)
    (hback : EnvReadBack E eqs safety venv) (side : Bool) {Γ : List LocalDecl} {df : Equation}
    {ls : List VLevel} {X : Expr} (hdf : eqs df) (hdfa : eqAllowed safety df)
    (hls : ∀ l ∈ ls, l.WF U)
    (hal : EqUpToLevels X ((if side then df.lhs else df.rhs).instL ls)) (hX : X.LevelWF U) :
    TypedDefEq ext pg E eqs U safety Γ ((if side then df.lhs else df.rhs).instL ls) X
      (df.type.instL ls) := by
  obtain ⟨vl, vr, vt, hvl, hvr, hvt, hvdf⟩ := hsim.extra_sim hdf hdfa
  obtain ⟨hl, hr⟩ := henv.defEqWF hvdf
  rw [eq_ofV_of_toV hvt]
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte] at hal ⊢
    rw [eq_ofV_of_toV hvr] at hal ⊢
    exact instL_upToLevels_conv henv hback hr hls hal hX Γ
  · simp only [↓reduceIte] at hal ⊢
    rw [eq_ofV_of_toV hvl] at hal ⊢
    exact instL_upToLevels_conv henv hback hl hls hal hX Γ

/-- The type of an equation, instantiated plainly and up to level equivalence, converts at a
sort. -/
theorem eqnType_conv (henv : venv.Ordered) (hsim : EnvSim E eqs safety venv)
    (hback : EnvReadBack E eqs safety venv) {Γ : List LocalDecl} {df : Equation}
    {ls : List VLevel} {T : Expr} (hdf : eqs df) (hdfa : eqAllowed safety df)
    (hls : ∀ l ∈ ls, l.WF U)
    (hal : EqUpToLevels T (df.type.instL ls)) (hT : T.LevelWF U) :
    ∃ u, TypedDefEq ext pg E eqs U safety Γ (df.type.instL ls) T (.sort u) := by
  obtain ⟨vl, vr, vt, hvl, hvr, hvt, hvdf⟩ := hsim.extra_sim hdf hdfa
  obtain ⟨hl, _⟩ := henv.defEqWF hvdf
  obtain ⟨v, hv⟩ := VEnv.IsDefEq.isType (Γ := []) henv trivial hl
  rw [eq_ofV_of_toV hvt] at hal ⊢
  exact ⟨v.inst ls, instL_upToLevels_conv henv hback hv hls hal hT Γ⟩

/-- **Level-equivalent instantiations of constants convert**: for every allowed constant and
every list of scoped levels of its arity, its type instantiated plainly converts with each
scoped term equal to it up to level equivalence, at a sort, and so does a definition's value at
the instantiated type. -/
structure PolyInstConv (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop)
    (U : Nat) (safety : DefinitionSafety) : Prop where
  type : ∀ {Γ : List LocalDecl} {c : Name} {ci : ConstInfo} {ls : List VLevel} {T : Expr},
    E.lookup c = some ci → constAllowed safety ci → (∀ l ∈ ls, l.WF U) →
    ls.length = ci.uvars → EqUpToLevels T (ci.type.instL ls) → T.LevelWF U →
    ∃ u, TypedDefEq ext pg E eqs U safety Γ (ci.type.instL ls) T (.sort u)
  value : ∀ {Γ : List LocalDecl} {c : Name} {ci : ConstInfo} {val : Expr} {ls : List VLevel}
    {V : Expr}, E.lookup c = some ci → constAllowed safety ci → ci.deltaValue? = some val →
    (∀ l ∈ ls, l.WF U) → ls.length = ci.uvars → EqUpToLevels V (val.instL ls) → V.LevelWF U →
    TypedDefEq ext pg E eqs U safety Γ (val.instL ls) V (ci.type.instL ls)

/-- **Level-equivalent instantiations of equations convert**: both sides at the instantiated
type, and the type at a sort. -/
structure PolyInstEq (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop)
    (U : Nat) (safety : DefinitionSafety) : Prop where
  lhs : ∀ {Γ : List LocalDecl} {df : Equation} {ls : List VLevel} {L : Expr},
    eqs df → eqAllowed safety df → (∀ l ∈ ls, l.WF U) → ls.length = df.uvars →
    EqUpToLevels L (df.lhs.instL ls) →
    L.LevelWF U → TypedDefEq ext pg E eqs U safety Γ (df.lhs.instL ls) L (df.type.instL ls)
  rhs : ∀ {Γ : List LocalDecl} {df : Equation} {ls : List VLevel} {R : Expr},
    eqs df → eqAllowed safety df → (∀ l ∈ ls, l.WF U) → ls.length = df.uvars →
    EqUpToLevels R (df.rhs.instL ls) →
    R.LevelWF U → TypedDefEq ext pg E eqs U safety Γ (df.rhs.instL ls) R (df.type.instL ls)
  type : ∀ {Γ : List LocalDecl} {df : Equation} {ls : List VLevel} {T : Expr},
    eqs df → eqAllowed safety df → (∀ l ∈ ls, l.WF U) → ls.length = df.uvars →
    EqUpToLevels T (df.type.instL ls) →
    T.LevelWF U → ∃ u, TypedDefEq ext pg E eqs U safety Γ (df.type.instL ls) T (.sort u)

/-- **`PolyInstConv` holds in every well-formed environment**: one whose allowed part erases to
exactly an `Ordered` lean4lean environment (`EnvSim` and `EnvReadBack`). -/
theorem polyInstConv_of_wellFormed (henv : venv.Ordered) (hsim : EnvSim E eqs safety venv)
    (hback : EnvReadBack E eqs safety venv) : PolyInstConv ext pg E eqs U safety where
  type hc ha hls _ hal hT := instType_conv henv hsim hback hc ha hls hal hT
  value hc ha hdv hls _ hal hV := instValue_conv henv hsim hback hc ha hdv hls hal hV

/-- **`PolyInstEq` holds in every well-formed environment.** -/
theorem polyInstEq_of_wellFormed (henv : venv.Ordered) (hsim : EnvSim E eqs safety venv)
    (hback : EnvReadBack E eqs safety venv) : PolyInstEq ext pg E eqs U safety where
  lhs hdf hdfa hls _ hal hL := eqnSide_conv henv hsim hback true hdf hdfa hls hal hL
  rhs hdf hdfa hls _ hal hR := eqnSide_conv henv hsim hback false hdf hdfa hls hal hR
  type hdf hdfa hls _ hal hT := eqnType_conv henv hsim hback hdf hdfa hls hal hT

end WellFormed

/-! ## 4. Positive control: a universe-polymorphic definition -/

namespace PolyInstControl

/-- The polymorphic identity's name. -/
def iddName : Name := `idd

/-- `∀ (α : Sort l), α → α`. -/
def polyIdType (l : VLevel) : Expr := .forallE (.sort l) (.forallE (.bvar 0) (.bvar 1))

/-- `fun (α : Sort l) (a : α) => a`. -/
def polyIdValue (l : VLevel) : Expr := .lam (.sort l) (.lam (.bvar 0) (.bvar 0))

/-- `max u u`. -/
def maxUU : VLevel := .max (.param 0) (.param 0)

/-- `def idd.{u} : ∀ (α : Sort (max u u)), α → α := fun α a => a`. -/
def iddInfo : ConstInfo := .defnInfo iddName 1 (polyIdType maxUU) (polyIdValue maxUU) .safe

/-- The environment holding only `idd`. -/
def EIdd : Env := Env.empty.extend iddInfo

/-- `∀ (α : Sort l), α → α` in lean4lean. -/
def vPolyIdType (l : VLevel) : VExpr := .forallE (.sort l) (.forallE (.bvar 0) (.bvar 1))

/-- `fun (α : Sort l) (a : α) => a` in lean4lean. -/
def vPolyIdValue (l : VLevel) : VExpr := .lam (.sort l) (.lam (.bvar 0) (.bvar 0))

/-- lean4lean's environment after adding the constant `idd`. -/
def venvIdd₀ : VEnv :=
  { VEnv.empty with
    constants := fun n => if iddName = n then some ⟨1, vPolyIdType maxUU⟩ else
        VEnv.empty.constants n }

/-- lean4lean's environment after adding `idd` and its unfolding. -/
def venvIdd : VEnv :=
  venvIdd₀.addDefEq ⟨1, .const iddName (VLevel.params 1), vPolyIdValue maxUU, vPolyIdType maxUU⟩

theorem vPolyIdType_hasType {env : VEnv} {l : VLevel} (hl : l.WF 1) :
    env.HasType 1 [] (vPolyIdType l) (.sort (.imax (.succ l) (.imax l l))) :=
  .forallE (.sort hl) (.forallE (.bvar .zero) (.bvar (.succ .zero)))

theorem vPolyIdValue_hasType {env : VEnv} {l : VLevel} (hl : l.WF 1) :
    env.HasType 1 [] (vPolyIdValue l) (vPolyIdType l) :=
  .lam (.sort hl) (.lam (.bvar .zero) (.bvar .zero))

theorem maxUU_wf : maxUU.WF 1 := ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩

theorem venvIdd_ordered : venvIdd.Ordered := by
  refine .defeq (.const .empty ⟨_, vPolyIdType_hasType maxUU_wf⟩ rfl) ⟨?_, ?_⟩
  · refine .const (ci := ⟨1, vPolyIdType maxUU⟩) ?_ VLevel.params_wf VLevel.params_length
    simp [venvIdd₀]
  · exact vPolyIdValue_hasType maxUU_wf

theorem EIdd_lookup {c : Name} {ci : ConstInfo} (h : EIdd.lookup c = some ci) :
    c = iddName ∧ ci = iddInfo := by
  by_cases hc : c = iddName
  · subst hc
    simp only [EIdd, Env.extend, iddInfo, ConstInfo.name, ↓reduceIte, Option.some.injEq] at h
    exact ⟨rfl, h.symm⟩
  · simp [EIdd, Env.extend, Env.empty, iddInfo, ConstInfo.name, hc] at h

theorem iddInfo_allowed : constAllowed .safe iddInfo :=
  ⟨fun h => by simp [iddInfo, ConstInfo.isUnsafe] at h,
    fun h => by simp [iddInfo, ConstInfo.isPartial] at h⟩

theorem envSim_idd : EnvSim EIdd (fun _ => False) .safe venvIdd where
  const_sim h _ := by
    obtain ⟨rfl, rfl⟩ := EIdd_lookup h
    exact ⟨vPolyIdType maxUU, rfl,
      by simp [venvIdd, venvIdd₀, VEnv.addDefEq, iddInfo, ConstInfo.uvars, vPolyIdType]⟩
  delta_sim h _ hdv := by
    obtain ⟨rfl, rfl⟩ := EIdd_lookup h
    simp only [iddInfo, ConstInfo.deltaValue?, Option.some.injEq] at hdv
    subst hdv
    exact ⟨_, _, rfl, rfl, .inl rfl⟩
  extra_sim h := h.elim

theorem envReadBack_idd : EnvReadBack EIdd (fun _ => False) .safe venvIdd where
  const_back h := by
    simp only [venvIdd, venvIdd₀, VEnv.addDefEq, VEnv.empty] at h
    split at h
    · rename_i hn
      subst hn
      cases h
      exact ⟨iddInfo, by simp [EIdd, Env.extend, iddInfo, ConstInfo.name], iddInfo_allowed, rfl,
          rfl⟩
    · cases h
  defeq_back h := by
    rcases h with rfl | h
    · exact .inl ⟨iddName, iddInfo, polyIdValue maxUU,
        by simp [EIdd, Env.extend, iddInfo, ConstInfo.name], iddInfo_allowed, rfl, rfl, rfl, rfl,
        rfl⟩
    · exact h.elim

/-- `idd` at universe `0`: its type with the level simplified (`max 0 0` to `0`) converts with the
plain instantiation. -/
theorem idd_type_conv (pg : ProjGuardPolicy) :
    ∃ u, TypedDefEq true pg EIdd (fun _ => False) 0 .safe []
      (polyIdType (.max .zero .zero)) (polyIdType .zero) (.sort u) :=
  (polyInstConv_of_wellFormed (ext := true) (pg := pg) (U := 0)
    venvIdd_ordered envSim_idd envReadBack_idd).type (Γ := []) (c := iddName) (ci := iddInfo)
    (ls := [.zero]) (by simp [EIdd, Env.extend, iddInfo, ConstInfo.name]) iddInfo_allowed
    (by decide) rfl
    (.forallE (.sort ((VLevel.max_self (a := VLevel.zero)).symm)) (EqUpToLevels.refl _))
    (by decide)

/-- `idd` at universe `0`: its value with the level simplified converts with the plain
instantiation, at the plainly instantiated type. -/
theorem idd_value_conv (pg : ProjGuardPolicy) :
    TypedDefEq true pg EIdd (fun _ => False) 0 .safe []
      (polyIdValue (.max .zero .zero)) (polyIdValue .zero) (polyIdType (.max .zero .zero)) :=
  (polyInstConv_of_wellFormed (ext := true) (pg := pg) (U := 0)
    venvIdd_ordered envSim_idd envReadBack_idd).value (Γ := []) (c := iddName) (ci := iddInfo)
    (ls := [.zero]) (by simp [EIdd, Env.extend, iddInfo, ConstInfo.name]) iddInfo_allowed rfl
    (by decide) rfl
    (.lam (.sort ((VLevel.max_self (a := VLevel.zero)).symm)) (EqUpToLevels.refl _))
    (by decide)

/-! ## 5. Negative control: `Ordered` and `EnvSim` alone do not give `PolyInstConv`

`E` declares `c.{u} : d.{max u u} Prop` without declaring `d`. A lean4lean environment that also
declares `d.{v} : Type → Type` is `Ordered` and simulates `E`, but does not read back from `E`. In
`TypedDefEq` over `E`, the constant `d` only ever occurs at a level `max l l`, so the
level-simplified instance `d.{0} Prop` of `c`'s type does not convert with the plain one. -/

/-- Every occurrence of the constant `d` carries the single level `max l l`, for some `l`. -/
def DMaxSelf (d : Name) : Expr → Prop
  | .const n ls => n = d → ∃ l, ls = [.max l l]
  | .app f a => DMaxSelf d f ∧ DMaxSelf d a
  | .lam t b | .forallE t b => DMaxSelf d t ∧ DMaxSelf d b
  | .letE t v b => DMaxSelf d t ∧ DMaxSelf d v ∧ DMaxSelf d b
  | .proj _ _ s => DMaxSelf d s
  | .bvar _ | .sort _ | .lit _ => True

theorem DMaxSelf.liftN {d : Name} {n : Nat} :
    ∀ {e : Expr} {k : Nat}, DMaxSelf d e → DMaxSelf d (e.liftN n k)
  | .bvar _, _, _ => trivial
  | .sort _, _, h | .const .., _, h | .lit _, _, h => h
  | .app _ _, _, h => ⟨DMaxSelf.liftN h.1, DMaxSelf.liftN h.2⟩
  | .lam _ _, _, h | .forallE _ _, _, h => ⟨DMaxSelf.liftN h.1, DMaxSelf.liftN h.2⟩
  | .letE _ _ _, _, h => ⟨DMaxSelf.liftN h.1, DMaxSelf.liftN h.2.1, DMaxSelf.liftN h.2.2⟩
  | .proj _ _ s, _, h => DMaxSelf.liftN (e := s) h

theorem DMaxSelf.inst {d : Name} {a : Expr} (ha : DMaxSelf d a) :
    ∀ {e : Expr} {k : Nat}, DMaxSelf d e → DMaxSelf d (e.inst a k)
  | .bvar i, k, _ => by
    rw [inst_bvar]
    split
    · trivial
    · split
      · exact DMaxSelf.liftN ha
      · trivial
  | .sort _, _, h | .const .., _, h | .lit _, _, h => h
  | .app _ _, _, h => ⟨DMaxSelf.inst ha h.1, DMaxSelf.inst ha h.2⟩
  | .lam _ _, _, h | .forallE _ _, _, h => ⟨DMaxSelf.inst ha h.1, DMaxSelf.inst ha h.2⟩
  | .letE _ _ _, _, h => ⟨DMaxSelf.inst ha h.1, DMaxSelf.inst ha h.2.1, DMaxSelf.inst ha h.2.2⟩
  | .proj _ _ s, _, h => DMaxSelf.inst ha (e := s) h

theorem DMaxSelf.instL {d : Name} {us : List VLevel} :
    ∀ {e : Expr}, DMaxSelf d e → DMaxSelf d (e.instL us)
  | .const _ _, h => fun hn => by
    obtain ⟨l, rfl⟩ := h hn
    exact ⟨l.inst us, rfl⟩
  | .bvar _, h | .sort _, h | .lit _, h => h
  | .app _ _, h => ⟨DMaxSelf.instL h.1, DMaxSelf.instL h.2⟩
  | .lam _ _, h | .forallE _ _, h => ⟨DMaxSelf.instL h.1, DMaxSelf.instL h.2⟩
  | .letE _ _ _, h => ⟨DMaxSelf.instL h.1, DMaxSelf.instL h.2.1, DMaxSelf.instL h.2.2⟩
  | .proj _ _ s, h => DMaxSelf.instL (e := s) h

theorem DMaxSelf.lookup {d : Name} {Γ : List LocalDecl} {i : Nat} {A : Expr}
    (h : LocalTyLookup Γ i A) (hΓ : ∀ x ∈ Γ, DMaxSelf d x.type) : DMaxSelf d A := by
  induction h with
  | @zeroC ty Γ => exact DMaxSelf.liftN (hΓ (.cdecl ty) List.mem_cons_self)
  | @zeroL ty val Γ => exact DMaxSelf.liftN (hΓ (.ldecl ty val) List.mem_cons_self)
  | succ _ ih => exact DMaxSelf.liftN (ih fun y hy => hΓ y (List.mem_cons_of_mem _ hy))

theorem DMaxSelf.cons {d : Name} {Γ : List LocalDecl} {A : Expr} (hA : DMaxSelf d A)
    (hΓ : ∀ x ∈ Γ, DMaxSelf d x.type) : ∀ x ∈ LocalDecl.cdecl A :: Γ, DMaxSelf d x.type := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hA
  · exact hΓ x hx

/-- In an environment where `d` is not a constant, every constant type satisfies `DMaxSelf d` and
nothing unfolds, every term of a core judgment without equations satisfies `DMaxSelf d` when its
context does. -/
theorem dMaxSelf_of_typedDefEq {pg : ProjGuardPolicy} {E : Env} {U : Nat}
    {safety : DefinitionSafety} {d : Name}
    (hE : ∀ c ci, E.lookup c = some ci → c ≠ d ∧ DMaxSelf d ci.type ∧ ci.deltaValue? = none)
    {Γ : List LocalDecl} {e₁ e₂ A : Expr}
    (H : TypedDefEq false pg E (fun _ => False) U safety Γ e₁ e₂ A) :
    (∀ x ∈ Γ, DMaxSelf d x.type) → DMaxSelf d e₁ ∧ DMaxSelf d e₂ ∧ DMaxSelf d A := by
  induction H with
  | bvar hl => exact fun hΓ => ⟨trivial, trivial, DMaxSelf.lookup hl hΓ⟩
  | symm _ ih => exact fun hΓ => ⟨(ih hΓ).2.1, (ih hΓ).1, (ih hΓ).2.2⟩
  | trans _ _ ih1 ih2 => exact fun hΓ => ⟨(ih1 hΓ).1, (ih2 hΓ).2.1, (ih1 hΓ).2.2⟩
  | sortDF => exact fun _ => ⟨trivial, trivial, trivial⟩
  | @constDF _ c ci _ _ hc =>
    exact fun _ => ⟨fun h => absurd h (hE c ci hc).1, fun h => absurd h (hE c ci hc).1,
      DMaxSelf.instL (hE c ci hc).2.1⟩
  | appDF _ _ ihf iha =>
    exact fun hΓ => ⟨⟨(ihf hΓ).1, (iha hΓ).1⟩, ⟨(ihf hΓ).2.1, (iha hΓ).2.1⟩,
      DMaxSelf.inst (iha hΓ).1 (ihf hΓ).2.2.2⟩
  | lamDF _ _ ihA ihb =>
    exact fun hΓ =>
      have hb := ihb (DMaxSelf.cons (ihA hΓ).1 hΓ)
      ⟨⟨(ihA hΓ).1, hb.1⟩, ⟨(ihA hΓ).2.1, hb.2.1⟩, ⟨(ihA hΓ).1, hb.2.2⟩⟩
  | forallEDF _ _ ihA ihb =>
    exact fun hΓ =>
      have hb := ihb (DMaxSelf.cons (ihA hΓ).1 hΓ)
      ⟨⟨(ihA hΓ).1, hb.1⟩, ⟨(ihA hΓ).2.1, hb.2.1⟩, trivial⟩
  | defeqDF _ _ ihAB ihe => exact fun hΓ => ⟨(ihe hΓ).1, (ihe hΓ).2.1, (ihAB hΓ).2.1⟩
  | beta _ _ ihe ihe' =>
    exact fun hΓ =>
      have he := ihe (DMaxSelf.cons (ihe' hΓ).2.2 hΓ)
      ⟨⟨⟨(ihe' hΓ).2.2, he.1⟩, (ihe' hΓ).1⟩, DMaxSelf.inst (ihe' hΓ).1 he.1,
        DMaxSelf.inst (ihe' hΓ).1 he.2.2⟩
  | eta _ ihe =>
    exact fun hΓ => ⟨⟨(ihe hΓ).2.2.1, DMaxSelf.liftN (ihe hΓ).1, trivial⟩, (ihe hΓ).1,
      (ihe hΓ).2.2⟩
  | proofIrrel _ _ _ _ ih2 ih3 => exact fun hΓ => ⟨(ih2 hΓ).1, (ih3 hΓ).1, (ih2 hΓ).2.2⟩
  | @delta _ c ci _ _ hc _ hdv =>
    rw [(hE c ci hc).2.2] at hdv
    cases hdv
  | extra hdf => exact hdf.elim
  | bvarZeta h | letDF h | zeta h | natLitDF h | strLitDF h | projDF h
  | projBeta h | structEta h => cases h

/-- `d`. -/
def dName : Name := `d

/-- `c`. -/
def cName : Name := `c

/-- The assumption `c.{u} : d.{max u u} Prop`. -/
def cInfo : ConstInfo := .axiomInfo cName 1 (.app (.const dName [maxUU]) (.sort .zero)) false

/-- The environment holding only `c`; `d` is not declared. -/
def EBad : Env := Env.empty.extend cInfo

/-- `Type → Type` in lean4lean. -/
def vdType : VExpr := .forallE (.sort (.succ .zero)) (.sort (.succ .zero))

/-- `d.{max u u} Prop` in lean4lean. -/
def vcType : VExpr := .app (.const dName [maxUU]) (.sort .zero)

/-- lean4lean's environment with `d.{v} : Type → Type`. -/
def venvBad₀ : VEnv :=
  { VEnv.empty with
    constants := fun n => if dName = n then some ⟨1, vdType⟩ else VEnv.empty.constants n }

/-- lean4lean's environment with `d` and then `c.{u} : d.{max u u} Prop`. -/
def venvBad : VEnv :=
  { venvBad₀ with
    constants := fun n => if cName = n then some ⟨1, vcType⟩ else venvBad₀.constants n }

theorem venvBad_ordered : venvBad.Ordered := by
  have hdTy : VEnv.empty.HasType 1 [] vdType
      (.sort (.imax (.succ (.succ .zero)) (.succ (.succ .zero)))) := by
    refine .forallE (.sort ?_) (.sort ?_) <;> trivial
  have h₀ : venvBad₀.Ordered := .const .empty ⟨_, hdTy⟩ rfl
  have hd : venvBad₀.constants dName = some ⟨1, vdType⟩ := by simp [venvBad₀]
  have hcTy : venvBad₀.HasType 1 [] vcType (.sort (.succ .zero)) := by
    refine .app (.const hd ?_ rfl) (.sort ?_)
    · intro l hl
      simp only [List.mem_singleton] at hl
      subst hl
      exact maxUU_wf
    · trivial
  have hc : venvBad₀.constants cName = none := by
    simp [venvBad₀, VEnv.empty, cName, dName]
  have hadd : venvBad₀.addConst cName ⟨1, vcType⟩ = some venvBad := by
    simp only [VEnv.addConst, hc]
    rfl
  exact .const h₀ ⟨_, hcTy⟩ hadd

theorem EBad_lookup {c : Name} {ci : ConstInfo} (h : EBad.lookup c = some ci) :
    c = cName ∧ ci = cInfo := by
  by_cases hc : c = cName
  · subst hc
    simp only [EBad, Env.extend, cInfo, ConstInfo.name, ↓reduceIte, Option.some.injEq] at h
    exact ⟨rfl, h.symm⟩
  · simp [EBad, Env.extend, Env.empty, cInfo, ConstInfo.name, hc] at h

theorem envSim_bad (safety : DefinitionSafety) : EnvSim EBad (fun _ => False) safety venvBad where
  const_sim h _ := by
    obtain ⟨rfl, rfl⟩ := EBad_lookup h
    exact ⟨vcType, rfl, by simp [venvBad, cInfo, ConstInfo.uvars]⟩
  delta_sim h _ hdv := by
    obtain ⟨rfl, rfl⟩ := EBad_lookup h
    cases hdv
  extra_sim h := h.elim

/-- **Negative control.** The lean4lean environment is `Ordered` and simulates `E`, yet the
level-simplified instance of `c`'s type does not convert with the plain one: the hypothesis
`EnvReadBack` of `polyInstConv_of_wellFormed` cannot be dropped, and `PolyInstConv` is not a
theorem for ill-formed environments. -/
theorem polyInstConv_fails_without_readBack (pg : ProjGuardPolicy) (safety : DefinitionSafety) :
    venvBad.Ordered ∧ EnvSim EBad (fun _ => False) safety venvBad ∧
      ¬ PolyInstConv false pg EBad (fun _ => False) 0 safety := by
  refine ⟨venvBad_ordered, envSim_bad safety, fun hpoly => ?_⟩
  obtain ⟨u, h⟩ := hpoly.type (Γ := []) (c := cName) (ci := cInfo) (ls := [.zero])
    (T := .app (.const dName [.zero]) (.sort .zero))
    (by simp [EBad, Env.extend, cInfo, ConstInfo.name])
    ⟨fun h => by simp [cInfo, ConstInfo.isUnsafe] at h,
      fun h => by simp [cInfo, ConstInfo.isPartial] at h⟩
    (by decide) rfl
    (.app (.const _ (.cons ((VLevel.max_self (a := VLevel.zero)).symm) .nil)) (EqUpToLevels.refl _))
    (by decide)
  have hE : ∀ c ci, EBad.lookup c = some ci →
      c ≠ dName ∧ DMaxSelf dName ci.type ∧ ci.deltaValue? = none := by
    intro c ci hc
    obtain ⟨rfl, rfl⟩ := EBad_lookup hc
    refine ⟨by simp [cName, dName], ⟨fun _ => ⟨_, rfl⟩, trivial⟩, rfl⟩
  have hT := (dMaxSelf_of_typedDefEq hE h (by simp)).2.1
  obtain ⟨l, hl⟩ := hT.1 rfl
  simp at hl

/-- Consequently `venvBad` simulates `EBad` without reading back from it. -/
theorem envSim_not_readBack (safety : DefinitionSafety) :
    ¬ EnvReadBack EBad (fun _ => False) safety venvBad := fun hback =>
  (polyInstConv_fails_without_readBack .strictNeverZero safety).2.2
    (polyInstConv_of_wellFormed venvBad_ordered (envSim_bad safety) hback)

end PolyInstControl

end Mettapedia.Languages.Lean.Spec
