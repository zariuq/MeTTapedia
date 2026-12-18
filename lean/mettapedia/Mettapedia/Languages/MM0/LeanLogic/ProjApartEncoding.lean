module

public import Mettapedia.Languages.MM0.LeanLogic.ApartEncoding
public import Mettapedia.Languages.MM0.LeanLogic.ProjSpecTables
public import Mettapedia.Languages.MM0.LeanLogic.NatLitSpecTables
public import Mettapedia.Languages.MM0.LeanLogic.StrLitSpecTables
public import Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON
public import Mettapedia.Languages.Lean.Spec.Env
public import Mettapedia.Languages.Lean.Spec.Literals

/-!
# Unified Globally Binder-Apart MM0 Encoding of `Spec.Expr` (`proj.mm0`, `natlit.mm0`, `strlit.mm0`)

Parameterizes binder-apart encoding and world-fact licensing over `ArenaProjNDJSON.LitMode`:
- `.unary` (`proj.mm0`): encodes `.proj`, refuses `.lit` (literals already expanded to unary);
- `.compactNat` (`natlit.mm0`): additionally encodes `.lit (.natVal n)` as `(natLit (encodeBnum n))`
  using canonical LSB-first binary numerals (`pos` ≥ 1, `bnum` ≥ 0) and licenses `natInduct`
  when Prelude `Nat`/`Nat.zero`/`Nat.succ` are admitted (NEVER licensing `isNat*` certificates);
- `.compact` (`strlit.mm0`, importing `conj.mm0`): additionally encodes `.lit (.strVal s)` as
  `(strLit (encodeCPList s.toList))` and allows `wconj` trees over licensed leaf facts (NEVER
  licensing `isNat*` or `isStrLit` certificates).

All existing `.unary` names (`projApartTerm`, `projExprApart`, `LicensedProjApart`, etc.) are
preserved verbatim as the `.unary` instance.

This module imports no derivation search, proof compiler, or proof renderer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.ProjApartEncoding

open Lean4Lean Kernel
open Mettapedia.Languages.MM0.Kernel (Preterm)
open Mettapedia.Languages.MM0.LeanLogic
open Mettapedia.Languages.MM0.LeanLogic.ApartEncoding
open Mettapedia.Languages.MM0.LeanLogic.ProjSpecTables
open Mettapedia.Languages.MM0.LeanLogic.NatLitSpecTables
open Mettapedia.Languages.MM0.LeanLogic.StrLitSpecTables
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON (natLitUnaryBound)
open Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON (LitMode)
open Mettapedia.Languages.Lean

/-- Apply a raw MM0 term constructor ID (from `ProjSpecTables` / `NatLitSpecTables` / `StrLitSpecTables`) to arguments. -/
def projOp (tid : Nat) (xs : List Preterm) : Preterm :=
  xs.foldl Preterm.app (.term tid)

/-- Canonical LSB-first positive binary numeral (`n ≥ 1`): `p1 = 1`, `pO p = 2*p`, `pI p = 2*p + 1`. -/
def encodePos (n : Nat) : Preterm :=
  if _ : n ≤ 1 then .term p1TermIdx
  else if n % 2 == 0 then projOp pOTermIdx [encodePos (n / 2)]
  else projOp pITermIdx [encodePos (n / 2)]
termination_by n
decreasing_by all_goals omega

/-- Canonical non-negative binary numeral (`b0 = 0`, `bpos (encodePos n)` for `n ≥ 1`). -/
def encodeBnum (n : Nat) : Preterm :=
  if n == 0 then .term b0TermIdx else projOp bposTermIdx [encodePos n]

/-- Canonical Unicode scalar code-point list (`cpNil` / `cpCons (encodeBnum c.toNat) rest`). -/
def encodeCPList : List Char → Preterm
  | [] => .term cpNilTermIdx
  | c :: cs => projOp cpConsTermIdx [encodeBnum c.toNat, encodeCPList cs]

/-- Deterministic balanced binary conjunction tree over non-empty `ps` using `conj.mm0`'s `wconj`. -/
def foldWConjTree (ps : List Preterm) : Option Preterm :=
  match ps with
  | [] => none
  | [p] => some p
  | a :: b :: rest =>
      let xs := a :: b :: rest
      let mid := xs.length / 2
      match foldWConjTree (xs.take mid), foldWConjTree (xs.drop mid) with
      | some l, some r => some (projOp wconjTermIdx [l, r])
      | _, _ => none
termination_by ps.length
decreasing_by
  · simp [List.length_take]; omega
  · simp [List.length_drop]; omega

/-- Flatten every `wconj` node into its ordered list of leaf terms. -/
def flattenWConj : Preterm → List Preterm
  | .app (.app (.term tid) l) r =>
      if tid == wconjTermIdx then flattenWConj l ++ flattenWConj r
      else [.app (.app (.term tid) l) r]
  | t => [t]

/-- Maximum `lam`/`forallE` binder nesting depth of a `Spec.Expr`. -/
def specBinderCount : Spec.Expr → Nat
  | .bvar _ | .sort _ | .const _ _ | .lit _ => 0
  | .app f a => max (specBinderCount f) (specBinderCount a)
  | .lam A b | .forallE A b => 1 + max (specBinderCount A) (specBinderCount b)
  | .letE A v b => 1 + max (max (specBinderCount A) (specBinderCount v)) (specBinderCount b)
  | .proj _ _ s => specBinderCount s

/-- Mode-parameterized binder-apart MM0 encoding of `Spec.Expr`:
- `.unary`: refuses `.lit`;
- `.compactNat`: encodes `.lit (.natVal n)` as `(natLit (encodeBnum n))`, refuses `.strVal`;
- `.compact`: additionally encodes `.lit (.strVal s)` as `(strLit (encodeCPList s.toList))`.
Always returns `none` on `.letE`. -/
def projApartTermWith (mode : LitMode) (σ : Nat → Preterm) (next : Nat) :
    Spec.Expr → Option (Preterm × Nat)
  | .bvar i => some (σ i, next)
  | .sort l => some (op .univ [level l], next)
  | .const c ls => some (op .constant [encodeName c, levels ls], next)
  | .app f a => do
      let (tf, n1) ← projApartTermWith mode σ next f
      let (ta, n2) ← projApartTermWith mode σ next a
      pure (op .app [tf, ta], max n1 n2)
  | .lam A b => do
      let (tA, n1) ← projApartTermWith mode σ (next + 1) A
      let (tb, n2) ← projApartTermWith mode (bind (.var next) σ) (next + 1) b
      pure (op .lam [.var next, tA, tb], max n1 n2)
  | .forallE A b => do
      let (tA, n1) ← projApartTermWith mode σ (next + 1) A
      let (tb, n2) ← projApartTermWith mode (bind (.var next) σ) (next + 1) b
      pure (op .pi [.var next, tA, tb], max n1 n2)
  | .proj tn i s => do
      let (ts, n1) ← projApartTermWith mode σ next s
      pure (projOp projTermIdx [encodeName tn, num i, ts], n1)
  | .lit (.natVal n) =>
      if mode.allowsCompactNat then some (projOp natLitTermIdx [encodeBnum n], next) else none
  | .lit (.strVal s) =>
      if mode.allowsCompactStr then some (projOp strLitTermIdx [encodeCPList s.toList], next) else none
  | .letE _ _ _ => none

abbrev projApartTerm := projApartTermWith (.unary natLitUnaryBound)

/-- Exact agreement of `projApartTermWith mode` with `ApartEncoding.apartTerm` on core `VExpr` terms. -/
theorem projApartTermWith_ofV (mode : LitMode) (σ : Nat → Preterm) (next : Nat) (e : VExpr) :
    projApartTermWith mode σ next (Spec.ofV e) = some (apartTerm σ next e) := by
  induction e generalizing σ next with
  | bvar _ | sort _ | const _ _ => rfl
  | app f a ihf iha =>
      simp only [Spec.ofV, projApartTermWith, apartTerm, ihf, iha]; rfl
  | lam A b ihA ihb =>
      simp only [Spec.ofV, projApartTermWith, apartTerm, ihA, ihb]; rfl
  | forallE A b ihA ihb =>
      simp only [Spec.ofV, projApartTermWith, apartTerm, ihA, ihb]; rfl

theorem projApartTerm_ofV (σ : Nat → Preterm) (next : Nat) (e : VExpr) :
    projApartTerm σ next (Spec.ofV e) = some (apartTerm σ next e) :=
  projApartTermWith_ofV (.unary natLitUnaryBound) σ next e

/-- Closed binder-apart MM0 encoding of `Spec.Expr` under `mode`. -/
def projExprApartWith (mode : LitMode) (e : Spec.Expr) : Option Preterm :=
  (projApartTermWith mode (fun _ => .var 1) 1 e).map Prod.fst

abbrev projExprApart := projExprApartWith (.unary natLitUnaryBound)

theorem projExprApart_ofV (e : VExpr) :
    projExprApart (Spec.ofV e) = some (exprApart e) := by
  simp only [projExprApart, projExprApartWith, projApartTermWith_ofV, exprApart, Option.map_some]

/-- Binder-apart `has` world fact for a `Spec.Expr` constant declaration under `mode`. -/
def projHasApartWith (mode : LitMode) (c : Lean.Name) (k : Nat) (ty : Spec.Expr) : Option Preterm := do
  let tA ← projExprApartWith mode ty
  pure (op .has [world, encodeName c, num k, tA])

abbrev projHasApart := projHasApartWith (.unary natLitUnaryBound)

/-- Binder-apart `equation` world fact for a `Spec.Expr` delta or extra equation under `mode`. -/
def projEquationApartWith (mode : LitMode) (k : Nat) (lhs rhs ty : Spec.Expr) : Option Preterm := do
  let tl ← projExprApartWith mode lhs
  let tr ← projExprApartWith mode rhs
  let tT ← projExprApartWith mode ty
  pure (op .equation [world, num k, tl, tr, tT])

abbrev projEquationApart := projEquationApartWith (.unary natLitUnaryBound)

/-- Binder-apart `structInfo` world fact for a single-constructor inductive block under `mode`:
the constructor's declared type and the level of the type former's declared sort. -/
def projStructInfoApartWith (mode : LitMode) (tn ctor : Lean.Name) (nL nP nI nF : Nat)
    (ctorTy : Spec.Expr) (lT : VLevel) : Option Preterm := do
  let tC ← projExprApartWith mode ctorTy
  pure (projOp structInfoTermIdx
    [world, encodeName tn, encodeName ctor, num nL, num nP, num nI, num nF, tC, level lT])

abbrev projStructInfoApart := projStructInfoApartWith (.unary natLitUnaryBound)

/-- Binder-apart `structEtaInfo` world fact for a non-indexed, non-recursive single-constructor structure. -/
def projStructEtaInfoApart (tn ctor : Lean.Name) (nL nP nF : Nat) : Preterm :=
  projOp structEtaInfoTermIdx
    [world, encodeName tn, encodeName ctor, num nL, num nP, num nF]

/-- Canonical `natInduct` world fact licensed in compact modes ONLY when Prelude `Nat`/`Nat.zero`/`Nat.succ` are admitted. -/
def natLitNatInductApart : Preterm :=
  projOp natInductTermIdx
    [world, encodeName Spec.natName, encodeName Spec.natZeroName, encodeName Spec.natSuccName]

/-- Binder-apart empty-context `eq` conclusion for `Spec.Expr` under `mode`. -/
def projJudgmentApartWith (mode : LitMode) (U : Nat) (l r A : Spec.Expr) : Option Preterm := do
  let tl ← projExprApartWith mode l
  let tr ← projExprApartWith mode r
  let tA ← projExprApartWith mode A
  pure (op .eq [world, num U, op .empty [], tl, tr, tA])

abbrev projJudgmentApart := projJudgmentApartWith (.unary natLitUnaryBound)

/-! ## Scoped binder-apart encoding for non-empty `Spec.Expr` contexts (`push`) -/

/-- Maximum internal `lam`/`forallE` binder nesting depth across all types in `Γ`. -/
def projScopeBinderCount : List Spec.Expr → Nat
  | [] => 0
  | A :: Γ => max (projScopeBinderCount Γ) (specBinderCount A)

/-- Substitution mapping de Bruijn index `i < k` to pushed scope variable `H + k - i`
(`i = k - 1` outermost → `H + 1`, `i = 0` innermost → `H + k`). -/
def projScopeVarSubst (H k : Nat) : Nat → Preterm :=
  fun i => .var (H + k - i)

/-- Encode `Γ` (head = innermost) pushing variables `H + 1 .. H + Γ.length` under `mode`. -/
def projScopeApartAuxWith (mode : LitMode) (H next : Nat) : List Spec.Expr → Option (Preterm × Nat)
  | [] => some (op .empty [], next)
  | A :: Γ => do
      let (tG, n1) ← projScopeApartAuxWith mode H next Γ
      let (tA, n2) ← projApartTermWith mode (projScopeVarSubst H Γ.length) next A
      pure (op .push [tG, .var (H + Γ.length + 1), tA], max n1 n2)

abbrev projScopeApartAux := projScopeApartAuxWith (.unary natLitUnaryBound)

/-- Binder-apart MM0 `scope` encoding `Γ` above `H` world-hypothesis slots under `mode`. -/
def projScopeApartWith (mode : LitMode) (H : Nat) (Γ : List Spec.Expr) : Option Preterm :=
  (projScopeApartAuxWith mode H (H + Γ.length + 1) Γ).map Prod.fst

abbrev projScopeApart := projScopeApartWith (.unary natLitUnaryBound)

/-- Binder-apart MM0 `expr` encoding `e` (closed under `Γ.length`) in `projScopeApartWith mode H Γ`. -/
def projExprApartInScopeWith (mode : LitMode) (H : Nat) (Γ : List Spec.Expr) (e : Spec.Expr) :
    Option Preterm :=
  (projApartTermWith mode (projScopeVarSubst H Γ.length) (H + Γ.length + 1) e).map Prod.fst

abbrev projExprApartInScope := projExprApartInScopeWith (.unary natLitUnaryBound)

/-- Binder-apart scoped `eq` conclusion under `mode`. -/
def projJudgmentApartInScopeWith (mode : LitMode) (U H : Nat) (Γ : List Spec.Expr)
    (l r A : Spec.Expr) : Option Preterm := do
  let tG ← projScopeApartWith mode H Γ
  let tl ← projExprApartInScopeWith mode H Γ l
  let tr ← projExprApartInScopeWith mode H Γ r
  let tA ← projExprApartInScopeWith mode H Γ A
  pure (op .eq [world, num U, tG, tl, tr, tA])

abbrev projJudgmentApartInScope := projJudgmentApartInScopeWith (.unary natLitUnaryBound)

/-- Variable budget covering `1 .. H`, pushed scope vars, and scoped binders of `Γ, l, r, A`. -/
def projScopeJudgmentBound (H : Nat) (Γ : List Spec.Expr) (l r A : Spec.Expr) : Nat :=
  H + Γ.length + max (projScopeBinderCount Γ)
    (max (specBinderCount l) (max (specBinderCount r) (specBinderCount A)))

/-- Closedness and universe-parameter well-formedness of a `Spec.Env` and equation set. -/
structure SpecEnvWF (E : Spec.Env) (eqs : Spec.Equation → Prop) : Prop where
  constants : ∀ (c : Lean.Name) (ci : Spec.ConstInfo), E.lookup c = some ci →
    ci.type.ClosedN 0 ∧ ci.type.LevelWF ci.uvars ∧
    (∀ (v : Spec.Expr), ci.deltaValue? = some v → v.ClosedN 0 ∧ v.LevelWF ci.uvars)
  equations : ∀ (df : Spec.Equation), eqs df →
    df.lhs.ClosedN 0 ∧ df.rhs.ClosedN 0 ∧ df.type.ClosedN 0 ∧
    df.lhs.LevelWF df.uvars ∧ df.rhs.LevelWF df.uvars ∧ df.type.LevelWF df.uvars

/-- **Single leaf world fact licensed by `(E, eqs)` under `mode`:**
an allowed constant (`has`), allowed delta unfolding (`equation`), allowed extra equation (`equation`),
admitted single-constructor inductive block whose type former and constructor are declared at
literal telescopes (`structInfo` / `structEtaInfo`), or (when
`mode.allowsCompactNat = true`) `natInduct E Nat Nat.zero Nat.succ` when Prelude `Nat`/`Nat.zero`/`Nat.succ`
are admitted in `E`. NEVER licenses any `isNat*` or `isStrLit` certificate! -/
def LicensedWorldFactWith (mode : LitMode) (E : Spec.Env) (eqs : Spec.Equation → Prop)
    (h : Preterm) : Prop :=
  (∃ (c : Lean.Name) (ci : Spec.ConstInfo), E.lookup c = some ci ∧ Spec.constAllowed .safe ci ∧
    projHasApartWith mode c ci.uvars ci.type = some h) ∨
  (∃ (c : Lean.Name) (ci : Spec.ConstInfo) (v : Spec.Expr),
    E.lookup c = some ci ∧ Spec.constAllowed .safe ci ∧ ci.deltaValue? = some v ∧
    projEquationApartWith mode ci.uvars (.const c (VLevel.params ci.uvars)) v ci.type = some h) ∨
  (∃ (df : Spec.Equation), eqs df ∧ Spec.eqAllowed .safe df ∧
    projEquationApartWith mode df.uvars df.lhs df.rhs df.type = some h) ∨
  (∃ tn indU nP nI nN allNms isRec isRefl uInd ctor nF uCtor ΓT lT ΔC BC,
    E.lookup tn = some (Spec.ConstInfo.inductInfo tn indU (Spec.Expr.forallTel ΓT (.sort lT))
      nP nI nN allNms [ctor] isRec isRefl uInd) ∧
    E.lookup ctor = some (Spec.ConstInfo.ctorInfo ctor indU (Spec.Expr.forallTel ΔC BC) tn 0 nP nF
      uCtor) ∧
    ΓT.length = nP + nI ∧ ΔC.length = nP + nF ∧
    projStructInfoApartWith mode tn ctor indU nP nI nF (Spec.Expr.forallTel ΔC BC) lT = some h) ∨
  (∃ tn indU nP nN allNms isRefl uInd ctor nF uCtor ΓT lT ΔC BC,
    E.lookup tn = some (Spec.ConstInfo.inductInfo tn indU (Spec.Expr.forallTel ΓT (.sort lT))
      nP 0 nN allNms [ctor] false isRefl uInd) ∧
    E.lookup ctor = some (Spec.ConstInfo.ctorInfo ctor indU (Spec.Expr.forallTel ΔC BC) tn 0 nP nF
      uCtor) ∧
    ΓT.length = nP ∧ ΔC.length = nP + nF ∧
    projStructEtaInfoApart tn ctor indU nP nF = h) ∨
  (mode.allowsCompactNat = true ∧
    E.lookup Spec.natName = some Spec.natInductInfo ∧
    E.lookup Spec.natZeroName = some Spec.natZeroInfo ∧
    E.lookup Spec.natSuccName = some Spec.natSuccInfo ∧
    natLitNatInductApart = h)

/-- A licensed world hypothesis is either a single `LicensedWorldFactWith` leaf, or (when
`mode.supportsWConj = true`) a finite binary `wconj` tree whose every leaf is licensed. -/
inductive LicensedWorldHypWith (mode : LitMode) (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    Preterm → Prop where
  | leaf {h : Preterm} : LicensedWorldFactWith mode E eqs h → LicensedWorldHypWith mode E eqs h
  | conj {l r : Preterm} : mode.supportsWConj = true →
      LicensedWorldHypWith mode E eqs l → LicensedWorldHypWith mode E eqs r →
      LicensedWorldHypWith mode E eqs (projOp wconjTermIdx [l, r])

/-- **Unified exact licensing predicate for `proj.mm0`, `natlit.mm0`, and `strlit.mm0`:**
every hypothesis `h ∈ hs` satisfies `LicensedWorldHypWith mode E eqs h`. -/
def LicensedProjApartWith (mode : LitMode) (E : Spec.Env) (eqs : Spec.Equation → Prop)
    (hs : List Preterm) : Prop :=
  ∀ h ∈ hs, LicensedWorldHypWith mode E eqs h

abbrev LicensedProjApart (E : Spec.Env) (eqs : Spec.Equation → Prop) (hs : List Preterm) : Prop :=
  LicensedProjApartWith (.unary natLitUnaryBound) E eqs hs

end Mettapedia.Languages.MM0.LeanLogic.ProjApartEncoding
