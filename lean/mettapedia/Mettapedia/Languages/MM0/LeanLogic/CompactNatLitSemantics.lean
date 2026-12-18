module

public import Mettapedia.Languages.MM0.LeanLogic.ProjLetSoundness
public import Mettapedia.Languages.Lean.Spec.NatLitArith

/-!
# Modular Semantic Extension for Byte-Certified `natlit.mm0` (`ProjExtBase` / `ProjExtExpr` / `ProjExtClaims`)

Extends `LeanProjSemantics` and `LeanProjCoreAxioms` to `NatLitSpecTables.leanNatLitTheory`
(13 sorts, 84 terms, 172 axioms) WITHOUT copying any of the 109 `core + alpha + proj` axiom
tables or soundness proofs:

* `ProjExtBase leanNatLitTheory`: reuses `leanNatLitTheory_extends_leanProj` and `leanNatLit_sort_profile`.
* `denPos`, `denBnum`: exact canonical binary numeral denotations (`1 ≤ denPos p`), invariant under
  renaming and substitution on `AllExpr` contexts.
* `ProjExtExpr leanNatLitTheory`: adds `natLit k ↦ Spec.Expr.lit (.natVal (denBnum k))`.
* `SpecEnvWF.toEnvClosed`: discharges `Spec.EnvClosed E eqs` directly from `SpecEnvWF E eqs`.
* Generalized `NatLitArith` literal families (`IsNatAddFamily` .. `IsNatBleFamily`): prove literal
  evaluation families for ANY constant names satisfying the defining open equations (never by name),
  lifted to all universe counts `U` and contexts `Γ` via `TypedDefEq.instL_strict` + `TypedDefEq.weak0`.
* `ProjExtClaims leanNatLitTheory`: interprets the 19 new claim heads (`pSucc..bShl`, `natInduct`,
  `isNatAdd..isNatBle`), plus certified `ReadsTerm` decoders for terms `59..83` and apart-encoding
  evaluation theorems for `natLitApartTerm` and `natLitScopeApartAux`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.CompactNatLitSemantics

open Lean4Lean Kernel
open Mettapedia.OSLF.Binding (Signature Ctx Var Args MetaArity Ren Sub
  rename renameArgs bindArgs weaken weakenVar liftRen liftSub argsToSub sameVar sameVar_self)
open Mettapedia.OSLF.Binding.ContextualFamily (signature instantiate instantiateArgs Judgment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.LeanLogic
open Mettapedia.Languages.MM0.LeanLogic.SpecTables
open Mettapedia.Languages.MM0.LeanLogic.ProjSpecTables
open Mettapedia.Languages.MM0.LeanLogic.ProjApartEncoding
open Mettapedia.Languages.MM0.LeanLogic.NatLitSpecTables
open Mettapedia.Languages.MM0.LeanLogic.LeanAlphaSemantics (SemName termSize argsSize termSize_cons1 argHead0 argTail argHead0_cons argTail_cons)
open Mettapedia.Languages.MM0.LeanLogic.LeanProjSemantics
open Mettapedia.Languages.MM0.LeanLogic.LeanProjAxiomSoundness
open Mettapedia.Languages.Lean
open Mettapedia.Languages.Lean.Spec.NatLitArith (natE zeroE succC succE litE app2 binTy)

/-! ## Section 1: `NatLitExtBase` and Binary Numeral Sorts/Denotations -/

/-- Any MM0 `Theory` extending `NatLitSpecTables.leanNatLitTheory` on sorts `0..12`, terms `0..83`,
and axioms `0..171`. Allows all `natlit.mm0` numeral denotations, decoders, and soundness proofs
(`109..171`) to be reused verbatim by `strlit.mm0` and future additive layers. -/
class NatLitExtBase (T : Theory) extends ProjExtBase T where
  natLit_sort_ext : ∀ i < 13, T.sortSignature i = leanNatLitTheory.sortSignature i
  natLit_term_ext : ∀ i < 84, T.termSignature i = leanNatLitTheory.termSignature i
  natLit_thm_ext : ∀ i < 172, T.theoremSignature i = leanNatLitTheory.theoremSignature i

instance natLit_extBase : NatLitExtBase leanNatLitTheory where
  sort_ext := leanNatLitTheory_extends_leanProj.1
  term_ext := leanNatLitTheory_extends_leanProj.2.1
  thm_ext := leanNatLitTheory_extends_leanProj.2.2
  strict_only_expr := leanNatLit_sort_profile.1
  provable_only_claim := leanNatLit_sort_profile.2.1
  natLit_sort_ext _ _ := rfl
  natLit_term_ext _ _ := rfl
  natLit_thm_ext _ _ := rfl

theorem leanNatLitTheory_thm_lt {id : Nat} {ax : TheoremDecl}
    (hfound : leanNatLitTheory.theoremSignature id = some ax) : id < 172 := by
  have hmem : (id, ax) ∈ leanNatLitTheory.theorems := by
    unfold Theory.theoremSignature at hfound
    exact list_lookup_mem hfound
  exact leanNatLit_sort_profile.2.2.1 _ hmem

def mkNatLitSort {T : Theory} [B : NatLitExtBase T] (idx : Nat)
    (hlt : idx < 13) (hs : (leanNatLitTheory.sortSignature idx).isSome = true) : MM0Sort T :=
  ⟨idx, by rw [B.natLit_sort_ext idx hlt]; exact hs⟩

abbrev posSort {T : Theory} [NatLitExtBase T] : MM0Sort T :=
  mkNatLitSort posSortIdx (by decide) (by decide)

abbrev bnumSort {T : Theory} [NatLitExtBase T] : MM0Sort T :=
  mkNatLitSort bnumSortIdx (by decide) (by decide)

theorem termSig_natLit {T : Theory} [B : NatLitExtBase T] {tid : Nat} {td : TermDecl}
    (hlt : tid < 84 := by decide)
    (h : leanNatLitTheory.termSignature tid = some td := by
      (try dsimp [mkProjSort, mkNatLitSort, posSort, bnumSort]); decide +kernel) :
    T.termSignature tid = some td :=
  (B.natLit_term_ext tid hlt).trans h

section NatLitTerms
variable {T : Theory} [NatLitExtBase T]

def mkFP1 {Γ : Ctx (FSig T)} : FTerm Γ posSort :=
  .op (.inl (.inl ⟨p1TermIdx, ⟨[], posSortIdx, ∅⟩, termSig_natLit, rfl, [],
    termArity?_regulars [] _ _⟩)) .nil

def mkFPO {Γ : Ctx (FSig T)} (p : FTerm Γ posSort) : FTerm Γ posSort :=
  .op (.inl (.inl ⟨pOTermIdx, ⟨[.regular posSortIdx ∅], posSortIdx, ∅⟩, termSig_natLit, rfl,
    [([], posSort)], termArity?_regulars [posSort] _ _⟩)) (.cons (bs := []) p .nil)

def mkFPI {Γ : Ctx (FSig T)} (p : FTerm Γ posSort) : FTerm Γ posSort :=
  .op (.inl (.inl ⟨pITermIdx, ⟨[.regular posSortIdx ∅], posSortIdx, ∅⟩, termSig_natLit, rfl,
    [([], posSort)], termArity?_regulars [posSort] _ _⟩)) (.cons (bs := []) p .nil)

def mkFB0 {Γ : Ctx (FSig T)} : FTerm Γ bnumSort :=
  .op (.inl (.inl ⟨b0TermIdx, ⟨[], bnumSortIdx, ∅⟩, termSig_natLit, rfl, [],
    termArity?_regulars [] _ _⟩)) .nil

def mkFBpos {Γ : Ctx (FSig T)} (p : FTerm Γ posSort) : FTerm Γ bnumSort :=
  .op (.inl (.inl ⟨bposTermIdx, ⟨[.regular posSortIdx ∅], bnumSortIdx, ∅⟩, termSig_natLit, rfl,
    [([], posSort)], termArity?_regulars [posSort] _ _⟩)) (.cons (bs := []) p .nil)

def mkFNatLit {Γ : Ctx (FSig T)} (k : FTerm Γ bnumSort) : FTerm Γ exprSort :=
  .op (.inl (.inl ⟨natLitTermIdx, ⟨[.regular bnumSortIdx ∅], exprSortIdx, ∅⟩, termSig_natLit, rfl,
    [([], bnumSort)], termArity?_regulars [bnumSort] _ _⟩)) (.cons (bs := []) k .nil)

/-- Exact positive natural value of a `pos`-sorted `FTerm` (`≥ 1` unconditionally). -/
def denPos {Γ : Ctx (FSig T)} : FTerm Γ posSort → Nat
  | .var _ => 1
  | .op (.inl (.inl op)) args =>
      let args' : Args (FSig T) op.arity Γ := args
      match op.id with
      | 59 => 1
      | 60 =>
          if h : op.arity = [([], posSort)] then
            match _hargs : h ▸ args' with
            | .cons p .nil => 2 * denPos p
          else 1
      | 61 =>
          if h : op.arity = [([], posSort)] then
            match _hargs : h ▸ args' with
            | .cons p .nil => 2 * denPos p + 1
          else 1
      | _ => 1
  | .op (.inl (.inr _)) _ => 1
  | .op (.inr p) _ => PEmpty.elim p.key
termination_by t => termSize t
decreasing_by all_goals exact termSize_cons1 h args _hargs

/-- Exact non-negative natural value of a `bnum`-sorted `FTerm`. -/
def denBnum {Γ : Ctx (FSig T)} : FTerm Γ bnumSort → Nat
  | .var _ => 0
  | .op (.inl (.inl op)) args =>
      let args' : Args (FSig T) op.arity Γ := args
      match op.id with
      | 62 => 0
      | 63 =>
          if h : op.arity = [([], posSort)] then
            match h ▸ args' with
            | .cons p .nil => denPos p
          else 0
      | _ => 0
  | .op (.inl (.inr _)) _ => 0
  | .op (.inr p) _ => PEmpty.elim p.key

theorem denPos_pos {Γ : Ctx (FSig T)} (t : FTerm Γ posSort) : 1 ≤ denPos t := by
  cases _ht : t with
  | var _ => rw [denPos.eq_def]
  | op f args =>
      cases f with
      | inr p => exact PEmpty.elim p.key
      | inl f' =>
          cases f' with
          | inr _ => rw [denPos.eq_def]
          | inl op =>
              rw [denPos.eq_def]
              rcases op with ⟨id, decl, hf, hr, ar, har⟩
              change Args (FSig T) ar Γ at args
              dsimp only
              split
              · exact Nat.le_refl 1
              · by_cases h : ar = [([], posSort)]
                · subst h; simp only [↓reduceDIte]
                  match args with
                  | .cons a .nil =>
                      have h1 := denPos_pos a
                      change 1 ≤ 2 * denPos a
                      omega
                · simp only [h, ↓reduceDIte]; exact Nat.le_refl 1
              · by_cases h : ar = [([], posSort)]
                · subst h; simp only [↓reduceDIte]
                  match args with
                  | .cons a .nil =>
                      change 1 ≤ 2 * denPos a + 1
                      omega
                · simp only [h, ↓reduceDIte]; exact Nat.le_refl 1
              · exact Nat.le_refl 1
termination_by termSize t
decreasing_by
  rw [_ht]; simp only [termSize, argsSize]; omega

theorem denPos_bind {Γ Δ : Ctx (FSig T)} (hΓ : AllExpr Γ)
    (σ : Sub (FSig T) Γ Δ) (t : FTerm Γ posSort) :
    denPos (OSLF.Binding.bind (S := FSig T) σ t) = denPos t := by
  cases _ht : t with
  | var v =>
      exact False.elim (no_var_of_ne_expr hΓ (ne_exprSort_of_val (by dsimp [posSort, mkNatLitSort]; decide)) v)
  | op f args =>
      cases f with
      | inr p => exact PEmpty.elim p.key
      | inl f' =>
          cases f' with
          | inr _ => rw [OSLF.Binding.bind, denPos.eq_def, denPos.eq_def]
          | inl op =>
              rw [OSLF.Binding.bind, denPos.eq_def]
              conv_rhs => rw [denPos.eq_def]
              rcases op with ⟨id, decl, hf, hr, ar, har⟩
              change Args (FSig T) ar Γ at args
              dsimp only
              split
              · rfl
              · by_cases h : ar = [([], posSort)]
                · subst h; simp only [↓reduceDIte]
                  match args with
                  | .cons a .nil => exact congrArg (2 * ·) (denPos_bind hΓ σ a)
                · simp only [h, ↓reduceDIte]
              · by_cases h : ar = [([], posSort)]
                · subst h; simp only [↓reduceDIte]
                  match args with
                  | .cons a .nil => exact congrArg (fun k => 2 * k + 1) (denPos_bind hΓ σ a)
                · simp only [h, ↓reduceDIte]
              · rfl
termination_by termSize t
decreasing_by all_goals (rw [_ht]; simp only [termSize, argsSize]; omega)

theorem denPos_rename {Γ Δ : Ctx (FSig T)} (hΓ : AllExpr Γ)
    (r : Ren (FSig T) Γ Δ) (t : FTerm Γ posSort) :
    denPos (rename (S := FSig T) r t) = denPos t := by
  rw [← bind_of_ren (S := FSig T)]
  exact denPos_bind hΓ _ t

theorem denBnum_bind {Γ Δ : Ctx (FSig T)} (hΓ : AllExpr Γ)
    (σ : Sub (FSig T) Γ Δ) (t : FTerm Γ bnumSort) :
    denBnum (OSLF.Binding.bind (S := FSig T) σ t) = denBnum t := by
  cases t with
  | var v =>
      exact False.elim (no_var_of_ne_expr hΓ (ne_exprSort_of_val (by dsimp [bnumSort, mkNatLitSort]; decide)) v)
  | op f args =>
      cases f with
      | inr p => exact PEmpty.elim p.key
      | inl f' =>
          cases f' with
          | inr _ => rw [OSLF.Binding.bind, denBnum.eq_def, denBnum.eq_def]
          | inl op =>
              rw [OSLF.Binding.bind, denBnum.eq_def]
              conv_rhs => rw [denBnum.eq_def]
              rcases op with ⟨id, decl, hf, hr, ar, har⟩
              change Args (FSig T) ar Γ at args
              dsimp only
              split
              · rfl
              · by_cases h : ar = [([], posSort)]
                · subst h; simp only [↓reduceDIte]
                  match args with
                  | .cons a .nil => exact denPos_bind hΓ σ a
                · simp only [h, ↓reduceDIte]
              · rfl

theorem denBnum_rename {Γ Δ : Ctx (FSig T)} (hΓ : AllExpr Γ)
    (r : Ren (FSig T) Γ Δ) (t : FTerm Γ bnumSort) :
    denBnum (rename (S := FSig T) r t) = denBnum t := by
  rw [← bind_of_ren (S := FSig T)]
  exact denBnum_bind hΓ _ t

end NatLitTerms

/-! ## Section 2: `ProjExtExpr leanNatLitTheory` (`natLit k ↦ .lit (.natVal (denBnum k))`) -/

instance natLit_extExpr : ProjExtExpr leanNatLitTheory where
  evalExtra {Γ} op args e :=
    op.id = natLitTermIdx ∧
    ∃ (h : op.arity = [([], bnumSort)]), e = .lit (.natVal (denBnum (argHead0 (h ▸ args))))
  extra_id_ge h := by rcases h with ⟨hid, _⟩; rw [hid]; decide
  extra_unique h1 h2 := by
    rcases h1 with ⟨_, har, rfl⟩
    rcases h2 with ⟨_, _, rfl⟩
    rfl
  extra_rename {Γ Δ} hΓ r {op args e} h := by
    rcases h with ⟨hid, har, rfl⟩
    refine ⟨hid, har, ?_⟩
    rcases op with ⟨oid, otd, ohtd, ohsr, oar, ohar⟩
    change Args (FSig leanNatLitTheory) oar Γ at args
    dsimp only at har
    subst har
    match args with
    | .cons a .nil =>
        simp only [renameArgs, liftRen, argHead0, denBnum_rename hΓ r a]
  extra_of_rename {Γ Δ} hΓ r {op args e} h := by
    rcases h with ⟨hid, har, rfl⟩
    refine ⟨hid, har, ?_⟩
    rcases op with ⟨oid, otd, ohtd, ohsr, oar, ohar⟩
    change Args (FSig leanNatLitTheory) oar Γ at args
    dsimp only at har
    subst har
    match args with
    | .cons a .nil =>
        simp only [renameArgs, liftRen, argHead0, denBnum_rename hΓ r a]
  extra_bind {Γ Δ} hΓ σ {op args e} h := by
    rcases h with ⟨hid, har, rfl⟩
    refine ⟨hid, har, ?_⟩
    rcases op with ⟨oid, otd, ohtd, ohsr, oar, ohar⟩
    change Args (FSig leanNatLitTheory) oar Γ at args
    dsimp only at har
    subst har
    match args with
    | .cons a .nil =>
        simp only [bindArgs, liftSub, argHead0, denBnum_bind hΓ σ a]
  extra_liftN _ h := by rcases h with ⟨_, _, rfl⟩; rfl
  extra_inst _ _ h := by rcases h with ⟨_, _, rfl⟩; rfl
  extra_no_loose _ h := by rcases h with ⟨_, _, rfl⟩; rfl

/-! ## Section 3: `SpecEnvWF.toEnvClosed` and Generalized `NatLitArith` Families -/

/-- A well-formed environment is closed: `Spec.EnvClosed` follows from `SpecEnvWF`. -/
theorem SpecEnvWF.toEnvClosed {E : Spec.Env} {eqs : Spec.Equation → Prop}
    (hwf : SpecEnvWF E eqs) : Spec.EnvClosed E eqs where
  type_closed h := (hwf.constants _ _ h).1
  value_closed h hv := ((hwf.constants _ _ h).2.2 _ hv).1
  eqn_closed h := let r := hwf.equations _ h; ⟨r.1, r.2.1, r.2.2.1⟩

/-- Helper lifting a closed, level-parameter-free `U = 0, Γ = []` `TypedDefEq` to every `(U, Γ)`. -/
theorem lift_closed_nat_eq {E : Spec.Env} {eqs : Spec.Equation → Prop}
    (henv : Spec.EnvClosed E eqs) {e₁ e₂ A : Spec.Expr}
    (he₁ : e₁.instL [] = e₁) (he₂ : e₂.instL [] = e₂) (hA : A.instL [] = A)
    (_hl₁ : ∀ n k, e₁.liftN n k = e₁) (_hl₂ : ∀ n k, e₂.liftN n k = e₂) (_hlA : ∀ n k, A.liftN n k = A)
    (H : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] e₁ e₂ A)
    (U : Nat) (Γ : List Spec.LocalDecl) :
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe Γ e₁ e₂ A := by
  have hU := H.instL_strict (U' := U) (us := []) (fun _ h => nomatch h)
  simp only [List.map_nil, he₁, he₂, hA] at hU
  exact hU.weak0 henv Γ

/-- Constant `Nat.zero : Nat` in any `(U, Γ)` from `E.lookup Nat.zero = some natZeroInfo`. -/
theorem natZero_typed {E : Spec.Env} {eqs : Spec.Equation → Prop}
    (hzero : E.lookup Spec.natZeroName = some Spec.natZeroInfo)
    (U : Nat) (Γ : List Spec.LocalDecl) :
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe Γ zeroE zeroE natE :=
  Spec.TypedDefEq.constDF (ls := []) (ls' := []) hzero
    ⟨fun h => (by cases h), fun h => (by cases h)⟩
    (by decide)
    (fun _ h => nomatch h) (fun _ h => nomatch h) rfl .nil

/-- Constant `Nat.succ : Nat → Nat` in any `(U, Γ)` from `E.lookup Nat.succ = some natSuccInfo`. -/
theorem natSucc_typed {E : Spec.Env} {eqs : Spec.Equation → Prop}
    (hsucc : E.lookup Spec.natSuccName = some Spec.natSuccInfo)
    (U : Nat) (Γ : List Spec.LocalDecl) :
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe Γ succC succC (.forallE natE natE) :=
  Spec.TypedDefEq.constDF (ls := []) (ls' := []) hsucc
    ⟨fun h => (by cases h), fun h => (by cases h)⟩
    (by decide)
    (fun _ h => nomatch h) (fun _ h => nomatch h) rfl .nil

/-- Semantic certificate for an addition-behaving binary operation `addN : Nat → Nat → Nat` (any name). -/
def IsNatAddFamily (E : Spec.Env) (eqs : Spec.Equation → Prop) (addN : Lean.Name) : Prop :=
  Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] (.const addN []) (.const addN []) (binTy natE) ∧
  ∀ (U : Nat) (Γ : List Spec.LocalDecl) (m n : Nat),
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe Γ (app2 addN (litE m) (litE n)) (litE (m + n)) natE

/-- Semantic certificate for a predecessor-behaving unary operation `predN : Nat → Nat` (any name). -/
def IsNatPredFamily (E : Spec.Env) (eqs : Spec.Equation → Prop) (predN : Lean.Name) : Prop :=
  Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] (.const predN []) (.const predN []) (.forallE natE natE) ∧
  ∀ (U : Nat) (Γ : List Spec.LocalDecl) (n : Nat),
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe Γ (.app (.const predN []) (litE n)) (litE n.pred) natE

/-- Semantic certificate for a subtraction-behaving binary operation `subN : Nat → Nat → Nat` (any name). -/
def IsNatSubFamily (E : Spec.Env) (eqs : Spec.Equation → Prop) (subN : Lean.Name) : Prop :=
  Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] (.const subN []) (.const subN []) (binTy natE) ∧
  ∀ (U : Nat) (Γ : List Spec.LocalDecl) (m n : Nat),
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe Γ (app2 subN (litE m) (litE n)) (litE (m - n)) natE

/-- Semantic certificate for a multiplication-behaving binary operation `mulN : Nat → Nat → Nat` (any name). -/
def IsNatMulFamily (E : Spec.Env) (eqs : Spec.Equation → Prop) (mulN : Lean.Name) : Prop :=
  Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] (.const mulN []) (.const mulN []) (binTy natE) ∧
  ∀ (U : Nat) (Γ : List Spec.LocalDecl) (m n : Nat),
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe Γ (app2 mulN (litE m) (litE n)) (litE (m * n)) natE

/-- Semantic certificate for an exponentiation-behaving binary operation `powN : Nat → Nat → Nat` (any name). -/
def IsNatPowFamily (E : Spec.Env) (eqs : Spec.Equation → Prop) (powN : Lean.Name) : Prop :=
  Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] (.const powN []) (.const powN []) (binTy natE) ∧
  ∀ (U : Nat) (Γ : List Spec.LocalDecl) (m n : Nat),
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe Γ (app2 powN (litE m) (litE n)) (litE (Nat.pow m n)) natE

/-- Semantic certificate for a left-shift-behaving binary operation `shlN : Nat → Nat → Nat` (any name). -/
def IsNatShlFamily (E : Spec.Env) (eqs : Spec.Equation → Prop) (shlN : Lean.Name) : Prop :=
  Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] (.const shlN []) (.const shlN []) (binTy natE) ∧
  ∀ (U : Nat) (Γ : List Spec.LocalDecl) (m n : Nat),
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe Γ (app2 shlN (litE m) (litE n)) (litE (Nat.shiftLeft m n)) natE

/-- Semantic certificate for a Boolean-equality-behaving operation `beqN : Nat → Nat → boolN` (any names). -/
def IsNatBeqFamily (E : Spec.Env) (eqs : Spec.Equation → Prop) (beqN boolN trueN falseN : Lean.Name) : Prop :=
  Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] (.const beqN []) (.const beqN []) (binTy (.const boolN [])) ∧
  ∀ (U : Nat) (Γ : List Spec.LocalDecl) (m n : Nat),
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe Γ
      (app2 beqN (litE m) (litE n)) (.const (if Nat.beq m n then trueN else falseN) []) (.const boolN [])

/-- Semantic certificate for a Boolean-le-behaving operation `bleN : Nat → Nat → boolN` (any names). -/
def IsNatBleFamily (E : Spec.Env) (eqs : Spec.Equation → Prop) (bleN boolN trueN falseN : Lean.Name) : Prop :=
  Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] (.const bleN []) (.const bleN []) (binTy (.const boolN [])) ∧
  ∀ (U : Nat) (Γ : List Spec.LocalDecl) (m n : Nat),
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe Γ
      (app2 bleN (litE m) (litE n)) (.const (if Nat.ble m n then trueN else falseN) []) (.const boolN [])

theorem mkNatAdd_family {E : Spec.Env} {eqs : Spec.Equation → Prop} {addN : Lean.Name}
    (hnat : E.lookup Spec.natName = some Spec.natInductInfo)
    (henv : Spec.EnvClosed E eqs)
    (hz : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] zeroE zeroE natE)
    (hs : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] succC succC (.forallE natE natE))
    (hc : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] (.const addN []) (.const addN []) (binTy natE))
    (h0 : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [.cdecl natE]
      (app2 addN (.bvar 0) zeroE) (.bvar 0) natE)
    (hS : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [.cdecl natE, .cdecl natE]
      (app2 addN (.bvar 1) (succE (.bvar 0))) (succE (app2 addN (.bvar 1) (.bvar 0))) natE) :
    IsNatAddFamily E eqs addN := by
  have S : Spec.NatLitArith.Setting true .strictNeverZero E eqs 0 .safe := ⟨rfl, hnat, henv, hz, hs⟩
  refine ⟨hc, fun U Γ m n => lift_closed_nat_eq henv rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ?_ U Γ⟩
  exact S.rec2 (c := addN) (t := Spec.natName) (r := fun m n => litE (m + n)) hc
    (fun m => S.inst1 h0 m)
    (fun k ih m =>
      .trans (S.inst2 hS m k) (.trans (Spec.NatLitArith.app1 hs (ih m)) (.symm (S.lit [] (m + k + 1)))))
    n m

theorem mkNatPred_family {E : Spec.Env} {eqs : Spec.Equation → Prop} {predN : Lean.Name}
    (hnat : E.lookup Spec.natName = some Spec.natInductInfo)
    (henv : Spec.EnvClosed E eqs)
    (hz : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] zeroE zeroE natE)
    (hs : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] succC succC (.forallE natE natE))
    (hc : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] (.const predN []) (.const predN []) (.forallE natE natE))
    (h0 : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] (.app (.const predN []) zeroE) (litE 0) natE)
    (h1 : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [.cdecl natE]
      (.app (.const predN []) (succE (.bvar 0))) (.bvar 0) natE) :
    IsNatPredFamily E eqs predN := by
  have S : Spec.NatLitArith.Setting true .strictNeverZero E eqs 0 .safe := ⟨rfl, hnat, henv, hz, hs⟩
  refine ⟨hc, fun U Γ n => lift_closed_nat_eq henv rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ?_ U Γ⟩
  cases n with
  | zero => exact .trans (Spec.NatLitArith.app1 hc (S.lit [] 0)) h0
  | succ k =>
      exact .trans (Spec.NatLitArith.app1 hc (S.lit [] (k + 1))) (S.inst1 h1 k)

theorem mkNatSub_family {E : Spec.Env} {eqs : Spec.Equation → Prop} {predN subN : Lean.Name}
    (hnat : E.lookup Spec.natName = some Spec.natInductInfo)
    (henv : Spec.EnvClosed E eqs)
    (hz : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] zeroE zeroE natE)
    (hs : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] succC succC (.forallE natE natE))
    (hpred : IsNatPredFamily E eqs predN)
    (hc : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] (.const subN []) (.const subN []) (binTy natE))
    (h0 : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [.cdecl natE]
      (app2 subN (.bvar 0) zeroE) (.bvar 0) natE)
    (hS : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [.cdecl natE, .cdecl natE]
      (app2 subN (.bvar 1) (succE (.bvar 0))) (.app (.const predN []) (app2 subN (.bvar 1) (.bvar 0))) natE) :
    IsNatSubFamily E eqs subN := by
  have S : Spec.NatLitArith.Setting true .strictNeverZero E eqs 0 .safe := ⟨rfl, hnat, henv, hz, hs⟩
  refine ⟨hc, fun U Γ m n => lift_closed_nat_eq henv rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ?_ U Γ⟩
  exact S.rec2 (c := subN) (t := Spec.natName) (r := fun m n => litE (m - n)) hc
    (fun m => S.inst1 h0 m)
    (fun k ih m =>
      .trans (S.inst2 hS m k) (.trans (Spec.NatLitArith.app1 hpred.1 (ih m)) (hpred.2 0 [] (m - k))))
    n m

theorem mkNatMul_family {E : Spec.Env} {eqs : Spec.Equation → Prop} {addN mulN : Lean.Name}
    (hnat : E.lookup Spec.natName = some Spec.natInductInfo)
    (henv : Spec.EnvClosed E eqs)
    (hz : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] zeroE zeroE natE)
    (hs : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] succC succC (.forallE natE natE))
    (hadd : IsNatAddFamily E eqs addN)
    (hc : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] (.const mulN []) (.const mulN []) (binTy natE))
    (h0 : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [.cdecl natE]
      (app2 mulN (.bvar 0) zeroE) (litE 0) natE)
    (hS : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [.cdecl natE, .cdecl natE]
      (app2 mulN (.bvar 1) (succE (.bvar 0))) (app2 addN (app2 mulN (.bvar 1) (.bvar 0)) (.bvar 1)) natE) :
    IsNatMulFamily E eqs mulN := by
  have S : Spec.NatLitArith.Setting true .strictNeverZero E eqs 0 .safe := ⟨rfl, hnat, henv, hz, hs⟩
  refine ⟨hc, fun U Γ m n => lift_closed_nat_eq henv rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ?_ U Γ⟩
  exact S.rec2 (c := mulN) (t := Spec.natName) (r := fun m n => litE (m * n)) hc
    (fun m => S.inst1 h0 m)
    (fun k ih m =>
      .trans (S.inst2 hS m k)
        (.trans (Spec.NatLitArith.app2_congr hadd.1 (ih m) (S.litT [] m)) (hadd.2 0 [] (m * k) m)))
    n m

theorem mkNatPow_family {E : Spec.Env} {eqs : Spec.Equation → Prop} {mulN powN : Lean.Name}
    (hnat : E.lookup Spec.natName = some Spec.natInductInfo)
    (henv : Spec.EnvClosed E eqs)
    (hz : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] zeroE zeroE natE)
    (hs : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] succC succC (.forallE natE natE))
    (hmul : IsNatMulFamily E eqs mulN)
    (hc : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] (.const powN []) (.const powN []) (binTy natE))
    (h0 : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [.cdecl natE]
      (app2 powN (.bvar 0) zeroE) (litE 1) natE)
    (hS : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [.cdecl natE, .cdecl natE]
      (app2 powN (.bvar 1) (succE (.bvar 0))) (app2 mulN (app2 powN (.bvar 1) (.bvar 0)) (.bvar 1)) natE) :
    IsNatPowFamily E eqs powN := by
  have S : Spec.NatLitArith.Setting true .strictNeverZero E eqs 0 .safe := ⟨rfl, hnat, henv, hz, hs⟩
  refine ⟨hc, fun U Γ m n => lift_closed_nat_eq henv rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ?_ U Γ⟩
  exact S.rec2 (c := powN) (t := Spec.natName) (r := fun m n => litE (Nat.pow m n)) hc
    (fun m => S.inst1 h0 m)
    (fun k ih m =>
      .trans (S.inst2 hS m k)
        (.trans (Spec.NatLitArith.app2_congr hmul.1 (ih m) (S.litT [] m)) (hmul.2 0 [] (Nat.pow m k) m)))
    n m

theorem mkNatShl_family {E : Spec.Env} {eqs : Spec.Equation → Prop} {mulN shlN : Lean.Name}
    (hnat : E.lookup Spec.natName = some Spec.natInductInfo)
    (henv : Spec.EnvClosed E eqs)
    (hz : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] zeroE zeroE natE)
    (hs : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] succC succC (.forallE natE natE))
    (hmul : IsNatMulFamily E eqs mulN)
    (hc : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] (.const shlN []) (.const shlN []) (binTy natE))
    (h0 : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [.cdecl natE]
      (app2 shlN (.bvar 0) zeroE) (.bvar 0) natE)
    (hS : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [.cdecl natE, .cdecl natE]
      (app2 shlN (.bvar 1) (succE (.bvar 0))) (app2 shlN (app2 mulN (litE 2) (.bvar 1)) (.bvar 0)) natE) :
    IsNatShlFamily E eqs shlN := by
  have S : Spec.NatLitArith.Setting true .strictNeverZero E eqs 0 .safe := ⟨rfl, hnat, henv, hz, hs⟩
  refine ⟨hc, fun U Γ m n => lift_closed_nat_eq henv rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ?_ U Γ⟩
  exact S.rec2 (c := shlN) (t := Spec.natName) (r := fun m n => litE (Nat.shiftLeft m n)) hc
    (fun m => S.inst1 h0 m)
    (fun k ih m =>
      .trans (S.inst2 hS m k)
        (.trans (Spec.NatLitArith.app2_congr hc (hmul.2 0 [] 2 m) (S.litT [] k)) (ih (2 * m))))
    n m

theorem mkNatCmp_family {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {cmpN boolN trueN falseN : Lean.Name} {p : Nat → Nat → Bool} {b₀₀ b₀₁ b₁₀ : Bool}
    (hp₀₀ : p 0 0 = b₀₀) (hp₀₁ : ∀ n, p 0 (n + 1) = b₀₁)
    (hp₁₀ : ∀ m, p (m + 1) 0 = b₁₀) (hp₁₁ : ∀ m n, p (m + 1) (n + 1) = p m n)
    (hnat : E.lookup Spec.natName = some Spec.natInductInfo)
    (henv : Spec.EnvClosed E eqs)
    (hz : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] zeroE zeroE natE)
    (hs : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] succC succC (.forallE natE natE))
    (hc : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] (.const cmpN []) (.const cmpN []) (binTy (.const boolN [])))
    (h00 : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe []
      (app2 cmpN zeroE zeroE) (.const (if b₀₀ then trueN else falseN) []) (.const boolN []))
    (h01 : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [.cdecl natE]
      (app2 cmpN zeroE (succE (.bvar 0))) (.const (if b₀₁ then trueN else falseN) []) (.const boolN []))
    (h10 : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [.cdecl natE]
      (app2 cmpN (succE (.bvar 0)) zeroE) (.const (if b₁₀ then trueN else falseN) []) (.const boolN []))
    (h11 : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [.cdecl natE, .cdecl natE]
      (app2 cmpN (succE (.bvar 1)) (succE (.bvar 0))) (app2 cmpN (.bvar 1) (.bvar 0)) (.const boolN [])) :
    Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] (.const cmpN []) (.const cmpN []) (binTy (.const boolN [])) ∧
    ∀ (U : Nat) (Γ : List Spec.LocalDecl) (m n : Nat),
      Spec.TypedDefEq true .strictNeverZero E eqs U .safe Γ
        (app2 cmpN (litE m) (litE n)) (.const (if p m n then trueN else falseN) []) (.const boolN []) := by
  have S : Spec.NatLitArith.Setting true .strictNeverZero E eqs 0 .safe := ⟨rfl, hnat, henv, hz, hs⟩
  refine ⟨hc, fun U Γ m n => ?_⟩
  refine lift_closed_nat_eq henv rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ?_ U Γ
  refine S.rec11 (c := cmpN) (t := boolN) (r := fun m n => .const (if p m n then trueN else falseN) []) hc ?_ ?_ ?_ ?_ m n
  · rw [hp₀₀]; exact h00
  · intro k; rw [hp₀₁]; exact S.inst1 h01 k
  · intro k; rw [hp₁₀]; exact S.inst1 h10 k
  · intro j k ih; rw [hp₁₁]; exact .trans (S.inst2 h11 j k) ih

/-! ## Section 4: Generic `semNatLitExtraClaim` (`65..83`), `NatLitExtSemantics`, and `leanNatLitTheory` Instance -/

def semNatLitExtraClaim {T : Theory} [NatLitExtBase T]
    (E : Spec.Env) (eqs : Spec.Equation → Prop)
    {Γ : Ctx (FSig T)} (op : MM0Op T claimSort) (args : Args (FSig T) op.arity Γ) : Prop :=
  match op.id with
  | 65 => -- pSucc (p q: pos)
      if h : op.arity = [([], posSort), ([], posSort)] then
        let xs := h ▸ args
        denPos (argHead0 (argTail xs)) = denPos (argHead0 xs) + 1
      else False
  | 66 => -- bSucc (a b: bnum)
      if h : op.arity = [([], bnumSort), ([], bnumSort)] then
        let xs := h ▸ args
        denBnum (argHead0 (argTail xs)) = denBnum (argHead0 xs) + 1
      else False
    | 67 => -- pAdd (p q r: pos)
        if h : op.arity = [([], posSort), ([], posSort), ([], posSort)] then
          let xs := h ▸ args
          denPos (argHead0 (argTail (argTail xs))) = denPos (argHead0 xs) + denPos (argHead0 (argTail xs))
        else False
    | 68 => -- pAddC (p q r: pos)
        if h : op.arity = [([], posSort), ([], posSort), ([], posSort)] then
          let xs := h ▸ args
          denPos (argHead0 (argTail (argTail xs))) = denPos (argHead0 xs) + denPos (argHead0 (argTail xs)) + 1
        else False
    | 69 => -- bAdd (a b c: bnum)
        if h : op.arity = [([], bnumSort), ([], bnumSort), ([], bnumSort)] then
          let xs := h ▸ args
          denBnum (argHead0 (argTail (argTail xs))) = denBnum (argHead0 xs) + denBnum (argHead0 (argTail xs))
        else False
    | 70 => -- pMul (p q r: pos)
        if h : op.arity = [([], posSort), ([], posSort), ([], posSort)] then
          let xs := h ▸ args
          denPos (argHead0 (argTail (argTail xs))) = denPos (argHead0 xs) * denPos (argHead0 (argTail xs))
        else False
    | 71 => -- bMul (a b c: bnum)
        if h : op.arity = [([], bnumSort), ([], bnumSort), ([], bnumSort)] then
          let xs := h ▸ args
          denBnum (argHead0 (argTail (argTail xs))) = denBnum (argHead0 xs) * denBnum (argHead0 (argTail xs))
        else False
    | 72 => -- pPow (a e r: pos)
        if h : op.arity = [([], posSort), ([], posSort), ([], posSort)] then
          let xs := h ▸ args
          denPos (argHead0 (argTail (argTail xs))) = Nat.pow (denPos (argHead0 xs)) (denPos (argHead0 (argTail xs)))
        else False
    | 73 => -- bPow (a e r: bnum)
        if h : op.arity = [([], bnumSort), ([], bnumSort), ([], bnumSort)] then
          let xs := h ▸ args
          denBnum (argHead0 (argTail (argTail xs))) = Nat.pow (denBnum (argHead0 xs)) (denBnum (argHead0 (argTail xs)))
        else False
    | 74 => -- bShl (a e r: bnum)
        if h : op.arity = [([], bnumSort), ([], bnumSort), ([], bnumSort)] then
          let xs := h ▸ args
          denBnum (argHead0 (argTail (argTail xs))) = Nat.shiftLeft (denBnum (argHead0 xs)) (denBnum (argHead0 (argTail xs)))
        else False
    | 75 => -- natInduct (E: world) (natN zeroN succN: name)
        if h : op.arity = [([], worldSort), ([], nameSort), ([], nameSort), ([], nameSort)] then
          let xs := h ▸ args
          let natN := argHead0 (argTail xs)
          let zeroN := argHead0 (argTail (argTail xs))
          let succN := argHead0 (argTail (argTail (argTail xs)))
          denName natN = SemName.embed Spec.natName ∧
          denName zeroN = SemName.embed Spec.natZeroName ∧
          denName succN = SemName.embed Spec.natSuccName ∧
          E.lookup Spec.natName = some Spec.natInductInfo ∧
          E.lookup Spec.natZeroName = some Spec.natZeroInfo ∧
          E.lookup Spec.natSuccName = some Spec.natSuccInfo
        else False
    | 76 => -- isNatAdd (E: world) (natN addN: name)
        if h : op.arity = [([], worldSort), ([], nameSort), ([], nameSort)] then
          let xs := h ▸ args
          let natN := argHead0 (argTail xs)
          let addN := argHead0 (argTail (argTail xs))
          denName natN = SemName.embed Spec.natName ∧
          ∃ nm : Lean.Name, denName addN = SemName.embed nm ∧ IsNatAddFamily E eqs nm
        else False
    | 77 => -- isNatPred (E: world) (natN predN: name)
        if h : op.arity = [([], worldSort), ([], nameSort), ([], nameSort)] then
          let xs := h ▸ args
          let natN := argHead0 (argTail xs)
          let predN := argHead0 (argTail (argTail xs))
          denName natN = SemName.embed Spec.natName ∧
          ∃ nm : Lean.Name, denName predN = SemName.embed nm ∧ IsNatPredFamily E eqs nm
        else False
    | 78 => -- isNatSub (E: world) (natN subN: name)
        if h : op.arity = [([], worldSort), ([], nameSort), ([], nameSort)] then
          let xs := h ▸ args
          let natN := argHead0 (argTail xs)
          let subN := argHead0 (argTail (argTail xs))
          denName natN = SemName.embed Spec.natName ∧
          ∃ nm : Lean.Name, denName subN = SemName.embed nm ∧ IsNatSubFamily E eqs nm
        else False
    | 79 => -- isNatMul (E: world) (natN mulN: name)
        if h : op.arity = [([], worldSort), ([], nameSort), ([], nameSort)] then
          let xs := h ▸ args
          let natN := argHead0 (argTail xs)
          let mulN := argHead0 (argTail (argTail xs))
          denName natN = SemName.embed Spec.natName ∧
          ∃ nm : Lean.Name, denName mulN = SemName.embed nm ∧ IsNatMulFamily E eqs nm
        else False
    | 80 => -- isNatPow (E: world) (natN powN: name)
        if h : op.arity = [([], worldSort), ([], nameSort), ([], nameSort)] then
          let xs := h ▸ args
          let natN := argHead0 (argTail xs)
          let powN := argHead0 (argTail (argTail xs))
          denName natN = SemName.embed Spec.natName ∧
          ∃ nm : Lean.Name, denName powN = SemName.embed nm ∧ IsNatPowFamily E eqs nm
        else False
    | 81 => -- isNatShl (E: world) (natN shlN: name)
        if h : op.arity = [([], worldSort), ([], nameSort), ([], nameSort)] then
          let xs := h ▸ args
          let natN := argHead0 (argTail xs)
          let shlN := argHead0 (argTail (argTail xs))
          denName natN = SemName.embed Spec.natName ∧
          ∃ nm : Lean.Name, denName shlN = SemName.embed nm ∧ IsNatShlFamily E eqs nm
        else False
    | 82 => -- isNatBeq (E: world) (natN beqN boolN trueN falseN: name)
        if h : op.arity = [([], worldSort), ([], nameSort), ([], nameSort), ([], nameSort), ([], nameSort), ([], nameSort)] then
          let xs := h ▸ args
          let natN := argHead0 (argTail xs)
          let beqN := argHead0 (argTail (argTail xs))
          let boolN := argHead0 (argTail (argTail (argTail xs)))
          let trueN := argHead0 (argTail (argTail (argTail (argTail xs))))
          let falseN := argHead0 (argTail (argTail (argTail (argTail (argTail xs)))))
          denName natN = SemName.embed Spec.natName ∧
          ∃ bq bl tr fl : Lean.Name,
            denName beqN = SemName.embed bq ∧ denName boolN = SemName.embed bl ∧
            denName trueN = SemName.embed tr ∧ denName falseN = SemName.embed fl ∧
            IsNatBeqFamily E eqs bq bl tr fl
        else False
    | 83 => -- isNatBle (E: world) (natN bleN boolN trueN falseN: name)
        if h : op.arity = [([], worldSort), ([], nameSort), ([], nameSort), ([], nameSort), ([], nameSort), ([], nameSort)] then
          let xs := h ▸ args
          let natN := argHead0 (argTail xs)
          let bleN := argHead0 (argTail (argTail xs))
          let boolN := argHead0 (argTail (argTail (argTail xs)))
          let trueN := argHead0 (argTail (argTail (argTail (argTail xs))))
          let falseN := argHead0 (argTail (argTail (argTail (argTail (argTail xs)))))
          denName natN = SemName.embed Spec.natName ∧
          ∃ blp bl tr fl : Lean.Name,
            denName bleN = SemName.embed blp ∧ denName boolN = SemName.embed bl ∧
            denName trueN = SemName.embed tr ∧ denName falseN = SemName.embed fl ∧
            IsNatBleFamily E eqs blp bl tr fl
        else False
    | _ => False

theorem semNatLitExtraClaim_of_weaken {T : Theory} [NatLitExtBase T]
    (E : Spec.Env) (eqs : Spec.Equation → Prop)
    {Γ : Ctx (FSig T)} (hΓ : AllExpr Γ)
    {op : MM0Op T claimSort} {args : Args (FSig T) op.arity Γ}
    (hsem : semNatLitExtraClaim E eqs op
      (renameArgs (S := FSig T) (Δ := exprSort :: Γ) (fun _ v => .succ v) args)) :
    semNatLitExtraClaim E eqs op args := by
    unfold semNatLitExtraClaim at hsem ⊢
    rcases op with ⟨oid, otd, ohtd, ohsr, oar, ohar⟩
    change Args (FSig T) oar Γ at args
    dsimp only at hsem ⊢
    split at hsem
    · by_cases har : oar = [([], posSort), ([], posSort)]
      · subst har
        match args with
        | .cons a (.cons b .nil) =>
            simpa only [renameArgs, liftRen, argHead0_cons, argTail_cons, denPos_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], bnumSort), ([], bnumSort)]
      · subst har
        match args with
        | .cons a (.cons b .nil) =>
            simpa only [renameArgs, liftRen, argHead0_cons, argTail_cons, denBnum_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], posSort), ([], posSort), ([], posSort)]
      · subst har
        match args with
        | .cons a (.cons b (.cons c .nil)) =>
            simpa only [renameArgs, liftRen, argHead0_cons, argTail_cons, denPos_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], posSort), ([], posSort), ([], posSort)]
      · subst har
        match args with
        | .cons a (.cons b (.cons c .nil)) =>
            simpa only [renameArgs, liftRen, argHead0_cons, argTail_cons, denPos_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], bnumSort), ([], bnumSort), ([], bnumSort)]
      · subst har
        match args with
        | .cons a (.cons b (.cons c .nil)) =>
            simpa only [renameArgs, liftRen, argHead0_cons, argTail_cons, denBnum_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], posSort), ([], posSort), ([], posSort)]
      · subst har
        match args with
        | .cons a (.cons b (.cons c .nil)) =>
            simpa only [renameArgs, liftRen, argHead0_cons, argTail_cons, denPos_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], bnumSort), ([], bnumSort), ([], bnumSort)]
      · subst har
        match args with
        | .cons a (.cons b (.cons c .nil)) =>
            simpa only [renameArgs, liftRen, argHead0_cons, argTail_cons, denBnum_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], posSort), ([], posSort), ([], posSort)]
      · subst har
        match args with
        | .cons a (.cons b (.cons c .nil)) =>
            simpa only [renameArgs, liftRen, argHead0_cons, argTail_cons, denPos_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], bnumSort), ([], bnumSort), ([], bnumSort)]
      · subst har
        match args with
        | .cons a (.cons b (.cons c .nil)) =>
            simpa only [renameArgs, liftRen, argHead0_cons, argTail_cons, denBnum_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], bnumSort), ([], bnumSort), ([], bnumSort)]
      · subst har
        match args with
        | .cons a (.cons b (.cons c .nil)) =>
            simpa only [renameArgs, liftRen, argHead0_cons, argTail_cons, denBnum_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], worldSort), ([], nameSort), ([], nameSort), ([], nameSort)]
      · subst har
        match args with
        | .cons w (.cons n1 (.cons n2 (.cons n3 .nil))) =>
            simpa only [renameArgs, liftRen, argHead0_cons, argTail_cons, denName_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], worldSort), ([], nameSort), ([], nameSort)]
      · subst har
        match args with
        | .cons w (.cons n1 (.cons n2 .nil)) =>
            simpa only [renameArgs, liftRen, argHead0_cons, argTail_cons, denName_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], worldSort), ([], nameSort), ([], nameSort)]
      · subst har
        match args with
        | .cons w (.cons n1 (.cons n2 .nil)) =>
            simpa only [renameArgs, liftRen, argHead0_cons, argTail_cons, denName_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], worldSort), ([], nameSort), ([], nameSort)]
      · subst har
        match args with
        | .cons w (.cons n1 (.cons n2 .nil)) =>
            simpa only [renameArgs, liftRen, argHead0_cons, argTail_cons, denName_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], worldSort), ([], nameSort), ([], nameSort)]
      · subst har
        match args with
        | .cons w (.cons n1 (.cons n2 .nil)) =>
            simpa only [renameArgs, liftRen, argHead0_cons, argTail_cons, denName_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], worldSort), ([], nameSort), ([], nameSort)]
      · subst har
        match args with
        | .cons w (.cons n1 (.cons n2 .nil)) =>
            simpa only [renameArgs, liftRen, argHead0_cons, argTail_cons, denName_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], worldSort), ([], nameSort), ([], nameSort)]
      · subst har
        match args with
        | .cons w (.cons n1 (.cons n2 .nil)) =>
            simpa only [renameArgs, liftRen, argHead0_cons, argTail_cons, denName_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], worldSort), ([], nameSort), ([], nameSort), ([], nameSort), ([], nameSort), ([], nameSort)]
      · subst har
        match args with
        | .cons w (.cons n1 (.cons n2 (.cons n3 (.cons n4 (.cons n5 .nil))))) =>
            simpa only [renameArgs, liftRen, argHead0_cons, argTail_cons, denName_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], worldSort), ([], nameSort), ([], nameSort), ([], nameSort), ([], nameSort), ([], nameSort)]
      · subst har
        match args with
        | .cons w (.cons n1 (.cons n2 (.cons n3 (.cons n4 (.cons n5 .nil))))) =>
            simpa only [renameArgs, liftRen, argHead0_cons, argTail_cons, denName_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · exact False.elim hsem

/-- Semantic agreement contract for any `NatLitExtBase T` extending `leanNatLitTheory`
(e.g. `leanNatLitTheory` itself and `leanStrLitTheory`): `natLit` evaluates via `denBnum`,
optional conjunction head `conjId?` is `≥ 84`, and claims `65..83` agree with `semNatLitExtraClaim`. -/
class NatLitExtSemantics (T : Theory) [NatLitExtBase T] [ProjExtExpr T] [ProjExtClaims T] : Prop where
  evalExtra_natLit : ∀ {Γ : Ctx (FSig T)} (op : MM0Op T exprSort)
    (args : Args (FSig T) op.arity Γ) (e : Spec.Expr),
    op.id = natLitTermIdx →
    (ProjExtExpr.evalExtra op args e ↔
      ∃ (h : op.arity = [([], bnumSort)]), e = .lit (.natVal (denBnum (argHead0 (h ▸ args)))))
  conjId_ge_natLit : ∀ id, (ProjExtClaims.conjId? T).map Subtype.val = some id → 84 ≤ id
  semExtraClaim_natLit : ∀ {Γ : Ctx (FSig T)} (E : Spec.Env) (eqs : Spec.Equation → Prop)
    (op : MM0Op T claimSort) (args : Args (FSig T) op.arity Γ),
    65 ≤ op.id → op.id < 84 →
    (ProjExtClaims.semExtraClaim E eqs op args ↔ semNatLitExtraClaim E eqs op args)

instance natLit_extClaims : ProjExtClaims leanNatLitTheory where
  semExtraClaim := semNatLitExtraClaim
  extraClaim_of_weaken := semNatLitExtraClaim_of_weaken

instance natLit_extSemantics : NatLitExtSemantics leanNatLitTheory where
  evalExtra_natLit op args e hid := by
    change (op.id = natLitTermIdx ∧ _) ↔ _
    exact ⟨fun h => h.2, fun h => ⟨hid, h⟩⟩
  conjId_ge_natLit _ h := by cases h
  semExtraClaim_natLit _ _ _ _ _ _ := Iff.rfl

theorem evalExpr_natLit {T : Theory} [NatLitExtBase T] [ProjExtExpr T] [ProjExtClaims T]
    [S : NatLitExtSemantics T] {Γ : Ctx (FSig T)} {ρ : GScope Γ}
    (tk : FTerm Γ bnumSort) :
    EvalExpr ρ (mkFNatLit tk) (.lit (.natVal (denBnum tk))) :=
  EvalExpr.extra ((S.evalExtra_natLit _ _ _ rfl).mpr ⟨rfl, rfl⟩)

theorem semClaimTerm_natLit_iff {T : Theory} [NatLitExtBase T] [ProjExtExpr T] [ProjExtClaims T]
    [S : NatLitExtSemantics T] (E : Spec.Env) (eqs : Spec.Equation → Prop)
    {Γ : Ctx (FSig T)} (op : MM0Op T claimSort) (args : Args (FSig T) op.arity Γ)
    (hlo : 65 ≤ op.id) (hhi : op.id < 84) :
    semClaimTerm E eqs (.op (.inl (.inl op)) args) ↔ semNatLitExtraClaim E eqs op args := by
  have hnotConj : ¬ ((ProjExtClaims.conjId? T).map Subtype.val = some op.id) := fun h => by
    have := S.conjId_ge_natLit op.id h; omega
  have hmatch : semClaimTerm E eqs (.op (.inl (.inl op)) args) =
      ProjExtClaims.semExtraClaim E eqs op args := by
    unfold semClaimTerm semClaimWith
    rcases op with ⟨id, decl, hf, hr, ar, har⟩
    dsimp only at hlo hhi hnotConj ⊢
    have hne : ∀ k < 59, id ≠ k := fun k hk => by omega
    split
    all_goals first
      | exact False.elim (hne _ (by decide) rfl)
      | exact ite_eq_right_of_eq_false _ _ (eq_false hnotConj)
  rw [hmatch]
  exact S.semExtraClaim_natLit E eqs op args hlo hhi

/-! ## Section 5: Certified `ReadsTerm` Decoders for Terms `59..83` (Polymorphic in `[NatLitExtBase T]`) -/

section NatLitDecoders

variable {T : Theory} [NatLitExtBase T]
variable {B : Frame (mm0Sig T)} {rm : RegMap T B}
variable {Γ : Ctx (mm0Sig T)} {env_v : VarEnv (mm0Sig T) Γ}
variable (σ : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world B).arity (emptyFrame (S_world T)).arity)

theorem reads_p1 {t} (hr : ReadsTerm rm env_v (.term 59) posSort t) :
    denPos (instF σ t) = 1 := by
  have h := reads_op0 (T := T) (tid := 59) (sr := posSort) termSig_natLit (hr := hr)
  subst h
  exact (denPos.eq_def _).trans (by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs])

theorem reads_pO {p t} (hr : ReadsTerm rm env_v (.app (.term 60) p) posSort t) :
    ∃ tp, ReadsTerm rm env_v p posSort tp ∧ denPos (instF σ t) = 2 * denPos (instF σ tp) := by
  obtain ⟨tp, hp, rfl⟩ := reads_op1 (T := T) (tid := 60) (s₁ := posSort) (sr := posSort)
    termSig_natLit (hr := hr)
  exact ⟨tp, hp, (denPos.eq_def _).trans (by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, ↓reduceDIte]; rfl)⟩

theorem reads_pI {p t} (hr : ReadsTerm rm env_v (.app (.term 61) p) posSort t) :
    ∃ tp, ReadsTerm rm env_v p posSort tp ∧ denPos (instF σ t) = 2 * denPos (instF σ tp) + 1 := by
  obtain ⟨tp, hp, rfl⟩ := reads_op1 (T := T) (tid := 61) (s₁ := posSort) (sr := posSort)
    termSig_natLit (hr := hr)
  exact ⟨tp, hp, (denPos.eq_def _).trans (by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, ↓reduceDIte]; rfl)⟩

theorem reads_b0 {t} (hr : ReadsTerm rm env_v (.term 62) bnumSort t) :
    denBnum (instF σ t) = 0 := by
  have h := reads_op0 (T := T) (tid := 62) (sr := bnumSort) termSig_natLit (hr := hr)
  subst h
  exact (denBnum.eq_def _).trans (by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs])

theorem reads_bpos {p t} (hr : ReadsTerm rm env_v (.app (.term 63) p) bnumSort t) :
    ∃ tp, ReadsTerm rm env_v p posSort tp ∧ denBnum (instF σ t) = denPos (instF σ tp) := by
  obtain ⟨tp, hp, rfl⟩ := reads_op1 (T := T) (tid := 63) (s₁ := posSort) (sr := bnumSort)
    termSig_natLit (hr := hr)
  exact ⟨tp, hp, (denBnum.eq_def _).trans (by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, ↓reduceDIte]; rfl)⟩

theorem reads_natLit {k t} (hr : ReadsTerm rm env_v (.app (.term 64) k) exprSort t) :
    ∃ tk, ReadsTerm rm env_v k bnumSort tk ∧ instF σ t = mkFNatLit (instF σ tk) := by
  obtain ⟨tk, hk, rfl⟩ := reads_op1 (T := T) (tid := 64) (s₁ := bnumSort) (sr := exprSort)
    termSig_natLit (hr := hr)
  exact ⟨tk, hk, by simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, mkFNatLit]; rfl⟩

variable [ProjExtExpr T] [ProjExtClaims T] [NatLitExtSemantics T]
variable (E : Spec.Env) (eqs : Spec.Equation → Prop)

theorem reads_pSucc {p q t} (hr : ReadsTerm rm env_v (.app (.app (.term 65) p) q) claimSort t) :
    ∃ tp tq, ReadsTerm rm env_v p posSort tp ∧ ReadsTerm rm env_v q posSort tq ∧
      (semClaimTerm E eqs (instF σ t) ↔ denPos (instF σ tq) = denPos (instF σ tp) + 1) := by
  obtain ⟨tp, tq, hp, hq, rfl⟩ := reads_op2 (T := T) (tid := 65)
    (s₁ := posSort) (s₂ := posSort) (sr := claimSort) termSig_natLit (hr := hr)
  exact ⟨tp, tq, hp, hq, (semClaimTerm_natLit_iff E eqs _ _ (by dsimp; decide) (by dsimp; decide)).trans (by
    simp only [instF, liftRuleArgs, instantiateArgs, semNatLitExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_bSucc {a b t} (hr : ReadsTerm rm env_v (.app (.app (.term 66) a) b) claimSort t) :
    ∃ ta tb, ReadsTerm rm env_v a bnumSort ta ∧ ReadsTerm rm env_v b bnumSort tb ∧
      (semClaimTerm E eqs (instF σ t) ↔ denBnum (instF σ tb) = denBnum (instF σ ta) + 1) := by
  obtain ⟨ta, tb, ha, hb, rfl⟩ := reads_op2 (T := T) (tid := 66)
    (s₁ := bnumSort) (s₂ := bnumSort) (sr := claimSort) termSig_natLit (hr := hr)
  exact ⟨ta, tb, ha, hb, (semClaimTerm_natLit_iff E eqs _ _ (by dsimp; decide) (by dsimp; decide)).trans (by
    simp only [instF, liftRuleArgs, instantiateArgs, semNatLitExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_pAdd {p q r t} (hr : ReadsTerm rm env_v (.app (.app (.app (.term 67) p) q) r) claimSort t) :
    ∃ tp tq tr, ReadsTerm rm env_v p posSort tp ∧ ReadsTerm rm env_v q posSort tq ∧ ReadsTerm rm env_v r posSort tr ∧
      (semClaimTerm E eqs (instF σ t) ↔ denPos (instF σ tr) = denPos (instF σ tp) + denPos (instF σ tq)) := by
  obtain ⟨tp, tq, tr, hp, hq, hr', rfl⟩ := reads_op3 (T := T) (tid := 67)
    (s₁ := posSort) (s₂ := posSort) (s₃ := posSort) (sr := claimSort) termSig_natLit (hr := hr)
  exact ⟨tp, tq, tr, hp, hq, hr', (semClaimTerm_natLit_iff E eqs _ _ (by dsimp; decide) (by dsimp; decide)).trans (by
    simp only [instF, liftRuleArgs, instantiateArgs, semNatLitExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_pAddC {p q r t} (hr : ReadsTerm rm env_v (.app (.app (.app (.term 68) p) q) r) claimSort t) :
    ∃ tp tq tr, ReadsTerm rm env_v p posSort tp ∧ ReadsTerm rm env_v q posSort tq ∧ ReadsTerm rm env_v r posSort tr ∧
      (semClaimTerm E eqs (instF σ t) ↔ denPos (instF σ tr) = denPos (instF σ tp) + denPos (instF σ tq) + 1) := by
  obtain ⟨tp, tq, tr, hp, hq, hr', rfl⟩ := reads_op3 (T := T) (tid := 68)
    (s₁ := posSort) (s₂ := posSort) (s₃ := posSort) (sr := claimSort) termSig_natLit (hr := hr)
  exact ⟨tp, tq, tr, hp, hq, hr', (semClaimTerm_natLit_iff E eqs _ _ (by dsimp; decide) (by dsimp; decide)).trans (by
    simp only [instF, liftRuleArgs, instantiateArgs, semNatLitExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_bAdd {a b c t} (hr : ReadsTerm rm env_v (.app (.app (.app (.term 69) a) b) c) claimSort t) :
    ∃ ta tb tc, ReadsTerm rm env_v a bnumSort ta ∧ ReadsTerm rm env_v b bnumSort tb ∧ ReadsTerm rm env_v c bnumSort tc ∧
      (semClaimTerm E eqs (instF σ t) ↔ denBnum (instF σ tc) = denBnum (instF σ ta) + denBnum (instF σ tb)) := by
  obtain ⟨ta, tb, tc, ha, hb, hc, rfl⟩ := reads_op3 (T := T) (tid := 69)
    (s₁ := bnumSort) (s₂ := bnumSort) (s₃ := bnumSort) (sr := claimSort) termSig_natLit (hr := hr)
  exact ⟨ta, tb, tc, ha, hb, hc, (semClaimTerm_natLit_iff E eqs _ _ (by dsimp; decide) (by dsimp; decide)).trans (by
    simp only [instF, liftRuleArgs, instantiateArgs, semNatLitExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_pMul {p q r t} (hr : ReadsTerm rm env_v (.app (.app (.app (.term 70) p) q) r) claimSort t) :
    ∃ tp tq tr, ReadsTerm rm env_v p posSort tp ∧ ReadsTerm rm env_v q posSort tq ∧ ReadsTerm rm env_v r posSort tr ∧
      (semClaimTerm E eqs (instF σ t) ↔ denPos (instF σ tr) = denPos (instF σ tp) * denPos (instF σ tq)) := by
  obtain ⟨tp, tq, tr, hp, hq, hr', rfl⟩ := reads_op3 (T := T) (tid := 70)
    (s₁ := posSort) (s₂ := posSort) (s₃ := posSort) (sr := claimSort) termSig_natLit (hr := hr)
  exact ⟨tp, tq, tr, hp, hq, hr', (semClaimTerm_natLit_iff E eqs _ _ (by dsimp; decide) (by dsimp; decide)).trans (by
    simp only [instF, liftRuleArgs, instantiateArgs, semNatLitExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_bMul {a b c t} (hr : ReadsTerm rm env_v (.app (.app (.app (.term 71) a) b) c) claimSort t) :
    ∃ ta tb tc, ReadsTerm rm env_v a bnumSort ta ∧ ReadsTerm rm env_v b bnumSort tb ∧ ReadsTerm rm env_v c bnumSort tc ∧
      (semClaimTerm E eqs (instF σ t) ↔ denBnum (instF σ tc) = denBnum (instF σ ta) * denBnum (instF σ tb)) := by
  obtain ⟨ta, tb, tc, ha, hb, hc, rfl⟩ := reads_op3 (T := T) (tid := 71)
    (s₁ := bnumSort) (s₂ := bnumSort) (s₃ := bnumSort) (sr := claimSort) termSig_natLit (hr := hr)
  exact ⟨ta, tb, tc, ha, hb, hc, (semClaimTerm_natLit_iff E eqs _ _ (by dsimp; decide) (by dsimp; decide)).trans (by
    simp only [instF, liftRuleArgs, instantiateArgs, semNatLitExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_pPow {a e r t} (hr : ReadsTerm rm env_v (.app (.app (.app (.term 72) a) e) r) claimSort t) :
    ∃ ta te tr, ReadsTerm rm env_v a posSort ta ∧ ReadsTerm rm env_v e posSort te ∧ ReadsTerm rm env_v r posSort tr ∧
      (semClaimTerm E eqs (instF σ t) ↔ denPos (instF σ tr) = Nat.pow (denPos (instF σ ta)) (denPos (instF σ te))) := by
  obtain ⟨ta, te, tr, ha, he, hr', rfl⟩ := reads_op3 (T := T) (tid := 72)
    (s₁ := posSort) (s₂ := posSort) (s₃ := posSort) (sr := claimSort) termSig_natLit (hr := hr)
  exact ⟨ta, te, tr, ha, he, hr', (semClaimTerm_natLit_iff E eqs _ _ (by dsimp; decide) (by dsimp; decide)).trans (by
    simp only [instF, liftRuleArgs, instantiateArgs, semNatLitExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_bPow {a e r t} (hr : ReadsTerm rm env_v (.app (.app (.app (.term 73) a) e) r) claimSort t) :
    ∃ ta te tr, ReadsTerm rm env_v a bnumSort ta ∧ ReadsTerm rm env_v e bnumSort te ∧ ReadsTerm rm env_v r bnumSort tr ∧
      (semClaimTerm E eqs (instF σ t) ↔ denBnum (instF σ tr) = Nat.pow (denBnum (instF σ ta)) (denBnum (instF σ te))) := by
  obtain ⟨ta, te, tr, ha, he, hr', rfl⟩ := reads_op3 (T := T) (tid := 73)
    (s₁ := bnumSort) (s₂ := bnumSort) (s₃ := bnumSort) (sr := claimSort) termSig_natLit (hr := hr)
  exact ⟨ta, te, tr, ha, he, hr', (semClaimTerm_natLit_iff E eqs _ _ (by dsimp; decide) (by dsimp; decide)).trans (by
    simp only [instF, liftRuleArgs, instantiateArgs, semNatLitExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_bShl {a e r t} (hr : ReadsTerm rm env_v (.app (.app (.app (.term 74) a) e) r) claimSort t) :
    ∃ ta te tr, ReadsTerm rm env_v a bnumSort ta ∧ ReadsTerm rm env_v e bnumSort te ∧ ReadsTerm rm env_v r bnumSort tr ∧
      (semClaimTerm E eqs (instF σ t) ↔ denBnum (instF σ tr) = Nat.shiftLeft (denBnum (instF σ ta)) (denBnum (instF σ te))) := by
  obtain ⟨ta, te, tr, ha, he, hr', rfl⟩ := reads_op3 (T := T) (tid := 74)
    (s₁ := bnumSort) (s₂ := bnumSort) (s₃ := bnumSort) (sr := claimSort) termSig_natLit (hr := hr)
  exact ⟨ta, te, tr, ha, he, hr', (semClaimTerm_natLit_iff E eqs _ _ (by dsimp; decide) (by dsimp; decide)).trans (by
    simp only [instF, liftRuleArgs, instantiateArgs, semNatLitExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_natInduct {w natN zeroN succN t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.app (.term 75) w) natN) zeroN) succN) claimSort t) :
    ∃ tw tnat tzero tsucc,
      ReadsTerm rm env_v w worldSort tw ∧ ReadsTerm rm env_v natN nameSort tnat ∧
      ReadsTerm rm env_v zeroN nameSort tzero ∧ ReadsTerm rm env_v succN nameSort tsucc ∧
      (semClaimTerm E eqs (instF σ t) ↔
        denName (instF σ tnat) = .embed Spec.natName ∧
        denName (instF σ tzero) = .embed Spec.natZeroName ∧
        denName (instF σ tsucc) = .embed Spec.natSuccName ∧
        E.lookup Spec.natName = some Spec.natInductInfo ∧
        E.lookup Spec.natZeroName = some Spec.natZeroInfo ∧
        E.lookup Spec.natSuccName = some Spec.natSuccInfo) := by
  obtain ⟨tw, tnat, tzero, tsucc, hw, hnat, hzero, hsucc, rfl⟩ := reads_op4 (T := T) (tid := 75)
    (s₁ := worldSort) (s₂ := nameSort) (s₃ := nameSort) (s₄ := nameSort) (sr := claimSort) termSig_natLit (hr := hr)
  exact ⟨tw, tnat, tzero, tsucc, hw, hnat, hzero, hsucc, (semClaimTerm_natLit_iff E eqs _ _ (by dsimp; decide) (by dsimp; decide)).trans (by
    simp only [instF, liftRuleArgs, instantiateArgs, semNatLitExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_isNatAdd {w natN addN t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.term 76) w) natN) addN) claimSort t) :
    ∃ tw tnat tadd, ReadsTerm rm env_v w worldSort tw ∧ ReadsTerm rm env_v natN nameSort tnat ∧
      ReadsTerm rm env_v addN nameSort tadd ∧
      (semClaimTerm E eqs (instF σ t) ↔
        denName (instF σ tnat) = .embed Spec.natName ∧
        ∃ nm, denName (instF σ tadd) = .embed nm ∧ IsNatAddFamily E eqs nm) := by
  obtain ⟨tw, tnat, tadd, hw, hnat, hadd, rfl⟩ := reads_op3 (T := T) (tid := 76)
    (s₁ := worldSort) (s₂ := nameSort) (s₃ := nameSort) (sr := claimSort) termSig_natLit (hr := hr)
  exact ⟨tw, tnat, tadd, hw, hnat, hadd, (semClaimTerm_natLit_iff E eqs _ _ (by dsimp; decide) (by dsimp; decide)).trans (by
    simp only [instF, liftRuleArgs, instantiateArgs, semNatLitExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_isNatPred {w natN predN t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.term 77) w) natN) predN) claimSort t) :
    ∃ tw tnat tpred, ReadsTerm rm env_v w worldSort tw ∧ ReadsTerm rm env_v natN nameSort tnat ∧
      ReadsTerm rm env_v predN nameSort tpred ∧
      (semClaimTerm E eqs (instF σ t) ↔
        denName (instF σ tnat) = .embed Spec.natName ∧
        ∃ nm, denName (instF σ tpred) = .embed nm ∧ IsNatPredFamily E eqs nm) := by
  obtain ⟨tw, tnat, tpred, hw, hnat, hpred, rfl⟩ := reads_op3 (T := T) (tid := 77)
    (s₁ := worldSort) (s₂ := nameSort) (s₃ := nameSort) (sr := claimSort) termSig_natLit (hr := hr)
  exact ⟨tw, tnat, tpred, hw, hnat, hpred, (semClaimTerm_natLit_iff E eqs _ _ (by dsimp; decide) (by dsimp; decide)).trans (by
    simp only [instF, liftRuleArgs, instantiateArgs, semNatLitExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_isNatSub {w natN subN t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.term 78) w) natN) subN) claimSort t) :
    ∃ tw tnat tsub, ReadsTerm rm env_v w worldSort tw ∧ ReadsTerm rm env_v natN nameSort tnat ∧
      ReadsTerm rm env_v subN nameSort tsub ∧
      (semClaimTerm E eqs (instF σ t) ↔
        denName (instF σ tnat) = .embed Spec.natName ∧
        ∃ nm, denName (instF σ tsub) = .embed nm ∧ IsNatSubFamily E eqs nm) := by
  obtain ⟨tw, tnat, tsub, hw, hnat, hsub, rfl⟩ := reads_op3 (T := T) (tid := 78)
    (s₁ := worldSort) (s₂ := nameSort) (s₃ := nameSort) (sr := claimSort) termSig_natLit (hr := hr)
  exact ⟨tw, tnat, tsub, hw, hnat, hsub, (semClaimTerm_natLit_iff E eqs _ _ (by dsimp; decide) (by dsimp; decide)).trans (by
    simp only [instF, liftRuleArgs, instantiateArgs, semNatLitExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_isNatMul {w natN mulN t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.term 79) w) natN) mulN) claimSort t) :
    ∃ tw tnat tmul, ReadsTerm rm env_v w worldSort tw ∧ ReadsTerm rm env_v natN nameSort tnat ∧
      ReadsTerm rm env_v mulN nameSort tmul ∧
      (semClaimTerm E eqs (instF σ t) ↔
        denName (instF σ tnat) = .embed Spec.natName ∧
        ∃ nm, denName (instF σ tmul) = .embed nm ∧ IsNatMulFamily E eqs nm) := by
  obtain ⟨tw, tnat, tmul, hw, hnat, hmul, rfl⟩ := reads_op3 (T := T) (tid := 79)
    (s₁ := worldSort) (s₂ := nameSort) (s₃ := nameSort) (sr := claimSort) termSig_natLit (hr := hr)
  exact ⟨tw, tnat, tmul, hw, hnat, hmul, (semClaimTerm_natLit_iff E eqs _ _ (by dsimp; decide) (by dsimp; decide)).trans (by
    simp only [instF, liftRuleArgs, instantiateArgs, semNatLitExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_isNatPow {w natN powN t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.term 80) w) natN) powN) claimSort t) :
    ∃ tw tnat tpow, ReadsTerm rm env_v w worldSort tw ∧ ReadsTerm rm env_v natN nameSort tnat ∧
      ReadsTerm rm env_v powN nameSort tpow ∧
      (semClaimTerm E eqs (instF σ t) ↔
        denName (instF σ tnat) = .embed Spec.natName ∧
        ∃ nm, denName (instF σ tpow) = .embed nm ∧ IsNatPowFamily E eqs nm) := by
  obtain ⟨tw, tnat, tpow, hw, hnat, hpow, rfl⟩ := reads_op3 (T := T) (tid := 80)
    (s₁ := worldSort) (s₂ := nameSort) (s₃ := nameSort) (sr := claimSort) termSig_natLit (hr := hr)
  exact ⟨tw, tnat, tpow, hw, hnat, hpow, (semClaimTerm_natLit_iff E eqs _ _ (by dsimp; decide) (by dsimp; decide)).trans (by
    simp only [instF, liftRuleArgs, instantiateArgs, semNatLitExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_isNatShl {w natN shlN t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.term 81) w) natN) shlN) claimSort t) :
    ∃ tw tnat tshl, ReadsTerm rm env_v w worldSort tw ∧ ReadsTerm rm env_v natN nameSort tnat ∧
      ReadsTerm rm env_v shlN nameSort tshl ∧
      (semClaimTerm E eqs (instF σ t) ↔
        denName (instF σ tnat) = .embed Spec.natName ∧
        ∃ nm, denName (instF σ tshl) = .embed nm ∧ IsNatShlFamily E eqs nm) := by
  obtain ⟨tw, tnat, tshl, hw, hnat, hshl, rfl⟩ := reads_op3 (T := T) (tid := 81)
    (s₁ := worldSort) (s₂ := nameSort) (s₃ := nameSort) (sr := claimSort) termSig_natLit (hr := hr)
  exact ⟨tw, tnat, tshl, hw, hnat, hshl, (semClaimTerm_natLit_iff E eqs _ _ (by dsimp; decide) (by dsimp; decide)).trans (by
    simp only [instF, liftRuleArgs, instantiateArgs, semNatLitExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_isNatBeq {w natN beqN boolN trueN falseN t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.app (.app (.app (.term 82) w) natN) beqN) boolN) trueN) falseN) claimSort t) :
    ∃ tw tnat tbeq tbool ttrue tfalse,
      ReadsTerm rm env_v w worldSort tw ∧ ReadsTerm rm env_v natN nameSort tnat ∧
      ReadsTerm rm env_v beqN nameSort tbeq ∧ ReadsTerm rm env_v boolN nameSort tbool ∧
      ReadsTerm rm env_v trueN nameSort ttrue ∧ ReadsTerm rm env_v falseN nameSort tfalse ∧
      (semClaimTerm E eqs (instF σ t) ↔
        denName (instF σ tnat) = .embed Spec.natName ∧
        ∃ bq bl tr fl,
          denName (instF σ tbeq) = .embed bq ∧ denName (instF σ tbool) = .embed bl ∧
          denName (instF σ ttrue) = .embed tr ∧ denName (instF σ tfalse) = .embed fl ∧
          IsNatBeqFamily E eqs bq bl tr fl) := by
  obtain ⟨tw, tnat, tbeq, tbool, ttrue, tfalse, hw, hnat, hbeq, hbool, htrue, hfalse, rfl⟩ :=
    reads_op6 (T := T) (tid := 82)
      (s₁ := worldSort) (s₂ := nameSort) (s₃ := nameSort) (s₄ := nameSort) (s₅ := nameSort) (s₆ := nameSort)
      (sr := claimSort) termSig_natLit (hr := hr)
  exact ⟨tw, tnat, tbeq, tbool, ttrue, tfalse, hw, hnat, hbeq, hbool, htrue, hfalse,
    (semClaimTerm_natLit_iff E eqs _ _ (by dsimp; decide) (by dsimp; decide)).trans (by
      simp only [instF, liftRuleArgs, instantiateArgs, semNatLitExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_isNatBle {w natN bleN boolN trueN falseN t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.app (.app (.app (.term 83) w) natN) bleN) boolN) trueN) falseN) claimSort t) :
    ∃ tw tnat tble tbool ttrue tfalse,
      ReadsTerm rm env_v w worldSort tw ∧ ReadsTerm rm env_v natN nameSort tnat ∧
      ReadsTerm rm env_v bleN nameSort tble ∧ ReadsTerm rm env_v boolN nameSort tbool ∧
      ReadsTerm rm env_v trueN nameSort ttrue ∧ ReadsTerm rm env_v falseN nameSort tfalse ∧
      (semClaimTerm E eqs (instF σ t) ↔
        denName (instF σ tnat) = .embed Spec.natName ∧
        ∃ blp bl tr fl,
          denName (instF σ tble) = .embed blp ∧ denName (instF σ tbool) = .embed bl ∧
          denName (instF σ ttrue) = .embed tr ∧ denName (instF σ tfalse) = .embed fl ∧
          IsNatBleFamily E eqs blp bl tr fl) := by
  obtain ⟨tw, tnat, tble, tbool, ttrue, tfalse, hw, hnat, hble, hbool, htrue, hfalse, rfl⟩ :=
    reads_op6 (T := T) (tid := 83)
      (s₁ := worldSort) (s₂ := nameSort) (s₃ := nameSort) (s₄ := nameSort) (s₅ := nameSort) (s₆ := nameSort)
      (sr := claimSort) termSig_natLit (hr := hr)
  exact ⟨tw, tnat, tble, tbool, ttrue, tfalse, hw, hnat, hble, hbool, htrue, hfalse,
    (semClaimTerm_natLit_iff E eqs _ _ (by dsimp; decide) (by dsimp; decide)).trans (by
      simp only [instF, liftRuleArgs, instantiateArgs, semNatLitExtraClaim, ↓reduceDIte]; rfl)⟩

end NatLitDecoders

/-! ## Section 6: Apart-Encoding Evaluation for `encodePos`, `encodeBnum`, `natLit` (Polymorphic in `T`) -/

theorem readsTerm_encodePos_den {T : Theory} [NatLitExtBase T]
    {F : Frame (mm0Sig T)} {rm : RegMap T F}
    (σ' : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world F).arity (emptyFrame (S_world T)).arity)
    {Δ : Ctx (mm0Sig T)} {env_v : VarEnv (mm0Sig T) Δ} :
    ∀ {n : Nat} (_ : 1 ≤ n) {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) F.arity) Δ posSort},
      ReadsTerm rm env_v (encodePos n) posSort t →
      denPos (instF σ' t) = n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro hpos t hr
      unfold encodePos at hr
      by_cases hle : n ≤ 1
      · have hn : n = 1 := by omega
        subst hn
        simp only [Nat.le_refl, ↓reduceDIte] at hr
        exact reads_p1 σ' hr
      · simp only [hle, ↓reduceDIte] at hr
        by_cases heven : n % 2 = 0
        · simp only [heven, beq_self_eq_true, ↓reduceIte, projOp, pOTermIdx, List.foldl] at hr
          obtain ⟨tp, hp, hden⟩ := reads_pO σ' hr
          rw [hden, ih (n / 2) (by omega) (by omega) hp]
          omega
        · have hne : (n % 2 == 0) = false := beq_eq_false_iff_ne.mpr heven
          simp only [hne, Bool.false_eq_true, ↓reduceIte, projOp, pITermIdx, List.foldl] at hr
          obtain ⟨tp, hp, hden⟩ := reads_pI σ' hr
          rw [hden, ih (n / 2) (by omega) (by omega) hp]
          omega

theorem readsTerm_encodeBnum_den {T : Theory} [NatLitExtBase T]
    {F : Frame (mm0Sig T)} {rm : RegMap T F}
    (σ' : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world F).arity (emptyFrame (S_world T)).arity)
    {Δ : Ctx (mm0Sig T)} {env_v : VarEnv (mm0Sig T) Δ}
    {n : Nat} {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) F.arity) Δ bnumSort}
    (hr : ReadsTerm rm env_v (encodeBnum n) bnumSort t) :
    denBnum (instF σ' t) = n := by
  unfold encodeBnum at hr
  cases n with
  | zero =>
      simp only [beq_self_eq_true, ↓reduceIte] at hr
      exact reads_b0 σ' hr
  | succ k =>
      simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, projOp, bposTermIdx, List.foldl] at hr
      obtain ⟨tp, hp, hden⟩ := reads_bpos σ' hr
      rw [hden]
      exact readsTerm_encodePos_den σ' (Nat.succ_pos k) hp

/-- Exact evaluation witness for `ProjRouteSound.evalNatLit` on any `[NatLitExtSemantics T]`. -/
theorem readsTerm_natLit_encodeBnum_eval {T : Theory} [NatLitExtBase T] [ProjExtExpr T]
    [ProjExtClaims T] [NatLitExtSemantics T]
    {F : Frame (mm0Sig T)} {rm : RegMap T F}
    (σ' : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world F).arity (emptyFrame (S_world T)).arity)
    {Δ : Ctx (mm0Sig T)} {env_v : VarEnv (mm0Sig T) Δ}
    {ρ : GScope Δ} {n : Nat}
    {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) F.arity) Δ exprSort}
    (hr : ReadsTerm rm env_v (projOp natLitTermIdx [encodeBnum n]) exprSort t) :
    EvalExpr ρ (instF σ' t) (.lit (.natVal n)) := by
  simp only [projOp, natLitTermIdx, List.foldl] at hr
  obtain ⟨tk, hk, hd⟩ := reads_natLit σ' hr
  rw [hd, ← readsTerm_encodeBnum_den σ' hk]
  exact evalExpr_natLit (instF σ' tk)

end Mettapedia.Languages.MM0.LeanLogic.CompactNatLitSemantics
