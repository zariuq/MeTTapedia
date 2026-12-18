module

public import Mettapedia.Languages.MM0.LeanLogic.CompactStrLitSemantics
public import Mettapedia.Languages.MM0.LeanLogic.NatOpsSpecTables

/-!
# Modular Semantic Extension for Byte-Certified `natops.mm0`

Extends `CompactStrLitSemantics` to `NatOpsSpecTables.leanNatOpsTheory` (15 sorts, 114 terms,
242 axioms) WITHOUT duplicating any of the 109 `core + alpha + proj`, 63 `natlit`, or 16
`conj + strlit` proofs:

* `StrLitExtBase leanNatOpsTheory`: inherits all 14 sorts, 93 terms, and 188 axioms verbatim.
* `bbitSort` (`14`) and `denBbit : FTerm Γ bbitSort → Bool` (`bf ↦ false`, `bt ↦ true`).
* `natOps_extExpr : ProjExtExpr leanNatOpsTheory := mkStrLitProjExtExpr leanNatOpsTheory`
  (zero new expression constructors).
* Pure `Nat` arithmetic lemmas for Euclidean uniqueness (`bDivMod`), Bezout divisibility (`bGcd`),
  base-2 logarithm (`bLog2`), right shift with huge-shift cutoff (`bShr`), and unified truth-table
  bitwise arithmetic (`bBitwise`).
* Self-certifying semantic family theorems (`mkBoolCond_family`, `mkBoolBranch_family`,
  `mkNatEagerId_family`, `mkNatEagerBeq_family`, `mkNatDiv_family`, `mkNatModCore_family`,
  `mkNatModWrap_family`, `mkNatGcd_family`, `mkNatLog2_family`, `mkNatBitwise_family`,
  `mkNatLand_family`, `mkNatLor_family`, `mkNatXor_family`, `mkNatShr_family`) proved purely
  from open defining equations — never by operation name, with zero `Decidable`/`WellFounded`/
  `PSigma` names and zero `proofIrrel`.
* `ProjExtClaims leanNatOpsTheory`, `StrLitExtSemantics leanNatOpsTheory`, and certified
  `ReadsTerm` decoders for all 21 new terms (`93..113`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.CompactNatOpsSemantics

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
open Mettapedia.Languages.MM0.LeanLogic.StrLitSpecTables
open Mettapedia.Languages.MM0.LeanLogic.NatOpsSpecTables
open Mettapedia.Languages.MM0.LeanLogic.LeanAlphaSemantics
  (SemName termSize argsSize termSize_cons1 termSize_cons2 argHead0 argTail argHead0_cons argTail_cons)
open Mettapedia.Languages.MM0.LeanLogic.LeanProjSemantics
open Mettapedia.Languages.MM0.LeanLogic.LeanProjAxiomSoundness
open Mettapedia.Languages.MM0.LeanLogic.CompactNatLitSemantics
open Mettapedia.Languages.MM0.LeanLogic.CompactStrLitSemantics
open Mettapedia.Languages.Lean
open Mettapedia.Languages.Lean.Spec.NatLitArith (natE zeroE succC succE litE app2 binTy)

/-! ## Section 1: `StrLitExtBase leanNatOpsTheory` and `bbit` Denotation -/

instance natOps_extBase : StrLitExtBase leanNatOpsTheory where
  sort_ext := leanNatOpsTheory_extends_leanProj.1
  term_ext := leanNatOpsTheory_extends_leanProj.2.1
  thm_ext := leanNatOpsTheory_extends_leanProj.2.2
  strict_only_expr := leanNatOps_sort_profile.1
  provable_only_claim := leanNatOps_sort_profile.2.1
  natLit_sort_ext := leanNatOpsTheory_extends_leanNatLit.1
  natLit_term_ext := leanNatOpsTheory_extends_leanNatLit.2.1
  natLit_thm_ext := leanNatOpsTheory_extends_leanNatLit.2.2
  strLit_sort_ext := leanNatOpsTheory_extends_leanStrLit.1
  strLit_term_ext := leanNatOpsTheory_extends_leanStrLit.2.1
  strLit_thm_ext := leanNatOpsTheory_extends_leanStrLit.2.2

theorem leanNatOpsTheory_thm_lt {id : Nat} {ax : TheoremDecl}
    (hfound : leanNatOpsTheory.theoremSignature id = some ax) : id < 242 := by
  have hmem : (id, ax) ∈ leanNatOpsTheory.theorems := by
    unfold Theory.theoremSignature at hfound
    exact list_lookup_mem hfound
  exact leanNatOps_sort_profile.2.2.1 _ hmem

theorem leanNatOpsTheory_thm_isSome (id : Fin 242) :
    (leanNatOpsTheory.theoremSignature id.val).isSome = true :=
  List.all_eq_true.mp leanNatOps_sort_profile.2.2.2 id.val (List.mem_range.mpr id.isLt)

abbrev bbitSort : MM0Sort leanNatOpsTheory := ⟨bbitSortIdx, by decide⟩

theorem termSig_natOps {tid : Nat} {td : TermDecl}
    (h : leanNatOpsTheory.termSignature tid = some td := by
      (try dsimp [mkProjSort, mkNatLitSort, mkStrLitSort, posSort, bnumSort, cplistSort, bbitSort]);
      decide +kernel) :
    leanNatOpsTheory.termSignature tid = some td := h

def mkFBF {Γ : Ctx (FSig leanNatOpsTheory)} : FTerm Γ bbitSort :=
  .op (.inl (.inl ⟨bfTermIdx, ⟨[], bbitSortIdx, ∅⟩, termSig_natOps, rfl, [],
    termArity?_regulars [] _ _⟩)) .nil

def mkFBT {Γ : Ctx (FSig leanNatOpsTheory)} : FTerm Γ bbitSort :=
  .op (.inl (.inl ⟨btTermIdx, ⟨[], bbitSortIdx, ∅⟩, termSig_natOps, rfl, [],
    termArity?_regulars [] _ _⟩)) .nil

/-- Exact Boolean denotation of a `bbit`-sorted `FTerm`. -/
def denBbit {Γ : Ctx (FSig leanNatOpsTheory)} : FTerm Γ bbitSort → Bool
  | .var _ => false
  | .op (.inl (.inl op)) _ =>
      match op.id with
      | 93 => false
      | 94 => true
      | _ => false
  | .op (.inl (.inr _)) _ => false
  | .op (.inr p) _ => PEmpty.elim p.key

theorem denBbit_bind {Γ Δ : Ctx (FSig leanNatOpsTheory)} (hΓ : AllExpr Γ)
    (σ : Sub (FSig leanNatOpsTheory) Γ Δ) (t : FTerm Γ bbitSort) :
    denBbit (OSLF.Binding.bind (S := FSig leanNatOpsTheory) σ t) = denBbit t := by
  cases t with
  | var v =>
      exact False.elim (no_var_of_ne_expr hΓ (ne_exprSort_of_val (by dsimp [bbitSort]; decide)) v)
  | op f args =>
      cases f with
      | inr p => exact PEmpty.elim p.key
      | inl f' =>
          cases f' with
          | inr _ => rfl
          | inl op => rfl

theorem denBbit_rename {Γ Δ : Ctx (FSig leanNatOpsTheory)} (hΓ : AllExpr Γ)
    (r : Ren (FSig leanNatOpsTheory) Γ Δ) (t : FTerm Γ bbitSort) :
    denBbit (rename (S := FSig leanNatOpsTheory) r t) = denBbit t := by
  rw [← bind_of_ren (S := FSig leanNatOpsTheory)]
  exact denBbit_bind hΓ _ t

instance natOps_extExpr : ProjExtExpr leanNatOpsTheory :=
  mkStrLitProjExtExpr leanNatOpsTheory

/-! ## Section 2: Pure `Nat` Arithmetic Lemmas (`bDivMod`, `bGcd`, `bLog2`, `bShr`, `bBitwise`) -/

theorem divMod_unique {a b q r m d : Nat} (hb : 1 ≤ b) (hd : 1 ≤ d)
    (hm : b * q = m) (ha : m + r = a) (hlt : r + d = b) :
    q = a / b ∧ r = a % b := by
  have hbPos : 0 < b := by omega
  have hrLt : r < b := by omega
  have haEq : a = b * q + r := by omega
  rw [haEq, Nat.mul_add_div hbPos, Nat.div_eq_of_lt hrLt, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hrLt]
  exact ⟨rfl, rfl⟩

theorem gcd_bezout_left {a b g qa qb u v ua vb : Nat}
    (h1 : g * qa = a) (h2 : g * qb = b)
    (h3 : u * a = ua) (h4 : v * b = vb) (h5 : vb + g = ua) :
    Nat.gcd a b = g := by
  have hga : g ∣ a := ⟨qa, h1.symm⟩
  have hgb : g ∣ b := ⟨qb, h2.symm⟩
  have hgDvd : g ∣ Nat.gcd a b := Nat.dvd_gcd hga hgb
  have hda : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
  have hdb : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
  have hdua : Nat.gcd a b ∣ ua := h3 ▸ Nat.dvd_trans hda (Nat.dvd_mul_left a u)
  have hdvb : Nat.gcd a b ∣ vb := h4 ▸ Nat.dvd_trans hdb (Nat.dvd_mul_left b v)
  have hdG : Nat.gcd a b ∣ g := (Nat.dvd_add_right hdvb).mp (h5 ▸ hdua)
  exact Nat.dvd_antisymm hdG hgDvd

theorem gcd_bezout_right {a b g qa qb u v ua vb : Nat}
    (h1 : g * qa = a) (h2 : g * qb = b)
    (h3 : u * a = ua) (h4 : v * b = vb) (h5 : ua + g = vb) :
    Nat.gcd a b = g := by
  have hga : g ∣ a := ⟨qa, h1.symm⟩
  have hgb : g ∣ b := ⟨qb, h2.symm⟩
  have hgDvd : g ∣ Nat.gcd a b := Nat.dvd_gcd hga hgb
  have hda : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
  have hdb : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
  have hdua : Nat.gcd a b ∣ ua := h3 ▸ Nat.dvd_trans hda (Nat.dvd_mul_left a u)
  have hdvb : Nat.gcd a b ∣ vb := h4 ▸ Nat.dvd_trans hdb (Nat.dvd_mul_left b v)
  have hdG : Nat.gcd a b ∣ g := (Nat.dvd_add_right hdua).mp (h5 ▸ hdvb)
  exact Nat.dvd_antisymm hdG hgDvd

theorem log2_two_mul {a : Nat} (ha : 1 ≤ a) : Nat.log2 (2 * a) = Nat.log2 a + 1 := by
  rw [Nat.log2_def]
  have h2 : 2 ≤ 2 * a := by omega
  have hd : 2 * a / 2 = a := by omega
  simp only [h2, ↓reduceIte, hd]

theorem log2_two_mul_add_one {a : Nat} (ha : 1 ≤ a) : Nat.log2 (2 * a + 1) = Nat.log2 a + 1 := by
  rw [Nat.log2_def]
  have h2 : 2 ≤ 2 * a + 1 := by omega
  have hd : (2 * a + 1) / 2 = a := by omega
  simp only [h2, ↓reduceIte, hd]

theorem lt_two_pow_log2_succ : ∀ a : Nat, a < 2 ^ (a.log2 + 1) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    rw [Nat.log2_def]
    split
    · rename_i h2
      have hsub := ih (a / 2) (by omega)
      rw [Nat.pow_succ]
      omega
    · simp only [Nat.zero_add, Nat.pow_one]; omega

theorem shr_huge {a k e d : Nat} (hk : Nat.log2 a = k) (hadd : k + d = e) (hd : 1 ≤ d) :
    Nat.shiftRight a e = 0 := by
  change a >>> e = 0
  rw [Nat.shiftRight_eq_div_pow]
  have hlt1 : a < 2 ^ (k + 1) := hk ▸ lt_two_pow_log2_succ a
  have hle : 2 ^ (k + 1) ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt1 hle)

theorem shr_step_even (a e : Nat) : Nat.shiftRight (2 * a) (e + 1) = Nat.shiftRight a e := by
  change (2 * a) >>> (e + 1) = a >>> e
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
  have h : 2 * a / 2 = a := by omega
  rw [h]

theorem shr_step_odd (a e : Nat) : Nat.shiftRight (2 * a + 1) (e + 1) = Nat.shiftRight a e := by
  change (2 * a + 1) >>> (e + 1) = a >>> e
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
  have h : (2 * a + 1) / 2 = a := by omega
  rw [h]

/-- Truth-table function for unified bitwise arithmetic (`o00 = false`). -/
def bwFn (o01 o10 o11 : Bool) : Bool → Bool → Bool
  | false, false => false
  | false, true  => o01
  | true,  false => o10
  | true,  true  => o11

theorem bwFn_and : bwFn false false true = Bool.and := by
  funext x y; cases x <;> cases y <;> rfl

theorem bwFn_or : bwFn true true true = Bool.or := by
  funext x y; cases x <;> cases y <;> rfl

theorem bwFn_xor : bwFn true true false = (fun x y => bne x y) := by
  funext x y; cases x <;> cases y <;> rfl

theorem bitwise_zero_left' {f : Bool → Bool → Bool} (h00 : f false false = false) (m : Nat) :
    Nat.bitwise f 0 m = if f false true then m else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_bitwise h00]
  cases h : f false true with
  | false => cases hb : m.testBit i <;> simp [h, h00]
  | true => cases hb : m.testBit i <;> simp [h, h00, hb]

theorem bitwise_zero_right' {f : Bool → Bool → Bool} (h00 : f false false = false) (n : Nat) :
    Nat.bitwise f n 0 = if f true false then n else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_bitwise h00]
  cases h : f true false with
  | false => cases hb : n.testBit i <;> simp [h, h00]
  | true => cases hb : n.testBit i <;> simp [h, h00, hb]

theorem bitwise_pos_pos {f : Bool → Bool → Bool} (h00 : f false false = false)
    {n m : Nat} :
    Nat.bitwise f n m =
      2 * Nat.bitwise f (n / 2) (m / 2) +
        if f (decide (n % 2 = 1)) (decide (m % 2 = 1)) then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_bitwise h00]
  cases i with
  | zero =>
      cases h : f (decide (n % 2 = 1)) (decide (m % 2 = 1)) <;>
        simp [Nat.testBit_zero, h]
  | succ k =>
      cases h : f (decide (n % 2 = 1)) (decide (m % 2 = 1)) with
      | false => simp [Nat.testBit_succ, Nat.testBit_bitwise h00]
      | true => simp [Nat.testBit_succ, Nat.testBit_bitwise h00, Nat.mul_add_div]

/-! ## Section 3: Dependent Instantiation Helpers & Self-Certifying Family Predicates -/

/-- Helper: `Spec.TypedDefEq` at `U = 0, safety = .safe` for `natops.mm0`. -/
abbrev TDE0 (E : Spec.Env) (eqs : Spec.Equation → Prop)
    (Γ : List Spec.LocalDecl) (a b T : Spec.Expr) : Prop :=
  Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe Γ a b T

def boolConst (trueN falseN : Lean.Name) (b : Bool) : Spec.Expr :=
  .const (if b then trueN else falseN) []

private theorem instDep1 {E : Spec.Env} {eqs : Spec.Equation → Prop}
    (henv : Spec.EnvClosed E eqs) {A₁ a b T e₁ : Spec.Expr}
    (H : TDE0 E eqs [.cdecl A₁] a b T) (he₁ : TDE0 E eqs [] e₁ e₁ A₁) :
    TDE0 E eqs [] (a.inst e₁) (b.inst e₁) (T.inst e₁) :=
  Spec.TypedDefEq.instN henv (d₀ := .cdecl A₁) he₁ H .zero

private theorem instDep2 {E : Spec.Env} {eqs : Spec.Equation → Prop}
    (henv : Spec.EnvClosed E eqs) {A₁ A₂ a b T e₁ e₂ : Spec.Expr}
    (H : TDE0 E eqs [.cdecl A₂, .cdecl A₁] a b T)
    (he₁ : TDE0 E eqs [] e₁ e₁ A₁)
    (he₂ : TDE0 E eqs [] e₂ e₂ (A₂.inst e₁)) :
    TDE0 E eqs [] ((a.inst e₁ 1).inst e₂) ((b.inst e₁ 1).inst e₂) ((T.inst e₁ 1).inst e₂) :=
  Spec.TypedDefEq.instN henv (d₀ := .cdecl (A₂.inst e₁)) he₂
    (Spec.TypedDefEq.instN henv (d₀ := .cdecl A₁) he₁ H (.succ .zero)) .zero

private theorem instDep3 {E : Spec.Env} {eqs : Spec.Equation → Prop}
    (henv : Spec.EnvClosed E eqs) {A₁ A₂ A₃ a b T e₁ e₂ e₃ : Spec.Expr}
    (H : TDE0 E eqs [.cdecl A₃, .cdecl A₂, .cdecl A₁] a b T)
    (he₁ : TDE0 E eqs [] e₁ e₁ A₁)
    (he₂ : TDE0 E eqs [] e₂ e₂ (A₂.inst e₁))
    (he₃ : TDE0 E eqs [] e₃ e₃ ((A₃.inst e₁ 1).inst e₂)) :
    TDE0 E eqs []
      (((a.inst e₁ 2).inst e₂ 1).inst e₃)
      (((b.inst e₁ 2).inst e₂ 1).inst e₃)
      (((T.inst e₁ 2).inst e₂ 1).inst e₃) :=
  Spec.TypedDefEq.instN henv (d₀ := .cdecl ((A₃.inst e₁ 1).inst e₂)) he₃
    (Spec.TypedDefEq.instN henv (d₀ := .cdecl (A₂.inst e₁)) he₂
      (Spec.TypedDefEq.instN henv (d₀ := .cdecl A₁) he₁ H (.succ (.succ .zero)))
      (.succ .zero)) .zero

private theorem instDep4 {E : Spec.Env} {eqs : Spec.Equation → Prop}
    (henv : Spec.EnvClosed E eqs) {A₁ A₂ A₃ A₄ a b T e₁ e₂ e₃ e₄ : Spec.Expr}
    (H : TDE0 E eqs [.cdecl A₄, .cdecl A₃, .cdecl A₂, .cdecl A₁] a b T)
    (he₁ : TDE0 E eqs [] e₁ e₁ A₁)
    (he₂ : TDE0 E eqs [] e₂ e₂ (A₂.inst e₁))
    (he₃ : TDE0 E eqs [] e₃ e₃ ((A₃.inst e₁ 1).inst e₂))
    (he₄ : TDE0 E eqs [] e₄ e₄ (((A₄.inst e₁ 2).inst e₂ 1).inst e₃)) :
    TDE0 E eqs []
      ((((a.inst e₁ 3).inst e₂ 2).inst e₃ 1).inst e₄)
      ((((b.inst e₁ 3).inst e₂ 2).inst e₃ 1).inst e₄)
      ((((T.inst e₁ 3).inst e₂ 2).inst e₃ 1).inst e₄) :=
  Spec.TypedDefEq.instN henv (d₀ := .cdecl (((A₄.inst e₁ 2).inst e₂ 1).inst e₃)) he₄
    (Spec.TypedDefEq.instN henv (d₀ := .cdecl ((A₃.inst e₁ 1).inst e₂)) he₃
      (Spec.TypedDefEq.instN henv (d₀ := .cdecl (A₂.inst e₁)) he₂
        (Spec.TypedDefEq.instN henv (d₀ := .cdecl A₁) he₁ H (.succ (.succ (.succ .zero))))
        (.succ (.succ .zero)))
      (.succ .zero)) .zero

private theorem instDep5 {E : Spec.Env} {eqs : Spec.Equation → Prop}
    (henv : Spec.EnvClosed E eqs) {A₁ A₂ A₃ A₄ A₅ a b T e₁ e₂ e₃ e₄ e₅ : Spec.Expr}
    (H : TDE0 E eqs [.cdecl A₅, .cdecl A₄, .cdecl A₃, .cdecl A₂, .cdecl A₁] a b T)
    (he₁ : TDE0 E eqs [] e₁ e₁ A₁)
    (he₂ : TDE0 E eqs [] e₂ e₂ (A₂.inst e₁))
    (he₃ : TDE0 E eqs [] e₃ e₃ ((A₃.inst e₁ 1).inst e₂))
    (he₄ : TDE0 E eqs [] e₄ e₄ (((A₄.inst e₁ 2).inst e₂ 1).inst e₃))
    (he₅ : TDE0 E eqs [] e₅ e₅ ((((A₅.inst e₁ 3).inst e₂ 2).inst e₃ 1).inst e₄)) :
    TDE0 E eqs []
      (((((a.inst e₁ 4).inst e₂ 3).inst e₃ 2).inst e₄ 1).inst e₅)
      (((((b.inst e₁ 4).inst e₂ 3).inst e₃ 2).inst e₄ 1).inst e₅)
      (((((T.inst e₁ 4).inst e₂ 3).inst e₃ 2).inst e₄ 1).inst e₅) :=
  Spec.TypedDefEq.instN henv (d₀ := .cdecl ((((A₅.inst e₁ 3).inst e₂ 2).inst e₃ 1).inst e₄)) he₅
    (Spec.TypedDefEq.instN henv (d₀ := .cdecl (((A₄.inst e₁ 2).inst e₂ 1).inst e₃)) he₄
      (Spec.TypedDefEq.instN henv (d₀ := .cdecl ((A₃.inst e₁ 1).inst e₂)) he₃
        (Spec.TypedDefEq.instN henv (d₀ := .cdecl (A₂.inst e₁)) he₂
          (Spec.TypedDefEq.instN henv (d₀ := .cdecl A₁) he₁ H (.succ (.succ (.succ (.succ .zero)))))
          (.succ (.succ (.succ .zero))))
        (.succ (.succ .zero)))
      (.succ .zero)) .zero

private theorem app_closed {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {Γ : List Spec.LocalDecl} {f₁ f₂ a₁ a₂ A B : Spec.Expr}
    (hB : B.ClosedN 0)
    (hf : TDE0 E eqs Γ f₁ f₂ (.forallE A B)) (ha : TDE0 E eqs Γ a₁ a₂ A) :
    TDE0 E eqs Γ (.app f₁ a₁) (.app f₂ a₂) B := by
  have h := Spec.TypedDefEq.appDF hf ha
  rw [hB.inst_eq' a₁ 0] at h
  exact h

private theorem app_dep {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {Γ : List Spec.LocalDecl} {f₁ f₂ a₁ a₂ A B B' : Spec.Expr}
    (hf : TDE0 E eqs Γ f₁ f₂ (.forallE A B)) (ha : TDE0 E eqs Γ a₁ a₂ A)
    (hEq : B.inst a₁ = B') :
    TDE0 E eqs Γ (.app f₁ a₁) (.app f₂ a₂) B' :=
  hEq ▸ .appDF hf ha

private theorem closed_inst {e : Spec.Expr} (h : e.ClosedN 0) (a : Spec.Expr) (k : Nat) :
    e.inst a k = e :=
  h.inst_eq' a k

private theorem closed_liftN {e : Spec.Expr} (h : e.ClosedN 0) (n k : Nat) :
    e.liftN n k = e :=
  h.liftN_eq (Nat.zero_le k)

private theorem liftN_zero_eq (e : Spec.Expr) (k : Nat) : e.liftN 0 k = e := by
  induction e generalizing k with
  | bvar i => simp [Spec.Expr.liftN_bvar]
  | sort _ | const _ _ | lit _ => rfl
  | app f a ihf iha => simp [Spec.Expr.liftN, ihf, iha]
  | lam A b ihA ihb | forallE A b ihA ihb => simp [Spec.Expr.liftN, ihA, ihb]
  | letE A v b ihA ihv ihb => simp [Spec.Expr.liftN, ihA, ihv, ihb]
  | proj _ _ s ihs => simp [Spec.Expr.liftN, ihs]

private theorem litE_closed (n : Nat) : (litE n).ClosedN 0 := trivial
private theorem natE_closed : natE.ClosedN 0 := trivial
private theorem zeroE_closed : zeroE.ClosedN 0 := trivial
private theorem succC_closed : succC.ClosedN 0 := trivial
private theorem inst_litE (n : Nat) (a : Spec.Expr) (k : Nat) : (litE n).inst a k = litE n := rfl
private theorem liftN_litE (n m k : Nat) : (litE n).liftN m k = litE n := rfl
private theorem inst_natE (a : Spec.Expr) (k : Nat) : natE.inst a k = natE := rfl
private theorem inst_zeroE (a : Spec.Expr) (k : Nat) : zeroE.inst a k = zeroE := rfl
private theorem inst_succC (a : Spec.Expr) (k : Nat) : succC.inst a k = succC := rfl
private theorem liftN_natE (m k : Nat) : natE.liftN m k = natE := rfl
private theorem liftN_zeroE (m k : Nat) : zeroE.liftN m k = zeroE := rfl
private theorem liftN_succC (m k : Nat) : succC.liftN m k = succC := rfl

private theorem bvar0_closed_ty {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {A : Spec.Expr} (hAcl : A.ClosedN 0) :
    TDE0 E eqs [.cdecl A] (.bvar 0) (.bvar 0) A := by
  have h := Spec.TypedDefEq.bvar (ext := true) (pg := .strictNeverZero) (E := E) (eqs := eqs)
    (U := 0) (safety := .safe) (Γ := [.cdecl A]) .zeroC
  simpa only [Spec.Expr.lift, hAcl.liftN_eq (Nat.zero_le _)] using h

/-- Semantic certificate for a non-dependent Boolean conditional `condE : Bool → Nat → Nat → Nat`. -/
def IsBoolCondFamily (E : Spec.Env) (eqs : Spec.Equation → Prop)
    (natN boolN trueN falseN : Lean.Name) (condE : Spec.Expr) : Prop :=
  condE.ClosedN 0 ∧
  TDE0 E eqs [] (.const trueN []) (.const trueN []) (.const boolN []) ∧
  TDE0 E eqs [] (.const falseN []) (.const falseN []) (.const boolN []) ∧
  TDE0 E eqs [] condE condE
    (.forallE (.const boolN []) (.forallE (.const natN []) (.forallE (.const natN []) (.const natN [])))) ∧
  (∀ t e, TDE0 E eqs [] t t (.const natN []) → TDE0 E eqs [] e e (.const natN []) →
    TDE0 E eqs [] (.app (.app (.app condE (.const trueN [])) t) e) t (.const natN [])) ∧
  (∀ t e, TDE0 E eqs [] t t (.const natN []) → TDE0 E eqs [] e e (.const natN []) →
    TDE0 E eqs [] (.app (.app (.app condE (.const falseN [])) t) e) e (.const natN []))

theorem IsBoolCondFamily.eval_bool {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {natN boolN trueN falseN : Lean.Name} {condE b t e : Spec.Expr} {bv : Bool}
    (hcond : IsBoolCondFamily E eqs natN boolN trueN falseN condE)
    (hb : TDE0 E eqs [] b (boolConst trueN falseN bv) (.const boolN []))
    (ht : TDE0 E eqs [] t t (.const natN []))
    (he : TDE0 E eqs [] e e (.const natN [])) :
    TDE0 E eqs [] (.app (.app (.app condE b) t) e) (if bv then t else e) (.const natN []) := by
  obtain ⟨_, _, _, hcTy, hT, hF⟩ := hcond
  have hstep : TDE0 E eqs [] (.app (.app (.app condE b) t) e)
      (.app (.app (.app condE (boolConst trueN falseN bv)) t) e) (.const natN []) :=
    app_closed (by trivial) (app_closed (by trivial) (app_closed (by trivial) hcTy hb) ht) he
  cases bv with
  | true => exact .trans hstep (hT t e ht he)
  | false => exact .trans hstep (hF t e ht he)

/-- Semantic certificate for an abstract dependent Boolean branch (`dite` / `Bool.casesOn` on
`Bool.Reflects`, with ZERO hardcoded `Decidable`/`Bool.Reflects`/`Not` names). -/
def IsBoolBranchFamily (E : Spec.Env) (eqs : Spec.Equation → Prop)
    (natN boolN trueN falseN : Lean.Name) (R br : Spec.Expr) : Prop :=
  R.ClosedN 0 ∧ br.ClosedN 0 ∧
  TDE0 E eqs [] (.const trueN []) (.const trueN []) (.const boolN []) ∧
  TDE0 E eqs [] (.const falseN []) (.const falseN []) (.const boolN []) ∧
  TDE0 E eqs [] R R (.forallE (.const boolN []) (.forallE (.sort .zero) (.sort .zero))) ∧
  TDE0 E eqs [] br br
    (.forallE (.sort .zero)
      (.forallE (.const boolN [])
        (.forallE (.app (.app R (.bvar 0)) (.bvar 1))
          (.forallE (.forallE (.app (.app R (.const trueN [])) (.bvar 2)) (.const natN []))
            (.forallE (.forallE (.app (.app R (.const falseN [])) (.bvar 3)) (.const natN []))
              (.const natN [])))))) ∧
  (∀ P r t e,
    TDE0 E eqs [] P P (.sort .zero) →
    TDE0 E eqs [] r r (.app (.app R (.const trueN [])) P) →
    TDE0 E eqs [] t t (.forallE (.app (.app R (.const trueN [])) P) (.const natN [])) →
    TDE0 E eqs [] e e (.forallE (.app (.app R (.const falseN [])) P) (.const natN [])) →
    TDE0 E eqs [] (.app (.app (.app (.app (.app br P) (.const trueN [])) r) t) e)
      (.app t r) (.const natN [])) ∧
  (∀ P r t e,
    TDE0 E eqs [] P P (.sort .zero) →
    TDE0 E eqs [] r r (.app (.app R (.const falseN [])) P) →
    TDE0 E eqs [] t t (.forallE (.app (.app R (.const trueN [])) P) (.const natN [])) →
    TDE0 E eqs [] e e (.forallE (.app (.app R (.const falseN [])) P) (.const natN [])) →
    TDE0 E eqs [] (.app (.app (.app (.app (.app br P) (.const falseN [])) r) t) e)
      (.app e r) (.const natN []))

theorem IsBoolBranchFamily.eval_true {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {natN boolN trueN falseN : Lean.Name} {R br P b r t e : Spec.Expr}
    (hbr : IsBoolBranchFamily E eqs natN boolN trueN falseN R br)
    (henv : Spec.EnvClosed E eqs)
    (hP : TDE0 E eqs [] P P (.sort .zero))
    (hb : TDE0 E eqs [] b (.const trueN []) (.const boolN []))
    (hr : TDE0 E eqs [] r r (.app (.app R b) P))
    (ht : TDE0 E eqs [] t t (.forallE (.app (.app R (.const trueN [])) P) (.const natN [])))
    (he : TDE0 E eqs [] e e (.forallE (.app (.app R (.const falseN [])) P) (.const natN []))) :
    TDE0 E eqs [] r r (.app (.app R (.const trueN [])) P) ∧
    TDE0 E eqs [] (.app (.app (.app (.app (.app br P) b) r) t) e) (.app t r) (.const natN []) := by
  obtain ⟨hRcl, _, _, _, hRTy, hbrTy, hTrue, _⟩ := hbr
  have hPcl : P.ClosedN 0 := (hP.closedN henv trivial).1
  have hRbEq : TDE0 E eqs [] (.app (.app R b) P) (.app (.app R (.const trueN [])) P) (.sort .zero) :=
    app_closed (by trivial) (app_closed (by trivial) hRTy hb) hP
  have hrTrue : TDE0 E eqs [] r r (.app (.app R (.const trueN [])) P) := .defeqDF hRbEq hr
  have h1 := app_dep hbrTy hP (by
    simp [Spec.Expr.inst, Spec.Expr.instVar, closed_inst hRcl, hPcl.liftN_eq (Nat.zero_le _)]; rfl)
  have h2 := app_dep h1 hb (by
    simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_zero_eq, closed_inst hRcl, closed_inst hPcl]; rfl)
  have h3 := app_dep h2 hr (by
    simp [Spec.Expr.inst, closed_inst hRcl, closed_inst hPcl]; rfl)
  have h4 := app_dep h3 ht (by
    simp [Spec.Expr.inst, closed_inst hRcl, closed_inst hPcl]; rfl)
  have h5 := app_closed (by trivial) h4 he
  exact ⟨hrTrue, .trans h5 (hTrue P r t e hP hrTrue ht he)⟩

theorem IsBoolBranchFamily.eval_false {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {natN boolN trueN falseN : Lean.Name} {R br P b r t e : Spec.Expr}
    (hbr : IsBoolBranchFamily E eqs natN boolN trueN falseN R br)
    (henv : Spec.EnvClosed E eqs)
    (hP : TDE0 E eqs [] P P (.sort .zero))
    (hb : TDE0 E eqs [] b (.const falseN []) (.const boolN []))
    (hr : TDE0 E eqs [] r r (.app (.app R b) P))
    (ht : TDE0 E eqs [] t t (.forallE (.app (.app R (.const trueN [])) P) (.const natN [])))
    (he : TDE0 E eqs [] e e (.forallE (.app (.app R (.const falseN [])) P) (.const natN []))) :
    TDE0 E eqs [] r r (.app (.app R (.const falseN [])) P) ∧
    TDE0 E eqs [] (.app (.app (.app (.app (.app br P) b) r) t) e) (.app e r) (.const natN []) := by
  obtain ⟨hRcl, _, _, _, hRTy, hbrTy, _, hFalse⟩ := hbr
  have hPcl : P.ClosedN 0 := (hP.closedN henv trivial).1
  have hRbEq : TDE0 E eqs [] (.app (.app R b) P) (.app (.app R (.const falseN [])) P) (.sort .zero) :=
    app_closed (by trivial) (app_closed (by trivial) hRTy hb) hP
  have hrFalse : TDE0 E eqs [] r r (.app (.app R (.const falseN [])) P) := .defeqDF hRbEq hr
  have h1 := app_dep hbrTy hP (by
    simp [Spec.Expr.inst, Spec.Expr.instVar, closed_inst hRcl, hPcl.liftN_eq (Nat.zero_le _)]; rfl)
  have h2 := app_dep h1 hb (by
    simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_zero_eq, closed_inst hRcl, closed_inst hPcl]; rfl)
  have h3 := app_dep h2 hr (by
    simp [Spec.Expr.inst, closed_inst hRcl, closed_inst hPcl]; rfl)
  have h4 := app_dep h3 ht (by
    simp [Spec.Expr.inst, closed_inst hRcl, closed_inst hPcl]; rfl)
  have h5 := app_closed (by trivial) h4 he
  exact ⟨hrFalse, .trans h5 (hFalse P r t e hP hrFalse ht he)⟩

/-- Semantic certificate for an identity-on-literals `Nat → Nat` wrapper (e.g. `WellFounded.Nat.eager`). -/
def IsNatEagerFamily (E : Spec.Env) (eqs : Spec.Equation → Prop) (eagerE : Spec.Expr) : Prop :=
  eagerE.ClosedN 0 ∧
  TDE0 E eqs [] eagerE eagerE (.forallE natE natE) ∧
  ∀ k : Nat, TDE0 E eqs [] (litE k) (litE k) natE →
    TDE0 E eqs [] (.app eagerE (litE k)) (litE k) natE

/-- Semantic certificate for a division-behaving operation `divN : Nat → Nat → Nat` (any name). -/
def IsNatDivFamily (E : Spec.Env) (eqs : Spec.Equation → Prop) (divN : Lean.Name) : Prop :=
  TDE0 E eqs [] (.const divN []) (.const divN []) (binTy natE) ∧
  ∀ (U : Nat) (Γ : List Spec.LocalDecl) (m n : Nat),
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe Γ
      (app2 divN (litE m) (litE n)) (litE (m / n)) natE

/-- Semantic certificate for a modulo-behaving operation `modN : Nat → Nat → Nat` (any name). -/
def IsNatModFamily (E : Spec.Env) (eqs : Spec.Equation → Prop) (modN : Lean.Name) : Prop :=
  TDE0 E eqs [] (.const modN []) (.const modN []) (binTy natE) ∧
  ∀ (U : Nat) (Γ : List Spec.LocalDecl) (m n : Nat),
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe Γ
      (app2 modN (litE m) (litE n)) (litE (m % n)) natE

/-- Semantic certificate for a GCD-behaving operation `gcdN : Nat → Nat → Nat` (any name). -/
def IsNatGcdFamily (E : Spec.Env) (eqs : Spec.Equation → Prop) (gcdN : Lean.Name) : Prop :=
  TDE0 E eqs [] (.const gcdN []) (.const gcdN []) (binTy natE) ∧
  ∀ (U : Nat) (Γ : List Spec.LocalDecl) (m n : Nat),
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe Γ
      (app2 gcdN (litE m) (litE n)) (litE (Nat.gcd m n)) natE

/-- Semantic certificate for a base-2 log operation `log2N : Nat → Nat` (any name). -/
def IsNatLog2Family (E : Spec.Env) (eqs : Spec.Equation → Prop) (log2N : Lean.Name) : Prop :=
  TDE0 E eqs [] (.const log2N []) (.const log2N []) (.forallE natE natE) ∧
  ∀ (U : Nat) (Γ : List Spec.LocalDecl) (n : Nat),
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe Γ
      (.app (.const log2N []) (litE n)) (litE (Nat.log2 n)) natE

/-- Semantic certificate for a general bitwise operation `bwN : (Bool → Bool → Bool) → Nat → Nat → Nat`
(any name). Carries `Nat` inductive readiness so `mkNatLand`/`mkNatLor`/`mkNatXor` inherit it. -/
def IsNatBitwiseFamily (E : Spec.Env) (eqs : Spec.Equation → Prop)
    (boolN trueN falseN bwN : Lean.Name) : Prop :=
  E.lookup Spec.natName = some Spec.natInductInfo ∧
  TDE0 E eqs [] zeroE zeroE natE ∧
  TDE0 E eqs [] succC succC (.forallE natE natE) ∧
  ∀ (g : Spec.Expr) (fn : Bool → Bool → Bool),
    fn false false = false →
    TDE0 E eqs [] g g (.forallE (.const boolN []) (.forallE (.const boolN []) (.const boolN []))) →
    (∀ b1 b2 : Bool,
      TDE0 E eqs [] (.app (.app g (boolConst trueN falseN b1)) (boolConst trueN falseN b2))
        (boolConst trueN falseN (fn b1 b2)) (.const boolN [])) →
    ∀ (n m : Nat),
      TDE0 E eqs [] (.app (.app (.app (.const bwN []) g) (litE n)) (litE m))
        (litE (Nat.bitwise fn n m)) natE

/-- Semantic certificate for bitwise AND (`Nat.land`, any name). -/
def IsNatLandFamily (E : Spec.Env) (eqs : Spec.Equation → Prop) (opN : Lean.Name) : Prop :=
  TDE0 E eqs [] (.const opN []) (.const opN []) (binTy natE) ∧
  ∀ (U : Nat) (Γ : List Spec.LocalDecl) (m n : Nat),
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe Γ
      (app2 opN (litE m) (litE n)) (litE (Nat.land m n)) natE

/-- Semantic certificate for bitwise OR (`Nat.lor`, any name). -/
def IsNatLorFamily (E : Spec.Env) (eqs : Spec.Equation → Prop) (opN : Lean.Name) : Prop :=
  TDE0 E eqs [] (.const opN []) (.const opN []) (binTy natE) ∧
  ∀ (U : Nat) (Γ : List Spec.LocalDecl) (m n : Nat),
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe Γ
      (app2 opN (litE m) (litE n)) (litE (Nat.lor m n)) natE

/-- Semantic certificate for bitwise XOR (`Nat.xor`, any name). -/
def IsNatXorFamily (E : Spec.Env) (eqs : Spec.Equation → Prop) (opN : Lean.Name) : Prop :=
  TDE0 E eqs [] (.const opN []) (.const opN []) (binTy natE) ∧
  ∀ (U : Nat) (Γ : List Spec.LocalDecl) (m n : Nat),
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe Γ
      (app2 opN (litE m) (litE n)) (litE (Nat.xor m n)) natE

/-- Semantic certificate for right shift (`Nat.shiftRight`, any name). -/
def IsNatShrFamily (E : Spec.Env) (eqs : Spec.Equation → Prop) (shrN : Lean.Name) : Prop :=
  TDE0 E eqs [] (.const shrN []) (.const shrN []) (binTy natE) ∧
  ∀ (U : Nat) (Γ : List Spec.LocalDecl) (m n : Nat),
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe Γ
      (app2 shrN (litE m) (litE n)) (litE (Nat.shiftRight m n)) natE

/-! ## Section 4: Self-Certifying Soundness Theorems for All 14 `mk*` Rules -/

theorem mkBoolCond_family {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {natN boolN trueN falseN : Lean.Name} {condE : Spec.Expr}
    (henv : Spec.EnvClosed E eqs)
    (hT : TDE0 E eqs [] (.const trueN []) (.const trueN []) (.const boolN []))
    (hF : TDE0 E eqs [] (.const falseN []) (.const falseN []) (.const boolN []))
    (hc : TDE0 E eqs [] condE condE
      (.forallE (.const boolN []) (.forallE (.const natN []) (.forallE (.const natN []) (.const natN [])))))
    (hTrue : TDE0 E eqs [.cdecl (.const natN []), .cdecl (.const natN [])]
      (.app (.app (.app condE (.const trueN [])) (.bvar 1)) (.bvar 0)) (.bvar 1) (.const natN []))
    (hFalse : TDE0 E eqs [.cdecl (.const natN []), .cdecl (.const natN [])]
      (.app (.app (.app condE (.const falseN [])) (.bvar 1)) (.bvar 0)) (.bvar 0) (.const natN [])) :
    IsBoolCondFamily E eqs natN boolN trueN falseN condE := by
  have hcl : condE.ClosedN 0 := (hc.closedN henv trivial).1
  refine ⟨hcl, hT, hF, hc, fun t e ht he => ?_, fun t e ht he => ?_⟩
  · have htCl : t.ClosedN 0 := (ht.closedN henv trivial).1
    have h := instDep2 henv hTrue ht he
    simpa [Spec.Expr.inst, Spec.Expr.instVar, liftN_zero_eq, closed_inst hcl, closed_inst htCl, closed_liftN htCl] using h
  · have htCl : t.ClosedN 0 := (ht.closedN henv trivial).1
    have h := instDep2 henv hFalse ht he
    simpa [Spec.Expr.inst, Spec.Expr.instVar, liftN_zero_eq, closed_inst hcl, closed_inst htCl, closed_liftN htCl] using h

theorem mkBoolBranch_family {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {natN boolN trueN falseN : Lean.Name} {R br : Spec.Expr}
    (henv : Spec.EnvClosed E eqs)
    (hT : TDE0 E eqs [] (.const trueN []) (.const trueN []) (.const boolN []))
    (hF : TDE0 E eqs [] (.const falseN []) (.const falseN []) (.const boolN []))
    (hRTy : TDE0 E eqs [] R R (.forallE (.const boolN []) (.forallE (.sort .zero) (.sort .zero))))
    (hbrTy : TDE0 E eqs [] br br
      (.forallE (.sort .zero)
        (.forallE (.const boolN [])
          (.forallE (.app (.app R (.bvar 0)) (.bvar 1))
            (.forallE (.forallE (.app (.app R (.const trueN [])) (.bvar 2)) (.const natN []))
              (.forallE (.forallE (.app (.app R (.const falseN [])) (.bvar 3)) (.const natN []))
                (.const natN [])))))))
    (hTrue : TDE0 E eqs
      [.cdecl (.forallE (.app (.app R (.const falseN [])) (.bvar 2)) (.const natN [])),
       .cdecl (.forallE (.app (.app R (.const trueN [])) (.bvar 1)) (.const natN [])),
       .cdecl (.app (.app R (.const trueN [])) (.bvar 0)),
       .cdecl (.sort .zero)]
      (.app (.app (.app (.app (.app br (.bvar 3)) (.const trueN [])) (.bvar 2)) (.bvar 1)) (.bvar 0))
      (.app (.bvar 1) (.bvar 2)) (.const natN []))
    (hFalse : TDE0 E eqs
      [.cdecl (.forallE (.app (.app R (.const falseN [])) (.bvar 2)) (.const natN [])),
       .cdecl (.forallE (.app (.app R (.const trueN [])) (.bvar 1)) (.const natN [])),
       .cdecl (.app (.app R (.const falseN [])) (.bvar 0)),
       .cdecl (.sort .zero)]
      (.app (.app (.app (.app (.app br (.bvar 3)) (.const falseN [])) (.bvar 2)) (.bvar 1)) (.bvar 0))
      (.app (.bvar 0) (.bvar 2)) (.const natN [])) :
    IsBoolBranchFamily E eqs natN boolN trueN falseN R br := by
  have hRcl : R.ClosedN 0 := (hRTy.closedN henv trivial).1
  have hbrcl : br.ClosedN 0 := (hbrTy.closedN henv trivial).1
  refine ⟨hRcl, hbrcl, hT, hF, hRTy, hbrTy, fun P r t e hP hr ht he => ?_, fun P r t e hP hr ht he => ?_⟩
  · have hPcl : P.ClosedN 0 := (hP.closedN henv trivial).1
    have hrcl : r.ClosedN 0 := (hr.closedN henv trivial).1
    have htcl : t.ClosedN 0 := (ht.closedN henv trivial).1
    have h := instDep4 henv hTrue hP
      (by simpa [Spec.Expr.inst, Spec.Expr.instVar, liftN_zero_eq, closed_inst hRcl] using hr)
      (by simpa [Spec.Expr.inst, Spec.Expr.instVar, liftN_zero_eq, closed_inst hRcl, closed_inst hPcl, closed_liftN hPcl] using ht)
      (by simpa [Spec.Expr.inst, Spec.Expr.instVar, liftN_zero_eq, closed_inst hRcl, closed_inst hPcl, closed_liftN hPcl] using he)
    simpa [Spec.Expr.inst, Spec.Expr.instVar, liftN_zero_eq, closed_inst hbrcl, closed_inst hPcl, closed_inst hrcl, closed_inst htcl, closed_liftN hPcl, closed_liftN hrcl, closed_liftN htcl] using h
  · have hPcl : P.ClosedN 0 := (hP.closedN henv trivial).1
    have hrcl : r.ClosedN 0 := (hr.closedN henv trivial).1
    have htcl : t.ClosedN 0 := (ht.closedN henv trivial).1
    have h := instDep4 henv hFalse hP
      (by simpa [Spec.Expr.inst, Spec.Expr.instVar, liftN_zero_eq, closed_inst hRcl] using hr)
      (by simpa [Spec.Expr.inst, Spec.Expr.instVar, liftN_zero_eq, closed_inst hRcl, closed_inst hPcl, closed_liftN hPcl] using ht)
      (by simpa [Spec.Expr.inst, Spec.Expr.instVar, liftN_zero_eq, closed_inst hRcl, closed_inst hPcl, closed_liftN hPcl] using he)
    simpa [Spec.Expr.inst, Spec.Expr.instVar, liftN_zero_eq, closed_inst hbrcl, closed_inst hPcl, closed_inst hrcl, closed_inst htcl, closed_liftN hPcl, closed_liftN hrcl, closed_liftN htcl] using h

theorem mkNatEagerId_family {E : Spec.Env} {eqs : Spec.Equation → Prop} {eagerE : Spec.Expr}
    (henv : Spec.EnvClosed E eqs)
    (heTy : TDE0 E eqs [] eagerE eagerE (.forallE natE natE))
    (heEq : TDE0 E eqs [.cdecl natE] (.app eagerE (.bvar 0)) (.bvar 0) natE) :
    IsNatEagerFamily E eqs eagerE := by
  have hcl : eagerE.ClosedN 0 := (heTy.closedN henv trivial).1
  refine ⟨hcl, heTy, fun k hk => ?_⟩
  have h := instDep1 henv heEq hk
  simpa [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, inst_natE, inst_zeroE, inst_succC, liftN_zero_eq, liftN_natE, liftN_zeroE, liftN_succC, closed_inst hcl] using h

theorem mkNatEagerBeq_family {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {beqN boolN trueN falseN : Lean.Name} {condE eagerE : Spec.Expr}
    (henv : Spec.EnvClosed E eqs)
    (hbeq : IsNatBeqFamily E eqs beqN boolN trueN falseN)
    (hcond : IsBoolCondFamily E eqs Spec.natName boolN trueN falseN condE)
    (heTy : TDE0 E eqs [] eagerE eagerE (.forallE natE natE))
    (heEq : TDE0 E eqs [.cdecl natE]
      (.app eagerE (.bvar 0))
      (.app (.app (.app condE (app2 beqN (.bvar 0) (.bvar 0))) (.bvar 0)) (.bvar 0)) natE) :
    IsNatEagerFamily E eqs eagerE := by
  have hcl : eagerE.ClosedN 0 := (heTy.closedN henv trivial).1
  have hccl : condE.ClosedN 0 := hcond.1
  refine ⟨hcl, heTy, fun k hk => ?_⟩
  have h1 : TDE0 E eqs [] (.app eagerE (litE k))
      (.app (.app (.app condE (app2 beqN (litE k) (litE k))) (litE k)) (litE k)) natE := by
    have h := instDep1 henv heEq hk
    simpa [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, inst_natE, inst_zeroE, inst_succC, liftN_zero_eq, liftN_natE, liftN_zeroE, liftN_succC, app2, closed_inst hcl, closed_inst hccl] using h
  have hbeqSelf : TDE0 E eqs [] (app2 beqN (litE k) (litE k)) (boolConst trueN falseN true) (.const boolN []) := by
    have h := hbeq.2 0 [] k k
    simpa only [Nat.beq_refl, boolConst] using h
  exact .trans h1 (hcond.eval_bool hbeqSelf hk hk)

/-- **Soundness of `mkNatDiv`**: proves `IsNatDivFamily E eqs divN` purely from the open fuel
equations by strong induction on fuel — never by name, zero `proofIrrel`. -/
theorem mkNatDiv_family {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {addN subN bleN boolN trueN falseN divN : Lean.Name}
    {R br ltP leP decLtR decLeR ltSucc fuelStep go : Spec.Expr}
    (hnat : E.lookup Spec.natName = some Spec.natInductInfo)
    (henv : Spec.EnvClosed E eqs)
    (hz : TDE0 E eqs [] zeroE zeroE natE)
    (hs : TDE0 E eqs [] succC succC (.forallE natE natE))
    (hadd : IsNatAddFamily E eqs addN)
    (hsub : IsNatSubFamily E eqs subN)
    (hble : IsNatBleFamily E eqs bleN boolN trueN falseN)
    (hbr : IsBoolBranchFamily E eqs Spec.natName boolN trueN falseN R br)
    (hltP : TDE0 E eqs [] ltP ltP (.forallE natE (.forallE natE (.sort .zero))))
    (hleP : TDE0 E eqs [] leP leP (.forallE natE (.forallE natE (.sort .zero))))
    (hdecLtR : TDE0 E eqs [] decLtR decLtR
      (.forallE natE (.app (.app R (app2 bleN (succE zeroE) (.bvar 0))) (.app (.app ltP zeroE) (.bvar 0)))))
    (hdecLeR : TDE0 E eqs [] decLeR decLeR
      (.forallE natE (.forallE natE (.app (.app R (app2 bleN (.bvar 1) (.bvar 0))) (.app (.app leP (.bvar 1)) (.bvar 0))))))
    (hltSucc : TDE0 E eqs [] ltSucc ltSucc (.forallE natE (.app (.app ltP (.bvar 0)) (succE (.bvar 0)))))
    (hfuelStep : TDE0 E eqs [] fuelStep fuelStep
      (.forallE natE
        (.forallE (.app (.app R (.const trueN [])) (.app (.app ltP zeroE) (.bvar 0)))
          (.forallE natE
            (.forallE natE
              (.forallE (.app (.app ltP (.bvar 0)) (succE (.bvar 1)))
                (.forallE (.app (.app R (.const trueN [])) (.app (.app leP (.bvar 4)) (.bvar 1)))
                  (.app (.app ltP (app2 subN (.bvar 2) (.bvar 5))) (.bvar 3)))))))))
    (hgo : TDE0 E eqs [] go go
      (.forallE natE
        (.forallE (.app (.app R (.const trueN [])) (.app (.app ltP zeroE) (.bvar 0)))
          (.forallE natE
            (.forallE natE
              (.forallE (.app (.app ltP (.bvar 0)) (.bvar 1)) natE))))))
    (hdiv : TDE0 E eqs [] (.const divN []) (.const divN []) (binTy natE))
    (hTop : TDE0 E eqs [.cdecl natE, .cdecl natE]
      (app2 divN (.bvar 1) (.bvar 0))
      (.app (.app (.app (.app (.app br (.app (.app ltP zeroE) (.bvar 0)))
        (app2 bleN (succE zeroE) (.bvar 0)))
        (.app decLtR (.bvar 0)))
        (.lam (.app (.app R (.const trueN [])) (.app (.app ltP zeroE) (.bvar 0)))
          (.app (.app (.app (.app (.app go (.bvar 1)) (.bvar 0)) (succE (.bvar 2))) (.bvar 2))
            (.app ltSucc (.bvar 2)))))
        (.lam (.app (.app R (.const falseN [])) (.app (.app ltP zeroE) (.bvar 0))) zeroE))
      natE)
    (hStep : TDE0 E eqs
      [.cdecl (.app (.app ltP (.bvar 0)) (succE (.bvar 1))),
       .cdecl natE, .cdecl natE,
       .cdecl (.app (.app R (.const trueN [])) (.app (.app ltP zeroE) (.bvar 0))),
       .cdecl natE]
      (.app (.app (.app (.app (.app go (.bvar 4)) (.bvar 3)) (succE (.bvar 2))) (.bvar 1)) (.bvar 0))
      (.app (.app (.app (.app (.app br (.app (.app leP (.bvar 4)) (.bvar 1)))
        (app2 bleN (.bvar 4) (.bvar 1)))
        (.app (.app decLeR (.bvar 4)) (.bvar 1)))
        (.lam (.app (.app R (.const trueN [])) (.app (.app leP (.bvar 4)) (.bvar 1)))
          (app2 addN
            (.app (.app (.app (.app (.app go (.bvar 5)) (.bvar 4)) (.bvar 3))
              (app2 subN (.bvar 2) (.bvar 5)))
              (.app (.app (.app (.app (.app (.app fuelStep (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)))
            (succE zeroE))))
        (.lam (.app (.app R (.const falseN [])) (.app (.app leP (.bvar 4)) (.bvar 1))) zeroE))
      natE) :
    IsNatDivFamily E eqs divN := by
  have S : Spec.NatLitArith.Setting true .strictNeverZero E eqs 0 .safe := ⟨rfl, hnat, henv, hz, hs⟩
  have hRcl : R.ClosedN 0 := hbr.1
  have hbrcl : br.ClosedN 0 := hbr.2.1
  have hltPcl : ltP.ClosedN 0 := (hltP.closedN henv trivial).1
  have hlePcl : leP.ClosedN 0 := (hleP.closedN henv trivial).1
  have hdecLtcl : decLtR.ClosedN 0 := (hdecLtR.closedN henv trivial).1
  have hdecLecl : decLeR.ClosedN 0 := (hdecLeR.closedN henv trivial).1
  have hltScl : ltSucc.ClosedN 0 := (hltSucc.closedN henv trivial).1
  have hfscl : fuelStep.ClosedN 0 := (hfuelStep.closedN henv trivial).1
  have hgocl : go.ClosedN 0 := (hgo.closedN henv trivial).1
  have h0eq : TDE0 E eqs [] zeroE (litE 0) natE := .symm (S.lit [] 0)
  have h1eq : TDE0 E eqs [] (succE zeroE) (litE 1) natE :=
    .trans (Spec.NatLitArith.app1 hs h0eq) (.symm (S.lit [] 1))
  have h1T : TDE0 E eqs [] (succE zeroE) (succE zeroE) natE := Spec.NatLitArith.app1 hs hz
  have hGoEval : ∀ (y : Nat) (hyPos : 0 < y) (hy : Spec.Expr),
      TDE0 E eqs [] hy hy (.app (.app R (.const trueN [])) (.app (.app ltP zeroE) (litE y))) →
      ∀ (fuel x : Nat), x < fuel →
      ∀ (hf : Spec.Expr), TDE0 E eqs [] hf hf (.app (.app ltP (litE x)) (litE fuel)) →
      TDE0 E eqs []
        (.app (.app (.app (.app (.app go (litE y)) hy) (litE fuel)) (litE x)) hf)
        (litE (x / y)) natE := by
    intro y hyPos hy hhy fuel
    have hyCl : hy.ClosedN 0 := (hhy.closedN henv trivial).1
    induction fuel with
    | zero => intro x hx; omega
    | succ f ih =>
        intro x hxf hf hhf
        have hfCl : hf.ClosedN 0 := (hhf.closedN henv trivial).1
        have hsuccF : TDE0 E eqs [] (litE (f + 1)) (succE (litE f)) natE := S.lit [] (f + 1)
        have hgoY : TDE0 E eqs [] (.app (.app go (litE y)) hy) (.app (.app go (litE y)) hy)
            (.forallE natE (.forallE natE (.forallE (.app (.app ltP (.bvar 0)) (.bvar 1)) natE))) := by
          have h1 := app_dep hgo (S.litT [] y) (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, inst_natE, inst_zeroE, closed_inst hRcl, closed_inst hltPcl]; rfl)
          exact app_dep h1 hhy (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_natE, closed_inst hltPcl])
        have hltEq : TDE0 E eqs [] (.app (.app ltP (litE x)) (litE (f + 1)))
            (.app (.app ltP (litE x)) (succE (litE f))) (.sort .zero) :=
          app_closed (by trivial) (app_closed (by trivial) hltP (S.litT [] x)) hsuccF
        have hhfSucc : TDE0 E eqs [] hf hf (.app (.app ltP (litE x)) (succE (litE f))) :=
          .defeqDF hltEq hhf
        have hGoConv : TDE0 E eqs []
            (.app (.app (.app (.app (.app go (litE y)) hy) (litE (f + 1))) (litE x)) hf)
            (.app (.app (.app (.app (.app go (litE y)) hy) (succE (litE f))) (litE x)) hf) natE := by
          have ha1 := app_dep hgoY hsuccF (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, inst_natE, closed_inst hltPcl]; rfl)
          have ha2 := app_dep ha1 (S.litT [] x) (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, inst_natE, closed_inst hltPcl]; rfl)
          exact app_dep ha2 hhf rfl
        have hInst : TDE0 E eqs []
            (.app (.app (.app (.app (.app go (litE y)) hy) (succE (litE f))) (litE x)) hf)
            (.app (.app (.app (.app (.app br (.app (.app leP (litE y)) (litE x)))
              (app2 bleN (litE y) (litE x)))
              (.app (.app decLeR (litE y)) (litE x)))
              (.lam (.app (.app R (.const trueN [])) (.app (.app leP (litE y)) (litE x)))
                (app2 addN
                  (.app (.app (.app (.app (.app go (litE y)) hy) (litE f))
                    (app2 subN (litE x) (litE y)))
                    (.app (.app (.app (.app (.app (.app fuelStep (litE y)) hy) (litE f)) (litE x)) hf) (.bvar 0)))
                  (succE zeroE))))
              (.lam (.app (.app R (.const falseN [])) (.app (.app leP (litE y)) (litE x))) zeroE))
            natE := by
          have h := instDep5 henv hStep (S.litT [] y)
            (by simpa [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, inst_natE, inst_zeroE, inst_succC, liftN_zero_eq, liftN_natE, liftN_zeroE, liftN_succC, closed_inst hRcl, closed_inst hltPcl] using hhy)
            (S.litT [] f) (S.litT [] x)
            (by simpa [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, inst_natE, inst_zeroE, inst_succC, liftN_zero_eq, liftN_natE, liftN_zeroE, liftN_succC, succE, closed_inst hltPcl] using hhfSucc)
          simpa [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, inst_natE, inst_zeroE, inst_succC, liftN_zero_eq, liftN_natE, liftN_zeroE, liftN_succC, app2, succE, zeroE, closed_inst hgocl, closed_inst hbrcl,
            closed_inst hlePcl, closed_inst hdecLecl, closed_inst hRcl, closed_inst hfscl,
            closed_inst hyCl, closed_inst hfCl, closed_liftN hyCl, closed_liftN hfCl] using h
        have hP : TDE0 E eqs [] (.app (.app leP (litE y)) (litE x)) (.app (.app leP (litE y)) (litE x)) (.sort .zero) :=
          app_closed (by trivial) (app_closed (by trivial) hleP (S.litT [] y)) (S.litT [] x)
        have hrDec : TDE0 E eqs [] (.app (.app decLeR (litE y)) (litE x)) (.app (.app decLeR (litE y)) (litE x))
            (.app (.app R (app2 bleN (litE y) (litE x))) (.app (.app leP (litE y)) (litE x))) := by
          have d1 := app_dep hdecLeR (S.litT [] y) (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, inst_natE, app2, closed_inst hRcl, closed_inst hlePcl]; rfl)
          exact app_dep d1 (S.litT [] x) (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, app2, closed_inst hRcl, closed_inst hlePcl])
        have hsubT : TDE0 E eqs [] (app2 subN (litE x) (litE y)) (app2 subN (litE x) (litE y)) natE :=
          Spec.NatLitArith.app2_congr hsub.1 (S.litT [] x) (S.litT [] y)
        have hfs5 : TDE0 E eqs []
            (.app (.app (.app (.app (.app fuelStep (litE y)) hy) (litE f)) (litE x)) hf)
            (.app (.app (.app (.app (.app fuelStep (litE y)) hy) (litE f)) (litE x)) hf)
            (.forallE (.app (.app R (.const trueN [])) (.app (.app leP (litE y)) (litE x)))
              (.app (.app ltP (app2 subN (litE x) (litE y))) (litE f))) := by
          have f1 := app_dep hfuelStep (S.litT [] y) (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, inst_natE, inst_zeroE, app2, closed_inst hRcl, closed_inst hltPcl, closed_inst hlePcl]; rfl)
          have f2 := app_dep f1 hhy (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, inst_natE, closed_inst hRcl, closed_inst hltPcl, closed_inst hlePcl]; rfl)
          have f3 := app_dep f2 (S.litT [] f) (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, inst_natE, closed_inst hRcl, closed_inst hltPcl, closed_inst hlePcl]; rfl)
          have f4 := app_dep f3 (S.litT [] x) (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, closed_inst hRcl, closed_inst hltPcl, closed_inst hlePcl]; rfl)
          exact app_dep f4 hhfSucc (by simp [Spec.Expr.inst, inst_litE, app2, closed_inst hRcl, closed_inst hltPcl, closed_inst hlePcl])
        have hgoSub : TDE0 E eqs []
            (.app (.app (.app (.app go (litE y)) hy) (litE f)) (app2 subN (litE x) (litE y)))
            (.app (.app (.app (.app go (litE y)) hy) (litE f)) (app2 subN (litE x) (litE y)))
            (.forallE (.app (.app ltP (app2 subN (litE x) (litE y))) (litE f)) natE) := by
          have g1 := app_dep hgoY (S.litT [] f) (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, inst_natE, closed_inst hltPcl]; rfl)
          exact app_dep g1 hsubT (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, inst_natE, liftN_zero_eq, closed_inst hltPcl])
        have hDomT : TDE0 E eqs [] (.app (.app R (.const trueN [])) (.app (.app leP (litE y)) (litE x)))
            (.app (.app R (.const trueN [])) (.app (.app leP (litE y)) (litE x))) (.sort .zero) :=
          app_closed (by trivial) (app_closed (by trivial) hbr.2.2.2.2.1 hbr.2.2.1) hP
        have hDomF : TDE0 E eqs [] (.app (.app R (.const falseN [])) (.app (.app leP (litE y)) (litE x)))
            (.app (.app R (.const falseN [])) (.app (.app leP (litE y)) (litE x))) (.sort .zero) :=
          app_closed (by trivial) (app_closed (by trivial) hbr.2.2.2.2.1 hbr.2.2.2.1) hP
        have htBody : TDE0 E eqs [.cdecl (.app (.app R (.const trueN [])) (.app (.app leP (litE y)) (litE x)))]
            (app2 addN
              (.app (.app (.app (.app (.app go (litE y)) hy) (litE f)) (app2 subN (litE x) (litE y)))
                (.app (.app (.app (.app (.app (.app fuelStep (litE y)) hy) (litE f)) (litE x)) hf) (.bvar 0)))
              (succE zeroE))
            (app2 addN
              (.app (.app (.app (.app (.app go (litE y)) hy) (litE f)) (app2 subN (litE x) (litE y)))
                (.app (.app (.app (.app (.app (.app fuelStep (litE y)) hy) (litE f)) (litE x)) hf) (.bvar 0)))
              (succE zeroE)) natE := by
          have hfsApp : TDE0 E eqs [.cdecl (.app (.app R (.const trueN [])) (.app (.app leP (litE y)) (litE x)))]
              (.app (.app (.app (.app (.app (.app fuelStep (litE y)) hy) (litE f)) (litE x)) hf) (.bvar 0))
              (.app (.app (.app (.app (.app (.app fuelStep (litE y)) hy) (litE f)) (litE x)) hf) (.bvar 0))
              (.app (.app ltP (app2 subN (litE x) (litE y))) (litE f)) :=
            app_closed (by exact ⟨⟨hltPcl, ⟨⟨trivial, trivial⟩, trivial⟩⟩, trivial⟩)
              (hfs5.weak0 henv _) (bvar0_closed_ty (hDomT.closedN henv trivial).1)
          have hgoApp := app_closed (by trivial) (hgoSub.weak0 henv _) hfsApp
          exact app_closed (by trivial) (app_closed (by trivial) (hadd.1.weak0 henv _) hgoApp) (h1T.weak0 henv _)
        have htLam : TDE0 E eqs [] _ _ (.forallE (.app (.app R (.const trueN [])) (.app (.app leP (litE y)) (litE x))) natE) :=
          .lamDF hDomT htBody
        have heBody : TDE0 E eqs [.cdecl (.app (.app R (.const falseN [])) (.app (.app leP (litE y)) (litE x)))]
            zeroE zeroE natE := hz.weak0 henv _
        have heLam : TDE0 E eqs [] _ _ (.forallE (.app (.app R (.const falseN [])) (.app (.app leP (litE y)) (litE x))) natE) :=
          .lamDF hDomF heBody
        by_cases hle : y ≤ x
        · have hbleT : TDE0 E eqs [] (app2 bleN (litE y) (litE x)) (.const trueN []) (.const boolN []) := by
            have h := hble.2 0 [] y x
            have hbe : Nat.ble y x = true := Nat.ble_eq.mpr hle
            simpa only [hbe, Bool.false_eq_true, ↓reduceIte] using h
          obtain ⟨hrTrue, hBrEq⟩ := hbr.eval_true henv hP hbleT hrDec htLam heLam
          have hBeta : TDE0 E eqs []
              (.app (.lam (.app (.app R (.const trueN [])) (.app (.app leP (litE y)) (litE x)))
                (app2 addN
                  (.app (.app (.app (.app (.app go (litE y)) hy) (litE f)) (app2 subN (litE x) (litE y)))
                    (.app (.app (.app (.app (.app (.app fuelStep (litE y)) hy) (litE f)) (litE x)) hf) (.bvar 0)))
                  (succE zeroE)))
                (.app (.app decLeR (litE y)) (litE x)))
              (app2 addN
                (.app (.app (.app (.app (.app go (litE y)) hy) (litE f)) (app2 subN (litE x) (litE y)))
                  (.app (.app (.app (.app (.app (.app fuelStep (litE y)) hy) (litE f)) (litE x)) hf)
                    (.app (.app decLeR (litE y)) (litE x))))
                (succE zeroE)) natE := by
            have hb := Spec.TypedDefEq.beta htBody hrTrue
            simpa [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, inst_natE, inst_zeroE, inst_succC, liftN_zero_eq, liftN_natE, liftN_zeroE, liftN_succC, app2, succE, zeroE, closed_inst hgocl, closed_inst hfscl,
              closed_inst hyCl, closed_inst hfCl] using hb
          have hsubEq : TDE0 E eqs [] (app2 subN (litE x) (litE y)) (litE (x - y)) natE := hsub.2 0 [] x y
          have hfsRes : TDE0 E eqs []
              (.app (.app (.app (.app (.app (.app fuelStep (litE y)) hy) (litE f)) (litE x)) hf)
                (.app (.app decLeR (litE y)) (litE x)))
              (.app (.app (.app (.app (.app (.app fuelStep (litE y)) hy) (litE f)) (litE x)) hf)
                (.app (.app decLeR (litE y)) (litE x)))
              (.app (.app ltP (app2 subN (litE x) (litE y))) (litE f)) :=
            app_closed (by exact ⟨⟨hltPcl, ⟨⟨trivial, trivial⟩, trivial⟩⟩, trivial⟩) hfs5 hrTrue
          have hltSubEq : TDE0 E eqs []
              (.app (.app ltP (app2 subN (litE x) (litE y))) (litE f))
              (.app (.app ltP (litE (x - y))) (litE f)) (.sort .zero) :=
            app_closed (by trivial) (app_closed (by trivial) hltP hsubEq) (S.litT [] f)
          have hfsRes' : TDE0 E eqs [] _ _ (.app (.app ltP (litE (x - y))) (litE f)) :=
            .defeqDF hltSubEq hfsRes
          have hGoSubConv : TDE0 E eqs []
              (.app (.app (.app (.app (.app go (litE y)) hy) (litE f)) (app2 subN (litE x) (litE y)))
                (.app (.app (.app (.app (.app (.app fuelStep (litE y)) hy) (litE f)) (litE x)) hf)
                  (.app (.app decLeR (litE y)) (litE x))))
              (.app (.app (.app (.app (.app go (litE y)) hy) (litE f)) (litE (x - y)))
                (.app (.app (.app (.app (.app (.app fuelStep (litE y)) hy) (litE f)) (litE x)) hf)
                  (.app (.app decLeR (litE y)) (litE x)))) natE := by
            have g1 := app_dep hgoY (S.litT [] f) (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, inst_natE, closed_inst hltPcl]; rfl)
            have g2 := app_dep g1 hsubEq (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, inst_natE, liftN_zero_eq, closed_inst hltPcl]; rfl)
            exact app_dep g2 hfsRes rfl
          have hIH := ih (x - y) (by omega) _ hfsRes'
          have hAddEq : TDE0 E eqs []
              (app2 addN
                (.app (.app (.app (.app (.app go (litE y)) hy) (litE f)) (app2 subN (litE x) (litE y))) _)
                (succE zeroE))
              (litE ((x - y) / y + 1)) natE :=
            .trans (Spec.NatLitArith.app2_congr hadd.1 (.trans hGoSubConv hIH) h1eq) (hadd.2 0 [] ((x - y) / y) 1)
          have hDivStep : (x - y) / y + 1 = x / y := (Nat.div_eq_sub_div hyPos hle).symm
          rw [hDivStep] at hAddEq
          exact .trans hGoConv (.trans hInst (.trans hBrEq (.trans hBeta hAddEq)))
        · have hbleF : TDE0 E eqs [] (app2 bleN (litE y) (litE x)) (.const falseN []) (.const boolN []) := by
            have h := hble.2 0 [] y x
            have hbe : Nat.ble y x = false := by
              cases hb' : Nat.ble y x with
              | false => rfl
              | true => exact absurd (Nat.ble_eq.mp hb') hle
            simpa only [hbe, Bool.false_eq_true, ↓reduceIte] using h
          obtain ⟨hrFalse, hBrEq⟩ := hbr.eval_false henv hP hbleF hrDec htLam heLam
          have hBeta : TDE0 E eqs []
              (.app (.lam (.app (.app R (.const falseN [])) (.app (.app leP (litE y)) (litE x))) zeroE)
                (.app (.app decLeR (litE y)) (litE x)))
              zeroE natE := Spec.TypedDefEq.beta heBody hrFalse
          have hDiv0 : x / y = 0 := Nat.div_eq_of_lt (by omega)
          rw [hDiv0]
          exact .trans hGoConv (.trans hInst (.trans hBrEq (.trans hBeta h0eq)))
  refine ⟨hdiv, fun U Γ x y => lift_closed_nat_eq henv rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ?_ U Γ⟩
  have hInstTop : TDE0 E eqs []
      (app2 divN (litE x) (litE y))
      (.app (.app (.app (.app (.app br (.app (.app ltP zeroE) (litE y)))
        (app2 bleN (succE zeroE) (litE y)))
        (.app decLtR (litE y)))
        (.lam (.app (.app R (.const trueN [])) (.app (.app ltP zeroE) (litE y)))
          (.app (.app (.app (.app (.app go (litE y)) (.bvar 0)) (succE (litE x))) (litE x))
            (.app ltSucc (litE x)))))
        (.lam (.app (.app R (.const falseN [])) (.app (.app ltP zeroE) (litE y))) zeroE))
      natE := by
    have h := instDep2 henv hTop (S.litT [] x) (S.litT [] y)
    simpa [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, inst_natE, inst_zeroE, inst_succC, liftN_zero_eq, liftN_natE, liftN_zeroE, liftN_succC, app2, succE, zeroE, closed_inst hbrcl, closed_inst hltPcl,
      closed_inst hdecLtcl, closed_inst hRcl, closed_inst hgocl, closed_inst hltScl] using h
  have hP0 : TDE0 E eqs [] (.app (.app ltP zeroE) (litE y)) (.app (.app ltP zeroE) (litE y)) (.sort .zero) :=
    app_closed (by trivial) (app_closed (by trivial) hltP hz) (S.litT [] y)
  have hrDec0 : TDE0 E eqs [] (.app decLtR (litE y)) (.app decLtR (litE y))
      (.app (.app R (app2 bleN (succE zeroE) (litE y))) (.app (.app ltP zeroE) (litE y))) :=
    app_dep hdecLtR (S.litT [] y) (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, inst_succC, app2, succE, zeroE, closed_inst hRcl, closed_inst hltPcl])
  have hDomT0 : TDE0 E eqs [] (.app (.app R (.const trueN [])) (.app (.app ltP zeroE) (litE y)))
      (.app (.app R (.const trueN [])) (.app (.app ltP zeroE) (litE y))) (.sort .zero) :=
    app_closed (by trivial) (app_closed (by trivial) hbr.2.2.2.2.1 hbr.2.2.1) hP0
  have hDomF0 : TDE0 E eqs [] (.app (.app R (.const falseN [])) (.app (.app ltP zeroE) (litE y)))
      (.app (.app R (.const falseN [])) (.app (.app ltP zeroE) (litE y))) (.sort .zero) :=
    app_closed (by trivial) (app_closed (by trivial) hbr.2.2.2.2.1 hbr.2.2.2.1) hP0
  have hltSuccX : TDE0 E eqs [] (.app ltSucc (litE x)) (.app ltSucc (litE x))
      (.app (.app ltP (litE x)) (succE (litE x))) :=
    app_dep hltSucc (S.litT [] x) (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, inst_succC, succE, closed_inst hltPcl])
  have hsuccXT : TDE0 E eqs [] (succE (litE x)) (succE (litE x)) natE := Spec.NatLitArith.app1 hs (S.litT [] x)
  have htBody0 : TDE0 E eqs [.cdecl (.app (.app R (.const trueN [])) (.app (.app ltP zeroE) (litE y)))]
      (.app (.app (.app (.app (.app go (litE y)) (.bvar 0)) (succE (litE x))) (litE x)) (.app ltSucc (litE x)))
      (.app (.app (.app (.app (.app go (litE y)) (.bvar 0)) (succE (litE x))) (litE x)) (.app ltSucc (litE x))) natE := by
    let Γ1 := [Spec.LocalDecl.cdecl (.app (.app R (.const trueN [])) (.app (.app ltP zeroE) (litE y)))]
    have g1 := app_dep (hgo.weak0 henv Γ1) (S.litT Γ1 y) (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, inst_natE, inst_zeroE, closed_inst hRcl, closed_inst hltPcl]; rfl)
    have g2 := app_dep g1 (bvar0_closed_ty (hDomT0.closedN henv trivial).1) (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_natE, closed_inst hltPcl]; rfl)
    have g3 := app_dep g2 (hsuccXT.weak0 henv Γ1) (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_natE, closed_inst hltPcl]; rfl)
    have g4 := app_dep g3 (S.litT Γ1 x) (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, inst_natE, closed_inst hltPcl]; rfl)
    exact app_dep g4 (hltSuccX.weak0 henv Γ1) rfl
  have htLam0 : TDE0 E eqs [] _ _ (.forallE (.app (.app R (.const trueN [])) (.app (.app ltP zeroE) (litE y))) natE) :=
    .lamDF hDomT0 htBody0
  have heBody0 : TDE0 E eqs [.cdecl (.app (.app R (.const falseN [])) (.app (.app ltP zeroE) (litE y)))]
      zeroE zeroE natE := hz.weak0 henv _
  have heLam0 : TDE0 E eqs [] _ _ (.forallE (.app (.app R (.const falseN [])) (.app (.app ltP zeroE) (litE y))) natE) :=
    .lamDF hDomF0 heBody0
  have hble1y : TDE0 E eqs [] (app2 bleN (succE zeroE) (litE y))
      (.const (if Nat.ble 1 y then trueN else falseN) []) (.const boolN []) :=
    .trans (Spec.NatLitArith.app2_congr hble.1 h1eq (S.litT [] y)) (hble.2 0 [] 1 y)
  cases y with
  | zero =>
      simp only [Nat.ble, Bool.false_eq_true, ↓reduceIte] at hble1y
      obtain ⟨hrFalse0, hBrEq0⟩ := hbr.eval_false henv hP0 hble1y hrDec0 htLam0 heLam0
      have hBeta0 : TDE0 E eqs [] _ zeroE natE := Spec.TypedDefEq.beta heBody0 hrFalse0
      rw [Nat.div_zero]
      exact .trans hInstTop (.trans hBrEq0 (.trans hBeta0 h0eq))
  | succ y' =>
      have hbe1 : Nat.ble 1 (y' + 1) = true := Nat.ble_eq.mpr (by omega)
      simp only [hbe1, ↓reduceIte] at hble1y
      obtain ⟨hrTrue0, hBrEq0⟩ := hbr.eval_true henv hP0 hble1y hrDec0 htLam0 heLam0
      have hBeta0 := Spec.TypedDefEq.beta htBody0 hrTrue0
      simp only [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, inst_natE, inst_succC, liftN_zero_eq, succE, closed_inst hgocl, closed_inst hltScl] at hBeta0
      have hsuccXEq : TDE0 E eqs [] (succE (litE x)) (litE (x + 1)) natE := .symm (S.lit [] (x + 1))
      have hltSuccEq : TDE0 E eqs [] (.app (.app ltP (litE x)) (succE (litE x)))
          (.app (.app ltP (litE x)) (litE (x + 1))) (.sort .zero) :=
        app_closed (by trivial) (app_closed (by trivial) hltP (S.litT [] x)) hsuccXEq
      have hltSuccX' : TDE0 E eqs [] (.app ltSucc (litE x)) (.app ltSucc (litE x))
          (.app (.app ltP (litE x)) (litE (x + 1))) :=
        .defeqDF hltSuccEq hltSuccX
      have hGoFuelConv : TDE0 E eqs []
          (.app (.app (.app (.app (.app go (litE (y' + 1))) (.app decLtR (litE (y' + 1))))
            (succE (litE x))) (litE x)) (.app ltSucc (litE x)))
          (.app (.app (.app (.app (.app go (litE (y' + 1))) (.app decLtR (litE (y' + 1))))
            (litE (x + 1))) (litE x)) (.app ltSucc (litE x))) natE := by
        have g1 := app_dep hgo (S.litT [] (y' + 1)) (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, inst_natE, inst_zeroE, closed_inst hRcl, closed_inst hltPcl]; rfl)
        have g2 := app_dep g1 hrTrue0 (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_natE, closed_inst hltPcl]; rfl)
        have g3 := app_dep g2 hsuccXEq (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_natE, closed_inst hltPcl]; rfl)
        have g4 := app_dep g3 (S.litT [] x) (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, inst_natE, closed_inst hltPcl]; rfl)
        exact app_dep g4 hltSuccX rfl
      exact .trans hInstTop (.trans hBrEq0 (.trans hBeta0 (.trans hGoFuelConv
        (hGoEval (y' + 1) (by omega) _ hrTrue0 (x + 1) x (by omega) _ hltSuccX'))))

/-- **Soundness of `mkNatModCore`**: proves `IsNatModFamily E eqs modN` purely from the open fuel
equations by strong induction on fuel — never by name, zero `proofIrrel`. -/
theorem mkNatModCore_family {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {subN bleN boolN trueN falseN modN : Lean.Name}
    {R br ltP leP decLtR decLeR ltSucc fuelStep go : Spec.Expr}
    (hnat : E.lookup Spec.natName = some Spec.natInductInfo)
    (henv : Spec.EnvClosed E eqs)
    (hz : TDE0 E eqs [] zeroE zeroE natE)
    (hs : TDE0 E eqs [] succC succC (.forallE natE natE))
    (hsub : IsNatSubFamily E eqs subN)
    (hble : IsNatBleFamily E eqs bleN boolN trueN falseN)
    (hbr : IsBoolBranchFamily E eqs Spec.natName boolN trueN falseN R br)
    (hltP : TDE0 E eqs [] ltP ltP (.forallE natE (.forallE natE (.sort .zero))))
    (hleP : TDE0 E eqs [] leP leP (.forallE natE (.forallE natE (.sort .zero))))
    (hdecLtR : TDE0 E eqs [] decLtR decLtR
      (.forallE natE (.app (.app R (app2 bleN (succE zeroE) (.bvar 0))) (.app (.app ltP zeroE) (.bvar 0)))))
    (hdecLeR : TDE0 E eqs [] decLeR decLeR
      (.forallE natE (.forallE natE (.app (.app R (app2 bleN (.bvar 1) (.bvar 0))) (.app (.app leP (.bvar 1)) (.bvar 0))))))
    (hltSucc : TDE0 E eqs [] ltSucc ltSucc (.forallE natE (.app (.app ltP (.bvar 0)) (succE (.bvar 0)))))
    (hfuelStep : TDE0 E eqs [] fuelStep fuelStep
      (.forallE natE
        (.forallE (.app (.app R (.const trueN [])) (.app (.app ltP zeroE) (.bvar 0)))
          (.forallE natE
            (.forallE natE
              (.forallE (.app (.app ltP (.bvar 0)) (succE (.bvar 1)))
                (.forallE (.app (.app R (.const trueN [])) (.app (.app leP (.bvar 4)) (.bvar 1)))
                  (.app (.app ltP (app2 subN (.bvar 2) (.bvar 5))) (.bvar 3)))))))))
    (hgo : TDE0 E eqs [] go go
      (.forallE natE
        (.forallE (.app (.app R (.const trueN [])) (.app (.app ltP zeroE) (.bvar 0)))
          (.forallE natE
            (.forallE natE
              (.forallE (.app (.app ltP (.bvar 0)) (.bvar 1)) natE))))))
    (hmod : TDE0 E eqs [] (.const modN []) (.const modN []) (binTy natE))
    (hTop : TDE0 E eqs [.cdecl natE, .cdecl natE]
      (app2 modN (.bvar 1) (.bvar 0))
      (.app (.app (.app (.app (.app br (.app (.app ltP zeroE) (.bvar 0)))
        (app2 bleN (succE zeroE) (.bvar 0)))
        (.app decLtR (.bvar 0)))
        (.lam (.app (.app R (.const trueN [])) (.app (.app ltP zeroE) (.bvar 0)))
          (.app (.app (.app (.app (.app go (.bvar 1)) (.bvar 0)) (succE (.bvar 2))) (.bvar 2))
            (.app ltSucc (.bvar 2)))))
        (.lam (.app (.app R (.const falseN [])) (.app (.app ltP zeroE) (.bvar 0))) (.bvar 2)))
      natE)
    (hStep : TDE0 E eqs
      [.cdecl (.app (.app ltP (.bvar 0)) (succE (.bvar 1))),
       .cdecl natE, .cdecl natE,
       .cdecl (.app (.app R (.const trueN [])) (.app (.app ltP zeroE) (.bvar 0))),
       .cdecl natE]
      (.app (.app (.app (.app (.app go (.bvar 4)) (.bvar 3)) (succE (.bvar 2))) (.bvar 1)) (.bvar 0))
      (.app (.app (.app (.app (.app br (.app (.app leP (.bvar 4)) (.bvar 1)))
        (app2 bleN (.bvar 4) (.bvar 1)))
        (.app (.app decLeR (.bvar 4)) (.bvar 1)))
        (.lam (.app (.app R (.const trueN [])) (.app (.app leP (.bvar 4)) (.bvar 1)))
          (.app (.app (.app (.app (.app go (.bvar 5)) (.bvar 4)) (.bvar 3))
            (app2 subN (.bvar 2) (.bvar 5)))
            (.app (.app (.app (.app (.app (.app fuelStep (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)))))
        (.lam (.app (.app R (.const falseN [])) (.app (.app leP (.bvar 4)) (.bvar 1))) (.bvar 2)))
      natE) :
    IsNatModFamily E eqs modN := by
  have S : Spec.NatLitArith.Setting true .strictNeverZero E eqs 0 .safe := ⟨rfl, hnat, henv, hz, hs⟩
  have hRcl : R.ClosedN 0 := hbr.1
  have hbrcl : br.ClosedN 0 := hbr.2.1
  have hltPcl : ltP.ClosedN 0 := (hltP.closedN henv trivial).1
  have hlePcl : leP.ClosedN 0 := (hleP.closedN henv trivial).1
  have hdecLtcl : decLtR.ClosedN 0 := (hdecLtR.closedN henv trivial).1
  have hdecLecl : decLeR.ClosedN 0 := (hdecLeR.closedN henv trivial).1
  have hltScl : ltSucc.ClosedN 0 := (hltSucc.closedN henv trivial).1
  have hfscl : fuelStep.ClosedN 0 := (hfuelStep.closedN henv trivial).1
  have hgocl : go.ClosedN 0 := (hgo.closedN henv trivial).1
  have h0eq : TDE0 E eqs [] zeroE (litE 0) natE := .symm (S.lit [] 0)
  have h1eq : TDE0 E eqs [] (succE zeroE) (litE 1) natE :=
    .trans (Spec.NatLitArith.app1 hs h0eq) (.symm (S.lit [] 1))
  have hGoEval : ∀ (y : Nat) (hyPos : 0 < y) (hy : Spec.Expr),
      TDE0 E eqs [] hy hy (.app (.app R (.const trueN [])) (.app (.app ltP zeroE) (litE y))) →
      ∀ (fuel x : Nat), x < fuel →
      ∀ (hf : Spec.Expr), TDE0 E eqs [] hf hf (.app (.app ltP (litE x)) (litE fuel)) →
      TDE0 E eqs []
        (.app (.app (.app (.app (.app go (litE y)) hy) (litE fuel)) (litE x)) hf)
        (litE (x % y)) natE := by
    intro y hyPos hy hhy fuel
    have hyCl : hy.ClosedN 0 := (hhy.closedN henv trivial).1
    induction fuel with
    | zero => intro x hx; omega
    | succ f ih =>
        intro x hxf hf hhf
        have hfCl : hf.ClosedN 0 := (hhf.closedN henv trivial).1
        have hsuccF : TDE0 E eqs [] (litE (f + 1)) (succE (litE f)) natE := S.lit [] (f + 1)
        have hgoY : TDE0 E eqs [] (.app (.app go (litE y)) hy) (.app (.app go (litE y)) hy)
            (.forallE natE (.forallE natE (.forallE (.app (.app ltP (.bvar 0)) (.bvar 1)) natE))) := by
          have h1 := app_dep hgo (S.litT [] y) (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, inst_natE, inst_zeroE, closed_inst hRcl, closed_inst hltPcl]; rfl)
          exact app_dep h1 hhy (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_natE, closed_inst hltPcl])
        have hltEq : TDE0 E eqs [] (.app (.app ltP (litE x)) (litE (f + 1)))
            (.app (.app ltP (litE x)) (succE (litE f))) (.sort .zero) :=
          app_closed (by trivial) (app_closed (by trivial) hltP (S.litT [] x)) hsuccF
        have hhfSucc : TDE0 E eqs [] hf hf (.app (.app ltP (litE x)) (succE (litE f))) :=
          .defeqDF hltEq hhf
        have hGoConv : TDE0 E eqs []
            (.app (.app (.app (.app (.app go (litE y)) hy) (litE (f + 1))) (litE x)) hf)
            (.app (.app (.app (.app (.app go (litE y)) hy) (succE (litE f))) (litE x)) hf) natE := by
          have ha1 := app_dep hgoY hsuccF (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, inst_natE, closed_inst hltPcl]; rfl)
          have ha2 := app_dep ha1 (S.litT [] x) (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, inst_natE, closed_inst hltPcl]; rfl)
          exact app_dep ha2 hhf rfl
        have hInst : TDE0 E eqs []
            (.app (.app (.app (.app (.app go (litE y)) hy) (succE (litE f))) (litE x)) hf)
            (.app (.app (.app (.app (.app br (.app (.app leP (litE y)) (litE x)))
              (app2 bleN (litE y) (litE x)))
              (.app (.app decLeR (litE y)) (litE x)))
              (.lam (.app (.app R (.const trueN [])) (.app (.app leP (litE y)) (litE x)))
                (.app (.app (.app (.app (.app go (litE y)) hy) (litE f))
                  (app2 subN (litE x) (litE y)))
                  (.app (.app (.app (.app (.app (.app fuelStep (litE y)) hy) (litE f)) (litE x)) hf) (.bvar 0)))))
              (.lam (.app (.app R (.const falseN [])) (.app (.app leP (litE y)) (litE x))) (litE x)))
            natE := by
          have h := instDep5 henv hStep (S.litT [] y)
            (by simpa [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, inst_natE, inst_zeroE, inst_succC, liftN_zero_eq, liftN_natE, liftN_zeroE, liftN_succC, closed_inst hRcl, closed_inst hltPcl] using hhy)
            (S.litT [] f) (S.litT [] x)
            (by simpa [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, inst_natE, inst_zeroE, inst_succC, liftN_zero_eq, liftN_natE, liftN_zeroE, liftN_succC, succE, closed_inst hltPcl] using hhfSucc)
          simpa [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, inst_natE, inst_zeroE, inst_succC, liftN_zero_eq, liftN_natE, liftN_zeroE, liftN_succC, app2, succE, zeroE, closed_inst hgocl, closed_inst hbrcl,
            closed_inst hlePcl, closed_inst hdecLecl, closed_inst hRcl, closed_inst hfscl,
            closed_inst hyCl, closed_inst hfCl, closed_liftN hyCl, closed_liftN hfCl] using h
        have hP : TDE0 E eqs [] (.app (.app leP (litE y)) (litE x)) (.app (.app leP (litE y)) (litE x)) (.sort .zero) :=
          app_closed (by trivial) (app_closed (by trivial) hleP (S.litT [] y)) (S.litT [] x)
        have hrDec : TDE0 E eqs [] (.app (.app decLeR (litE y)) (litE x)) (.app (.app decLeR (litE y)) (litE x))
            (.app (.app R (app2 bleN (litE y) (litE x))) (.app (.app leP (litE y)) (litE x))) := by
          have d1 := app_dep hdecLeR (S.litT [] y) (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, inst_natE, app2, closed_inst hRcl, closed_inst hlePcl]; rfl)
          exact app_dep d1 (S.litT [] x) (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, app2, closed_inst hRcl, closed_inst hlePcl])
        have hsubT : TDE0 E eqs [] (app2 subN (litE x) (litE y)) (app2 subN (litE x) (litE y)) natE :=
          Spec.NatLitArith.app2_congr hsub.1 (S.litT [] x) (S.litT [] y)
        have hfs5 : TDE0 E eqs []
            (.app (.app (.app (.app (.app fuelStep (litE y)) hy) (litE f)) (litE x)) hf)
            (.app (.app (.app (.app (.app fuelStep (litE y)) hy) (litE f)) (litE x)) hf)
            (.forallE (.app (.app R (.const trueN [])) (.app (.app leP (litE y)) (litE x)))
              (.app (.app ltP (app2 subN (litE x) (litE y))) (litE f))) := by
          have f1 := app_dep hfuelStep (S.litT [] y) (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, inst_natE, inst_zeroE, app2, closed_inst hRcl, closed_inst hltPcl, closed_inst hlePcl]; rfl)
          have f2 := app_dep f1 hhy (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, inst_natE, closed_inst hRcl, closed_inst hltPcl, closed_inst hlePcl]; rfl)
          have f3 := app_dep f2 (S.litT [] f) (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, inst_natE, closed_inst hRcl, closed_inst hltPcl, closed_inst hlePcl]; rfl)
          have f4 := app_dep f3 (S.litT [] x) (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, closed_inst hRcl, closed_inst hltPcl, closed_inst hlePcl]; rfl)
          exact app_dep f4 hhfSucc (by simp [Spec.Expr.inst, inst_litE, app2, closed_inst hRcl, closed_inst hltPcl, closed_inst hlePcl])
        have hgoSub : TDE0 E eqs []
            (.app (.app (.app (.app go (litE y)) hy) (litE f)) (app2 subN (litE x) (litE y)))
            (.app (.app (.app (.app go (litE y)) hy) (litE f)) (app2 subN (litE x) (litE y)))
            (.forallE (.app (.app ltP (app2 subN (litE x) (litE y))) (litE f)) natE) := by
          have g1 := app_dep hgoY (S.litT [] f) (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, inst_natE, closed_inst hltPcl]; rfl)
          exact app_dep g1 hsubT (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, inst_natE, liftN_zero_eq, closed_inst hltPcl])
        have hDomT : TDE0 E eqs [] (.app (.app R (.const trueN [])) (.app (.app leP (litE y)) (litE x)))
            (.app (.app R (.const trueN [])) (.app (.app leP (litE y)) (litE x))) (.sort .zero) :=
          app_closed (by trivial) (app_closed (by trivial) hbr.2.2.2.2.1 hbr.2.2.1) hP
        have hDomF : TDE0 E eqs [] (.app (.app R (.const falseN [])) (.app (.app leP (litE y)) (litE x)))
            (.app (.app R (.const falseN [])) (.app (.app leP (litE y)) (litE x))) (.sort .zero) :=
          app_closed (by trivial) (app_closed (by trivial) hbr.2.2.2.2.1 hbr.2.2.2.1) hP
        have htBody : TDE0 E eqs [.cdecl (.app (.app R (.const trueN [])) (.app (.app leP (litE y)) (litE x)))]
            (.app (.app (.app (.app (.app go (litE y)) hy) (litE f)) (app2 subN (litE x) (litE y)))
              (.app (.app (.app (.app (.app (.app fuelStep (litE y)) hy) (litE f)) (litE x)) hf) (.bvar 0)))
            (.app (.app (.app (.app (.app go (litE y)) hy) (litE f)) (app2 subN (litE x) (litE y)))
              (.app (.app (.app (.app (.app (.app fuelStep (litE y)) hy) (litE f)) (litE x)) hf) (.bvar 0))) natE := by
          have hfsApp : TDE0 E eqs [.cdecl (.app (.app R (.const trueN [])) (.app (.app leP (litE y)) (litE x)))]
              (.app (.app (.app (.app (.app (.app fuelStep (litE y)) hy) (litE f)) (litE x)) hf) (.bvar 0))
              (.app (.app (.app (.app (.app (.app fuelStep (litE y)) hy) (litE f)) (litE x)) hf) (.bvar 0))
              (.app (.app ltP (app2 subN (litE x) (litE y))) (litE f)) :=
            app_closed (by exact ⟨⟨hltPcl, ⟨⟨trivial, trivial⟩, trivial⟩⟩, trivial⟩)
              (hfs5.weak0 henv _) (bvar0_closed_ty (hDomT.closedN henv trivial).1)
          exact app_closed (by trivial) (hgoSub.weak0 henv _) hfsApp
        have htLam : TDE0 E eqs [] _ _ (.forallE (.app (.app R (.const trueN [])) (.app (.app leP (litE y)) (litE x))) natE) :=
          .lamDF hDomT htBody
        have heBody : TDE0 E eqs [.cdecl (.app (.app R (.const falseN [])) (.app (.app leP (litE y)) (litE x)))]
            (litE x) (litE x) natE := S.litT [_] x
        have heLam : TDE0 E eqs [] _ _ (.forallE (.app (.app R (.const falseN [])) (.app (.app leP (litE y)) (litE x))) natE) :=
          .lamDF hDomF heBody
        by_cases hle : y ≤ x
        · have hbleT : TDE0 E eqs [] (app2 bleN (litE y) (litE x)) (.const trueN []) (.const boolN []) := by
            have h := hble.2 0 [] y x
            have hbe : Nat.ble y x = true := Nat.ble_eq.mpr hle
            simpa only [hbe, Bool.false_eq_true, ↓reduceIte] using h
          obtain ⟨hrTrue, hBrEq⟩ := hbr.eval_true henv hP hbleT hrDec htLam heLam
          have hBeta : TDE0 E eqs []
              (.app (.lam (.app (.app R (.const trueN [])) (.app (.app leP (litE y)) (litE x)))
                (.app (.app (.app (.app (.app go (litE y)) hy) (litE f)) (app2 subN (litE x) (litE y)))
                  (.app (.app (.app (.app (.app (.app fuelStep (litE y)) hy) (litE f)) (litE x)) hf) (.bvar 0))))
                (.app (.app decLeR (litE y)) (litE x)))
              (.app (.app (.app (.app (.app go (litE y)) hy) (litE f)) (app2 subN (litE x) (litE y)))
                (.app (.app (.app (.app (.app (.app fuelStep (litE y)) hy) (litE f)) (litE x)) hf)
                  (.app (.app decLeR (litE y)) (litE x)))) natE := by
            have hb := Spec.TypedDefEq.beta htBody hrTrue
            simpa [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, inst_natE, inst_zeroE, inst_succC, liftN_zero_eq, liftN_natE, liftN_zeroE, liftN_succC, app2, closed_inst hgocl, closed_inst hfscl,
              closed_inst hyCl, closed_inst hfCl] using hb
          have hsubEq : TDE0 E eqs [] (app2 subN (litE x) (litE y)) (litE (x - y)) natE := hsub.2 0 [] x y
          have hfsRes : TDE0 E eqs []
              (.app (.app (.app (.app (.app (.app fuelStep (litE y)) hy) (litE f)) (litE x)) hf)
                (.app (.app decLeR (litE y)) (litE x)))
              (.app (.app (.app (.app (.app (.app fuelStep (litE y)) hy) (litE f)) (litE x)) hf)
                (.app (.app decLeR (litE y)) (litE x)))
              (.app (.app ltP (app2 subN (litE x) (litE y))) (litE f)) :=
            app_closed (by exact ⟨⟨hltPcl, ⟨⟨trivial, trivial⟩, trivial⟩⟩, trivial⟩) hfs5 hrTrue
          have hltSubEq : TDE0 E eqs []
              (.app (.app ltP (app2 subN (litE x) (litE y))) (litE f))
              (.app (.app ltP (litE (x - y))) (litE f)) (.sort .zero) :=
            app_closed (by trivial) (app_closed (by trivial) hltP hsubEq) (S.litT [] f)
          have hfsRes' : TDE0 E eqs [] _ _ (.app (.app ltP (litE (x - y))) (litE f)) :=
            .defeqDF hltSubEq hfsRes
          have hGoSubConv : TDE0 E eqs []
              (.app (.app (.app (.app (.app go (litE y)) hy) (litE f)) (app2 subN (litE x) (litE y)))
                (.app (.app (.app (.app (.app (.app fuelStep (litE y)) hy) (litE f)) (litE x)) hf)
                  (.app (.app decLeR (litE y)) (litE x))))
              (.app (.app (.app (.app (.app go (litE y)) hy) (litE f)) (litE (x - y)))
                (.app (.app (.app (.app (.app (.app fuelStep (litE y)) hy) (litE f)) (litE x)) hf)
                  (.app (.app decLeR (litE y)) (litE x)))) natE := by
            have g1 := app_dep hgoY (S.litT [] f) (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, inst_natE, closed_inst hltPcl]; rfl)
            have g2 := app_dep g1 hsubEq (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, inst_natE, liftN_zero_eq, closed_inst hltPcl]; rfl)
            exact app_dep g2 hfsRes rfl
          have hIH := ih (x - y) (by omega) _ hfsRes'
          have hModStep : (x - y) % y = x % y := (Nat.mod_eq_sub_mod hle).symm
          rw [hModStep] at hIH
          exact .trans hGoConv (.trans hInst (.trans hBrEq (.trans hBeta (.trans hGoSubConv hIH))))
        · have hbleF : TDE0 E eqs [] (app2 bleN (litE y) (litE x)) (.const falseN []) (.const boolN []) := by
            have h := hble.2 0 [] y x
            have hbe : Nat.ble y x = false := by
              cases hb' : Nat.ble y x with
              | false => rfl
              | true => exact absurd (Nat.ble_eq.mp hb') hle
            simpa only [hbe, Bool.false_eq_true, ↓reduceIte] using h
          obtain ⟨hrFalse, hBrEq⟩ := hbr.eval_false henv hP hbleF hrDec htLam heLam
          have hBeta : TDE0 E eqs []
              (.app (.lam (.app (.app R (.const falseN [])) (.app (.app leP (litE y)) (litE x))) (litE x))
                (.app (.app decLeR (litE y)) (litE x)))
              (litE x) natE := Spec.TypedDefEq.beta heBody hrFalse
          have hModLt : x % y = x := Nat.mod_eq_of_lt (by omega)
          rw [hModLt]
          exact .trans hGoConv (.trans hInst (.trans hBrEq hBeta))
  refine ⟨hmod, fun U Γ x y => lift_closed_nat_eq henv rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ?_ U Γ⟩
  have hInstTop : TDE0 E eqs []
      (app2 modN (litE x) (litE y))
      (.app (.app (.app (.app (.app br (.app (.app ltP zeroE) (litE y)))
        (app2 bleN (succE zeroE) (litE y)))
        (.app decLtR (litE y)))
        (.lam (.app (.app R (.const trueN [])) (.app (.app ltP zeroE) (litE y)))
          (.app (.app (.app (.app (.app go (litE y)) (.bvar 0)) (succE (litE x))) (litE x))
            (.app ltSucc (litE x)))))
        (.lam (.app (.app R (.const falseN [])) (.app (.app ltP zeroE) (litE y))) (litE x)))
      natE := by
    have h := instDep2 henv hTop (S.litT [] x) (S.litT [] y)
    simpa [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, inst_natE, inst_zeroE, inst_succC, liftN_zero_eq, liftN_natE, liftN_zeroE, liftN_succC, app2, succE, zeroE, closed_inst hbrcl, closed_inst hltPcl,
      closed_inst hdecLtcl, closed_inst hRcl, closed_inst hgocl, closed_inst hltScl] using h
  have hP0 : TDE0 E eqs [] (.app (.app ltP zeroE) (litE y)) (.app (.app ltP zeroE) (litE y)) (.sort .zero) :=
    app_closed (by trivial) (app_closed (by trivial) hltP hz) (S.litT [] y)
  have hrDec0 : TDE0 E eqs [] (.app decLtR (litE y)) (.app decLtR (litE y))
      (.app (.app R (app2 bleN (succE zeroE) (litE y))) (.app (.app ltP zeroE) (litE y))) :=
    app_dep hdecLtR (S.litT [] y) (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, inst_succC, app2, succE, zeroE, closed_inst hRcl, closed_inst hltPcl])
  have hDomT0 : TDE0 E eqs [] (.app (.app R (.const trueN [])) (.app (.app ltP zeroE) (litE y)))
      (.app (.app R (.const trueN [])) (.app (.app ltP zeroE) (litE y))) (.sort .zero) :=
    app_closed (by trivial) (app_closed (by trivial) hbr.2.2.2.2.1 hbr.2.2.1) hP0
  have hDomF0 : TDE0 E eqs [] (.app (.app R (.const falseN [])) (.app (.app ltP zeroE) (litE y)))
      (.app (.app R (.const falseN [])) (.app (.app ltP zeroE) (litE y))) (.sort .zero) :=
    app_closed (by trivial) (app_closed (by trivial) hbr.2.2.2.2.1 hbr.2.2.2.1) hP0
  have hltSuccX : TDE0 E eqs [] (.app ltSucc (litE x)) (.app ltSucc (litE x))
      (.app (.app ltP (litE x)) (succE (litE x))) :=
    app_dep hltSucc (S.litT [] x) (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, inst_succC, succE, closed_inst hltPcl])
  have hsuccXT : TDE0 E eqs [] (succE (litE x)) (succE (litE x)) natE := Spec.NatLitArith.app1 hs (S.litT [] x)
  have htBody0 : TDE0 E eqs [.cdecl (.app (.app R (.const trueN [])) (.app (.app ltP zeroE) (litE y)))]
      (.app (.app (.app (.app (.app go (litE y)) (.bvar 0)) (succE (litE x))) (litE x)) (.app ltSucc (litE x)))
      (.app (.app (.app (.app (.app go (litE y)) (.bvar 0)) (succE (litE x))) (litE x)) (.app ltSucc (litE x))) natE := by
    let Γ1 := [Spec.LocalDecl.cdecl (.app (.app R (.const trueN [])) (.app (.app ltP zeroE) (litE y)))]
    have g1 := app_dep (hgo.weak0 henv Γ1) (S.litT Γ1 y) (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, inst_natE, inst_zeroE, closed_inst hRcl, closed_inst hltPcl]; rfl)
    have g2 := app_dep g1 (bvar0_closed_ty (hDomT0.closedN henv trivial).1) (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_natE, closed_inst hltPcl]; rfl)
    have g3 := app_dep g2 (hsuccXT.weak0 henv Γ1) (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_natE, closed_inst hltPcl]; rfl)
    have g4 := app_dep g3 (S.litT Γ1 x) (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, inst_natE, closed_inst hltPcl]; rfl)
    exact app_dep g4 (hltSuccX.weak0 henv Γ1) rfl
  have htLam0 : TDE0 E eqs [] _ _ (.forallE (.app (.app R (.const trueN [])) (.app (.app ltP zeroE) (litE y))) natE) :=
    .lamDF hDomT0 htBody0
  have heBody0 : TDE0 E eqs [.cdecl (.app (.app R (.const falseN [])) (.app (.app ltP zeroE) (litE y)))]
      (litE x) (litE x) natE := S.litT [_] x
  have heLam0 : TDE0 E eqs [] _ _ (.forallE (.app (.app R (.const falseN [])) (.app (.app ltP zeroE) (litE y))) natE) :=
    .lamDF hDomF0 heBody0
  have hble1y : TDE0 E eqs [] (app2 bleN (succE zeroE) (litE y))
      (.const (if Nat.ble 1 y then trueN else falseN) []) (.const boolN []) :=
    .trans (Spec.NatLitArith.app2_congr hble.1 h1eq (S.litT [] y)) (hble.2 0 [] 1 y)
  cases y with
  | zero =>
      simp only [Nat.ble, Bool.false_eq_true, ↓reduceIte] at hble1y
      obtain ⟨hrFalse0, hBrEq0⟩ := hbr.eval_false henv hP0 hble1y hrDec0 htLam0 heLam0
      have hBeta0 : TDE0 E eqs [] _ (litE x) natE := Spec.TypedDefEq.beta heBody0 hrFalse0
      rw [Nat.mod_zero]
      exact .trans hInstTop (.trans hBrEq0 hBeta0)
  | succ y' =>
      have hbe1 : Nat.ble 1 (y' + 1) = true := Nat.ble_eq.mpr (by omega)
      simp only [hbe1, ↓reduceIte] at hble1y
      obtain ⟨hrTrue0, hBrEq0⟩ := hbr.eval_true henv hP0 hble1y hrDec0 htLam0 heLam0
      have hBeta0 := Spec.TypedDefEq.beta htBody0 hrTrue0
      simp only [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, inst_natE, inst_succC, liftN_zero_eq, succE, closed_inst hgocl, closed_inst hltScl] at hBeta0
      have hsuccXEq : TDE0 E eqs [] (succE (litE x)) (litE (x + 1)) natE := .symm (S.lit [] (x + 1))
      have hltSuccEq : TDE0 E eqs [] (.app (.app ltP (litE x)) (succE (litE x)))
          (.app (.app ltP (litE x)) (litE (x + 1))) (.sort .zero) :=
        app_closed (by trivial) (app_closed (by trivial) hltP (S.litT [] x)) hsuccXEq
      have hltSuccX' : TDE0 E eqs [] (.app ltSucc (litE x)) (.app ltSucc (litE x))
          (.app (.app ltP (litE x)) (litE (x + 1))) :=
        .defeqDF hltSuccEq hltSuccX
      have hGoFuelConv : TDE0 E eqs []
          (.app (.app (.app (.app (.app go (litE (y' + 1))) (.app decLtR (litE (y' + 1))))
            (succE (litE x))) (litE x)) (.app ltSucc (litE x)))
          (.app (.app (.app (.app (.app go (litE (y' + 1))) (.app decLtR (litE (y' + 1))))
            (litE (x + 1))) (litE x)) (.app ltSucc (litE x))) natE := by
        have g1 := app_dep hgo (S.litT [] (y' + 1)) (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, inst_natE, inst_zeroE, closed_inst hRcl, closed_inst hltPcl]; rfl)
        have g2 := app_dep g1 hrTrue0 (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_natE, closed_inst hltPcl]; rfl)
        have g3 := app_dep g2 hsuccXEq (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_natE, closed_inst hltPcl]; rfl)
        have g4 := app_dep g3 (S.litT [] x) (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, inst_natE, closed_inst hltPcl]; rfl)
        exact app_dep g4 hltSuccX rfl
      exact .trans hInstTop (.trans hBrEq0 (.trans hBeta0 (.trans hGoFuelConv
        (hGoEval (y' + 1) (by omega) _ hrTrue0 (x + 1) x (by omega) _ hltSuccX'))))

/-- **Soundness of `mkNatModWrap`**: certifies `Nat.mod`'s 2-equation wrapper over any certified
`IsNatModFamily E eqs modCoreN`. -/
theorem mkNatModWrap_family {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {bleN boolN trueN falseN modCoreN modN : Lean.Name}
    {R br leP decLeR : Spec.Expr}
    (hnat : E.lookup Spec.natName = some Spec.natInductInfo)
    (henv : Spec.EnvClosed E eqs)
    (hz : TDE0 E eqs [] zeroE zeroE natE)
    (hs : TDE0 E eqs [] succC succC (.forallE natE natE))
    (hble : IsNatBleFamily E eqs bleN boolN trueN falseN)
    (hbr : IsBoolBranchFamily E eqs Spec.natName boolN trueN falseN R br)
    (hcore : IsNatModFamily E eqs modCoreN)
    (hleP : TDE0 E eqs [] leP leP (.forallE natE (.forallE natE (.sort .zero))))
    (hdecLeR : TDE0 E eqs [] decLeR decLeR
      (.forallE natE (.forallE natE (.app (.app R (app2 bleN (.bvar 1) (.bvar 0))) (.app (.app leP (.bvar 1)) (.bvar 0))))))
    (hmod : TDE0 E eqs [] (.const modN []) (.const modN []) (binTy natE))
    (h0 : TDE0 E eqs [.cdecl natE] (app2 modN zeroE (.bvar 0)) zeroE natE)
    (hS : TDE0 E eqs [.cdecl natE, .cdecl natE]
      (app2 modN (succE (.bvar 1)) (.bvar 0))
      (.app (.app (.app (.app (.app br (.app (.app leP (.bvar 0)) (succE (.bvar 1))))
        (app2 bleN (.bvar 0) (succE (.bvar 1))))
        (.app (.app decLeR (.bvar 0)) (succE (.bvar 1))))
        (.lam (.app (.app R (.const trueN [])) (.app (.app leP (.bvar 0)) (succE (.bvar 1))))
          (app2 modCoreN (succE (.bvar 2)) (.bvar 1))))
        (.lam (.app (.app R (.const falseN [])) (.app (.app leP (.bvar 0)) (succE (.bvar 1))))
          (succE (.bvar 2))))
      natE) :
    IsNatModFamily E eqs modN := by
  have S : Spec.NatLitArith.Setting true .strictNeverZero E eqs 0 .safe := ⟨rfl, hnat, henv, hz, hs⟩
  have hRcl : R.ClosedN 0 := hbr.1
  have hbrcl : br.ClosedN 0 := hbr.2.1
  have hlePcl : leP.ClosedN 0 := (hleP.closedN henv trivial).1
  have hdecLecl : decLeR.ClosedN 0 := (hdecLeR.closedN henv trivial).1
  have h0eq : TDE0 E eqs [] zeroE (litE 0) natE := .symm (S.lit [] 0)
  refine ⟨hmod, fun U Γ x y => lift_closed_nat_eq henv rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ?_ U Γ⟩
  cases x with
  | zero =>
      rw [Nat.zero_mod]
      have h1 := Spec.NatLitArith.app2_congr hmod (S.lit [] 0) (S.litT [] y)
      have h2 : TDE0 E eqs [] (app2 modN zeroE (litE y)) zeroE natE := by
        simpa [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, inst_natE, inst_zeroE, inst_succC, liftN_zero_eq, liftN_natE, liftN_zeroE, liftN_succC, app2, zeroE] using instDep1 henv h0 (S.litT [] y)
      exact .trans h1 (.trans h2 h0eq)
  | succ k =>
      have hsuccK : TDE0 E eqs [] (litE (k + 1)) (succE (litE k)) natE := S.lit [] (k + 1)
      have hsuccKT : TDE0 E eqs [] (succE (litE k)) (succE (litE k)) natE := Spec.NatLitArith.app1 hs (S.litT [] k)
      have h1 := Spec.NatLitArith.app2_congr hmod hsuccK (S.litT [] y)
      have h2 : TDE0 E eqs [] (app2 modN (succE (litE k)) (litE y))
          (.app (.app (.app (.app (.app br (.app (.app leP (litE y)) (succE (litE k))))
            (app2 bleN (litE y) (succE (litE k))))
            (.app (.app decLeR (litE y)) (succE (litE k))))
            (.lam (.app (.app R (.const trueN [])) (.app (.app leP (litE y)) (succE (litE k))))
              (app2 modCoreN (succE (litE k)) (litE y))))
            (.lam (.app (.app R (.const falseN [])) (.app (.app leP (litE y)) (succE (litE k))))
              (succE (litE k))))
          natE := by
        have h := instDep2 henv hS (S.litT [] k) (S.litT [] y)
        simpa [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, inst_natE, inst_zeroE, inst_succC, liftN_zero_eq, liftN_natE, liftN_zeroE, liftN_succC, app2, succE, closed_inst hbrcl, closed_inst hlePcl,
          closed_inst hdecLecl, closed_inst hRcl] using h
      have hP : TDE0 E eqs [] (.app (.app leP (litE y)) (succE (litE k)))
          (.app (.app leP (litE y)) (succE (litE k))) (.sort .zero) :=
        app_closed (by trivial) (app_closed (by trivial) hleP (S.litT [] y)) hsuccKT
      have hrDec : TDE0 E eqs [] (.app (.app decLeR (litE y)) (succE (litE k)))
          (.app (.app decLeR (litE y)) (succE (litE k)))
          (.app (.app R (app2 bleN (litE y) (succE (litE k)))) (.app (.app leP (litE y)) (succE (litE k)))) := by
        have d1 := app_dep hdecLeR (S.litT [] y) (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, inst_natE, app2, closed_inst hRcl, closed_inst hlePcl]; rfl)
        exact app_dep d1 hsuccKT (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_zero_eq, app2, closed_inst hRcl, closed_inst hlePcl])
      have hDomT : TDE0 E eqs [] (.app (.app R (.const trueN [])) (.app (.app leP (litE y)) (succE (litE k))))
          (.app (.app R (.const trueN [])) (.app (.app leP (litE y)) (succE (litE k)))) (.sort .zero) :=
        app_closed (by trivial) (app_closed (by trivial) hbr.2.2.2.2.1 hbr.2.2.1) hP
      have hDomF : TDE0 E eqs [] (.app (.app R (.const falseN [])) (.app (.app leP (litE y)) (succE (litE k))))
          (.app (.app R (.const falseN [])) (.app (.app leP (litE y)) (succE (litE k)))) (.sort .zero) :=
        app_closed (by trivial) (app_closed (by trivial) hbr.2.2.2.2.1 hbr.2.2.2.1) hP
      have htBody : TDE0 E eqs [.cdecl (.app (.app R (.const trueN [])) (.app (.app leP (litE y)) (succE (litE k))))]
          (app2 modCoreN (succE (litE k)) (litE y)) (app2 modCoreN (succE (litE k)) (litE y)) natE :=
        (Spec.NatLitArith.app2_congr hcore.1 hsuccKT (S.litT [] y)).weak0 henv _
      have htLam := Spec.TypedDefEq.lamDF hDomT htBody
      have heBody : TDE0 E eqs [.cdecl (.app (.app R (.const falseN [])) (.app (.app leP (litE y)) (succE (litE k))))]
          (succE (litE k)) (succE (litE k)) natE := hsuccKT.weak0 henv _
      have heLam := Spec.TypedDefEq.lamDF hDomF heBody
      have hbleSucc : TDE0 E eqs [] (app2 bleN (litE y) (succE (litE k)))
          (.const (if Nat.ble y (k + 1) then trueN else falseN) []) (.const boolN []) :=
        .trans (Spec.NatLitArith.app2_congr hble.1 (S.litT [] y) (.symm hsuccK)) (hble.2 0 [] y (k + 1))
      by_cases hle : y ≤ k + 1
      · have hbe : Nat.ble y (k + 1) = true := Nat.ble_eq.mpr hle
        simp only [hbe, ↓reduceIte] at hbleSucc
        obtain ⟨hrTrue, hBrEq⟩ := hbr.eval_true henv hP hbleSucc hrDec htLam heLam
        have hBeta : TDE0 E eqs [] _ (app2 modCoreN (succE (litE k)) (litE y)) natE :=
          Spec.TypedDefEq.beta htBody hrTrue
        have hCoreEq : TDE0 E eqs [] (app2 modCoreN (succE (litE k)) (litE y)) (litE ((k + 1) % y)) natE :=
          .trans (Spec.NatLitArith.app2_congr hcore.1 (.symm hsuccK) (S.litT [] y)) (hcore.2 0 [] (k + 1) y)
        exact .trans h1 (.trans h2 (.trans hBrEq (.trans hBeta hCoreEq)))
      · have hbe : Nat.ble y (k + 1) = false := by
          cases hb' : Nat.ble y (k + 1) with
          | false => rfl
          | true => exact absurd (Nat.ble_eq.mp hb') hle
        simp only [hbe, Bool.false_eq_true, ↓reduceIte] at hbleSucc
        obtain ⟨hrFalse, hBrEq⟩ := hbr.eval_false henv hP hbleSucc hrDec htLam heLam
        have hBeta : TDE0 E eqs [] _ (succE (litE k)) natE := Spec.TypedDefEq.beta heBody hrFalse
        have hModLt : (k + 1) % y = k + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hModLt]
        exact .trans h1 (.trans h2 (.trans hBrEq (.trans hBeta (.symm hsuccK))))

/-- **Soundness of `mkNatGcd`**: proves `IsNatGcdFamily E eqs gcdN` purely from the certified
defining fuel equations by strong induction on fuel — NEVER by name, ZERO `proofIrrel`. -/
theorem mkNatGcd_family {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {addN modN beqN boolN trueN falseN gcdN : Lean.Name}
    {R br eagerE ltP eqP decEqR ltSucc fuelStep go : Spec.Expr}
    (hnat : E.lookup Spec.natName = some Spec.natInductInfo)
    (henv : Spec.EnvClosed E eqs)
    (hz : TDE0 E eqs [] zeroE zeroE natE)
    (hs : TDE0 E eqs [] succC succC (.forallE natE natE))
    (hadd : IsNatAddFamily E eqs addN)
    (hmod : IsNatModFamily E eqs modN)
    (hbeq : IsNatBeqFamily E eqs beqN boolN trueN falseN)
    (hbr : IsBoolBranchFamily E eqs Spec.natName boolN trueN falseN R br)
    (heager : IsNatEagerFamily E eqs eagerE)
    (hltP : TDE0 E eqs [] ltP ltP (.forallE natE (.forallE natE (.sort .zero))))
    (heqP : TDE0 E eqs [] eqP eqP (.forallE natE (.forallE natE (.sort .zero))))
    (hdecEqR : TDE0 E eqs [] decEqR decEqR
      (.forallE natE (.app (.app R (app2 beqN (.bvar 0) zeroE)) (.app (.app eqP (.bvar 0)) zeroE))))
    (hltSucc : TDE0 E eqs [] ltSucc ltSucc
      (.forallE natE (.forallE natE
        (.app (.app ltP (.bvar 1)) (.app eagerE (app2 addN (.bvar 1) (succE zeroE)))))))
    (hfuelStep : TDE0 E eqs [] fuelStep fuelStep
      (.forallE natE
        (.forallE natE
          (.forallE natE
            (.forallE (.app (.app ltP (.bvar 1)) (succE (.bvar 2)))
              (.forallE (.app (.app R (.const falseN [])) (.app (.app eqP (.bvar 2)) zeroE))
                (.app (.app ltP (app2 modN (.bvar 2) (.bvar 3))) (.bvar 4))))))))
    (hgo : TDE0 E eqs [] go go
      (.forallE natE
        (.forallE natE
          (.forallE natE
            (.forallE (.app (.app ltP (.bvar 1)) (.bvar 2)) natE)))))
    (hgcd : TDE0 E eqs [] (.const gcdN []) (.const gcdN []) (binTy natE))
    (hTop : TDE0 E eqs [.cdecl natE, .cdecl natE]
      (app2 gcdN (.bvar 1) (.bvar 0))
      (.app (.app (.app (.app go (.app eagerE (app2 addN (.bvar 1) (succE zeroE)))) (.bvar 1)) (.bvar 0))
        (.app (.app ltSucc (.bvar 1)) (.bvar 0)))
      natE)
    (hStep : TDE0 E eqs
      [.cdecl (.app (.app ltP (.bvar 1)) (succE (.bvar 2))),
       .cdecl natE, .cdecl natE, .cdecl natE]
      (.app (.app (.app (.app go (succE (.bvar 3))) (.bvar 2)) (.bvar 1)) (.bvar 0))
      (.app (.app (.app (.app (.app br (.app (.app eqP (.bvar 2)) zeroE))
        (app2 beqN (.bvar 2) zeroE))
        (.app decEqR (.bvar 2)))
        (.lam (.app (.app R (.const trueN [])) (.app (.app eqP (.bvar 2)) zeroE)) (.bvar 2)))
        (.lam (.app (.app R (.const falseN [])) (.app (.app eqP (.bvar 2)) zeroE))
          (.app (.app (.app (.app go (.bvar 4)) (app2 modN (.bvar 2) (.bvar 3))) (.bvar 3))
            (.app (.app (.app (.app (.app fuelStep (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)))))
      natE) :
    IsNatGcdFamily E eqs gcdN := by
  have S : Spec.NatLitArith.Setting true .strictNeverZero E eqs 0 .safe := ⟨rfl, hnat, henv, hz, hs⟩
  have hRcl : R.ClosedN 0 := hbr.1
  have hbrcl : br.ClosedN 0 := hbr.2.1
  have heagCl : eagerE.ClosedN 0 := heager.1
  have hltPcl : ltP.ClosedN 0 := (hltP.closedN henv trivial).1
  have heqPcl : eqP.ClosedN 0 := (heqP.closedN henv trivial).1
  have hdecEqcl : decEqR.ClosedN 0 := (hdecEqR.closedN henv trivial).1
  have hltScl : ltSucc.ClosedN 0 := (hltSucc.closedN henv trivial).1
  have hfscl : fuelStep.ClosedN 0 := (hfuelStep.closedN henv trivial).1
  have hgocl : go.ClosedN 0 := (hgo.closedN henv trivial).1
  have h0eq : TDE0 E eqs [] zeroE (litE 0) natE := .symm (S.lit [] 0)
  have h1eq : TDE0 E eqs [] (succE zeroE) (litE 1) natE :=
    .trans (Spec.NatLitArith.app1 hs h0eq) (.symm (S.lit [] 1))
  -- Strong induction on `fuel`: any `go` satisfying the certified step equation evaluates to `Nat.gcd`.
  have hGoEval : ∀ (fuel m n : Nat), m < fuel →
      ∀ (hf : Spec.Expr), TDE0 E eqs [] hf hf (.app (.app ltP (litE m)) (litE fuel)) →
      TDE0 E eqs [] (.app (.app (.app (.app go (litE fuel)) (litE m)) (litE n)) hf)
        (litE (Nat.gcd m n)) natE := by
    intro fuel
    induction fuel with
    | zero => intro m _ hm; omega
    | succ f ih =>
        intro m n hmf hf hhf
        have hfCl : hf.ClosedN 0 := (hhf.closedN henv trivial).1
        have hsuccF : TDE0 E eqs [] (litE (f + 1)) (succE (litE f)) natE := S.lit [] (f + 1)
        have hltEq : TDE0 E eqs [] (.app (.app ltP (litE m)) (litE (f + 1)))
            (.app (.app ltP (litE m)) (succE (litE f))) (.sort .zero) :=
          app_closed (by trivial) (app_closed (by trivial) hltP (S.litT [] m)) hsuccF
        have hhfSucc : TDE0 E eqs [] hf hf (.app (.app ltP (litE m)) (succE (litE f))) :=
          .defeqDF hltEq hhf
        have hGoConv : TDE0 E eqs []
            (.app (.app (.app (.app go (litE (f + 1))) (litE m)) (litE n)) hf)
            (.app (.app (.app (.app go (succE (litE f))) (litE m)) (litE n)) hf) natE := by
          have g1 := app_dep hgo hsuccF (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, inst_natE, closed_inst hltPcl]; rfl)
          have g2 := app_dep g1 (S.litT [] m) (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, inst_natE, closed_inst hltPcl]; rfl)
          have g3 := app_dep g2 (S.litT [] n) (by simp [Spec.Expr.inst, inst_litE, inst_natE, closed_inst hltPcl]; rfl)
          exact app_dep g3 hhf rfl
        have hInst : TDE0 E eqs []
            (.app (.app (.app (.app go (succE (litE f))) (litE m)) (litE n)) hf)
            (.app (.app (.app (.app (.app br (.app (.app eqP (litE m)) zeroE))
              (app2 beqN (litE m) zeroE))
              (.app decEqR (litE m)))
              (.lam (.app (.app R (.const trueN [])) (.app (.app eqP (litE m)) zeroE)) (litE n)))
              (.lam (.app (.app R (.const falseN [])) (.app (.app eqP (litE m)) zeroE))
                (.app (.app (.app (.app go (litE f)) (app2 modN (litE n) (litE m))) (litE m))
                  (.app (.app (.app (.app (.app fuelStep (litE f)) (litE m)) (litE n)) hf) (.bvar 0)))))
            natE := by
          have h := instDep4 henv hStep (S.litT [] f) (S.litT [] m) (S.litT [] n)
            (by simpa [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, inst_natE, inst_zeroE, inst_succC, liftN_zero_eq, liftN_natE, liftN_zeroE, liftN_succC, succE, closed_inst hltPcl] using hhfSucc)
          simpa [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, inst_natE, inst_zeroE, inst_succC, liftN_zero_eq, liftN_natE, liftN_zeroE, liftN_succC, app2, succE, zeroE, closed_inst hgocl, closed_inst hbrcl,
            closed_inst heqPcl, closed_inst hdecEqcl, closed_inst hRcl, closed_inst hfscl,
            closed_inst hfCl, closed_liftN hfCl] using h
        have hP : TDE0 E eqs [] (.app (.app eqP (litE m)) zeroE) (.app (.app eqP (litE m)) zeroE) (.sort .zero) :=
          app_closed (by trivial) (app_closed (by trivial) heqP (S.litT [] m)) hz
        have hrDec : TDE0 E eqs [] (.app decEqR (litE m)) (.app decEqR (litE m))
            (.app (.app R (app2 beqN (litE m) zeroE)) (.app (.app eqP (litE m)) zeroE)) :=
          app_dep hdecEqR (S.litT [] m) (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, app2, zeroE, closed_inst hRcl, closed_inst heqPcl])
        have hDomT : TDE0 E eqs [] (.app (.app R (.const trueN [])) (.app (.app eqP (litE m)) zeroE))
            (.app (.app R (.const trueN [])) (.app (.app eqP (litE m)) zeroE)) (.sort .zero) :=
          app_closed (by trivial) (app_closed (by trivial) hbr.2.2.2.2.1 hbr.2.2.1) hP
        have hDomF : TDE0 E eqs [] (.app (.app R (.const falseN [])) (.app (.app eqP (litE m)) zeroE))
            (.app (.app R (.const falseN [])) (.app (.app eqP (litE m)) zeroE)) (.sort .zero) :=
          app_closed (by trivial) (app_closed (by trivial) hbr.2.2.2.2.1 hbr.2.2.2.1) hP
        have hmodT : TDE0 E eqs [] (app2 modN (litE n) (litE m)) (app2 modN (litE n) (litE m)) natE :=
          Spec.NatLitArith.app2_congr hmod.1 (S.litT [] n) (S.litT [] m)
        have hfs4 : TDE0 E eqs []
            (.app (.app (.app (.app fuelStep (litE f)) (litE m)) (litE n)) hf)
            (.app (.app (.app (.app fuelStep (litE f)) (litE m)) (litE n)) hf)
            (.forallE (.app (.app R (.const falseN [])) (.app (.app eqP (litE m)) zeroE))
              (.app (.app ltP (app2 modN (litE n) (litE m))) (litE f))) := by
          have f1 := app_dep hfuelStep (S.litT [] f) (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, inst_natE, app2, zeroE, closed_inst hRcl, closed_inst hltPcl, closed_inst heqPcl]; rfl)
          have f2 := app_dep f1 (S.litT [] m) (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, inst_natE, closed_inst hRcl, closed_inst hltPcl, closed_inst heqPcl]; rfl)
          have f3 := app_dep f2 (S.litT [] n) (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, closed_inst hRcl, closed_inst hltPcl, closed_inst heqPcl]; rfl)
          exact app_dep f3 hhfSucc (by simp [Spec.Expr.inst, inst_litE, app2, zeroE, closed_inst hRcl, closed_inst hltPcl, closed_inst heqPcl])
        have hgoMod : TDE0 E eqs []
            (.app (.app (.app go (litE f)) (app2 modN (litE n) (litE m))) (litE m))
            (.app (.app (.app go (litE f)) (app2 modN (litE n) (litE m))) (litE m))
            (.forallE (.app (.app ltP (app2 modN (litE n) (litE m))) (litE f)) natE) := by
          have g1 := app_dep hgo (S.litT [] f) (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, inst_natE, closed_inst hltPcl]; rfl)
          have g2 := app_dep g1 hmodT (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, inst_natE, closed_inst hltPcl]; rfl)
          exact app_dep g2 (S.litT [] m) (by simp [Spec.Expr.inst, inst_litE, inst_natE, closed_inst hltPcl]; rfl)
        have htBody : TDE0 E eqs [.cdecl (.app (.app R (.const trueN [])) (.app (.app eqP (litE m)) zeroE))]
            (litE n) (litE n) natE := S.litT [_] n
        have htLam := Spec.TypedDefEq.lamDF hDomT htBody
        have heBody : TDE0 E eqs [.cdecl (.app (.app R (.const falseN [])) (.app (.app eqP (litE m)) zeroE))]
            (.app (.app (.app (.app go (litE f)) (app2 modN (litE n) (litE m))) (litE m))
              (.app (.app (.app (.app (.app fuelStep (litE f)) (litE m)) (litE n)) hf) (.bvar 0)))
            (.app (.app (.app (.app go (litE f)) (app2 modN (litE n) (litE m))) (litE m))
              (.app (.app (.app (.app (.app fuelStep (litE f)) (litE m)) (litE n)) hf) (.bvar 0))) natE := by
          have hfsApp : TDE0 E eqs [.cdecl (.app (.app R (.const falseN [])) (.app (.app eqP (litE m)) zeroE))]
              (.app (.app (.app (.app (.app fuelStep (litE f)) (litE m)) (litE n)) hf) (.bvar 0))
              (.app (.app (.app (.app (.app fuelStep (litE f)) (litE m)) (litE n)) hf) (.bvar 0))
              (.app (.app ltP (app2 modN (litE n) (litE m))) (litE f)) :=
            app_closed (by exact ⟨⟨hltPcl, ⟨⟨trivial, trivial⟩, trivial⟩⟩, trivial⟩)
              (hfs4.weak0 henv _) (bvar0_closed_ty (hDomF.closedN henv trivial).1)
          exact app_closed (by trivial) (hgoMod.weak0 henv _) hfsApp
        have heLam := Spec.TypedDefEq.lamDF hDomF heBody
        have hbeqZ : TDE0 E eqs [] (app2 beqN (litE m) zeroE)
            (.const (if Nat.beq m 0 then trueN else falseN) []) (.const boolN []) :=
          .trans (Spec.NatLitArith.app2_congr hbeq.1 (S.litT [] m) h0eq) (hbeq.2 0 [] m 0)
        cases m with
        | zero =>
            simp only [Nat.beq, ↓reduceIte] at hbeqZ
            obtain ⟨hrTrue, hBrEq⟩ := hbr.eval_true henv hP hbeqZ hrDec htLam heLam
            have hBeta : TDE0 E eqs [] _ (litE n) natE := Spec.TypedDefEq.beta htBody hrTrue
            rw [Nat.gcd_zero_left]
            exact .trans hGoConv (.trans hInst (.trans hBrEq hBeta))
        | succ m' =>
            simp only [Nat.beq, Bool.false_eq_true, ↓reduceIte] at hbeqZ
            obtain ⟨hrFalse, hBrEq⟩ := hbr.eval_false henv hP hbeqZ hrDec htLam heLam
            have hBeta : TDE0 E eqs []
                (.app (.lam (.app (.app R (.const falseN [])) (.app (.app eqP (litE (m' + 1))) zeroE))
                  (.app (.app (.app (.app go (litE f)) (app2 modN (litE n) (litE (m' + 1)))) (litE (m' + 1)))
                    (.app (.app (.app (.app (.app fuelStep (litE f)) (litE (m' + 1))) (litE n)) hf) (.bvar 0))))
                  (.app decEqR (litE (m' + 1))))
                (.app (.app (.app (.app go (litE f)) (app2 modN (litE n) (litE (m' + 1)))) (litE (m' + 1)))
                  (.app (.app (.app (.app (.app fuelStep (litE f)) (litE (m' + 1))) (litE n)) hf)
                    (.app decEqR (litE (m' + 1))))) natE := by
              have hb := Spec.TypedDefEq.beta heBody hrFalse
              simpa [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, inst_natE, inst_zeroE, inst_succC, liftN_zero_eq, liftN_natE, liftN_zeroE, liftN_succC, app2, closed_inst hgocl, closed_inst hfscl, closed_inst hfCl] using hb
            have hmodEq : TDE0 E eqs [] (app2 modN (litE n) (litE (m' + 1))) (litE (n % (m' + 1))) natE :=
              hmod.2 0 [] n (m' + 1)
            have hfsRes : TDE0 E eqs []
                (.app (.app (.app (.app (.app fuelStep (litE f)) (litE (m' + 1))) (litE n)) hf)
                  (.app decEqR (litE (m' + 1))))
                (.app (.app (.app (.app (.app fuelStep (litE f)) (litE (m' + 1))) (litE n)) hf)
                  (.app decEqR (litE (m' + 1))))
                (.app (.app ltP (app2 modN (litE n) (litE (m' + 1)))) (litE f)) :=
              app_closed (by exact ⟨⟨hltPcl, ⟨⟨trivial, trivial⟩, trivial⟩⟩, trivial⟩) hfs4 hrFalse
            have hltModEq : TDE0 E eqs []
                (.app (.app ltP (app2 modN (litE n) (litE (m' + 1)))) (litE f))
                (.app (.app ltP (litE (n % (m' + 1)))) (litE f)) (.sort .zero) :=
              app_closed (by trivial) (app_closed (by trivial) hltP hmodEq) (S.litT [] f)
            have hfsRes' : TDE0 E eqs [] _ _ (.app (.app ltP (litE (n % (m' + 1)))) (litE f)) :=
              .defeqDF hltModEq hfsRes
            have hGoModConv : TDE0 E eqs []
                (.app (.app (.app (.app go (litE f)) (app2 modN (litE n) (litE (m' + 1)))) (litE (m' + 1)))
                  (.app (.app (.app (.app (.app fuelStep (litE f)) (litE (m' + 1))) (litE n)) hf)
                    (.app decEqR (litE (m' + 1)))))
                (.app (.app (.app (.app go (litE f)) (litE (n % (m' + 1)))) (litE (m' + 1)))
                  (.app (.app (.app (.app (.app fuelStep (litE f)) (litE (m' + 1))) (litE n)) hf)
                    (.app decEqR (litE (m' + 1))))) natE := by
              have g1 := app_dep hgo (S.litT [] f) (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, inst_natE, closed_inst hltPcl]; rfl)
              have g2 := app_dep g1 hmodEq (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, inst_natE, closed_inst hltPcl]; rfl)
              have g3 := app_dep g2 (S.litT [] (m' + 1)) (by simp [Spec.Expr.inst, inst_litE, inst_natE, closed_inst hltPcl]; rfl)
              exact app_dep g3 hfsRes rfl
            have hModLt : n % (m' + 1) < f := Nat.lt_of_lt_of_le (Nat.mod_lt n (by omega)) (by omega)
            have hIH := ih (n % (m' + 1)) (m' + 1) hModLt _ hfsRes'
            rw [Nat.gcd_rec (m' + 1) n]
            exact .trans hGoConv (.trans hInst (.trans hBrEq (.trans hBeta (.trans hGoModConv hIH))))
  refine ⟨hgcd, fun U Γ m n => lift_closed_nat_eq henv rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ?_ U Γ⟩
  have hInstTop : TDE0 E eqs []
      (app2 gcdN (litE m) (litE n))
      (.app (.app (.app (.app go (.app eagerE (app2 addN (litE m) (succE zeroE)))) (litE m)) (litE n))
        (.app (.app ltSucc (litE m)) (litE n)))
      natE := by
    have h := instDep2 henv hTop (S.litT [] m) (S.litT [] n)
    simpa [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, inst_natE, inst_zeroE, inst_succC, liftN_zero_eq, liftN_natE, liftN_zeroE, liftN_succC, app2, succE, zeroE, closed_inst hgocl, closed_inst heagCl,
      closed_inst hltScl] using h
  have hAdd1 : TDE0 E eqs [] (app2 addN (litE m) (succE zeroE)) (litE (m + 1)) natE :=
    .trans (Spec.NatLitArith.app2_congr hadd.1 (S.litT [] m) h1eq) (hadd.2 0 [] m 1)
  have hEagEq : TDE0 E eqs [] (.app eagerE (app2 addN (litE m) (succE zeroE))) (litE (m + 1)) natE :=
    .trans (app_closed (by trivial) heager.2.1 hAdd1) (heager.2.2 (m + 1) (S.litT [] (m + 1)))
  have hltSuccMN : TDE0 E eqs [] (.app (.app ltSucc (litE m)) (litE n)) (.app (.app ltSucc (litE m)) (litE n))
      (.app (.app ltP (litE m)) (.app eagerE (app2 addN (litE m) (succE zeroE)))) := by
    have l1 := app_dep hltSucc (S.litT [] m) (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, inst_natE, inst_succC, app2, succE, zeroE, closed_inst hltPcl, closed_inst heagCl]; rfl)
    exact app_dep l1 (S.litT [] n) (by simp [Spec.Expr.inst, inst_litE, inst_succC, app2, succE, zeroE, closed_inst hltPcl, closed_inst heagCl])
  have hltEagEq : TDE0 E eqs []
      (.app (.app ltP (litE m)) (.app eagerE (app2 addN (litE m) (succE zeroE))))
      (.app (.app ltP (litE m)) (litE (m + 1))) (.sort .zero) :=
    app_closed (by trivial) (app_closed (by trivial) hltP (S.litT [] m)) hEagEq
  have hltSuccMN' : TDE0 E eqs [] _ _ (.app (.app ltP (litE m)) (litE (m + 1))) :=
    .defeqDF hltEagEq hltSuccMN
  have hGoFuelConv : TDE0 E eqs []
      (.app (.app (.app (.app go (.app eagerE (app2 addN (litE m) (succE zeroE)))) (litE m)) (litE n))
        (.app (.app ltSucc (litE m)) (litE n)))
      (.app (.app (.app (.app go (litE (m + 1))) (litE m)) (litE n))
        (.app (.app ltSucc (litE m)) (litE n))) natE := by
    have hEagTermCl : (Spec.Expr.app eagerE (app2 addN (litE m) (succE zeroE))).ClosedN 0 :=
      (hEagEq.closedN henv trivial).1
    have g1 := app_dep hgo hEagEq (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_natE, closed_inst hltPcl, closed_liftN hEagTermCl]; rfl)
    have g2 := app_dep g1 (S.litT [] m) (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, inst_natE, inst_succC, app2, succE, zeroE, closed_inst hltPcl, closed_inst heagCl]; rfl)
    have g3 := app_dep g2 (S.litT [] n) (by simp [Spec.Expr.inst, inst_litE, inst_natE, inst_succC, closed_inst hltPcl, closed_inst heagCl]; rfl)
    exact app_dep g3 hltSuccMN rfl
  exact .trans hInstTop (.trans hGoFuelConv (hGoEval (m + 1) m n (by omega) _ hltSuccMN'))

/-- **Soundness of `mkNatLog2`**: proves `IsNatLog2Family E eqs log2N` purely from the 3 open
`go`-fuel equations by induction on fuel. -/
theorem mkNatLog2_family {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {divN bleN boolN trueN falseN log2N : Lean.Name} {condE go : Spec.Expr}
    (hnat : E.lookup Spec.natName = some Spec.natInductInfo)
    (henv : Spec.EnvClosed E eqs)
    (hz : TDE0 E eqs [] zeroE zeroE natE)
    (hs : TDE0 E eqs [] succC succC (.forallE natE natE))
    (hdiv : IsNatDivFamily E eqs divN)
    (hble : IsNatBleFamily E eqs bleN boolN trueN falseN)
    (hcond : IsBoolCondFamily E eqs Spec.natName boolN trueN falseN condE)
    (hgo : TDE0 E eqs [] go go (binTy natE))
    (hlog2 : TDE0 E eqs [] (.const log2N []) (.const log2N []) (.forallE natE natE))
    (hTop : TDE0 E eqs [.cdecl natE]
      (.app (.const log2N []) (.bvar 0)) (.app (.app go (.bvar 0)) (.bvar 0)) natE)
    (hBase : TDE0 E eqs [.cdecl natE]
      (.app (.app go zeroE) (.bvar 0)) zeroE natE)
    (hStep : TDE0 E eqs [.cdecl natE, .cdecl natE]
      (.app (.app go (succE (.bvar 1))) (.bvar 0))
      (.app (.app (.app condE (app2 bleN (succE (succE zeroE)) (.bvar 0)))
        (succE (.app (.app go (.bvar 1)) (app2 divN (.bvar 0) (succE (succE zeroE))))))
        zeroE)
      natE) :
    IsNatLog2Family E eqs log2N := by
  have S : Spec.NatLitArith.Setting true .strictNeverZero E eqs 0 .safe := ⟨rfl, hnat, henv, hz, hs⟩
  have hccl : condE.ClosedN 0 := hcond.1
  have hgocl : go.ClosedN 0 := (hgo.closedN henv trivial).1
  have h0eq : TDE0 E eqs [] zeroE (litE 0) natE := .symm (S.lit [] 0)
  have h1eq : TDE0 E eqs [] (succE zeroE) (litE 1) natE :=
    .trans (Spec.NatLitArith.app1 hs h0eq) (.symm (S.lit [] 1))
  have h2eq : TDE0 E eqs [] (succE (succE zeroE)) (litE 2) natE :=
    .trans (Spec.NatLitArith.app1 hs h1eq) (.symm (S.lit [] 2))
  have h2T : TDE0 E eqs [] (succE (succE zeroE)) (succE (succE zeroE)) natE :=
    Spec.NatLitArith.app1 hs (Spec.NatLitArith.app1 hs hz)
  have hGoEval : ∀ (fuel x : Nat), x ≤ fuel →
      TDE0 E eqs [] (.app (.app go (litE fuel)) (litE x)) (litE (Nat.log2 x)) natE := by
    intro fuel
    induction fuel with
    | zero =>
        intro x hx
        have hx0 : x = 0 := by omega
        subst hx0
        have h1 : TDE0 E eqs [] (.app (.app go (litE 0)) (litE 0)) (.app (.app go zeroE) (litE 0)) natE :=
          app_closed (by trivial) (app_closed (by trivial) hgo (S.lit [] 0)) (S.litT [] 0)
        have h2 : TDE0 E eqs [] (.app (.app go zeroE) (litE 0)) zeroE natE := by
          simpa [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, inst_natE, inst_zeroE, inst_succC, liftN_zero_eq, liftN_natE, liftN_zeroE, liftN_succC, zeroE, closed_inst hgocl] using instDep1 henv hBase (S.litT [] 0)
        exact .trans h1 (.trans h2 h0eq)
    | succ f ih =>
        intro x hxf
        have h1 : TDE0 E eqs [] (.app (.app go (litE (f + 1))) (litE x))
            (.app (.app go (succE (litE f))) (litE x)) natE :=
          app_closed (by trivial) (app_closed (by trivial) hgo (S.lit [] (f + 1))) (S.litT [] x)
        have h2 : TDE0 E eqs [] (.app (.app go (succE (litE f))) (litE x))
            (.app (.app (.app condE (app2 bleN (succE (succE zeroE)) (litE x)))
              (succE (.app (.app go (litE f)) (app2 divN (litE x) (succE (succE zeroE))))))
              zeroE) natE := by
          have h := instDep2 henv hStep (S.litT [] f) (S.litT [] x)
          simpa [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, inst_natE, inst_zeroE, inst_succC, liftN_zero_eq, liftN_natE, liftN_zeroE, liftN_succC, app2, succE, zeroE, closed_inst hgocl, closed_inst hccl] using h
        have hble2x : TDE0 E eqs [] (app2 bleN (succE (succE zeroE)) (litE x))
            (boolConst trueN falseN (Nat.ble 2 x)) (.const boolN []) :=
          .trans (Spec.NatLitArith.app2_congr hble.1 h2eq (S.litT [] x)) (hble.2 0 [] 2 x)
        have hdivT : TDE0 E eqs [] (app2 divN (litE x) (succE (succE zeroE)))
            (app2 divN (litE x) (succE (succE zeroE))) natE :=
          Spec.NatLitArith.app2_congr hdiv.1 (S.litT [] x) h2T
        have hThenT : TDE0 E eqs []
            (succE (.app (.app go (litE f)) (app2 divN (litE x) (succE (succE zeroE)))))
            (succE (.app (.app go (litE f)) (app2 divN (litE x) (succE (succE zeroE))))) natE :=
          Spec.NatLitArith.app1 hs (app_closed (by trivial) (app_closed (by trivial) hgo (S.litT [] f)) hdivT)
        have hCond := hcond.eval_bool hble2x hThenT hz
        rw [Nat.log2_def]
        by_cases h2x : 2 ≤ x
        · have hbe : Nat.ble 2 x = true := Nat.ble_eq.mpr h2x
          simp only [hbe, ↓reduceIte] at hCond
          simp only [h2x, ↓reduceIte]
          have hdivEq : TDE0 E eqs [] (app2 divN (litE x) (succE (succE zeroE))) (litE (x / 2)) natE :=
            .trans (Spec.NatLitArith.app2_congr hdiv.1 (S.litT [] x) h2eq) (hdiv.2 0 [] x 2)
          have hgoDiv : TDE0 E eqs []
              (.app (.app go (litE f)) (app2 divN (litE x) (succE (succE zeroE))))
              (litE (Nat.log2 (x / 2))) natE :=
            .trans (app_closed (by trivial) (app_closed (by trivial) hgo (S.litT [] f)) hdivEq)
              (ih (x / 2) (by omega))
          have hSuccLog : TDE0 E eqs []
              (succE (.app (.app go (litE f)) (app2 divN (litE x) (succE (succE zeroE)))))
              (litE (Nat.log2 (x / 2) + 1)) natE :=
            .trans (Spec.NatLitArith.app1 hs hgoDiv) (.symm (S.lit [] (Nat.log2 (x / 2) + 1)))
          exact .trans h1 (.trans h2 (.trans hCond hSuccLog))
        · have hbe : Nat.ble 2 x = false := by
            cases hb' : Nat.ble 2 x with
            | false => rfl
            | true => exact absurd (Nat.ble_eq.mp hb') h2x
          simp only [hbe, Bool.false_eq_true, ↓reduceIte] at hCond
          simp only [h2x, ↓reduceIte]
          exact .trans h1 (.trans h2 (.trans hCond h0eq))
  refine ⟨hlog2, fun U Γ x => lift_closed_nat_eq henv rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ?_ U Γ⟩
  have h1 : TDE0 E eqs [] (.app (.const log2N []) (litE x)) (.app (.app go (litE x)) (litE x)) natE := by
    simpa [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, inst_natE, inst_zeroE, inst_succC, liftN_zero_eq, liftN_natE, liftN_zeroE, liftN_succC, closed_inst hgocl] using instDep1 henv hTop (S.litT [] x)
  exact .trans h1 (hGoEval x x le_rfl)

/-- **Soundness of `mkNatBitwise`**: proves `IsNatBitwiseFamily E eqs boolN trueN falseN bwN`
purely from the certified defining fuel equations by strong induction on fuel. -/
theorem mkNatBitwise_family {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {addN divN modN beqN boolN trueN falseN bwN : Lean.Name}
    {R br condE eagerE ltP eqP decEqR ltSucc fuelStep go : Spec.Expr}
    (hnat : E.lookup Spec.natName = some Spec.natInductInfo)
    (henv : Spec.EnvClosed E eqs)
    (hz : TDE0 E eqs [] zeroE zeroE natE)
    (hs : TDE0 E eqs [] succC succC (.forallE natE natE))
    (hadd : IsNatAddFamily E eqs addN)
    (hdiv : IsNatDivFamily E eqs divN)
    (hmod : IsNatModFamily E eqs modN)
    (hbeq : IsNatBeqFamily E eqs beqN boolN trueN falseN)
    (hcond : IsBoolCondFamily E eqs Spec.natName boolN trueN falseN condE)
    (hbr : IsBoolBranchFamily E eqs Spec.natName boolN trueN falseN R br)
    (heager : IsNatEagerFamily E eqs eagerE)
    (hltP : TDE0 E eqs [] ltP ltP (.forallE natE (.forallE natE (.sort .zero))))
    (heqP : TDE0 E eqs [] eqP eqP (.forallE natE (.forallE natE (.sort .zero))))
    (hdecEqR : TDE0 E eqs [] decEqR decEqR
      (.forallE natE (.app (.app R (app2 beqN (.bvar 0) zeroE)) (.app (.app eqP (.bvar 0)) zeroE))))
    (hltSucc : TDE0 E eqs [] ltSucc ltSucc
      (.forallE natE (.forallE natE
        (.app (.app ltP (.bvar 1)) (.app eagerE (app2 addN (.bvar 1) (succE zeroE)))))))
    (hfuelStep : TDE0 E eqs [] fuelStep fuelStep
      (.forallE natE
        (.forallE natE
          (.forallE natE
            (.forallE (.app (.app ltP (.bvar 1)) (succE (.bvar 2)))
              (.forallE (.app (.app R (.const falseN [])) (.app (.app eqP (.bvar 2)) zeroE))
                (.app (.app ltP (app2 divN (.bvar 3) (succE (succE zeroE)))) (.bvar 4))))))))
    (hgo : TDE0 E eqs [] go go
      (.forallE (.forallE (.const boolN []) (.forallE (.const boolN []) (.const boolN [])))
        (.forallE natE
          (.forallE natE
            (.forallE natE
              (.forallE (.app (.app ltP (.bvar 1)) (.bvar 2)) natE))))))
    (hTop : TDE0 E eqs
      [.cdecl natE, .cdecl natE,
       .cdecl (.forallE (.const boolN []) (.forallE (.const boolN []) (.const boolN [])))]
      (.app (.app (.app (.const bwN []) (.bvar 2)) (.bvar 1)) (.bvar 0))
      (.app (.app (.app (.app (.app go (.bvar 2))
        (.app eagerE (app2 addN (.bvar 1) (succE zeroE)))) (.bvar 1)) (.bvar 0))
        (.app (.app ltSucc (.bvar 1)) (.bvar 0)))
      natE)
    (hStep : TDE0 E eqs
      [.cdecl (.app (.app ltP (.bvar 1)) (succE (.bvar 2))),
       .cdecl natE, .cdecl natE, .cdecl natE,
       .cdecl (.forallE (.const boolN []) (.forallE (.const boolN []) (.const boolN [])))]
      (.app (.app (.app (.app (.app go (.bvar 4)) (succE (.bvar 3))) (.bvar 2)) (.bvar 1)) (.bvar 0))
      (.app (.app (.app (.app (.app br (.app (.app eqP (.bvar 2)) zeroE))
        (app2 beqN (.bvar 2) zeroE))
        (.app decEqR (.bvar 2)))
        (.lam (.app (.app R (.const trueN [])) (.app (.app eqP (.bvar 2)) zeroE))
          (.app (.app (.app condE (.app (.app (.bvar 5) (.const falseN [])) (.const trueN []))) (.bvar 2)) zeroE)))
        (.lam (.app (.app R (.const falseN [])) (.app (.app eqP (.bvar 2)) zeroE))
          (.app (.app (.app (.app (.app br (.app (.app eqP (.bvar 2)) zeroE))
            (app2 beqN (.bvar 2) zeroE))
            (.app decEqR (.bvar 2)))
            (.lam (.app (.app R (.const trueN [])) (.app (.app eqP (.bvar 2)) zeroE))
              (.app (.app (.app condE (.app (.app (.bvar 6) (.const trueN [])) (.const falseN []))) (.bvar 4)) zeroE)))
            (.lam (.app (.app R (.const falseN [])) (.app (.app eqP (.bvar 2)) zeroE))
              (.app (.app (.app condE
                (.app (.app (.bvar 6)
                  (app2 beqN (app2 modN (.bvar 4) (succE (succE zeroE))) (succE zeroE)))
                  (app2 beqN (app2 modN (.bvar 3) (succE (succE zeroE))) (succE zeroE))))
                (app2 addN
                  (app2 addN
                    (.app (.app (.app (.app (.app go (.bvar 6)) (.bvar 5))
                      (app2 divN (.bvar 4) (succE (succE zeroE))))
                      (app2 divN (.bvar 3) (succE (succE zeroE))))
                      (.app (.app (.app (.app (.app fuelStep (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1)))
                    (.app (.app (.app (.app (.app go (.bvar 6)) (.bvar 5))
                      (app2 divN (.bvar 4) (succE (succE zeroE))))
                      (app2 divN (.bvar 3) (succE (succE zeroE))))
                      (.app (.app (.app (.app (.app fuelStep (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1))))
                  (succE zeroE)))
                (app2 addN
                  (.app (.app (.app (.app (.app go (.bvar 6)) (.bvar 5))
                    (app2 divN (.bvar 4) (succE (succE zeroE))))
                    (app2 divN (.bvar 3) (succE (succE zeroE))))
                    (.app (.app (.app (.app (.app fuelStep (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1)))
                  (.app (.app (.app (.app (.app go (.bvar 6)) (.bvar 5))
                    (app2 divN (.bvar 4) (succE (succE zeroE))))
                    (app2 divN (.bvar 3) (succE (succE zeroE))))
                    (.app (.app (.app (.app (.app fuelStep (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1)))))))))
      natE) :
    IsNatBitwiseFamily E eqs boolN trueN falseN bwN := by
  have S : Spec.NatLitArith.Setting true .strictNeverZero E eqs 0 .safe := ⟨rfl, hnat, henv, hz, hs⟩
  have hRcl : R.ClosedN 0 := hbr.1
  have hbrcl : br.ClosedN 0 := hbr.2.1
  have hccl : condE.ClosedN 0 := hcond.1
  have heagCl : eagerE.ClosedN 0 := heager.1
  have hltPcl : ltP.ClosedN 0 := (hltP.closedN henv trivial).1
  have heqPcl : eqP.ClosedN 0 := (heqP.closedN henv trivial).1
  have hdecEqcl : decEqR.ClosedN 0 := (hdecEqR.closedN henv trivial).1
  have hltScl : ltSucc.ClosedN 0 := (hltSucc.closedN henv trivial).1
  have hfscl : fuelStep.ClosedN 0 := (hfuelStep.closedN henv trivial).1
  have hgocl : go.ClosedN 0 := (hgo.closedN henv trivial).1
  have h0eq : TDE0 E eqs [] zeroE (litE 0) natE := .symm (S.lit [] 0)
  have h1eq : TDE0 E eqs [] (succE zeroE) (litE 1) natE :=
    .trans (Spec.NatLitArith.app1 hs h0eq) (.symm (S.lit [] 1))
  have h1T : TDE0 E eqs [] (succE zeroE) (succE zeroE) natE := Spec.NatLitArith.app1 hs hz
  have h2eq : TDE0 E eqs [] (succE (succE zeroE)) (litE 2) natE :=
    .trans (Spec.NatLitArith.app1 hs h1eq) (.symm (S.lit [] 2))
  have h2T : TDE0 E eqs [] (succE (succE zeroE)) (succE (succE zeroE)) natE :=
    Spec.NatLitArith.app1 hs h1T
  refine ⟨hnat, hz, hs, fun g fn h00 hgTy hfn => ?_⟩
  have hgcl : g.ClosedN 0 := (hgTy.closedN henv trivial).1
  have hgoG : TDE0 E eqs [] (.app go g) (.app go g)
      (.forallE natE (.forallE natE (.forallE natE (.forallE (.app (.app ltP (.bvar 1)) (.bvar 2)) natE)))) :=
    app_dep hgo hgTy (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_natE, closed_inst hltPcl])
  have hGoEval : ∀ (fuel n m : Nat), n < fuel →
      ∀ (hf : Spec.Expr), TDE0 E eqs [] hf hf (.app (.app ltP (litE n)) (litE fuel)) →
      TDE0 E eqs [] (.app (.app (.app (.app (.app go g) (litE fuel)) (litE n)) (litE m)) hf)
        (litE (Nat.bitwise fn n m)) natE := by
    intro fuel
    induction fuel with
    | zero => intro n _ hn; omega
    | succ f ih =>
        intro n m hnf hf hhf
        have hfCl : hf.ClosedN 0 := (hhf.closedN henv trivial).1
        have hsuccF : TDE0 E eqs [] (litE (f + 1)) (succE (litE f)) natE := S.lit [] (f + 1)
        have hltEq : TDE0 E eqs [] (.app (.app ltP (litE n)) (litE (f + 1)))
            (.app (.app ltP (litE n)) (succE (litE f))) (.sort .zero) :=
          app_closed (by trivial) (app_closed (by trivial) hltP (S.litT [] n)) hsuccF
        have hhfSucc : TDE0 E eqs [] hf hf (.app (.app ltP (litE n)) (succE (litE f))) :=
          .defeqDF hltEq hhf
        have hGoConv : TDE0 E eqs []
            (.app (.app (.app (.app (.app go g) (litE (f + 1))) (litE n)) (litE m)) hf)
            (.app (.app (.app (.app (.app go g) (succE (litE f))) (litE n)) (litE m)) hf) natE := by
          have g1 := app_dep hgoG hsuccF (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, inst_natE, closed_inst hltPcl]; rfl)
          have g2 := app_dep g1 (S.litT [] n) (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, inst_natE, closed_inst hltPcl]; rfl)
          have g3 := app_dep g2 (S.litT [] m) (by simp [Spec.Expr.inst, inst_litE, inst_natE, closed_inst hltPcl]; rfl)
          exact app_dep g3 hhf rfl
        -- Instantiate 5-var `hStep` at `(g, litE f, litE n, litE m, hf)`.
        have hInst : TDE0 E eqs []
            (.app (.app (.app (.app (.app go g) (succE (litE f))) (litE n)) (litE m)) hf)
            (.app (.app (.app (.app (.app br (.app (.app eqP (litE n)) zeroE))
              (app2 beqN (litE n) zeroE))
              (.app decEqR (litE n)))
              (.lam (.app (.app R (.const trueN [])) (.app (.app eqP (litE n)) zeroE))
                (.app (.app (.app condE (.app (.app g (.const falseN [])) (.const trueN []))) (litE m)) zeroE)))
              (.lam (.app (.app R (.const falseN [])) (.app (.app eqP (litE n)) zeroE))
                (.app (.app (.app (.app (.app br (.app (.app eqP (litE m)) zeroE))
                  (app2 beqN (litE m) zeroE))
                  (.app decEqR (litE m)))
                  (.lam (.app (.app R (.const trueN [])) (.app (.app eqP (litE m)) zeroE))
                    (.app (.app (.app condE (.app (.app g (.const trueN [])) (.const falseN []))) (litE n)) zeroE)))
                  (.lam (.app (.app R (.const falseN [])) (.app (.app eqP (litE m)) zeroE))
                    (.app (.app (.app condE
                      (.app (.app g
                        (app2 beqN (app2 modN (litE n) (succE (succE zeroE))) (succE zeroE)))
                        (app2 beqN (app2 modN (litE m) (succE (succE zeroE))) (succE zeroE))))
                      (app2 addN
                        (app2 addN
                          (.app (.app (.app (.app (.app go g) (litE f))
                            (app2 divN (litE n) (succE (succE zeroE))))
                            (app2 divN (litE m) (succE (succE zeroE))))
                            (.app (.app (.app (.app (.app fuelStep (litE f)) (litE n)) (litE m)) hf) (.bvar 1)))
                          (.app (.app (.app (.app (.app go g) (litE f))
                            (app2 divN (litE n) (succE (succE zeroE))))
                            (app2 divN (litE m) (succE (succE zeroE))))
                            (.app (.app (.app (.app (.app fuelStep (litE f)) (litE n)) (litE m)) hf) (.bvar 1))))
                        (succE zeroE)))
                      (app2 addN
                        (.app (.app (.app (.app (.app go g) (litE f))
                          (app2 divN (litE n) (succE (succE zeroE))))
                          (app2 divN (litE m) (succE (succE zeroE))))
                          (.app (.app (.app (.app (.app fuelStep (litE f)) (litE n)) (litE m)) hf) (.bvar 1)))
                        (.app (.app (.app (.app (.app go g) (litE f))
                          (app2 divN (litE n) (succE (succE zeroE))))
                          (app2 divN (litE m) (succE (succE zeroE))))
                          (.app (.app (.app (.app (.app fuelStep (litE f)) (litE n)) (litE m)) hf) (.bvar 1)))))))))
            natE := by
          have h := instDep5 henv hStep hgTy (S.litT [] f) (S.litT [] n) (S.litT [] m)
            (by simpa [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, inst_natE, inst_zeroE, inst_succC, liftN_zero_eq, liftN_natE, liftN_zeroE, liftN_succC, succE, closed_inst hltPcl] using hhfSucc)
          simpa [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, inst_natE, inst_zeroE, inst_succC, liftN_zero_eq, liftN_natE, liftN_zeroE, liftN_succC, app2, succE, zeroE, closed_inst hgocl, closed_inst hbrcl,
            closed_inst hccl, closed_inst heqPcl, closed_inst hdecEqcl, closed_inst hRcl,
            closed_inst hfscl, closed_inst hgcl, closed_inst hfCl, closed_liftN hgcl, closed_liftN hfCl] using h
        have hPn : TDE0 E eqs [] (.app (.app eqP (litE n)) zeroE) (.app (.app eqP (litE n)) zeroE) (.sort .zero) :=
          app_closed (by trivial) (app_closed (by trivial) heqP (S.litT [] n)) hz
        have hPm : TDE0 E eqs [] (.app (.app eqP (litE m)) zeroE) (.app (.app eqP (litE m)) zeroE) (.sort .zero) :=
          app_closed (by trivial) (app_closed (by trivial) heqP (S.litT [] m)) hz
        have hrDecN : TDE0 E eqs [] (.app decEqR (litE n)) (.app decEqR (litE n))
            (.app (.app R (app2 beqN (litE n) zeroE)) (.app (.app eqP (litE n)) zeroE)) :=
          app_dep hdecEqR (S.litT [] n) (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, app2, zeroE, closed_inst hRcl, closed_inst heqPcl])
        have hrDecM : TDE0 E eqs [] (.app decEqR (litE m)) (.app decEqR (litE m))
            (.app (.app R (app2 beqN (litE m) zeroE)) (.app (.app eqP (litE m)) zeroE)) :=
          app_dep hdecEqR (S.litT [] m) (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, app2, zeroE, closed_inst hRcl, closed_inst heqPcl])
        have hDomTn : TDE0 E eqs [] (.app (.app R (.const trueN [])) (.app (.app eqP (litE n)) zeroE))
            (.app (.app R (.const trueN [])) (.app (.app eqP (litE n)) zeroE)) (.sort .zero) :=
          app_closed (by trivial) (app_closed (by trivial) hbr.2.2.2.2.1 hbr.2.2.1) hPn
        have hDomFn : TDE0 E eqs [] (.app (.app R (.const falseN [])) (.app (.app eqP (litE n)) zeroE))
            (.app (.app R (.const falseN [])) (.app (.app eqP (litE n)) zeroE)) (.sort .zero) :=
          app_closed (by trivial) (app_closed (by trivial) hbr.2.2.2.2.1 hbr.2.2.2.1) hPn
        have hDomTm : TDE0 E eqs [] (.app (.app R (.const trueN [])) (.app (.app eqP (litE m)) zeroE))
            (.app (.app R (.const trueN [])) (.app (.app eqP (litE m)) zeroE)) (.sort .zero) :=
          app_closed (by trivial) (app_closed (by trivial) hbr.2.2.2.2.1 hbr.2.2.1) hPm
        have hDomFm : TDE0 E eqs [] (.app (.app R (.const falseN [])) (.app (.app eqP (litE m)) zeroE))
            (.app (.app R (.const falseN [])) (.app (.app eqP (litE m)) zeroE)) (.sort .zero) :=
          app_closed (by trivial) (app_closed (by trivial) hbr.2.2.2.2.1 hbr.2.2.2.1) hPm
        have hcondFT : TDE0 E eqs []
            (.app (.app (.app condE (.app (.app g (.const falseN [])) (.const trueN []))) (litE m)) zeroE)
            (.app (.app (.app condE (.app (.app g (.const falseN [])) (.const trueN []))) (litE m)) zeroE) natE :=
          app_closed (by trivial) (app_closed (by trivial) (app_closed (by trivial) hcond.2.2.2.1
            (app_closed (by trivial) (app_closed (by trivial) hgTy hcond.2.2.1) hcond.2.1))
            (S.litT [] m)) hz
        have hcondTF : TDE0 E eqs []
            (.app (.app (.app condE (.app (.app g (.const trueN [])) (.const falseN []))) (litE n)) zeroE)
            (.app (.app (.app condE (.app (.app g (.const trueN [])) (.const falseN []))) (litE n)) zeroE) natE :=
          app_closed (by trivial) (app_closed (by trivial) (app_closed (by trivial) hcond.2.2.2.1
            (app_closed (by trivial) (app_closed (by trivial) hgTy hcond.2.1) hcond.2.2.1))
            (S.litT [] n)) hz
        have hdivNT : TDE0 E eqs [] (app2 divN (litE n) (succE (succE zeroE)))
            (app2 divN (litE n) (succE (succE zeroE))) natE :=
          Spec.NatLitArith.app2_congr hdiv.1 (S.litT [] n) h2T
        have hdivMT : TDE0 E eqs [] (app2 divN (litE m) (succE (succE zeroE)))
            (app2 divN (litE m) (succE (succE zeroE))) natE :=
          Spec.NatLitArith.app2_congr hdiv.1 (S.litT [] m) h2T
        have hbit1T : TDE0 E eqs [] (app2 beqN (app2 modN (litE n) (succE (succE zeroE))) (succE zeroE))
            (app2 beqN (app2 modN (litE n) (succE (succE zeroE))) (succE zeroE)) (.const boolN []) :=
          Spec.NatLitArith.app2_congr hbeq.1 (Spec.NatLitArith.app2_congr hmod.1 (S.litT [] n) h2T) h1T
        have hbit2T : TDE0 E eqs [] (app2 beqN (app2 modN (litE m) (succE (succE zeroE))) (succE zeroE))
            (app2 beqN (app2 modN (litE m) (succE (succE zeroE))) (succE zeroE)) (.const boolN []) :=
          Spec.NatLitArith.app2_congr hbeq.1 (Spec.NatLitArith.app2_congr hmod.1 (S.litT [] m) h2T) h1T
        have hgb12T : TDE0 E eqs []
            (.app (.app g (app2 beqN (app2 modN (litE n) (succE (succE zeroE))) (succE zeroE)))
              (app2 beqN (app2 modN (litE m) (succE (succE zeroE))) (succE zeroE)))
            (.app (.app g (app2 beqN (app2 modN (litE n) (succE (succE zeroE))) (succE zeroE)))
              (app2 beqN (app2 modN (litE m) (succE (succE zeroE))) (succE zeroE))) (.const boolN []) :=
          app_closed (by trivial) (app_closed (by trivial) hgTy hbit1T) hbit2T
        have hfs4 : TDE0 E eqs []
            (.app (.app (.app (.app fuelStep (litE f)) (litE n)) (litE m)) hf)
            (.app (.app (.app (.app fuelStep (litE f)) (litE n)) (litE m)) hf)
            (.forallE (.app (.app R (.const falseN [])) (.app (.app eqP (litE n)) zeroE))
              (.app (.app ltP (app2 divN (litE n) (succE (succE zeroE)))) (litE f))) := by
          have f1 := app_dep hfuelStep (S.litT [] f) (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, inst_natE, inst_succC, app2, succE, zeroE, closed_inst hRcl, closed_inst hltPcl, closed_inst heqPcl]; rfl)
          have f2 := app_dep f1 (S.litT [] n) (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, inst_natE, inst_succC, closed_inst hRcl, closed_inst hltPcl, closed_inst heqPcl]; rfl)
          have f3 := app_dep f2 (S.litT [] m) (by simp [Spec.Expr.inst, inst_litE, inst_succC, closed_inst hRcl, closed_inst hltPcl, closed_inst heqPcl]; rfl)
          exact app_dep f3 hhfSucc (by simp [Spec.Expr.inst, inst_litE, inst_succC, app2, succE, zeroE, closed_inst hRcl, closed_inst hltPcl, closed_inst heqPcl])
        have hgoDiv : TDE0 E eqs []
            (.app (.app (.app (.app go g) (litE f)) (app2 divN (litE n) (succE (succE zeroE))))
              (app2 divN (litE m) (succE (succE zeroE))))
            (.app (.app (.app (.app go g) (litE f)) (app2 divN (litE n) (succE (succE zeroE))))
              (app2 divN (litE m) (succE (succE zeroE))))
            (.forallE (.app (.app ltP (app2 divN (litE n) (succE (succE zeroE)))) (litE f)) natE) := by
          have g1 := app_dep hgoG (S.litT [] f) (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, inst_natE, closed_inst hltPcl]; rfl)
          have g2 := app_dep g1 hdivNT (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, inst_natE, closed_inst hltPcl]; rfl)
          exact app_dep g2 hdivMT (by simp [Spec.Expr.inst, inst_litE, inst_natE, closed_inst hltPcl]; rfl)
        have htBodyN : TDE0 E eqs [.cdecl (.app (.app R (.const trueN [])) (.app (.app eqP (litE n)) zeroE))]
            (.app (.app (.app condE (.app (.app g (.const falseN [])) (.const trueN []))) (litE m)) zeroE)
            (.app (.app (.app condE (.app (.app g (.const falseN [])) (.const trueN []))) (litE m)) zeroE) natE :=
          hcondFT.weak0 henv _
        have htLamN := Spec.TypedDefEq.lamDF hDomTn htBodyN
        -- Type the inner `m = 0` branch inside `[.cdecl DomFn]`.
        let bodyN : Spec.Expr :=
          (.app (.app (.app (.app (.app br (.app (.app eqP (litE m)) zeroE))
            (app2 beqN (litE m) zeroE))
            (.app decEqR (litE m)))
            (.lam (.app (.app R (.const trueN [])) (.app (.app eqP (litE m)) zeroE))
              (.app (.app (.app condE (.app (.app g (.const trueN [])) (.const falseN []))) (litE n)) zeroE)))
            (.lam (.app (.app R (.const falseN [])) (.app (.app eqP (litE m)) zeroE))
              (.app (.app (.app condE
                (.app (.app g
                  (app2 beqN (app2 modN (litE n) (succE (succE zeroE))) (succE zeroE)))
                  (app2 beqN (app2 modN (litE m) (succE (succE zeroE))) (succE zeroE))))
                (app2 addN
                  (app2 addN
                    (.app (.app (.app (.app (.app go g) (litE f))
                      (app2 divN (litE n) (succE (succE zeroE))))
                      (app2 divN (litE m) (succE (succE zeroE))))
                      (.app (.app (.app (.app (.app fuelStep (litE f)) (litE n)) (litE m)) hf) (.bvar 1)))
                    (.app (.app (.app (.app (.app go g) (litE f))
                      (app2 divN (litE n) (succE (succE zeroE))))
                      (app2 divN (litE m) (succE (succE zeroE))))
                      (.app (.app (.app (.app (.app fuelStep (litE f)) (litE n)) (litE m)) hf) (.bvar 1))))
                  (succE zeroE)))
                (app2 addN
                  (.app (.app (.app (.app (.app go g) (litE f))
                    (app2 divN (litE n) (succE (succE zeroE))))
                    (app2 divN (litE m) (succE (succE zeroE))))
                    (.app (.app (.app (.app (.app fuelStep (litE f)) (litE n)) (litE m)) hf) (.bvar 1)))
                  (.app (.app (.app (.app (.app go g) (litE f))
                    (app2 divN (litE n) (succE (succE zeroE))))
                    (app2 divN (litE m) (succE (succE zeroE))))
                    (.app (.app (.app (.app (.app fuelStep (litE f)) (litE n)) (litE m)) hf) (.bvar 1)))))))
        have heBodyN : TDE0 E eqs [.cdecl (.app (.app R (.const falseN [])) (.app (.app eqP (litE n)) zeroE))]
            bodyN bodyN natE := by
          let Γ1 := [Spec.LocalDecl.cdecl (.app (.app R (.const falseN [])) (.app (.app eqP (litE n)) zeroE))]
          let Γ2 := Spec.LocalDecl.cdecl (.app (.app R (.const falseN [])) (.app (.app eqP (litE m)) zeroE)) :: Γ1
          have hb1 : TDE0 E eqs Γ2 (.bvar 1) (.bvar 1)
              (.app (.app R (.const falseN [])) (.app (.app eqP (litE n)) zeroE)) := by
            have h := Spec.TypedDefEq.bvar (ext := true) (pg := .strictNeverZero) (E := E) (eqs := eqs)
              (U := 0) (safety := .safe) (Γ := Γ2) (.succ .zeroC)
            simpa only [Spec.Expr.lift, (hDomFn.closedN henv trivial).1.liftN_eq (Nat.zero_le _)] using h
          have hfs2 : TDE0 E eqs Γ2
              (.app (.app (.app (.app (.app fuelStep (litE f)) (litE n)) (litE m)) hf) (.bvar 1))
              (.app (.app (.app (.app (.app fuelStep (litE f)) (litE n)) (litE m)) hf) (.bvar 1))
              (.app (.app ltP (app2 divN (litE n) (succE (succE zeroE)))) (litE f)) :=
            app_closed (by exact ⟨⟨hltPcl, ⟨⟨trivial, trivial⟩, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩, trivial⟩)
              (hfs4.weak0 henv Γ2) hb1
          have hr2 : TDE0 E eqs Γ2
              (.app (.app (.app (.app (.app go g) (litE f))
                (app2 divN (litE n) (succE (succE zeroE))))
                (app2 divN (litE m) (succE (succE zeroE))))
                (.app (.app (.app (.app (.app fuelStep (litE f)) (litE n)) (litE m)) hf) (.bvar 1)))
              (.app (.app (.app (.app (.app go g) (litE f))
                (app2 divN (litE n) (succE (succE zeroE))))
                (app2 divN (litE m) (succE (succE zeroE))))
                (.app (.app (.app (.app (.app fuelStep (litE f)) (litE n)) (litE m)) hf) (.bvar 1)))
              natE :=
            app_closed (by trivial) (hgoDiv.weak0 henv Γ2) hfs2
          have hrr2 : TDE0 E eqs Γ2 (app2 addN _ _) (app2 addN _ _) natE :=
            app_closed (by trivial) (app_closed (by trivial) (hadd.1.weak0 henv Γ2) hr2) hr2
          have hrr12 : TDE0 E eqs Γ2 (app2 addN _ (succE zeroE)) (app2 addN _ (succE zeroE)) natE :=
            app_closed (by trivial) (app_closed (by trivial) (hadd.1.weak0 henv Γ2) hrr2) (h1T.weak0 henv Γ2)
          have hElse2 : TDE0 E eqs Γ2 _ _ natE :=
            app_closed (by trivial) (app_closed (by trivial) (app_closed (by trivial)
              (hcond.2.2.2.1.weak0 henv Γ2) (hgb12T.weak0 henv Γ2)) hrr12) hrr2
          have hTm1 : TDE0 E eqs Γ1 _ _ (.forallE (.app (.app R (.const trueN [])) (.app (.app eqP (litE m)) zeroE)) natE) :=
            .lamDF (hDomTm.weak0 henv Γ1) (hcondTF.weak0 henv _)
          have hEm1 : TDE0 E eqs Γ1 _ _ (.forallE (.app (.app R (.const falseN [])) (.app (.app eqP (litE m)) zeroE)) natE) :=
            .lamDF (hDomFm.weak0 henv Γ1) hElse2
          have hPmcl : (Spec.Expr.app (.app eqP (litE m)) zeroE).ClosedN 0 := (hPm.closedN henv trivial).1
          have b1 := app_dep (hbr.2.2.2.2.2.1.weak0 henv Γ1) (hPm.weak0 henv Γ1)
            (by simp [Spec.Expr.inst, Spec.Expr.instVar, closed_inst hRcl, hPmcl.liftN_eq (Nat.zero_le _)]; rfl)
          have b2 := app_dep b1 ((Spec.NatLitArith.app2_congr hbeq.1 (S.litT [] m) hz).weak0 henv Γ1)
            (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, inst_zeroE, liftN_zero_eq, closed_inst hRcl, closed_inst heqPcl]; rfl)
          have b3 := app_dep b2 (hrDecM.weak0 henv Γ1)
            (by simp [Spec.Expr.inst, inst_litE, inst_zeroE, closed_inst hRcl, closed_inst heqPcl]; rfl)
          have b4 := app_dep b3 hTm1
            (by simp [Spec.Expr.inst, inst_litE, inst_zeroE, closed_inst hRcl, closed_inst heqPcl]; rfl)
          exact app_dep b4 hEm1 rfl
        have heLamN := Spec.TypedDefEq.lamDF hDomFn heBodyN
        have hbeqNZ : TDE0 E eqs [] (app2 beqN (litE n) zeroE)
            (.const (if Nat.beq n 0 then trueN else falseN) []) (.const boolN []) :=
          .trans (Spec.NatLitArith.app2_congr hbeq.1 (S.litT [] n) h0eq) (hbeq.2 0 [] n 0)
        cases n with
        | zero =>
            simp only [Nat.beq, ↓reduceIte] at hbeqNZ
            obtain ⟨hrTrueN, hBrEqN⟩ := hbr.eval_true henv hPn hbeqNZ hrDecN htLamN heLamN
            have hBetaN := Spec.TypedDefEq.beta htBodyN hrTrueN
            simp only [Spec.Expr.inst, inst_litE, inst_zeroE, inst_natE, closed_inst hccl, closed_inst hgcl] at hBetaN
            have hCondFT := hcond.eval_bool (hfn false true) (S.litT [] m) hz
            have hFinal : TDE0 E eqs [] (if fn false true then litE m else zeroE)
                (litE (Nat.bitwise fn 0 m)) natE := by
              rw [bitwise_zero_left' h00]
              cases fn false true <;> [exact h0eq; exact S.litT [] m]
            exact .trans hGoConv (.trans hInst (.trans hBrEqN (.trans hBetaN (.trans hCondFT hFinal))))
        | succ n' =>
            simp only [Nat.beq, Bool.false_eq_true, ↓reduceIte] at hbeqNZ
            obtain ⟨hrFalseN, hBrEqN⟩ := hbr.eval_false henv hPn hbeqNZ hrDecN htLamN heLamN
            have hBetaN : TDE0 E eqs []
                (.app (.lam (.app (.app R (.const falseN [])) (.app (.app eqP (litE (n' + 1))) zeroE)) bodyN)
                  (.app decEqR (litE (n' + 1))))
                (.app (.app (.app (.app (.app br (.app (.app eqP (litE m)) zeroE))
                  (app2 beqN (litE m) zeroE))
                  (.app decEqR (litE m)))
                  (.lam (.app (.app R (.const trueN [])) (.app (.app eqP (litE m)) zeroE))
                    (.app (.app (.app condE (.app (.app g (.const trueN [])) (.const falseN []))) (litE (n' + 1))) zeroE)))
                  (.lam (.app (.app R (.const falseN [])) (.app (.app eqP (litE m)) zeroE))
                    (.app (.app (.app condE
                      (.app (.app g
                        (app2 beqN (app2 modN (litE (n' + 1)) (succE (succE zeroE))) (succE zeroE)))
                        (app2 beqN (app2 modN (litE m) (succE (succE zeroE))) (succE zeroE))))
                      (app2 addN
                        (app2 addN
                          (.app (.app (.app (.app (.app go g) (litE f))
                            (app2 divN (litE (n' + 1)) (succE (succE zeroE))))
                            (app2 divN (litE m) (succE (succE zeroE))))
                            (.app (.app (.app (.app (.app fuelStep (litE f)) (litE (n' + 1))) (litE m)) hf)
                              (.app decEqR (litE (n' + 1)))))
                          (.app (.app (.app (.app (.app go g) (litE f))
                            (app2 divN (litE (n' + 1)) (succE (succE zeroE))))
                            (app2 divN (litE m) (succE (succE zeroE))))
                            (.app (.app (.app (.app (.app fuelStep (litE f)) (litE (n' + 1))) (litE m)) hf)
                              (.app decEqR (litE (n' + 1))))))
                        (succE zeroE)))
                      (app2 addN
                        (.app (.app (.app (.app (.app go g) (litE f))
                          (app2 divN (litE (n' + 1)) (succE (succE zeroE))))
                          (app2 divN (litE m) (succE (succE zeroE))))
                          (.app (.app (.app (.app (.app fuelStep (litE f)) (litE (n' + 1))) (litE m)) hf)
                            (.app decEqR (litE (n' + 1)))))
                        (.app (.app (.app (.app (.app go g) (litE f))
                          (app2 divN (litE (n' + 1)) (succE (succE zeroE))))
                          (app2 divN (litE m) (succE (succE zeroE))))
                          (.app (.app (.app (.app (.app fuelStep (litE f)) (litE (n' + 1))) (litE m)) hf)
                            (.app decEqR (litE (n' + 1))))))))) natE := by
              have hb := Spec.TypedDefEq.beta heBodyN hrFalseN
              simpa [bodyN, Spec.Expr.inst, Spec.Expr.instVar, Spec.Expr.liftN, inst_litE, liftN_litE, inst_natE, inst_zeroE, inst_succC, liftN_zero_eq, liftN_natE, liftN_zeroE, liftN_succC, app2, succE, zeroE, closed_inst hbrcl, closed_inst heqPcl,
                closed_inst hdecEqcl, closed_liftN hdecEqcl, closed_inst hRcl, closed_inst hccl, closed_inst hgcl,
                closed_inst hgocl, closed_inst hfscl, closed_inst hfCl] using hb
            have hfsRes : TDE0 E eqs []
                (.app (.app (.app (.app (.app fuelStep (litE f)) (litE (n' + 1))) (litE m)) hf)
                  (.app decEqR (litE (n' + 1))))
                (.app (.app (.app (.app (.app fuelStep (litE f)) (litE (n' + 1))) (litE m)) hf)
                  (.app decEqR (litE (n' + 1))))
                (.app (.app ltP (app2 divN (litE (n' + 1)) (succE (succE zeroE)))) (litE f)) :=
              app_closed (by exact ⟨⟨hltPcl, ⟨⟨trivial, trivial⟩, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩, trivial⟩) hfs4 hrFalseN
            have hr0 : TDE0 E eqs []
                (.app (.app (.app (.app (.app go g) (litE f))
                  (app2 divN (litE (n' + 1)) (succE (succE zeroE))))
                  (app2 divN (litE m) (succE (succE zeroE))))
                  (.app (.app (.app (.app (.app fuelStep (litE f)) (litE (n' + 1))) (litE m)) hf)
                    (.app decEqR (litE (n' + 1)))))
                (.app (.app (.app (.app (.app go g) (litE f))
                  (app2 divN (litE (n' + 1)) (succE (succE zeroE))))
                  (app2 divN (litE m) (succE (succE zeroE))))
                  (.app (.app (.app (.app (.app fuelStep (litE f)) (litE (n' + 1))) (litE m)) hf)
                    (.app decEqR (litE (n' + 1))))) natE :=
              app_closed (by trivial) hgoDiv hfsRes
            have hrr0 := Spec.NatLitArith.app2_congr hadd.1 hr0 hr0
            have hrr10 := Spec.NatLitArith.app2_congr hadd.1 hrr0 h1T
            have hInner0 : TDE0 E eqs [] _ _ natE :=
              app_closed (by trivial) (app_closed (by trivial) (app_closed (by trivial) hcond.2.2.2.1 hgb12T) hrr10) hrr0
            have htBodyM : TDE0 E eqs [.cdecl (.app (.app R (.const trueN [])) (.app (.app eqP (litE m)) zeroE))]
                _ _ natE := hcondTF.weak0 henv _
            have htLamM := Spec.TypedDefEq.lamDF hDomTm htBodyM
            have heBodyM : TDE0 E eqs [.cdecl (.app (.app R (.const falseN [])) (.app (.app eqP (litE m)) zeroE))]
                _ _ natE := hInner0.weak0 henv _
            have heLamM := Spec.TypedDefEq.lamDF hDomFm heBodyM
            have hbeqMZ : TDE0 E eqs [] (app2 beqN (litE m) zeroE)
                (.const (if Nat.beq m 0 then trueN else falseN) []) (.const boolN []) :=
              .trans (Spec.NatLitArith.app2_congr hbeq.1 (S.litT [] m) h0eq) (hbeq.2 0 [] m 0)
            cases m with
            | zero =>
                simp only [Nat.beq, ↓reduceIte] at hbeqMZ
                obtain ⟨hrTrueM, hBrEqM⟩ := hbr.eval_true henv hPm hbeqMZ hrDecM htLamM heLamM
                have hBetaM := Spec.TypedDefEq.beta htBodyM hrTrueM
                simp only [Spec.Expr.inst, inst_litE, inst_zeroE, inst_natE, closed_inst hccl, closed_inst hgcl] at hBetaM
                have hCondTF := hcond.eval_bool (hfn true false) (S.litT [] (n' + 1)) hz
                have hFinal : TDE0 E eqs [] (if fn true false then litE (n' + 1) else zeroE)
                    (litE (Nat.bitwise fn (n' + 1) 0)) natE := by
                  rw [bitwise_zero_right' h00]
                  cases fn true false <;> [exact h0eq; exact S.litT [] (n' + 1)]
                exact .trans hGoConv (.trans hInst (.trans hBrEqN (.trans hBetaN (.trans hBrEqM (.trans hBetaM (.trans hCondTF hFinal))))))
            | succ m' =>
                simp only [Nat.beq, Bool.false_eq_true, ↓reduceIte] at hbeqMZ
                obtain ⟨hrFalseM, hBrEqM⟩ := hbr.eval_false henv hPm hbeqMZ hrDecM htLamM heLamM
                have hBetaM := Spec.TypedDefEq.beta heBodyM hrFalseM
                rw [(hInner0.closedN henv trivial).1.inst_eq' _ 0, inst_natE] at hBetaM
                have hdivNEq : TDE0 E eqs [] (app2 divN (litE (n' + 1)) (succE (succE zeroE))) (litE ((n' + 1) / 2)) natE :=
                  .trans (Spec.NatLitArith.app2_congr hdiv.1 (S.litT [] (n' + 1)) h2eq) (hdiv.2 0 [] (n' + 1) 2)
                have hdivMEq : TDE0 E eqs [] (app2 divN (litE (m' + 1)) (succE (succE zeroE))) (litE ((m' + 1) / 2)) natE :=
                  .trans (Spec.NatLitArith.app2_congr hdiv.1 (S.litT [] (m' + 1)) h2eq) (hdiv.2 0 [] (m' + 1) 2)
                have hltDivEq : TDE0 E eqs []
                    (.app (.app ltP (app2 divN (litE (n' + 1)) (succE (succE zeroE)))) (litE f))
                    (.app (.app ltP (litE ((n' + 1) / 2))) (litE f)) (.sort .zero) :=
                  app_closed (by trivial) (app_closed (by trivial) hltP hdivNEq) (S.litT [] f)
                have hfsRes' : TDE0 E eqs [] _ _ (.app (.app ltP (litE ((n' + 1) / 2))) (litE f)) :=
                  .defeqDF hltDivEq hfsRes
                have hGoDivConv : TDE0 E eqs []
                    (.app (.app (.app (.app (.app go g) (litE f))
                      (app2 divN (litE (n' + 1)) (succE (succE zeroE))))
                      (app2 divN (litE (m' + 1)) (succE (succE zeroE))))
                      (.app (.app (.app (.app (.app fuelStep (litE f)) (litE (n' + 1))) (litE (m' + 1))) hf)
                        (.app decEqR (litE (n' + 1)))))
                    (.app (.app (.app (.app (.app go g) (litE f))
                      (litE ((n' + 1) / 2))) (litE ((m' + 1) / 2)))
                      (.app (.app (.app (.app (.app fuelStep (litE f)) (litE (n' + 1))) (litE (m' + 1))) hf)
                        (.app decEqR (litE (n' + 1))))) natE := by
                  have g1 := app_dep hgoG (S.litT [] f) (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, inst_natE, closed_inst hltPcl]; rfl)
                  have g2 := app_dep g1 hdivNEq (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, inst_natE, closed_inst hltPcl]; rfl)
                  have g3 := app_dep g2 hdivMEq (by simp [Spec.Expr.inst, inst_litE, inst_natE, closed_inst hltPcl]; rfl)
                  exact app_dep g3 hfsRes rfl
                have hIH := ih ((n' + 1) / 2) ((m' + 1) / 2) (by omega) _ hfsRes'
                have hrEq : TDE0 E eqs [] _ (litE (Nat.bitwise fn ((n' + 1) / 2) ((m' + 1) / 2))) natE :=
                  .trans hGoDivConv hIH
                have hb1Eq : TDE0 E eqs []
                    (app2 beqN (app2 modN (litE (n' + 1)) (succE (succE zeroE))) (succE zeroE))
                    (boolConst trueN falseN (decide ((n' + 1) % 2 = 1))) (.const boolN []) := by
                  have hm2 := Spec.TypedDefEq.trans (Spec.NatLitArith.app2_congr hmod.1 (S.litT [] (n' + 1)) h2eq) (hmod.2 0 [] (n' + 1) 2)
                  have hb := Spec.TypedDefEq.trans (Spec.NatLitArith.app2_congr hbeq.1 hm2 h1eq) (hbeq.2 0 [] ((n' + 1) % 2) 1)
                  have hdec : Nat.beq ((n' + 1) % 2) 1 = decide ((n' + 1) % 2 = 1) := by
                    cases h : decide ((n' + 1) % 2 = 1) with
                    | true => exact Nat.beq_eq.mpr (of_decide_eq_true h)
                    | false =>
                        cases h2 : Nat.beq ((n' + 1) % 2) 1 with
                        | false => rfl
                        | true => exact absurd (decide_eq_true (Nat.eq_of_beq_eq_true h2)) (by rw [h]; decide)
                  simpa only [hdec, boolConst] using hb
                have hb2Eq : TDE0 E eqs []
                    (app2 beqN (app2 modN (litE (m' + 1)) (succE (succE zeroE))) (succE zeroE))
                    (boolConst trueN falseN (decide ((m' + 1) % 2 = 1))) (.const boolN []) := by
                  have hm2 := Spec.TypedDefEq.trans (Spec.NatLitArith.app2_congr hmod.1 (S.litT [] (m' + 1)) h2eq) (hmod.2 0 [] (m' + 1) 2)
                  have hb := Spec.TypedDefEq.trans (Spec.NatLitArith.app2_congr hbeq.1 hm2 h1eq) (hbeq.2 0 [] ((m' + 1) % 2) 1)
                  have hdec : Nat.beq ((m' + 1) % 2) 1 = decide ((m' + 1) % 2 = 1) := by
                    cases h : decide ((m' + 1) % 2 = 1) with
                    | true => exact Nat.beq_eq.mpr (of_decide_eq_true h)
                    | false =>
                        cases h2 : Nat.beq ((m' + 1) % 2) 1 with
                        | false => rfl
                        | true => exact absurd (decide_eq_true (Nat.eq_of_beq_eq_true h2)) (by rw [h]; decide)
                  simpa only [hdec, boolConst] using hb
                have hgBitEq : TDE0 E eqs []
                    (.app (.app g
                      (app2 beqN (app2 modN (litE (n' + 1)) (succE (succE zeroE))) (succE zeroE)))
                      (app2 beqN (app2 modN (litE (m' + 1)) (succE (succE zeroE))) (succE zeroE)))
                    (boolConst trueN falseN (fn (decide ((n' + 1) % 2 = 1)) (decide ((m' + 1) % 2 = 1))))
                    (.const boolN []) :=
                  .trans (app_closed (by trivial) (app_closed (by trivial) hgTy hb1Eq) hb2Eq)
                    (hfn (decide ((n' + 1) % 2 = 1)) (decide ((m' + 1) % 2 = 1)))
                have hCondRes := hcond.eval_bool hgBitEq hrr10 hrr0
                set rv := Nat.bitwise fn ((n' + 1) / 2) ((m' + 1) / 2)
                have hrrVal := Spec.TypedDefEq.trans (Spec.NatLitArith.app2_congr hadd.1 hrEq hrEq) (hadd.2 0 [] rv rv)
                rw [← Nat.two_mul] at hrrVal
                have hrr1Val := Spec.TypedDefEq.trans (Spec.NatLitArith.app2_congr hadd.1 hrrVal h1eq) (hadd.2 0 [] (2 * rv) 1)
                rw [bitwise_pos_pos h00]
                cases hbv : fn (decide ((n' + 1) % 2 = 1)) (decide ((m' + 1) % 2 = 1)) with
                | true =>
                    simp only [hbv, ↓reduceIte] at hCondRes ⊢
                    exact .trans hGoConv (.trans hInst (.trans hBrEqN (.trans hBetaN
                      (.trans hBrEqM (.trans hBetaM (.trans hCondRes hrr1Val))))))
                | false =>
                    simp only [hbv, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hCondRes ⊢
                    exact .trans hGoConv (.trans hInst (.trans hBrEqN (.trans hBetaN
                      (.trans hBrEqM (.trans hBetaM (.trans hCondRes hrrVal))))))
  intro n m
  have hInstTop : TDE0 E eqs []
      (.app (.app (.app (.const bwN []) g) (litE n)) (litE m))
      (.app (.app (.app (.app (.app go g) (.app eagerE (app2 addN (litE n) (succE zeroE)))) (litE n)) (litE m))
        (.app (.app ltSucc (litE n)) (litE m)))
      natE := by
    have h := instDep3 henv hTop hgTy (S.litT [] n) (S.litT [] m)
    simpa [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, inst_natE, inst_zeroE, inst_succC, liftN_zero_eq, liftN_natE, liftN_zeroE, liftN_succC, app2, succE, zeroE, closed_inst hgocl, closed_inst heagCl,
      closed_inst hltScl, closed_inst hgcl, closed_liftN hgcl] using h
  have hAdd1 : TDE0 E eqs [] (app2 addN (litE n) (succE zeroE)) (litE (n + 1)) natE :=
    .trans (Spec.NatLitArith.app2_congr hadd.1 (S.litT [] n) h1eq) (hadd.2 0 [] n 1)
  have hEagEq : TDE0 E eqs [] (.app eagerE (app2 addN (litE n) (succE zeroE))) (litE (n + 1)) natE :=
    .trans (app_closed (by trivial) heager.2.1 hAdd1) (heager.2.2 (n + 1) (S.litT [] (n + 1)))
  have hltSuccNM : TDE0 E eqs [] (.app (.app ltSucc (litE n)) (litE m)) (.app (.app ltSucc (litE n)) (litE m))
      (.app (.app ltP (litE n)) (.app eagerE (app2 addN (litE n) (succE zeroE)))) := by
    have l1 := app_dep hltSucc (S.litT [] n) (by simp [Spec.Expr.inst, Spec.Expr.instVar, liftN_litE, inst_natE, inst_succC, app2, succE, zeroE, closed_inst hltPcl, closed_inst heagCl]; rfl)
    exact app_dep l1 (S.litT [] m) (by simp [Spec.Expr.inst, inst_litE, inst_succC, app2, succE, zeroE, closed_inst hltPcl, closed_inst heagCl])
  have hltEagEq : TDE0 E eqs []
      (.app (.app ltP (litE n)) (.app eagerE (app2 addN (litE n) (succE zeroE))))
      (.app (.app ltP (litE n)) (litE (n + 1))) (.sort .zero) :=
    app_closed (by trivial) (app_closed (by trivial) hltP (S.litT [] n)) hEagEq
  have hltSuccNM' : TDE0 E eqs [] _ _ (.app (.app ltP (litE n)) (litE (n + 1))) :=
    .defeqDF hltEagEq hltSuccNM
  have hGoFuelConv : TDE0 E eqs []
      (.app (.app (.app (.app (.app go g) (.app eagerE (app2 addN (litE n) (succE zeroE)))) (litE n)) (litE m))
        (.app (.app ltSucc (litE n)) (litE m)))
      (.app (.app (.app (.app (.app go g) (litE (n + 1))) (litE n)) (litE m))
        (.app (.app ltSucc (litE n)) (litE m))) natE := by
    have hEagTermCl : (Spec.Expr.app eagerE (app2 addN (litE n) (succE zeroE))).ClosedN 0 :=
      (hEagEq.closedN henv trivial).1
    have g1 := app_dep hgoG hEagEq (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_natE, closed_inst hltPcl, closed_liftN hEagTermCl]; rfl)
    have g2 := app_dep g1 (S.litT [] n) (by simp [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, inst_natE, inst_succC, app2, succE, zeroE, closed_inst hltPcl, closed_inst heagCl]; rfl)
    have g3 := app_dep g2 (S.litT [] m) (by simp [Spec.Expr.inst, inst_litE, inst_natE, inst_succC, closed_inst hltPcl, closed_inst heagCl]; rfl)
    exact app_dep g3 hltSuccNM rfl
  exact .trans hInstTop (.trans hGoFuelConv (hGoEval (n + 1) n m (by omega) _ hltSuccNM'))

/-- Shared soundness helper for `mkNatLand`, `mkNatLor`, and `mkNatXor`. -/
theorem mkNatBitwiseOp_family {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {boolN trueN falseN bwN opN : Lean.Name} {g : Spec.Expr} {fn : Bool → Bool → Bool}
    (henv : Spec.EnvClosed E eqs)
    (hbw : IsNatBitwiseFamily E eqs boolN trueN falseN bwN)
    (h00 : fn false false = false := by rfl)
    (hgTy : TDE0 E eqs [] g g (.forallE (.const boolN []) (.forallE (.const boolN []) (.const boolN []))))
    (hff : TDE0 E eqs [] (.app (.app g (.const falseN [])) (.const falseN [])) (boolConst trueN falseN (fn false false)) (.const boolN []))
    (hft : TDE0 E eqs [] (.app (.app g (.const falseN [])) (.const trueN [])) (boolConst trueN falseN (fn false true)) (.const boolN []))
    (htf : TDE0 E eqs [] (.app (.app g (.const trueN [])) (.const falseN [])) (boolConst trueN falseN (fn true false)) (.const boolN []))
    (htt : TDE0 E eqs [] (.app (.app g (.const trueN [])) (.const trueN [])) (boolConst trueN falseN (fn true true)) (.const boolN []))
    (hopTy : TDE0 E eqs [] (.const opN []) (.const opN []) (binTy natE))
    (hopEq : TDE0 E eqs [.cdecl natE, .cdecl natE]
      (app2 opN (.bvar 1) (.bvar 0)) (.app (.app (.app (.const bwN []) g) (.bvar 1)) (.bvar 0)) natE) :
    TDE0 E eqs [] (.const opN []) (.const opN []) (binTy natE) ∧
    ∀ (U : Nat) (Γ : List Spec.LocalDecl) (n m : Nat),
      Spec.TypedDefEq true .strictNeverZero E eqs U .safe Γ
        (app2 opN (litE n) (litE m)) (litE (Nat.bitwise fn n m)) natE := by
  obtain ⟨hnat, hz, hs, hbwEval⟩ := hbw
  have S : Spec.NatLitArith.Setting true .strictNeverZero E eqs 0 .safe := ⟨rfl, hnat, henv, hz, hs⟩
  have hgcl : g.ClosedN 0 := (hgTy.closedN henv trivial).1
  have hfn : ∀ b1 b2 : Bool,
      TDE0 E eqs [] (.app (.app g (boolConst trueN falseN b1)) (boolConst trueN falseN b2))
        (boolConst trueN falseN (fn b1 b2)) (.const boolN []) := by
    intro b1 b2; cases b1 <;> cases b2
    · exact hff
    · exact hft
    · exact htf
    · exact htt
  refine ⟨hopTy, fun U Γ n m => lift_closed_nat_eq henv rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ?_ U Γ⟩
  have h1 : TDE0 E eqs [] (app2 opN (litE n) (litE m))
      (.app (.app (.app (.const bwN []) g) (litE n)) (litE m)) natE := by
    have h := instDep2 henv hopEq (S.litT [] n) (S.litT [] m)
    simpa [Spec.Expr.inst, Spec.Expr.instVar, inst_litE, liftN_litE, inst_natE, inst_zeroE, inst_succC, liftN_zero_eq, liftN_natE, liftN_zeroE, liftN_succC, app2, closed_inst hgcl] using h
  exact .trans h1 (hbwEval g fn h00 hgTy hfn n m)

/-- **Soundness of `mkNatShr`**: proves `IsNatShrFamily E eqs shrN` purely from the 2 structural
equations over any certified `IsNatDivFamily E eqs divN`. -/
theorem mkNatShr_family {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {divN shrN : Lean.Name}
    (hnat : E.lookup Spec.natName = some Spec.natInductInfo)
    (henv : Spec.EnvClosed E eqs)
    (hz : TDE0 E eqs [] zeroE zeroE natE)
    (hs : TDE0 E eqs [] succC succC (.forallE natE natE))
    (hdiv : IsNatDivFamily E eqs divN)
    (hc : TDE0 E eqs [] (.const shrN []) (.const shrN []) (binTy natE))
    (h0 : TDE0 E eqs [.cdecl natE] (app2 shrN (.bvar 0) zeroE) (.bvar 0) natE)
    (hS : TDE0 E eqs [.cdecl natE, .cdecl natE]
      (app2 shrN (.bvar 1) (succE (.bvar 0)))
      (app2 divN (app2 shrN (.bvar 1) (.bvar 0)) (succE (succE zeroE))) natE) :
    IsNatShrFamily E eqs shrN := by
  have S : Spec.NatLitArith.Setting true .strictNeverZero E eqs 0 .safe := ⟨rfl, hnat, henv, hz, hs⟩
  have h0eq : TDE0 E eqs [] zeroE (litE 0) natE := .symm (S.lit [] 0)
  have h1eq : TDE0 E eqs [] (succE zeroE) (litE 1) natE :=
    .trans (Spec.NatLitArith.app1 hs h0eq) (.symm (S.lit [] 1))
  have h2eq : TDE0 E eqs [] (succE (succE zeroE)) (litE 2) natE :=
    .trans (Spec.NatLitArith.app1 hs h1eq) (.symm (S.lit [] 2))
  refine ⟨hc, fun U Γ m n => lift_closed_nat_eq henv rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ?_ U Γ⟩
  exact S.rec2 (c := shrN) (t := Spec.natName) (r := fun m n => litE (Nat.shiftRight m n)) hc
    (fun m => S.inst1 h0 m)
    (fun k ih m =>
      .trans (S.inst2 hS m k)
        (.trans (Spec.NatLitArith.app2_congr hdiv.1 (ih m) h2eq) (hdiv.2 0 [] (Nat.shiftRight m k) 2)))
    n m

/-! ## Section 5: `ProjExtClaims leanNatOpsTheory` (`65..83` + `88..92` + `95..113`) and `StrLitExtSemantics` -/

def semNatOpsExtraClaim (E : Spec.Env) (eqs : Spec.Equation → Prop)
    {Γ : Ctx (FSig leanNatOpsTheory)} (op : MM0Op leanNatOpsTheory claimSort)
    (args : Args (FSig leanNatOpsTheory) op.arity Γ) : Prop :=
  if op.id < 93 then
    semStrLitExtraClaim E eqs op args
  else
    match op.id with
    | 95 => -- bDivMod (a b q r: bnum)
        if h : op.arity = [([], bnumSort), ([], bnumSort), ([], bnumSort), ([], bnumSort)] then
          let xs := h ▸ args
          let a := denBnum (argHead0 xs)
          let b := denBnum (argHead0 (argTail xs))
          let q := denBnum (argHead0 (argTail (argTail xs)))
          let r := denBnum (argHead0 (argTail (argTail (argTail xs))))
          q = a / b ∧ r = a % b
        else False
    | 96 => -- bGcd (a b g: bnum)
        if h : op.arity = [([], bnumSort), ([], bnumSort), ([], bnumSort)] then
          let xs := h ▸ args
          let a := denBnum (argHead0 xs)
          let b := denBnum (argHead0 (argTail xs))
          let g := denBnum (argHead0 (argTail (argTail xs)))
          Nat.gcd a b = g
        else False
    | 97 => -- bLog2 (a r: bnum)
        if h : op.arity = [([], bnumSort), ([], bnumSort)] then
          let xs := h ▸ args
          Nat.log2 (denBnum (argHead0 xs)) = denBnum (argHead0 (argTail xs))
        else False
    | 98 => -- bShr (a b c: bnum)
        if h : op.arity = [([], bnumSort), ([], bnumSort), ([], bnumSort)] then
          let xs := h ▸ args
          let a := denBnum (argHead0 xs)
          let b := denBnum (argHead0 (argTail xs))
          let c := denBnum (argHead0 (argTail (argTail xs)))
          Nat.shiftRight a b = c
        else False
    | 99 => -- bBitStep (r: bnum) (bit: bbit) (out: bnum)
        if h : op.arity = [([], bnumSort), ([], bbitSort), ([], bnumSort)] then
          let xs := h ▸ args
          let r := denBnum (argHead0 xs)
          let bit := denBbit (argHead0 (argTail xs))
          let out := denBnum (argHead0 (argTail (argTail xs)))
          out = 2 * r + (if bit then 1 else 0)
        else False
    | 100 => -- bSel (bit: bbit) (x out: bnum)
        if h : op.arity = [([], bbitSort), ([], bnumSort), ([], bnumSort)] then
          let xs := h ▸ args
          let bit := denBbit (argHead0 xs)
          let x := denBnum (argHead0 (argTail xs))
          let out := denBnum (argHead0 (argTail (argTail xs)))
          out = if bit then x else 0
        else False
    | 101 => -- bBitwise (o01 o10 o11: bbit) (a b c: bnum)
        if h : op.arity = [([], bbitSort), ([], bbitSort), ([], bbitSort),
            ([], bnumSort), ([], bnumSort), ([], bnumSort)] then
          let xs := h ▸ args
          let o01 := denBbit (argHead0 xs)
          let o10 := denBbit (argHead0 (argTail xs))
          let o11 := denBbit (argHead0 (argTail (argTail xs)))
          let a := denBnum (argHead0 (argTail (argTail (argTail xs))))
          let b := denBnum (argHead0 (argTail (argTail (argTail (argTail xs)))))
          let c := denBnum (argHead0 (argTail (argTail (argTail (argTail (argTail xs))))))
          Nat.bitwise (bwFn o01 o10 o11) a b = c
        else False
    | 102 => -- isBoolCond (E: world) (natN boolN trueN falseN: name) (condE: expr)
        if h : op.arity = [([], worldSort), ([], nameSort), ([], nameSort),
            ([], nameSort), ([], nameSort), ([], exprSort)] then
          let xs := h ▸ args
          let natT := argHead0 (argTail xs)
          let boolT := argHead0 (argTail (argTail xs))
          let trueT := argHead0 (argTail (argTail (argTail xs)))
          let falseT := argHead0 (argTail (argTail (argTail (argTail xs))))
          let condT := argHead0 (argTail (argTail (argTail (argTail (argTail xs)))))
          ∃ (natC boolC trueC falseC : Lean.Name) (condE : Spec.Expr),
            denName natT = SemName.embed natC ∧
            denName boolT = SemName.embed boolC ∧
            denName trueT = SemName.embed trueC ∧
            denName falseT = SemName.embed falseC ∧
            (∀ (ρ : GScope Γ), EvalExpr ρ condT condE) ∧
            IsBoolCondFamily E eqs natC boolC trueC falseC condE
        else False
    | 103 => -- isBoolBranch (E: world) (natN boolN trueN falseN: name) (R br: expr)
        if h : op.arity = [([], worldSort), ([], nameSort), ([], nameSort),
            ([], nameSort), ([], nameSort), ([], exprSort), ([], exprSort)] then
          let xs := h ▸ args
          let natT := argHead0 (argTail xs)
          let boolT := argHead0 (argTail (argTail xs))
          let trueT := argHead0 (argTail (argTail (argTail xs)))
          let falseT := argHead0 (argTail (argTail (argTail (argTail xs))))
          let rT := argHead0 (argTail (argTail (argTail (argTail (argTail xs)))))
          let brT := argHead0 (argTail (argTail (argTail (argTail (argTail (argTail xs))))))
          ∃ (natC boolC trueC falseC : Lean.Name) (R br : Spec.Expr),
            denName natT = SemName.embed natC ∧
            denName boolT = SemName.embed boolC ∧
            denName trueT = SemName.embed trueC ∧
            denName falseT = SemName.embed falseC ∧
            (∀ (ρ : GScope Γ), EvalExpr ρ rT R) ∧
            (∀ (ρ : GScope Γ), EvalExpr ρ brT br) ∧
            IsBoolBranchFamily E eqs natC boolC trueC falseC R br
        else False
    | 104 => -- isNatEager (E: world) (natN: name) (eagerE: expr)
        if h : op.arity = [([], worldSort), ([], nameSort), ([], exprSort)] then
          let xs := h ▸ args
          let natT := argHead0 (argTail xs)
          let eagerT := argHead0 (argTail (argTail xs))
          denName natT = SemName.embed Spec.natName ∧
          ∃ (eagerE : Spec.Expr),
            (∀ (ρ : GScope Γ), EvalExpr ρ eagerT eagerE) ∧
            IsNatEagerFamily E eqs eagerE
        else False
    | 105 => -- isNatDiv (E: world) (natN divN: name)
        if h : op.arity = [([], worldSort), ([], nameSort), ([], nameSort)] then
          let xs := h ▸ args
          denName (argHead0 (argTail xs)) = SemName.embed Spec.natName ∧
          ∃ c : Lean.Name, denName (argHead0 (argTail (argTail xs))) = SemName.embed c ∧
            IsNatDivFamily E eqs c
        else False
    | 106 => -- isNatMod (E: world) (natN modN: name)
        if h : op.arity = [([], worldSort), ([], nameSort), ([], nameSort)] then
          let xs := h ▸ args
          denName (argHead0 (argTail xs)) = SemName.embed Spec.natName ∧
          ∃ c : Lean.Name, denName (argHead0 (argTail (argTail xs))) = SemName.embed c ∧
            IsNatModFamily E eqs c
        else False
    | 107 => -- isNatGcd (E: world) (natN gcdN: name)
        if h : op.arity = [([], worldSort), ([], nameSort), ([], nameSort)] then
          let xs := h ▸ args
          denName (argHead0 (argTail xs)) = SemName.embed Spec.natName ∧
          ∃ c : Lean.Name, denName (argHead0 (argTail (argTail xs))) = SemName.embed c ∧
            IsNatGcdFamily E eqs c
        else False
    | 108 => -- isNatLog2 (E: world) (natN log2N: name)
        if h : op.arity = [([], worldSort), ([], nameSort), ([], nameSort)] then
          let xs := h ▸ args
          denName (argHead0 (argTail xs)) = SemName.embed Spec.natName ∧
          ∃ c : Lean.Name, denName (argHead0 (argTail (argTail xs))) = SemName.embed c ∧
            IsNatLog2Family E eqs c
        else False
    | 109 => -- isNatBitwise (E: world) (natN boolN trueN falseN bwN: name)
        if h : op.arity = [([], worldSort), ([], nameSort), ([], nameSort),
            ([], nameSort), ([], nameSort), ([], nameSort)] then
          let xs := h ▸ args
          denName (argHead0 (argTail xs)) = SemName.embed Spec.natName ∧
          ∃ boolC trueC falseC bwC : Lean.Name,
            denName (argHead0 (argTail (argTail xs))) = SemName.embed boolC ∧
            denName (argHead0 (argTail (argTail (argTail xs)))) = SemName.embed trueC ∧
            denName (argHead0 (argTail (argTail (argTail (argTail xs))))) = SemName.embed falseC ∧
            denName (argHead0 (argTail (argTail (argTail (argTail (argTail xs)))))) = SemName.embed bwC ∧
            IsNatBitwiseFamily E eqs boolC trueC falseC bwC
        else False
    | 110 => -- isNatLand (E: world) (natN opN: name)
        if h : op.arity = [([], worldSort), ([], nameSort), ([], nameSort)] then
          let xs := h ▸ args
          denName (argHead0 (argTail xs)) = SemName.embed Spec.natName ∧
          ∃ c : Lean.Name, denName (argHead0 (argTail (argTail xs))) = SemName.embed c ∧
            IsNatLandFamily E eqs c
        else False
    | 111 => -- isNatLor (E: world) (natN opN: name)
        if h : op.arity = [([], worldSort), ([], nameSort), ([], nameSort)] then
          let xs := h ▸ args
          denName (argHead0 (argTail xs)) = SemName.embed Spec.natName ∧
          ∃ c : Lean.Name, denName (argHead0 (argTail (argTail xs))) = SemName.embed c ∧
            IsNatLorFamily E eqs c
        else False
    | 112 => -- isNatXor (E: world) (natN opN: name)
        if h : op.arity = [([], worldSort), ([], nameSort), ([], nameSort)] then
          let xs := h ▸ args
          denName (argHead0 (argTail xs)) = SemName.embed Spec.natName ∧
          ∃ c : Lean.Name, denName (argHead0 (argTail (argTail xs))) = SemName.embed c ∧
            IsNatXorFamily E eqs c
        else False
    | 113 => -- isNatShr (E: world) (natN shrN: name)
        if h : op.arity = [([], worldSort), ([], nameSort), ([], nameSort)] then
          let xs := h ▸ args
          denName (argHead0 (argTail xs)) = SemName.embed Spec.natName ∧
          ∃ c : Lean.Name, denName (argHead0 (argTail (argTail xs))) = SemName.embed c ∧
            IsNatShrFamily E eqs c
        else False
    | _ => False

private theorem ite_bool_congr {a b : Bool} {α : Type} {x₁ x₂ y₁ y₂ : α}
    {da : Decidable (a = true)} {db : Decidable (b = true)}
    (h : a = b) (hx : x₁ = x₂) (hy : y₁ = y₂) :
    @ite α (a = true) da x₁ y₁ = @ite α (b = true) db x₂ y₂ := by
  subst h; subst hx; subst hy
  cases da with
  | isTrue h1 => cases db with | isTrue _ => rfl | isFalse h2 => exact absurd h1 h2
  | isFalse h1 => cases db with | isTrue h2 => exact absurd h2 h1 | isFalse _ => rfl

theorem semNatOpsExtraClaim_of_weaken (E : Spec.Env) (eqs : Spec.Equation → Prop)
    {Γ : Ctx (FSig leanNatOpsTheory)} (hΓ : AllExpr Γ)
    {op : MM0Op leanNatOpsTheory claimSort}
    {args : Args (FSig leanNatOpsTheory) op.arity Γ}
    (hsem : semNatOpsExtraClaim E eqs op
      (renameArgs (S := FSig leanNatOpsTheory) (Δ := exprSort :: Γ) (fun _ v => .succ v) args)) :
    semNatOpsExtraClaim E eqs op args := by
  unfold semNatOpsExtraClaim at hsem ⊢
  by_cases hlt : op.id < 93
  · simp only [hlt, ↓reduceIte] at hsem ⊢
    exact semStrLitExtraClaim_of_weaken E eqs hΓ hsem
  · simp only [hlt, ↓reduceIte] at hsem ⊢
    rcases op with ⟨oid, otd, ohtd, ohsr, oar, ohar⟩
    change Args (FSig leanNatOpsTheory) oar Γ at args
    dsimp only at hsem ⊢
    split at hsem
    · by_cases har : oar = [([], bnumSort), ([], bnumSort), ([], bnumSort), ([], bnumSort)]
      · subst har
        match args with
        | .cons a (.cons b (.cons q (.cons r .nil))) =>
            simpa only [renameArgs, liftRen, argHead0_cons, argTail_cons, denBnum_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], bnumSort), ([], bnumSort), ([], bnumSort)]
      · subst har
        match args with
        | .cons a (.cons b (.cons g .nil)) =>
            simpa only [renameArgs, liftRen, argHead0_cons, argTail_cons, denBnum_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], bnumSort), ([], bnumSort)]
      · subst har
        match args with
        | .cons a (.cons r .nil) =>
            simpa only [renameArgs, liftRen, argHead0_cons, argTail_cons, denBnum_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], bnumSort), ([], bnumSort), ([], bnumSort)]
      · subst har
        match args with
        | .cons a (.cons b (.cons c .nil)) =>
            simpa only [renameArgs, liftRen, argHead0_cons, argTail_cons, denBnum_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], bnumSort), ([], bbitSort), ([], bnumSort)]
      · subst har
        match args with
        | .cons r (.cons bit (.cons out .nil)) =>
            simp only [↓reduceDIte] at hsem ⊢
            dsimp only [renameArgs, liftRen, argHead0_cons, argTail_cons] at hsem ⊢
            have hbit := denBbit_rename hΓ (Δ := exprSort :: Γ) (fun _ v => v.succ) bit
            have hr := denBnum_rename hΓ (Δ := exprSort :: Γ) (fun _ v => v.succ) r
            have hout := denBnum_rename hΓ (Δ := exprSort :: Γ) (fun _ v => v.succ) out
            exact hout.symm.trans (hsem.trans (congrArg₂ (fun u v => 2 * u + v) hr (ite_bool_congr hbit rfl rfl)))
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], bbitSort), ([], bnumSort), ([], bnumSort)]
      · subst har
        match args with
        | .cons bit (.cons x (.cons out .nil)) =>
            simp only [↓reduceDIte] at hsem ⊢
            dsimp only [renameArgs, liftRen, argHead0_cons, argTail_cons] at hsem ⊢
            have hbit := denBbit_rename hΓ (Δ := exprSort :: Γ) (fun _ v => v.succ) bit
            have hx := denBnum_rename hΓ (Δ := exprSort :: Γ) (fun _ v => v.succ) x
            have hout := denBnum_rename hΓ (Δ := exprSort :: Γ) (fun _ v => v.succ) out
            exact hout.symm.trans (hsem.trans (ite_bool_congr hbit hx rfl))
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], bbitSort), ([], bbitSort), ([], bbitSort),
          ([], bnumSort), ([], bnumSort), ([], bnumSort)]
      · subst har
        match args with
        | .cons o1 (.cons o2 (.cons o3 (.cons a (.cons b (.cons c .nil))))) =>
            simpa only [renameArgs, liftRen, argHead0_cons, argTail_cons,
              denBnum_rename hΓ, denBbit_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], worldSort), ([], nameSort), ([], nameSort),
          ([], nameSort), ([], nameSort), ([], exprSort)]
      · subst har
        match args with
        | .cons w (.cons n1 (.cons n2 (.cons n3 (.cons n4 (.cons ce .nil))))) =>
            simp only [renameArgs, liftRen, argHead0_cons, argTail_cons, denName_rename hΓ, ↓reduceDIte] at hsem ⊢
            obtain ⟨natC, boolC, trueC, falseC, condE, h1, h2, h3, h4, hev, hfam⟩ := hsem
            exact ⟨natC, boolC, trueC, falseC, condE, h1, h2, h3, h4,
              fun ρ => (hev (dropZeroGScope ρ)).of_weaken_dropZero hΓ, hfam⟩
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], worldSort), ([], nameSort), ([], nameSort),
          ([], nameSort), ([], nameSort), ([], exprSort), ([], exprSort)]
      · subst har
        match args with
        | .cons w (.cons n1 (.cons n2 (.cons n3 (.cons n4 (.cons rT (.cons brT .nil)))))) =>
            simp only [renameArgs, liftRen, argHead0_cons, argTail_cons, denName_rename hΓ, ↓reduceDIte] at hsem ⊢
            obtain ⟨natC, boolC, trueC, falseC, R, br, h1, h2, h3, h4, hevR, hevBr, hfam⟩ := hsem
            exact ⟨natC, boolC, trueC, falseC, R, br, h1, h2, h3, h4,
              fun ρ => (hevR (dropZeroGScope ρ)).of_weaken_dropZero hΓ,
              fun ρ => (hevBr (dropZeroGScope ρ)).of_weaken_dropZero hΓ, hfam⟩
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], worldSort), ([], nameSort), ([], exprSort)]
      · subst har
        match args with
        | .cons w (.cons n1 (.cons egT .nil)) =>
            simp only [renameArgs, liftRen, argHead0_cons, argTail_cons, denName_rename hΓ, ↓reduceDIte] at hsem ⊢
            obtain ⟨hn, egE, hev, hfam⟩ := hsem
            exact ⟨hn, egE, fun ρ => (hev (dropZeroGScope ρ)).of_weaken_dropZero hΓ, hfam⟩
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], worldSort), ([], nameSort), ([], nameSort)]
      · subst har; match args with
        | .cons w (.cons n1 (.cons n2 .nil)) =>
            simpa only [renameArgs, liftRen, argHead0_cons, argTail_cons, denName_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], worldSort), ([], nameSort), ([], nameSort)]
      · subst har; match args with
        | .cons w (.cons n1 (.cons n2 .nil)) =>
            simpa only [renameArgs, liftRen, argHead0_cons, argTail_cons, denName_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], worldSort), ([], nameSort), ([], nameSort)]
      · subst har; match args with
        | .cons w (.cons n1 (.cons n2 .nil)) =>
            simpa only [renameArgs, liftRen, argHead0_cons, argTail_cons, denName_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], worldSort), ([], nameSort), ([], nameSort)]
      · subst har; match args with
        | .cons w (.cons n1 (.cons n2 .nil)) =>
            simpa only [renameArgs, liftRen, argHead0_cons, argTail_cons, denName_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], worldSort), ([], nameSort), ([], nameSort),
          ([], nameSort), ([], nameSort), ([], nameSort)]
      · subst har; match args with
        | .cons w (.cons n1 (.cons n2 (.cons n3 (.cons n4 (.cons n5 .nil))))) =>
            simpa only [renameArgs, liftRen, argHead0_cons, argTail_cons, denName_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], worldSort), ([], nameSort), ([], nameSort)]
      · subst har; match args with
        | .cons w (.cons n1 (.cons n2 .nil)) =>
            simpa only [renameArgs, liftRen, argHead0_cons, argTail_cons, denName_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], worldSort), ([], nameSort), ([], nameSort)]
      · subst har; match args with
        | .cons w (.cons n1 (.cons n2 .nil)) =>
            simpa only [renameArgs, liftRen, argHead0_cons, argTail_cons, denName_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], worldSort), ([], nameSort), ([], nameSort)]
      · subst har; match args with
        | .cons w (.cons n1 (.cons n2 .nil)) =>
            simpa only [renameArgs, liftRen, argHead0_cons, argTail_cons, denName_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], worldSort), ([], nameSort), ([], nameSort)]
      · subst har; match args with
        | .cons w (.cons n1 (.cons n2 .nil)) =>
            simpa only [renameArgs, liftRen, argHead0_cons, argTail_cons, denName_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · exact False.elim hsem

instance natOps_extClaims : ProjExtClaims leanNatOpsTheory where
  semExtraClaim := semNatOpsExtraClaim
  extraClaim_of_weaken := semNatOpsExtraClaim_of_weaken
  conjId? := some ⟨wconjTermIdx, by decide⟩

instance natOps_extSemantics : StrLitExtSemantics leanNatOpsTheory where
  evalExtra_natLit op args e hid := by
    change ((op.id = natLitTermIdx ∧ _) ∨ (op.id = strLitTermIdx ∧ _)) ↔ _
    constructor
    · rintro (⟨_, h⟩ | ⟨hstr, _⟩)
      · exact h
      · rw [hid] at hstr; cases hstr
    · intro h; exact Or.inl ⟨hid, h⟩
  conjId_ge_natLit id h := by
    change some wconjTermIdx = some id at h
    cases h; decide
  semExtraClaim_natLit E eqs op args _ hhi := by
    change semNatOpsExtraClaim E eqs op args ↔ semNatLitExtraClaim E eqs op args
    unfold semNatOpsExtraClaim semStrLitExtraClaim
    have hlt93 : op.id < 93 := by omega
    simp [hlt93, hhi]
  evalExtra_strLit op args e hid := by
    change ((op.id = natLitTermIdx ∧ _) ∨ (op.id = strLitTermIdx ∧ _)) ↔ _
    constructor
    · rintro (⟨hnat, _⟩ | ⟨_, h⟩)
      · rw [hid] at hnat; cases hnat
      · exact h
    · intro h; exact Or.inr ⟨hid, h⟩
  conjId_eq_wconj := rfl
  semExtraClaim_strLit := fun E eqs {_} op args _ hhi => by
    change semNatOpsExtraClaim E eqs op args ↔ semStrLitExtraClaim E eqs op args
    unfold semNatOpsExtraClaim
    simp [hhi]

theorem semClaimTerm_natOps_iff (E : Spec.Env) (eqs : Spec.Equation → Prop)
    {Γ : Ctx (FSig leanNatOpsTheory)} (op : MM0Op leanNatOpsTheory claimSort)
    (args : Args (FSig leanNatOpsTheory) op.arity Γ)
    (hlo : 95 ≤ op.id) :
    semClaimTerm E eqs (.op (.inl (.inl op)) args) ↔ semNatOpsExtraClaim E eqs op args := by
  have hnotConj : ¬ ((ProjExtClaims.conjId? leanNatOpsTheory).map Subtype.val = some op.id) := by
    change ¬ (some wconjTermIdx = some op.id)
    intro h; have h' := Option.some.inj h; simp [wconjTermIdx] at h'; omega
  have hmatch : semClaimTerm E eqs (.op (.inl (.inl op)) args) =
      semNatOpsExtraClaim E eqs op args := by
    unfold semClaimTerm semClaimWith
    rcases op with ⟨id, decl, hf, hr, ar, har⟩
    dsimp only at hlo hnotConj ⊢
    have hne : ∀ k < 59, id ≠ k := fun k hk => by omega
    split
    all_goals first
      | exact False.elim (hne _ (by decide) rfl)
      | exact ite_eq_right_of_eq_false _ _ (eq_false hnotConj)
  rw [hmatch]

/-! ## Section 6: Certified `ReadsTerm` Decoders for Terms `93..113` -/

section NatOpsDecoders

variable {B : Frame (mm0Sig leanNatOpsTheory)} {rm : RegMap leanNatOpsTheory B}
variable {Γ : Ctx (mm0Sig leanNatOpsTheory)} {env_v : VarEnv (mm0Sig leanNatOpsTheory) Γ}
variable (σ : OSLF.Binding.ContextualFamily.Assignment
  (liftFrame B_world B).arity (emptyFrame (S_world leanNatOpsTheory)).arity)

theorem reads_bf {t} (hr : ReadsTerm rm env_v (.term 93) bbitSort t) :
    denBbit (instF σ t) = false := by
  have h := reads_op0 (T := leanNatOpsTheory) (tid := 93) (sr := bbitSort) termSig_natOps (hr := hr)
  subst h; rfl

theorem reads_bt {t} (hr : ReadsTerm rm env_v (.term 94) bbitSort t) :
    denBbit (instF σ t) = true := by
  have h := reads_op0 (T := leanNatOpsTheory) (tid := 94) (sr := bbitSort) termSig_natOps (hr := hr)
  subst h; rfl

variable (E : Spec.Env) (eqs : Spec.Equation → Prop)

theorem reads_bDivMod {a b q r t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.app (.term 95) a) b) q) r) claimSort t) :
    ∃ ta tb tq tr,
      ReadsTerm rm env_v a bnumSort ta ∧ ReadsTerm rm env_v b bnumSort tb ∧
      ReadsTerm rm env_v q bnumSort tq ∧ ReadsTerm rm env_v r bnumSort tr ∧
      (semClaimTerm E eqs (instF σ t) ↔
        denBnum (instF σ tq) = denBnum (instF σ ta) / denBnum (instF σ tb) ∧
        denBnum (instF σ tr) = denBnum (instF σ ta) % denBnum (instF σ tb)) := by
  obtain ⟨ta, tb, tq, tr, ha, hb, hq, hr', rfl⟩ :=
    reads_op4 (T := leanNatOpsTheory) (tid := 95)
      (s₁ := bnumSort) (s₂ := bnumSort) (s₃ := bnumSort) (s₄ := bnumSort)
      (sr := claimSort) termSig_natOps (hr := hr)
  exact ⟨ta, tb, tq, tr, ha, hb, hq, hr',
    (semClaimTerm_natOps_iff E eqs _ _ (by dsimp; decide)).trans (by
      simp only [instF, liftRuleArgs, instantiateArgs, semNatOpsExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_bGcd {a b g t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.term 96) a) b) g) claimSort t) :
    ∃ ta tb tg,
      ReadsTerm rm env_v a bnumSort ta ∧ ReadsTerm rm env_v b bnumSort tb ∧
      ReadsTerm rm env_v g bnumSort tg ∧
      (semClaimTerm E eqs (instF σ t) ↔
        Nat.gcd (denBnum (instF σ ta)) (denBnum (instF σ tb)) = denBnum (instF σ tg)) := by
  obtain ⟨ta, tb, tg, ha, hb, hg, rfl⟩ :=
    reads_op3 (T := leanNatOpsTheory) (tid := 96)
      (s₁ := bnumSort) (s₂ := bnumSort) (s₃ := bnumSort) (sr := claimSort) termSig_natOps (hr := hr)
  exact ⟨ta, tb, tg, ha, hb, hg,
    (semClaimTerm_natOps_iff E eqs _ _ (by dsimp; decide)).trans (by
      simp only [instF, liftRuleArgs, instantiateArgs, semNatOpsExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_bLog2 {a r t}
    (hr : ReadsTerm rm env_v (.app (.app (.term 97) a) r) claimSort t) :
    ∃ ta tr,
      ReadsTerm rm env_v a bnumSort ta ∧ ReadsTerm rm env_v r bnumSort tr ∧
      (semClaimTerm E eqs (instF σ t) ↔
        Nat.log2 (denBnum (instF σ ta)) = denBnum (instF σ tr)) := by
  obtain ⟨ta, tr, ha, hr', rfl⟩ :=
    reads_op2 (T := leanNatOpsTheory) (tid := 97)
      (s₁ := bnumSort) (s₂ := bnumSort) (sr := claimSort) termSig_natOps (hr := hr)
  exact ⟨ta, tr, ha, hr',
    (semClaimTerm_natOps_iff E eqs _ _ (by dsimp; decide)).trans (by
      simp only [instF, liftRuleArgs, instantiateArgs, semNatOpsExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_bShr {a b c t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.term 98) a) b) c) claimSort t) :
    ∃ ta tb tc,
      ReadsTerm rm env_v a bnumSort ta ∧ ReadsTerm rm env_v b bnumSort tb ∧
      ReadsTerm rm env_v c bnumSort tc ∧
      (semClaimTerm E eqs (instF σ t) ↔
        Nat.shiftRight (denBnum (instF σ ta)) (denBnum (instF σ tb)) = denBnum (instF σ tc)) := by
  obtain ⟨ta, tb, tc, ha, hb, hc, rfl⟩ :=
    reads_op3 (T := leanNatOpsTheory) (tid := 98)
      (s₁ := bnumSort) (s₂ := bnumSort) (s₃ := bnumSort) (sr := claimSort) termSig_natOps (hr := hr)
  exact ⟨ta, tb, tc, ha, hb, hc,
    (semClaimTerm_natOps_iff E eqs _ _ (by dsimp; decide)).trans (by
      simp only [instF, liftRuleArgs, instantiateArgs, semNatOpsExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_bBitStep {r bit out t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.term 99) r) bit) out) claimSort t) :
    ∃ tr tbit tout,
      ReadsTerm rm env_v r bnumSort tr ∧ ReadsTerm rm env_v bit bbitSort tbit ∧
      ReadsTerm rm env_v out bnumSort tout ∧
      (semClaimTerm E eqs (instF σ t) ↔
        denBnum (instF σ tout) =
          2 * denBnum (instF σ tr) + (if denBbit (instF σ tbit) then 1 else 0)) := by
  obtain ⟨tr, tbit, tout, hr', hbit, hout, rfl⟩ :=
    reads_op3 (T := leanNatOpsTheory) (tid := 99)
      (s₁ := bnumSort) (s₂ := bbitSort) (s₃ := bnumSort) (sr := claimSort) termSig_natOps (hr := hr)
  exact ⟨tr, tbit, tout, hr', hbit, hout,
    (semClaimTerm_natOps_iff E eqs _ _ (by dsimp; decide)).trans (by
      simp only [instF, liftRuleArgs, instantiateArgs, semNatOpsExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_bSel {bit x out t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.term 100) bit) x) out) claimSort t) :
    ∃ tbit tx tout,
      ReadsTerm rm env_v bit bbitSort tbit ∧ ReadsTerm rm env_v x bnumSort tx ∧
      ReadsTerm rm env_v out bnumSort tout ∧
      (semClaimTerm E eqs (instF σ t) ↔
        denBnum (instF σ tout) = if denBbit (instF σ tbit) then denBnum (instF σ tx) else 0) := by
  obtain ⟨tbit, tx, tout, hbit, hx, hout, rfl⟩ :=
    reads_op3 (T := leanNatOpsTheory) (tid := 100)
      (s₁ := bbitSort) (s₂ := bnumSort) (s₃ := bnumSort) (sr := claimSort) termSig_natOps (hr := hr)
  exact ⟨tbit, tx, tout, hbit, hx, hout,
    (semClaimTerm_natOps_iff E eqs _ _ (by dsimp; decide)).trans (by
      simp only [instF, liftRuleArgs, instantiateArgs, semNatOpsExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_bBitwise {o01 o10 o11 a b c t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.app (.app (.app (.term 101) o01) o10) o11) a) b) c) claimSort t) :
    ∃ to01 to10 to11 ta tb tc,
      ReadsTerm rm env_v o01 bbitSort to01 ∧ ReadsTerm rm env_v o10 bbitSort to10 ∧
      ReadsTerm rm env_v o11 bbitSort to11 ∧ ReadsTerm rm env_v a bnumSort ta ∧
      ReadsTerm rm env_v b bnumSort tb ∧ ReadsTerm rm env_v c bnumSort tc ∧
      (semClaimTerm E eqs (instF σ t) ↔
        Nat.bitwise (bwFn (denBbit (instF σ to01)) (denBbit (instF σ to10)) (denBbit (instF σ to11)))
          (denBnum (instF σ ta)) (denBnum (instF σ tb)) = denBnum (instF σ tc)) := by
  obtain ⟨to01, to10, to11, ta, tb, tc, h1, h2, h3, h4, h5, h6, rfl⟩ :=
    reads_op6 (T := leanNatOpsTheory) (tid := 101)
      (s₁ := bbitSort) (s₂ := bbitSort) (s₃ := bbitSort)
      (s₄ := bnumSort) (s₅ := bnumSort) (s₆ := bnumSort)
      (sr := claimSort) termSig_natOps (hr := hr)
  exact ⟨to01, to10, to11, ta, tb, tc, h1, h2, h3, h4, h5, h6,
    (semClaimTerm_natOps_iff E eqs _ _ (by dsimp; decide)).trans (by
      simp only [instF, liftRuleArgs, instantiateArgs, semNatOpsExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_isBoolCond {w natN boolN trueN falseN condE t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.app (.app (.app (.term 102) w) natN) boolN) trueN) falseN) condE) claimSort t) :
    ∃ tw tn tb tt tf tce,
      ReadsTerm rm env_v w worldSort tw ∧ ReadsTerm rm env_v natN nameSort tn ∧
      ReadsTerm rm env_v boolN nameSort tb ∧ ReadsTerm rm env_v trueN nameSort tt ∧
      ReadsTerm rm env_v falseN nameSort tf ∧ ReadsTerm rm env_v condE exprSort tce ∧
      (semClaimTerm E eqs (instF σ t) ↔
        ∃ (natC boolC trueC falseC : Lean.Name) (cE : Spec.Expr),
          denName (instF σ tn) = SemName.embed natC ∧
          denName (instF σ tb) = SemName.embed boolC ∧
          denName (instF σ tt) = SemName.embed trueC ∧
          denName (instF σ tf) = SemName.embed falseC ∧
          (∀ (ρ : GScope Γ), EvalExpr ρ (instF σ tce) cE) ∧
          IsBoolCondFamily E eqs natC boolC trueC falseC cE) := by
  obtain ⟨tw, tn, tb, tt, tf, tce, hw, hn, hb, ht, hf, hce, rfl⟩ :=
    reads_op6 (T := leanNatOpsTheory) (tid := 102)
      (s₁ := worldSort) (s₂ := nameSort) (s₃ := nameSort)
      (s₄ := nameSort) (s₅ := nameSort) (s₆ := exprSort)
      (sr := claimSort) termSig_natOps (hr := hr)
  exact ⟨tw, tn, tb, tt, tf, tce, hw, hn, hb, ht, hf, hce,
    (semClaimTerm_natOps_iff E eqs _ _ (by dsimp; decide)).trans (by
      simp only [instF, liftRuleArgs, instantiateArgs, semNatOpsExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_isBoolBranch {w natN boolN trueN falseN rE brE t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.app (.app (.app (.app (.term 103) w) natN) boolN) trueN) falseN) rE) brE) claimSort t) :
    ∃ tw tn tb tt tf tr tbr,
      ReadsTerm rm env_v w worldSort tw ∧ ReadsTerm rm env_v natN nameSort tn ∧
      ReadsTerm rm env_v boolN nameSort tb ∧ ReadsTerm rm env_v trueN nameSort tt ∧
      ReadsTerm rm env_v falseN nameSort tf ∧ ReadsTerm rm env_v rE exprSort tr ∧
      ReadsTerm rm env_v brE exprSort tbr ∧
      (semClaimTerm E eqs (instF σ t) ↔
        ∃ (natC boolC trueC falseC : Lean.Name) (R br : Spec.Expr),
          denName (instF σ tn) = SemName.embed natC ∧
          denName (instF σ tb) = SemName.embed boolC ∧
          denName (instF σ tt) = SemName.embed trueC ∧
          denName (instF σ tf) = SemName.embed falseC ∧
          (∀ (ρ : GScope Γ), EvalExpr ρ (instF σ tr) R) ∧
          (∀ (ρ : GScope Γ), EvalExpr ρ (instF σ tbr) br) ∧
          IsBoolBranchFamily E eqs natC boolC trueC falseC R br) := by
  obtain ⟨tw, tn, tb, tt, tf, tr, tbr, hw, hn, hb, ht, hf, hr', hbr', rfl⟩ :=
    reads_op7 (T := leanNatOpsTheory) (tid := 103)
      (s₁ := worldSort) (s₂ := nameSort) (s₃ := nameSort)
      (s₄ := nameSort) (s₅ := nameSort) (s₆ := exprSort) (s₇ := exprSort)
      (sr := claimSort) termSig_natOps (hr := hr)
  exact ⟨tw, tn, tb, tt, tf, tr, tbr, hw, hn, hb, ht, hf, hr', hbr',
    (semClaimTerm_natOps_iff E eqs _ _ (by dsimp; decide)).trans (by
      simp only [instF, liftRuleArgs, instantiateArgs, semNatOpsExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_isNatEager {w natN eagerE t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.term 104) w) natN) eagerE) claimSort t) :
    ∃ tw tn teg,
      ReadsTerm rm env_v w worldSort tw ∧ ReadsTerm rm env_v natN nameSort tn ∧
      ReadsTerm rm env_v eagerE exprSort teg ∧
      (semClaimTerm E eqs (instF σ t) ↔
        denName (instF σ tn) = SemName.embed Spec.natName ∧
        ∃ eE : Spec.Expr,
          (∀ (ρ : GScope Γ), EvalExpr ρ (instF σ teg) eE) ∧
          IsNatEagerFamily E eqs eE) := by
  obtain ⟨tw, tn, teg, hw, hn, heg, rfl⟩ :=
    reads_op3 (T := leanNatOpsTheory) (tid := 104)
      (s₁ := worldSort) (s₂ := nameSort) (s₃ := exprSort)
      (sr := claimSort) termSig_natOps (hr := hr)
  exact ⟨tw, tn, teg, hw, hn, heg,
    (semClaimTerm_natOps_iff E eqs _ _ (by dsimp; decide)).trans (by
      simp only [instF, liftRuleArgs, instantiateArgs, semNatOpsExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_isNatDiv {w natN opN t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.term 105) w) natN) opN) claimSort t) :
    ∃ tw tn top,
      ReadsTerm rm env_v w worldSort tw ∧ ReadsTerm rm env_v natN nameSort tn ∧
      ReadsTerm rm env_v opN nameSort top ∧
      (semClaimTerm E eqs (instF σ t) ↔
        denName (instF σ tn) = SemName.embed Spec.natName ∧
        ∃ c : Lean.Name, denName (instF σ top) = SemName.embed c ∧ IsNatDivFamily E eqs c) := by
  obtain ⟨tw, tn, top, hw, hn, hop, rfl⟩ :=
    reads_op3 (T := leanNatOpsTheory) (tid := 105)
      (s₁ := worldSort) (s₂ := nameSort) (s₃ := nameSort)
      (sr := claimSort) termSig_natOps (hr := hr)
  exact ⟨tw, tn, top, hw, hn, hop,
    (semClaimTerm_natOps_iff E eqs _ _ (by dsimp; decide)).trans (by
      simp only [instF, liftRuleArgs, instantiateArgs, semNatOpsExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_isNatMod {w natN opN t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.term 106) w) natN) opN) claimSort t) :
    ∃ tw tn top,
      ReadsTerm rm env_v w worldSort tw ∧ ReadsTerm rm env_v natN nameSort tn ∧
      ReadsTerm rm env_v opN nameSort top ∧
      (semClaimTerm E eqs (instF σ t) ↔
        denName (instF σ tn) = SemName.embed Spec.natName ∧
        ∃ c : Lean.Name, denName (instF σ top) = SemName.embed c ∧ IsNatModFamily E eqs c) := by
  obtain ⟨tw, tn, top, hw, hn, hop, rfl⟩ :=
    reads_op3 (T := leanNatOpsTheory) (tid := 106)
      (s₁ := worldSort) (s₂ := nameSort) (s₃ := nameSort)
      (sr := claimSort) termSig_natOps (hr := hr)
  exact ⟨tw, tn, top, hw, hn, hop,
    (semClaimTerm_natOps_iff E eqs _ _ (by dsimp; decide)).trans (by
      simp only [instF, liftRuleArgs, instantiateArgs, semNatOpsExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_isNatGcd {w natN opN t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.term 107) w) natN) opN) claimSort t) :
    ∃ tw tn top,
      ReadsTerm rm env_v w worldSort tw ∧ ReadsTerm rm env_v natN nameSort tn ∧
      ReadsTerm rm env_v opN nameSort top ∧
      (semClaimTerm E eqs (instF σ t) ↔
        denName (instF σ tn) = SemName.embed Spec.natName ∧
        ∃ c : Lean.Name, denName (instF σ top) = SemName.embed c ∧ IsNatGcdFamily E eqs c) := by
  obtain ⟨tw, tn, top, hw, hn, hop, rfl⟩ :=
    reads_op3 (T := leanNatOpsTheory) (tid := 107)
      (s₁ := worldSort) (s₂ := nameSort) (s₃ := nameSort)
      (sr := claimSort) termSig_natOps (hr := hr)
  exact ⟨tw, tn, top, hw, hn, hop,
    (semClaimTerm_natOps_iff E eqs _ _ (by dsimp; decide)).trans (by
      simp only [instF, liftRuleArgs, instantiateArgs, semNatOpsExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_isNatLog2 {w natN opN t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.term 108) w) natN) opN) claimSort t) :
    ∃ tw tn top,
      ReadsTerm rm env_v w worldSort tw ∧ ReadsTerm rm env_v natN nameSort tn ∧
      ReadsTerm rm env_v opN nameSort top ∧
      (semClaimTerm E eqs (instF σ t) ↔
        denName (instF σ tn) = SemName.embed Spec.natName ∧
        ∃ c : Lean.Name, denName (instF σ top) = SemName.embed c ∧ IsNatLog2Family E eqs c) := by
  obtain ⟨tw, tn, top, hw, hn, hop, rfl⟩ :=
    reads_op3 (T := leanNatOpsTheory) (tid := 108)
      (s₁ := worldSort) (s₂ := nameSort) (s₃ := nameSort)
      (sr := claimSort) termSig_natOps (hr := hr)
  exact ⟨tw, tn, top, hw, hn, hop,
    (semClaimTerm_natOps_iff E eqs _ _ (by dsimp; decide)).trans (by
      simp only [instF, liftRuleArgs, instantiateArgs, semNatOpsExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_isNatBitwise {w natN boolN trueN falseN bwN t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.app (.app (.app (.term 109) w) natN) boolN) trueN) falseN) bwN) claimSort t) :
    ∃ tw tn tb tt tf tbw,
      ReadsTerm rm env_v w worldSort tw ∧ ReadsTerm rm env_v natN nameSort tn ∧
      ReadsTerm rm env_v boolN nameSort tb ∧ ReadsTerm rm env_v trueN nameSort tt ∧
      ReadsTerm rm env_v falseN nameSort tf ∧ ReadsTerm rm env_v bwN nameSort tbw ∧
      (semClaimTerm E eqs (instF σ t) ↔
        denName (instF σ tn) = SemName.embed Spec.natName ∧
        ∃ boolC trueC falseC bwC : Lean.Name,
          denName (instF σ tb) = SemName.embed boolC ∧
          denName (instF σ tt) = SemName.embed trueC ∧
          denName (instF σ tf) = SemName.embed falseC ∧
          denName (instF σ tbw) = SemName.embed bwC ∧
          IsNatBitwiseFamily E eqs boolC trueC falseC bwC) := by
  obtain ⟨tw, tn, tb, tt, tf, tbw, hw, hn, hb, ht, hf, hbw, rfl⟩ :=
    reads_op6 (T := leanNatOpsTheory) (tid := 109)
      (s₁ := worldSort) (s₂ := nameSort) (s₃ := nameSort)
      (s₄ := nameSort) (s₅ := nameSort) (s₆ := nameSort)
      (sr := claimSort) termSig_natOps (hr := hr)
  exact ⟨tw, tn, tb, tt, tf, tbw, hw, hn, hb, ht, hf, hbw,
    (semClaimTerm_natOps_iff E eqs _ _ (by dsimp; decide)).trans (by
      simp only [instF, liftRuleArgs, instantiateArgs, semNatOpsExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_isNatLand {w natN opN t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.term 110) w) natN) opN) claimSort t) :
    ∃ tw tn top,
      ReadsTerm rm env_v w worldSort tw ∧ ReadsTerm rm env_v natN nameSort tn ∧
      ReadsTerm rm env_v opN nameSort top ∧
      (semClaimTerm E eqs (instF σ t) ↔
        denName (instF σ tn) = SemName.embed Spec.natName ∧
        ∃ c : Lean.Name, denName (instF σ top) = SemName.embed c ∧ IsNatLandFamily E eqs c) := by
  obtain ⟨tw, tn, top, hw, hn, hop, rfl⟩ :=
    reads_op3 (T := leanNatOpsTheory) (tid := 110)
      (s₁ := worldSort) (s₂ := nameSort) (s₃ := nameSort)
      (sr := claimSort) termSig_natOps (hr := hr)
  exact ⟨tw, tn, top, hw, hn, hop,
    (semClaimTerm_natOps_iff E eqs _ _ (by dsimp; decide)).trans (by
      simp only [instF, liftRuleArgs, instantiateArgs, semNatOpsExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_isNatLor {w natN opN t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.term 111) w) natN) opN) claimSort t) :
    ∃ tw tn top,
      ReadsTerm rm env_v w worldSort tw ∧ ReadsTerm rm env_v natN nameSort tn ∧
      ReadsTerm rm env_v opN nameSort top ∧
      (semClaimTerm E eqs (instF σ t) ↔
        denName (instF σ tn) = SemName.embed Spec.natName ∧
        ∃ c : Lean.Name, denName (instF σ top) = SemName.embed c ∧ IsNatLorFamily E eqs c) := by
  obtain ⟨tw, tn, top, hw, hn, hop, rfl⟩ :=
    reads_op3 (T := leanNatOpsTheory) (tid := 111)
      (s₁ := worldSort) (s₂ := nameSort) (s₃ := nameSort)
      (sr := claimSort) termSig_natOps (hr := hr)
  exact ⟨tw, tn, top, hw, hn, hop,
    (semClaimTerm_natOps_iff E eqs _ _ (by dsimp; decide)).trans (by
      simp only [instF, liftRuleArgs, instantiateArgs, semNatOpsExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_isNatXor {w natN opN t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.term 112) w) natN) opN) claimSort t) :
    ∃ tw tn top,
      ReadsTerm rm env_v w worldSort tw ∧ ReadsTerm rm env_v natN nameSort tn ∧
      ReadsTerm rm env_v opN nameSort top ∧
      (semClaimTerm E eqs (instF σ t) ↔
        denName (instF σ tn) = SemName.embed Spec.natName ∧
        ∃ c : Lean.Name, denName (instF σ top) = SemName.embed c ∧ IsNatXorFamily E eqs c) := by
  obtain ⟨tw, tn, top, hw, hn, hop, rfl⟩ :=
    reads_op3 (T := leanNatOpsTheory) (tid := 112)
      (s₁ := worldSort) (s₂ := nameSort) (s₃ := nameSort)
      (sr := claimSort) termSig_natOps (hr := hr)
  exact ⟨tw, tn, top, hw, hn, hop,
    (semClaimTerm_natOps_iff E eqs _ _ (by dsimp; decide)).trans (by
      simp only [instF, liftRuleArgs, instantiateArgs, semNatOpsExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_isNatShr {w natN opN t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.term 113) w) natN) opN) claimSort t) :
    ∃ tw tn top,
      ReadsTerm rm env_v w worldSort tw ∧ ReadsTerm rm env_v natN nameSort tn ∧
      ReadsTerm rm env_v opN nameSort top ∧
      (semClaimTerm E eqs (instF σ t) ↔
        denName (instF σ tn) = SemName.embed Spec.natName ∧
        ∃ c : Lean.Name, denName (instF σ top) = SemName.embed c ∧ IsNatShrFamily E eqs c) := by
  obtain ⟨tw, tn, top, hw, hn, hop, rfl⟩ :=
    reads_op3 (T := leanNatOpsTheory) (tid := 113)
      (s₁ := worldSort) (s₂ := nameSort) (s₃ := nameSort)
      (sr := claimSort) termSig_natOps (hr := hr)
  exact ⟨tw, tn, top, hw, hn, hop,
    (semClaimTerm_natOps_iff E eqs _ _ (by dsimp; decide)).trans (by
      simp only [instF, liftRuleArgs, instantiateArgs, semNatOpsExtraClaim, ↓reduceDIte]; rfl)⟩

end NatOpsDecoders

end Mettapedia.Languages.MM0.LeanLogic.CompactNatOpsSemantics
