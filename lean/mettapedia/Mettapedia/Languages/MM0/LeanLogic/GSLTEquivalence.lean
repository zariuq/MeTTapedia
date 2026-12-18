module

meta import Lean
public import Mettapedia.Languages.MM0.LeanLogic.SpecTables
public import Mettapedia.Languages.MM0.LeanLogic.ArenaStatement
public import Mettapedia.Logic.TierZero.Adequacy.LeanLogicSource
public meta import Mettapedia.Languages.MM0.LeanLogic.SpecTables
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentCommands
import all Mettapedia.Languages.MM0.SpecParserSoundness.Composition
import all Mettapedia.Languages.MM0.SpecParserSoundness.Statements
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except

/-!
# Concrete `core.mm0 + alpha.mm0` Literal GSLT Equivalence and Negative Controls

Establishes:
1. **Theorem (iii) (`leanAlpha_eq_literal_iff`)**: on the kernel-certified `leanAlphaTheory`
   decoded from exact `mm0-rs join alpha.mm0` bytes, for closed `eq E n empty l r A` statements
   under `GroundRegular ctx` and `WorldHypReady` hypotheses (including hypothesis-free statements
   and `013_thmProof`'s `has` world hypotheses), GSLT derivability in
   `withHypotheses (mm0Presentation leanAlphaTheory) B hypsJ` is literally equivalent to
   `Kernel.Derives` with allowed dummies (no `AlphaEq` quotient in the final statement).
2. **Negative Control 1 (`ctrl1_counterexample_P_Q`)**: a certified MM0 table where
   `(mm0Presentation T).Holds` derives `Q (lam(^0))` while literal `Kernel.Derives` cannot
   derive `Q e` for any `e` or any dummy extension.
3. **Negative Control 2 (`ctrl2_counterexample_subst_in_leanAlpha`)**: on `leanAlphaTheory`,
   `subst x0 (univ base) (lam x1 (univ base) x1) (lam x1 (univ base) x1)` is derivable in
   `Kernel.Derives`, `subst x0 (univ base) (lam x0 (univ base) x0) (lam x0 (univ base) x0)`
   is refused for all dummy extensions, yet both have the identical native-binder GSLT reading.
4. **Negative Control 3 (`ctrl3_mutated_mm0_axiom`)**: mutating `alphaRefl` in an in-memory
   copy of the raw `mm0-rs join alpha.mm0` bytes changes the certified decoded `Theory` and
   breaks GSLT derivability of `alpha (univ base) (univ base)`.
5. **Negative Control 4 (`ctrl4_mutated_leanLogic_module`)**: mutating `LeanLogic.module` in
   memory and elaborating through the exact `#judgment_module_file` parser breaks
   `LeanLogicSource.rules?`.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.GSLTEquivalence

open Mettapedia.OSLF.Binding (Signature Ctx Var Term Args MetaArity Ren Sub
  rename renameArgs weaken weakenVar liftRen liftSub argsToSub
  rename_id rename_comp bind_id bind_rename rename_bind bind_comp sameVar sameVar_self)
open Mettapedia.OSLF.Binding.ContextualFamily (signature Assignment generator
  instantiate instantiateArgs Judgment Operator)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.GSLT.Compilation.Correctness (Presentation)
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.SpecGrammarStage1
open Mettapedia.Languages.MM0.SpecGrammarStage2
open Mettapedia.Languages.MM0.SpecParserSoundness
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.GSLTCompleteness
open Mettapedia.Languages.MM0.LeanLogic.SpecTables

@[expose] public section

/-! ## Section 1: Decoded `leanAlphaTheory` helpers, `extCtx`, and `GroundRegular` support -/

abbrev LDerives (ctx : Context) (hyps : List Preterm) (e : Preterm) : Prop :=
  Kernel.Derives leanAlphaTheory.termSignature leanAlphaTheory.definitionSignature
    leanAlphaTheory.theoremSignature ctx hyps e

abbrev LHasType (ctx : Context) (e : Preterm) (s : Nat) : Prop :=
  Preterm.HasType leanAlphaTheory.termSignature ctx e [] s

abbrev LAlphaEqUnder (ctx : Context) (ρ : List (Nat × Nat)) (e₁ e₂ : Preterm) : Prop :=
  AlphaEqUnder leanAlphaTheory ctx ρ e₁ e₂

abbrev LAlphaEq (ctx : Context) (e₁ e₂ : Preterm) : Prop :=
  AlphaEq leanAlphaTheory ctx e₁ e₂

/-- Term indices in `leanAlphaTheory`. -/
def zeroTermIdx : Nat := 0
def baseTermIdx : Nat := 8
def emptyTermIdx : Nat := 15
def pushTermIdx : Nat := 16
def univTermIdx : Nat := 17
def constTermIdx : Nat := 18
def appTermIdx : Nat := 19
def instTermIdx : Nat := 36
def instListTermIdx : Nat := 37
def instExprTermIdx : Nat := 38

/-- Axiom indices in `leanAlphaTheory` (`48..81`). -/
def instVarAxIdx : Nat := 48
def instSortAxIdx : Nat := 49
def instConstAxIdx : Nat := 50
def instAppAxIdx : Nat := 51
def instLamAxIdx : Nat := 52
def instPiAxIdx : Nat := 53
def substVarAxIdx : Nat := 54
def substFreshAxIdx : Nat := 55
def substAppAxIdx : Nat := 56
def substLamAxIdx : Nat := 57
def substPiAxIdx : Nat := 58
def hereAxIdx : Nat := 59
def thereAxIdx : Nat := 60
def varAxIdx : Nat := 61
def symmAxIdx : Nat := 62
def transAxIdx : Nat := 63
def sortEqAxIdx : Nat := 64
def constEqAxIdx : Nat := 65
def appEqAxIdx : Nat := 66
def lamEqAxIdx : Nat := 67
def piEqAxIdx : Nat := 68
def convAxIdx : Nat := 69
def betaAxIdx : Nat := 70
def etaAxIdx : Nat := 71
def proofIrrelAxIdx : Nat := 72
def extraAxIdx : Nat := 73
def alphaReflAxIdx : Nat := 74
def alphaTransAxIdx : Nat := 75
def alphaAppAxIdx : Nat := 76
def alphaLamCongAxIdx : Nat := 77
def alphaPiCongAxIdx : Nat := 78
def alphaLamRenameAxIdx : Nat := 79
def alphaPiRenameAxIdx : Nat := 80
def eqAlphaAxIdx : Nat := 81

/-- Preterm constructors matching `leanAlphaTheory`. -/
def mkEmpty : Preterm := .term emptyTermIdx
def mkPush (G x A : Preterm) : Preterm := Preterm.applyArgs (.term pushTermIdx) [G, x, A]
def mkUniv (l : Preterm) : Preterm := Preterm.applyArgs (.term univTermIdx) [l]
def mkConst (c ls : Preterm) : Preterm := Preterm.applyArgs (.term constTermIdx) [c, ls]
def mkApp (f a : Preterm) : Preterm := Preterm.applyArgs (.term appTermIdx) [f, a]
def mkLam (x A b : Preterm) : Preterm := Preterm.applyArgs (.term lamTermIdx) [x, A, b]
def mkPi (x A b : Preterm) : Preterm := Preterm.applyArgs (.term piTermIdx) [x, A, b]
def mkInst (ls a b : Preterm) : Preterm := Preterm.applyArgs (.term instTermIdx) [ls, a, b]
def mkInstList (ls xs ys : Preterm) : Preterm := Preterm.applyArgs (.term instListTermIdx) [ls, xs, ys]
def mkInstExpr (ls a b : Preterm) : Preterm := Preterm.applyArgs (.term instExprTermIdx) [ls, a, b]
def mkSubst (x a b r : Preterm) : Preterm := Preterm.applyArgs (.term substTermIdx) [x, a, b, r]
def mkHas (E c k A : Preterm) : Preterm := Preterm.applyArgs (.term hasTermIdx) [E, c, k, A]
def mkEquation (E k a b T : Preterm) : Preterm := Preterm.applyArgs (.term equationTermIdx) [E, k, a, b, T]
def mkLookup (G x A : Preterm) : Preterm := Preterm.applyArgs (.term lookupTermIdx) [G, x, A]
def mkEq (E n G a b A : Preterm) : Preterm := Preterm.applyArgs (.term eqTermIdx) [E, n, G, a, b, A]
def mkAlpha (a b : Preterm) : Preterm := Preterm.applyArgs (.term alphaTermIdx) [a, b]

theorem applyArgs_term_inj {t₁ t₂ : Nat} {xs₁ xs₂ : List Preterm}
    (h : Preterm.applyArgs (.term t₁) xs₁ = Preterm.applyArgs (.term t₂) xs₂) :
    t₁ = t₂ ∧ xs₁ = xs₂ := by
  induction xs₁ using List.reverseRecOn generalizing xs₂ with
  | nil =>
      cases xs₂ using List.reverseRecOn with
      | nil =>
          simp only [Preterm.applyArgs, Preterm.term.injEq] at h
          exact ⟨h, rfl⟩
      | append_singleton xs2 x2 =>
          rw [Preterm.applyArgs_append] at h
          simp [Preterm.applyArgs] at h
  | append_singleton xs1 x1 ih =>
      cases xs₂ using List.reverseRecOn with
      | nil =>
          rw [Preterm.applyArgs_append] at h
          simp [Preterm.applyArgs] at h
      | append_singleton xs2 x2 =>
          rw [Preterm.applyArgs_append, Preterm.applyArgs_append] at h
          simp only [Preterm.applyArgs, Preterm.app.injEq] at h
          obtain ⟨ht, hxs⟩ := ih h.1
          exact ⟨ht, by rw [hxs, h.2]⟩

theorem forall₂_append {α β : Type} {R : α → β → Prop} {l₁ l₂ : List α} {r₁ r₂ : List β}
    (h₁ : List.Forall₂ R l₁ r₁) (h₂ : List.Forall₂ R l₂ r₂) :
    List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons ha _ ih => exact .cons ha ih

theorem forall₂_getElem {α β : Type} {R : α → β → Prop} {l : List α} {r : List β}
    (h : List.Forall₂ R l r) {p : Nat} (hl : p < l.length) (hr : p < r.length) :
    R l[p] r[p] := by
  induction h generalizing p with
  | nil => simp at hl
  | cons hab _ ih =>
      cases p with
      | zero => exact hab
      | succ p => exact ih (by simpa using hl) (by simpa using hr)

theorem ctx_wf_bound_info {sorts : SortSignature} {ctx : Context}
    (hwf : Context.WellFormed sorts ctx) {i s : Nat} (hi : ctx[i]? = some (.bound s)) :
    ∃ info, sorts s = some info ∧ info.strict = false := by
  suffices ∀ {init ext : Context}, Context.Extension sorts init ext →
      ∀ {i : Nat}, init.length ≤ i → (init ++ ext)[i]? = some (.bound s) →
      ∃ info, sorts s = some info ∧ info.strict = false from
    this hwf (Nat.zero_le _) (by simpa using hi)
  intro init ext hext
  induction hext with
  | nil initial =>
      intro i hle hget
      have hlt : i < initial.length := by
        simpa using (List.getElem?_eq_some_iff.mp hget).1
      omega
  | @cons init hd tail hadm _ ih =>
      intro i hle hget
      by_cases hEq : i = init.length
      · subst hEq
        have hhd : hd = .bound s := by
          have : (init ++ hd :: tail)[init.length]? = some hd := by simp
          rw [this] at hget; exact Option.some.inj hget
        subst hhd
        cases hadm with
        | bound hinfo hns => exact ⟨_, hinfo, hns⟩
      · have hgt : (init ++ [hd]).length ≤ i := by simp; omega
        have hget' : ((init ++ [hd]) ++ tail)[i]? = some (.bound s) := by
          simpa [List.append_assoc] using hget
        exact ih hgt hget'

/-- Helper to determine if a sort is strictly non-expr, non-scope, non-claim (`1..7`). -/
def isAtomicSort (s : Nat) : Bool :=
  1 ≤ s && s ≤ 7

/-- Extract the head term index of an application spine `Preterm.applyArgs (.term tid) args`. -/
def headTermIdx : Preterm → Option Nat
  | .term tid => some tid
  | .app f _ => headTermIdx f
  | .var _ => none

/-- True iff the preterm's head is one of the purely atomic claim constructors (`tid < 38`). -/
def isAtomicClaimHead (e : Preterm) : Bool :=
  match headTermIdx e with
  | some tid => tid < 38
  | none => false

/-- Decidable `Bool` check of `leanAlphaTheory`'s theorem-table head and argument profile. -/
def checkLeanAlphaTheorems : Bool :=
  leanAlphaTheory.sorts.all (fun p => if p.2.provable then p.1 == claimSortIdx else true) &&
  leanAlphaTheory.theorems.all fun p =>
    decide (p.1 < 82) &&
    (if p.1 < 48 then
      p.2.arguments.all (fun b => match b with
        | .bound _ => false
        | .regular s deps => isAtomicSort s && decide (deps = ∅)) &&
      isAtomicClaimHead p.2.conclusion &&
      p.2.hypotheses.all isAtomicClaimHead
    else true) &&
    (if headTermIdx p.2.conclusion == some substTermIdx then decide (54 ≤ p.1 && p.1 ≤ 58) else true) &&
    (if headTermIdx p.2.conclusion == some alphaTermIdx then decide (74 ≤ p.1 && p.1 ≤ 80) else true)

/-- Single bundled `decide +kernel` check of `leanAlphaTheory`'s decoded sort/term/axiom
structural profile and the exact `TermDecl`s of `empty..alpha`. Evaluating this bundle once
avoids re-reducing `applyDecls {} leanAlphaDecls` across individual lemmas. -/
private theorem leanAlpha_profile_bundle :
    (∀ p ∈ leanAlphaTheory.sorts, p.2.strict = false → p.1 = exprSortIdx) ∧
    (leanAlphaTheory.sortSignature exprSortIdx = some {}) ∧
    (∀ p ∈ leanAlphaTheory.sorts, isAtomicSort p.1 = true → p.2.strict = true) ∧
    (∀ p ∈ leanAlphaTheory.terms, p.1 < 45) ∧
    (∀ p ∈ leanAlphaTheory.terms, isAtomicSort p.2.resultSort = true →
      p.2.arguments.all (fun b => match b with
        | .bound _ => false
        | .regular s deps => isAtomicSort s && decide (deps = ∅)) = true) ∧
    (∀ p ∈ leanAlphaTheory.terms,
      p.1 ≠ lamTermIdx → p.1 ≠ piTermIdx → p.1 ≠ substTermIdx →
      p.2.arguments.all (fun b => match b with
        | .bound _ => false
        | .regular _ deps => decide (deps = ∅)) = true) ∧
    (∀ p ∈ leanAlphaTheory.terms, p.2.resultSort = exprSortIdx →
      p.1 = univTermIdx ∨ p.1 = constTermIdx ∨ p.1 = appTermIdx ∨
      p.1 = lamTermIdx ∨ p.1 = piTermIdx) ∧
    (∀ p ∈ leanAlphaTheory.terms, p.2.resultSort = scopeSortIdx →
      p.1 = emptyTermIdx ∨ p.1 = pushTermIdx) ∧
    (∀ p ∈ leanAlphaTheory.terms, p.2.resultSort = claimSortIdx → p.1 < 38 →
      p.2.arguments.all (fun b => match b with
        | .bound _ => false
        | .regular s deps => isAtomicSort s && decide (deps = ∅)) = true) ∧
    (checkLeanAlphaTheorems = true) ∧
    (leanAlphaTheory.termSignature emptyTermIdx = some ⟨[], scopeSortIdx, ∅⟩) ∧
    (leanAlphaTheory.termSignature pushTermIdx =
      some ⟨[.regular scopeSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅], scopeSortIdx, ∅⟩) ∧
    (leanAlphaTheory.termSignature univTermIdx =
      some ⟨[.regular levelSortIdx ∅], exprSortIdx, ∅⟩) ∧
    (leanAlphaTheory.termSignature constTermIdx =
      some ⟨[.regular nameSortIdx ∅, .regular levelsSortIdx ∅], exprSortIdx, ∅⟩) ∧
    (leanAlphaTheory.termSignature appTermIdx =
      some ⟨[.regular exprSortIdx ∅, .regular exprSortIdx ∅], exprSortIdx, ∅⟩) ∧
    (leanAlphaTheory.termSignature lamTermIdx =
      some ⟨[.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0}], exprSortIdx, ∅⟩) ∧
    (leanAlphaTheory.termSignature piTermIdx =
      some ⟨[.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0}], exprSortIdx, ∅⟩) ∧
    (leanAlphaTheory.termSignature instExprTermIdx =
      some ⟨[.regular levelsSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅], claimSortIdx, ∅⟩) ∧
    (leanAlphaTheory.termSignature substTermIdx =
      some ⟨[.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0}, .regular exprSortIdx ∅],
        claimSortIdx, ∅⟩) ∧
    (leanAlphaTheory.termSignature hasTermIdx =
      some ⟨[.regular worldSortIdx ∅, .regular nameSortIdx ∅, .regular numSortIdx ∅, .regular exprSortIdx ∅],
        claimSortIdx, ∅⟩) ∧
    (leanAlphaTheory.termSignature equationTermIdx =
      some ⟨[.regular worldSortIdx ∅, .regular numSortIdx ∅, .regular exprSortIdx ∅,
        .regular exprSortIdx ∅, .regular exprSortIdx ∅], claimSortIdx, ∅⟩) ∧
    (leanAlphaTheory.termSignature lookupTermIdx =
      some ⟨[.regular scopeSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅], claimSortIdx, ∅⟩) ∧
    (leanAlphaTheory.termSignature eqTermIdx =
      some ⟨[.regular worldSortIdx ∅, .regular numSortIdx ∅, .regular scopeSortIdx ∅,
        .regular exprSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅], claimSortIdx, ∅⟩) ∧
    (leanAlphaTheory.termSignature alphaTermIdx =
      some ⟨[.regular exprSortIdx ∅, .regular exprSortIdx ∅], claimSortIdx, ∅⟩) := by
  decide +kernel

/-- Only sort `expr` (`9`) is non-strict and non-free in `leanAlphaTheory`. -/
theorem leanAlpha_dummyAllowed_iff (s : Nat) :
    DummyAllowedVal leanAlphaTheory s ↔ s = exprSortIdx := by
  constructor
  · rintro ⟨info, hs, hns, _⟩
    exact leanAlpha_profile_bundle.1 (s, info) (list_lookup_mem hs) hns
  · rintro rfl
    exact ⟨{}, leanAlpha_profile_bundle.2.1, rfl, rfl⟩

/-- Extend a context with `k` fresh `.bound exprSortIdx` dummy variables. -/
def extCtx (ctx : Context) (k : Nat) : Context :=
  ctx ++ List.replicate k (Binder.bound exprSortIdx)

theorem extCtx_zero (ctx : Context) : extCtx ctx 0 = ctx := by simp [extCtx]

theorem extCtx_add (ctx : Context) (k₁ k₂ : Nat) :
    extCtx (extCtx ctx k₁) k₂ = extCtx ctx (k₁ + k₂) := by
  simp only [extCtx, List.append_assoc, List.replicate_add]

theorem extCtx_length (ctx : Context) (k : Nat) :
    (extCtx ctx k).length = ctx.length + k := by simp [extCtx]

theorem extCtx_getElem?_lt {ctx : Context} {k i : Nat} (hi : i < ctx.length) :
    (extCtx ctx k)[i]? = ctx[i]? := by
  simp [extCtx, List.getElem?_append_left hi]

theorem extCtx_getElem?_ge {ctx : Context} {k i : Nat}
    (hlo : ctx.length ≤ i) (hhi : i < ctx.length + k) :
    (extCtx ctx k)[i]? = some (Binder.bound exprSortIdx) := by
  have h1 : i - ctx.length < k := by omega
  simp [extCtx, List.getElem?_append_right hlo, h1]

theorem extCtx_groundRegular {ctx : Context} (hg : GroundRegular ctx) (k : Nat) :
    GroundRegular (extCtx ctx k) := by
  have hrep : List.replicate k (Binder.bound exprSortIdx) =
      (List.replicate k exprSortIdx).map Binder.bound := by simp [List.map_replicate]
  rw [extCtx, hrep]
  exact hg.append_dummies _

theorem extCtx_wellFormed {ctx : Context}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (k : Nat) :
    Context.WellFormed leanAlphaTheory.sortSignature (extCtx ctx k) := by
  induction k with
  | zero => simpa [extCtx] using hwf
  | succ k ih =>
      have heq : extCtx ctx (k + 1) = extCtx ctx k ++ [Binder.bound exprSortIdx] := by
        simp [extCtx, List.replicate_succ', List.append_assoc]
      rw [heq]
      exact context_wf_append_bound ih leanAlpha_profile_bundle.2.1 rfl

theorem extCtx_derives_mono {ctx : Context} {hyps : List Preterm} {e : Preterm}
    {k₁ k₂ : Nat} (hle : k₁ ≤ k₂)
    (h : LDerives (extCtx ctx k₁) hyps e) :
    LDerives (extCtx ctx k₂) hyps e := by
  have heq : extCtx ctx k₂ = extCtx (extCtx ctx k₁) (k₂ - k₁) := by
    rw [extCtx_add, Nat.add_sub_of_le hle]
  rw [heq]
  exact derives_weakenContext leanAlphaTheory_tableWF h _

theorem extCtx_hasType_mono {ctx : Context} {e : Preterm} {s k₁ k₂ : Nat} (hle : k₁ ≤ k₂)
    (h : LHasType (extCtx ctx k₁) e s) :
    LHasType (extCtx ctx k₂) e s := by
  have heq : extCtx ctx k₂ = extCtx (extCtx ctx k₁) (k₂ - k₁) := by
    rw [extCtx_add, Nat.add_sub_of_le hle]
  rw [heq]
  exact h.weakenContext _

theorem alphaEqUnder_weakenContext {T : Theory} {ctx : Context} (hg : GroundRegular ctx)
    (extra : Context) {ρ : List (Nat × Nat)} {e₁ e₂ : Preterm}
    (h : AlphaEqUnder T ctx ρ e₁ e₂) :
    AlphaEqUnder T (ctx ++ extra) ρ e₁ e₂ := by
  induction h with
  | bvar hi hj hlp =>
      have hli : _ < ctx.length := (List.getElem?_eq_some_iff.mp hi).1
      have hlj : _ < ctx.length := (List.getElem?_eq_some_iff.mp hj).1
      exact .bvar (by rw [List.getElem?_append_left hli]; exact hi)
        (by rw [List.getElem?_append_left hlj]; exact hj) hlp
  | @rvar ρ i s deps hi _ =>
      have hli : i < ctx.length := (List.getElem?_eq_some_iff.mp hi).1
      have hdeps : deps = ∅ := hg _ (List.mem_of_getElem? hi) s deps rfl
      subst hdeps
      refine .rvar (by rw [List.getElem?_append_left hli]; exact hi) ?_
      intro d hd
      simp [boundDeps] at hd
  | term hsig hl1 hl2 hb _ ih =>
      refine .term hsig hl1 hl2 ?_ ih
      intro p s hp
      obtain ⟨x₁, x₂, h1, h2, hc1, hc2⟩ := hb p s hp
      have hlx1 : x₁ < ctx.length := (List.getElem?_eq_some_iff.mp hc1).1
      have hlx2 : x₂ < ctx.length := (List.getElem?_eq_some_iff.mp hc2).1
      exact ⟨x₁, x₂, h1, h2, by rw [List.getElem?_append_left hlx1]; exact hc1,
        by rw [List.getElem?_append_left hlx2]; exact hc2⟩

theorem extCtx_alphaEq_mono {ctx : Context} (hg : GroundRegular ctx)
    {e₁ e₂ : Preterm} {k₁ k₂ : Nat} (hle : k₁ ≤ k₂)
    (h : LAlphaEq (extCtx ctx k₁) e₁ e₂) :
    LAlphaEq (extCtx ctx k₂) e₁ e₂ := by
  have heq : extCtx ctx k₂ = extCtx (extCtx ctx k₁) (k₂ - k₁) := by
    rw [extCtx_add, Nat.add_sub_of_le hle]
  rw [heq]
  exact alphaEqUnder_weakenContext (extCtx_groundRegular hg k₁) _ h

/-- Under `GroundRegular ctx`, `Preterm.HasVar` at any declared bound variable coincides
with syntactic occurrence `Preterm.Occurs`. -/
theorem hasVar_iff_occurs_of_groundRegular {ctx : Context} (hg : GroundRegular ctx)
    {v s : Nat} (hv : ctx[v]? = some (.bound s)) (e : Preterm) :
    Preterm.HasVar ctx v e ↔ Preterm.Occurs v e := by
  constructor
  · intro h
    induction h with
    | bound _ => exact .var
    | regular hreg hmem =>
        have hempty := hg _ (List.mem_of_getElem? hreg) _ _ rfl
        subst hempty
        simp at hmem
    | function _ ih => exact .function ih
    | argument _ ih => exact .argument ih
  · intro h
    exact h.hasVar_of_bound hv

theorem not_occurs_of_varsBelow {n v : Nat} (hle : n ≤ v) {e : Preterm}
    (hb : Preterm.VarsBelow n e) : ¬ Preterm.Occurs v e := by
  intro hoc
  induction hoc with
  | var =>
      have : v < n := hb
      omega
  | function _ ih => exact ih hb.1
  | argument _ ih => exact ih hb.2

/-- Every declared term in `leanAlphaTheory` is well-typed with known sort & binder profile. -/
theorem leanAlpha_term_sig_lt (tid : Nat) (td : TermDecl)
    (h : leanAlphaTheory.termSignature tid = some td) : tid < 45 :=
  leanAlpha_profile_bundle.2.2.2.1 (tid, td) (list_lookup_mem h)

theorem leanAlpha_atomic_sort_strict :
    ∀ p ∈ leanAlphaTheory.sorts, isAtomicSort p.1 = true → p.2.strict = true :=
  leanAlpha_profile_bundle.2.2.1

/-- Every term whose result sort is in `1..7` has only `.regular s ∅` arguments of sorts in `1..7`. -/
theorem leanAlpha_atomic_term_args :
    ∀ p ∈ leanAlphaTheory.terms, isAtomicSort p.2.resultSort = true →
      p.2.arguments.all (fun b => match b with
        | .bound _ => false
        | .regular s deps => isAtomicSort s && decide (deps = ∅)) = true :=
  leanAlpha_profile_bundle.2.2.2.2.1

/-- Only `lam` (`20`), `pi` (`21`), and `subst` (`39`) have `.bound` arguments in `leanAlphaTheory`. -/
theorem leanAlpha_bound_terms_only :
    ∀ p ∈ leanAlphaTheory.terms,
      p.1 ≠ lamTermIdx → p.1 ≠ piTermIdx → p.1 ≠ substTermIdx →
      p.2.arguments.all (fun b => match b with
        | .bound _ => false
        | .regular _ deps => decide (deps = ∅)) = true :=
  leanAlpha_profile_bundle.2.2.2.2.2.1

/-- Only terms `17..21` have result sort `expr` (`9`). -/
theorem leanAlpha_expr_terms :
    ∀ p ∈ leanAlphaTheory.terms, p.2.resultSort = exprSortIdx →
      p.1 = univTermIdx ∨ p.1 = constTermIdx ∨ p.1 = appTermIdx ∨
      p.1 = lamTermIdx ∨ p.1 = piTermIdx :=
  leanAlpha_profile_bundle.2.2.2.2.2.2.1

/-- Only terms `15..16` have result sort `scope` (`8`). -/
theorem leanAlpha_scope_terms :
    ∀ p ∈ leanAlphaTheory.terms, p.2.resultSort = scopeSortIdx →
      p.1 = emptyTermIdx ∨ p.1 = pushTermIdx :=
  leanAlpha_profile_bundle.2.2.2.2.2.2.2.1

/-- Every term `tid < 38` with result sort `claim` (`25..37`) takes only atomic-sort arguments. -/
theorem leanAlpha_nonExpr_claim_terms :
    ∀ p ∈ leanAlphaTheory.terms, p.2.resultSort = claimSortIdx → p.1 < 38 →
      p.2.arguments.all (fun b => match b with
        | .bound _ => false
        | .regular s deps => isAtomicSort s && decide (deps = ∅)) = true :=
  leanAlpha_profile_bundle.2.2.2.2.2.2.2.2.1

theorem leanAlpha_provable_sort_eq_claim {s : Nat} {info : SortInfo}
    (hs : leanAlphaTheory.sortSignature s = some info) (hp : info.provable = true) :
    s = claimSortIdx := by
  have hall := (Bool.and_eq_true _ _).mp leanAlpha_profile_bundle.2.2.2.2.2.2.2.2.2.1
  have h := List.all_eq_true.mp hall.1 (s, info) (list_lookup_mem hs)
  simp only [hp, ↓reduceIte, beq_iff_eq] at h
  exact h

/-- Every axiom `idx < 48` has only ground atomic-sort arguments (no `expr`, `scope`, or `.bound`). -/
theorem leanAlpha_level_axioms_atomic :
    ∀ p ∈ leanAlphaTheory.theorems, p.1 < 48 →
      p.2.arguments.all (fun b => match b with
        | .bound _ => false
        | .regular s deps => isAtomicSort s && decide (deps = ∅)) = true := by
  intro p hp hlt
  have hall := (Bool.and_eq_true _ _).mp leanAlpha_profile_bundle.2.2.2.2.2.2.2.2.2.1
  have h := List.all_eq_true.mp hall.2 p hp
  simp only [Bool.and_eq_true, hlt, ↓reduceIte] at h
  exact h.1.1.2.1.1

theorem leanAlpha_theorems_lt_82 : ∀ p ∈ leanAlphaTheory.theorems, p.1 < 82 := by
  intro p hp
  have hall := (Bool.and_eq_true _ _).mp leanAlpha_profile_bundle.2.2.2.2.2.2.2.2.2.1
  have h := List.all_eq_true.mp hall.2 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

theorem leanAlpha_level_axioms_heads :
    ∀ p ∈ leanAlphaTheory.theorems, p.1 < 48 →
      isAtomicClaimHead p.2.conclusion = true ∧ p.2.hypotheses.all isAtomicClaimHead = true := by
  intro p hp hlt
  have hall := (Bool.and_eq_true _ _).mp leanAlpha_profile_bundle.2.2.2.2.2.2.2.2.2.1
  have h := List.all_eq_true.mp hall.2 p hp
  simp only [Bool.and_eq_true, hlt, ↓reduceIte] at h
  exact ⟨h.1.1.2.1.2, h.1.1.2.2⟩

theorem leanAlpha_subst_axioms_range :
    ∀ p ∈ leanAlphaTheory.theorems, headTermIdx p.2.conclusion = some substTermIdx →
      54 ≤ p.1 ∧ p.1 ≤ 58 := by
  intro p hp hh
  have hall := (Bool.and_eq_true _ _).mp leanAlpha_profile_bundle.2.2.2.2.2.2.2.2.2.1
  have h := List.all_eq_true.mp hall.2 p hp
  simp only [Bool.and_eq_true, hh, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h
  exact h.1.2

theorem leanAlpha_alpha_axioms_range :
    ∀ p ∈ leanAlphaTheory.theorems, headTermIdx p.2.conclusion = some alphaTermIdx →
      74 ≤ p.1 ∧ p.1 ≤ 80 := by
  intro p hp hh
  have hall := (Bool.and_eq_true _ _).mp leanAlpha_profile_bundle.2.2.2.2.2.2.2.2.2.1
  have h := List.all_eq_true.mp hall.2 p hp
  simp only [Bool.and_eq_true, hh, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h
  exact h.2

theorem varsBelow_applyArgs_args {n : Nat} {f : Preterm} {args : List Preterm}
    (h : Preterm.VarsBelow n (Preterm.applyArgs f args)) :
    ∀ a ∈ args, Preterm.VarsBelow n a := by
  induction args using List.reverseRecOn with
  | nil => intro _ ha; cases ha
  | append_singleton xs x ih =>
      rw [Preterm.applyArgs_append] at h
      intro a ha
      rcases List.mem_append.mp ha with h1 | h2
      · exact ih h.1 a h1
      · rw [List.mem_singleton.mp h2]; exact h.2

theorem boundDeps_empty (bs : Context) : boundDeps bs ∅ = [] := by
  simp [boundDeps]

theorem getElem?_zip_of_getElem? {α β : Type} {l₁ : List α} {l₂ : List β} {i : Nat} {a : α} {b : β}
    (h₁ : l₁[i]? = some a) (h₂ : l₂[i]? = some b) :
    (l₁.zip l₂)[i]? = some (a, b) := by
  have hi1 : i < l₁.length := (List.getElem?_eq_some_iff.mp h₁).1
  have hi2 : i < l₂.length := (List.getElem?_eq_some_iff.mp h₂).1
  have hi : i < (l₁.zip l₂).length := by simp; omega
  rw [List.getElem?_eq_getElem hi, List.getElem_zip]
  have ha : l₁[i] = a := by rw [List.getElem?_eq_getElem hi1] at h₁; exact Option.some.inj h₁
  have hb : l₂[i] = b := by rw [List.getElem?_eq_getElem hi2] at h₂; exact Option.some.inj h₂
  rw [ha, hb]

/-- Decoded `TermDecl` lookups for the `expr`, `scope`, and `expr`-bearing `claim` constructors. -/
theorem td_empty : leanAlphaTheory.termSignature emptyTermIdx = some ⟨[], scopeSortIdx, ∅⟩ :=
  leanAlpha_profile_bundle.2.2.2.2.2.2.2.2.2.2.1
theorem td_push : leanAlphaTheory.termSignature pushTermIdx =
    some ⟨[.regular scopeSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅], scopeSortIdx, ∅⟩ :=
  leanAlpha_profile_bundle.2.2.2.2.2.2.2.2.2.2.2.1
theorem td_univ : leanAlphaTheory.termSignature univTermIdx =
    some ⟨[.regular levelSortIdx ∅], exprSortIdx, ∅⟩ :=
  leanAlpha_profile_bundle.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem td_const : leanAlphaTheory.termSignature constTermIdx =
    some ⟨[.regular nameSortIdx ∅, .regular levelsSortIdx ∅], exprSortIdx, ∅⟩ :=
  leanAlpha_profile_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem td_app : leanAlphaTheory.termSignature appTermIdx =
    some ⟨[.regular exprSortIdx ∅, .regular exprSortIdx ∅], exprSortIdx, ∅⟩ :=
  leanAlpha_profile_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem td_lam : leanAlphaTheory.termSignature lamTermIdx =
    some ⟨[.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0}], exprSortIdx, ∅⟩ :=
  leanAlpha_profile_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem td_pi : leanAlphaTheory.termSignature piTermIdx =
    some ⟨[.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0}], exprSortIdx, ∅⟩ :=
  leanAlpha_profile_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem td_instExpr : leanAlphaTheory.termSignature instExprTermIdx =
    some ⟨[.regular levelsSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅], claimSortIdx, ∅⟩ :=
  leanAlpha_profile_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem td_subst : leanAlphaTheory.termSignature substTermIdx =
    some ⟨[.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0}, .regular exprSortIdx ∅],
      claimSortIdx, ∅⟩ :=
  leanAlpha_profile_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem td_has : leanAlphaTheory.termSignature hasTermIdx =
    some ⟨[.regular worldSortIdx ∅, .regular nameSortIdx ∅, .regular numSortIdx ∅, .regular exprSortIdx ∅],
      claimSortIdx, ∅⟩ :=
  leanAlpha_profile_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem td_equation : leanAlphaTheory.termSignature equationTermIdx =
    some ⟨[.regular worldSortIdx ∅, .regular numSortIdx ∅, .regular exprSortIdx ∅,
      .regular exprSortIdx ∅, .regular exprSortIdx ∅], claimSortIdx, ∅⟩ :=
  leanAlpha_profile_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem td_lookup : leanAlphaTheory.termSignature lookupTermIdx =
    some ⟨[.regular scopeSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅], claimSortIdx, ∅⟩ :=
  leanAlpha_profile_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem td_eq : leanAlphaTheory.termSignature eqTermIdx =
    some ⟨[.regular worldSortIdx ∅, .regular numSortIdx ∅, .regular scopeSortIdx ∅,
      .regular exprSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅], claimSortIdx, ∅⟩ :=
  leanAlpha_profile_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem td_alpha : leanAlphaTheory.termSignature alphaTermIdx =
    some ⟨[.regular exprSortIdx ∅, .regular exprSortIdx ∅], claimSortIdx, ∅⟩ :=
  leanAlpha_profile_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- General helper: decompose `HasType` on a fully applied term into its head `tid`, `td`,
and `List.Forall₂` argument typing. -/
theorem hasType_head_args {sig : TermSignature} {ctx : Context} {e : Preterm} {rem : Context} {s : Nat}
    (ht : Preterm.HasType sig ctx e rem s) :
    (∃ i b, e = .var i ∧ rem = [] ∧ ctx[i]? = some b ∧ b.sort = s) ∨
    (∃ tid td args, e = Preterm.applyArgs (.term tid) args ∧
      sig tid = some td ∧ td.resultSort = s ∧
      ∃ pref, td.arguments = pref ++ rem ∧
        List.Forall₂ (Preterm.FitsBinder sig ctx) args pref) := by
  induction ht with
  | var hi => exact Or.inl ⟨_, _, rfl, rfl, hi, rfl⟩
  | term hf => exact Or.inr ⟨_, _, [], rfl, hf, rfl, [], rfl, .nil⟩
  | @bound f idx sort res rem' _ hctx ih =>
      rcases ih with ⟨_, _, _, hrem, _, _⟩ | ⟨tid, td, args, heq, hf, hrs, pref, hsplit, hfa⟩
      · cases hrem
      · refine Or.inr ⟨tid, td, args ++ [.var idx], ?_, hf, hrs, pref ++ [.bound sort], ?_, ?_⟩
        · rw [heq, Preterm.applyArgs_append]; rfl
        · rw [List.append_assoc, List.singleton_append]; exact hsplit
        · exact forall₂_append hfa (.cons (.bound hctx) .nil)
  | @regular f a sort res deps rem' _ ha ih =>
      rcases ih with ⟨_, _, _, hrem, _, _⟩ | ⟨tid, td, args, heq, hf, hrs, pref, hsplit, hfa⟩
      · cases hrem
      · refine Or.inr ⟨tid, td, args ++ [a], ?_, hf, hrs, pref ++ [.regular sort deps], ?_, ?_⟩
        · rw [heq, Preterm.applyArgs_append]; rfl
        · rw [List.append_assoc, List.singleton_append]; exact hsplit
        · exact forall₂_append hfa (.cons (.regular ha) .nil)

/-- Typing inversion for any `expr`-sorted term in `leanAlphaTheory`. -/
theorem hasType_expr_inv {ctx : Context} {e : Preterm} (ht : LHasType ctx e exprSortIdx) :
    (∃ i b, e = .var i ∧ ctx[i]? = some b ∧ b.sort = exprSortIdx) ∨
    (∃ l, e = mkUniv l ∧ LHasType ctx l levelSortIdx) ∨
    (∃ c ls, e = mkConst c ls ∧ LHasType ctx c nameSortIdx ∧ LHasType ctx ls levelsSortIdx) ∨
    (∃ f a, e = mkApp f a ∧ LHasType ctx f exprSortIdx ∧ LHasType ctx a exprSortIdx) ∨
    (∃ x A b, e = mkLam (.var x) A b ∧ ctx[x]? = some (.bound exprSortIdx) ∧
      LHasType ctx A exprSortIdx ∧ LHasType ctx b exprSortIdx) ∨
    (∃ x A b, e = mkPi (.var x) A b ∧ ctx[x]? = some (.bound exprSortIdx) ∧
      LHasType ctx A exprSortIdx ∧ LHasType ctx b exprSortIdx) := by
  rcases hasType_head_args ht with ⟨i, b, he, _, hi, hs⟩ | ⟨tid, td, args, he, hf, hrs, pref, hsplit, hfa⟩
  · exact Or.inl ⟨i, b, he, hi, hs⟩
  · simp only [List.append_nil] at hsplit
    subst hsplit
    have hmem := list_lookup_mem hf
    rcases leanAlpha_expr_terms (tid, td) hmem hrs with h1 | h2 | h3 | h4 | h5
    · subst h1
      rw [td_univ] at hf; cases hf
      rcases hfa with _ | ⟨ha1, _ | _⟩
      cases ha1 with | regular hl => exact Or.inr (Or.inl ⟨_, he, hl⟩)
    · subst h2
      rw [td_const] at hf; cases hf
      rcases hfa with _ | ⟨ha1, _ | ⟨ha2, _ | _⟩⟩
      cases ha1 with | regular hc => cases ha2 with | regular hls =>
        exact Or.inr (Or.inr (Or.inl ⟨_, _, he, hc, hls⟩))
    · subst h3
      rw [td_app] at hf; cases hf
      rcases hfa with _ | ⟨ha1, _ | ⟨ha2, _ | _⟩⟩
      cases ha1 with | regular hf' => cases ha2 with | regular ha' =>
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, he, hf', ha'⟩)))
    · subst h4
      rw [td_lam] at hf; cases hf
      rcases hfa with _ | ⟨ha1, _ | ⟨ha2, _ | ⟨ha3, _ | _⟩⟩⟩
      cases ha1 with | bound hx => cases ha2 with | regular hA => cases ha3 with | regular hb =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, he, hx, hA, hb⟩))))
    · subst h5
      rw [td_pi] at hf; cases hf
      rcases hfa with _ | ⟨ha1, _ | ⟨ha2, _ | ⟨ha3, _ | _⟩⟩⟩
      cases ha1 with | bound hx => cases ha2 with | regular hA => cases ha3 with | regular hb =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, he, hx, hA, hb⟩))))

/-- Typing constructors for `expr` and `claim` terms in `leanAlphaTheory`. -/
theorem hasType_mkUniv {ctx : Context} {l : Preterm} (hl : LHasType ctx l levelSortIdx) :
    LHasType ctx (mkUniv l) exprSortIdx :=
  .regular (.term td_univ) hl

theorem hasType_mkConst {ctx : Context} {c ls : Preterm}
    (hc : LHasType ctx c nameSortIdx) (hls : LHasType ctx ls levelsSortIdx) :
    LHasType ctx (mkConst c ls) exprSortIdx :=
  .regular (.regular (.term td_const) hc) hls

theorem hasType_mkApp {ctx : Context} {f a : Preterm}
    (hf : LHasType ctx f exprSortIdx) (ha : LHasType ctx a exprSortIdx) :
    LHasType ctx (mkApp f a) exprSortIdx :=
  .regular (.regular (.term td_app) hf) ha

theorem hasType_mkLam {ctx : Context} {x : Nat} {A b : Preterm}
    (hx : ctx[x]? = some (.bound exprSortIdx))
    (hA : LHasType ctx A exprSortIdx) (hb : LHasType ctx b exprSortIdx) :
    LHasType ctx (mkLam (.var x) A b) exprSortIdx :=
  .regular (.regular (.bound (.term td_lam) hx) hA) hb

theorem hasType_mkPi {ctx : Context} {x : Nat} {A b : Preterm}
    (hx : ctx[x]? = some (.bound exprSortIdx))
    (hA : LHasType ctx A exprSortIdx) (hb : LHasType ctx b exprSortIdx) :
    LHasType ctx (mkPi (.var x) A b) exprSortIdx :=
  .regular (.regular (.bound (.term td_pi) hx) hA) hb

theorem hasType_mkEmpty {ctx : Context} : LHasType ctx mkEmpty scopeSortIdx :=
  .term td_empty

theorem hasType_mkPush {ctx : Context} {G x A : Preterm}
    (hG : LHasType ctx G scopeSortIdx) (hx : LHasType ctx x exprSortIdx)
    (hA : LHasType ctx A exprSortIdx) :
    LHasType ctx (mkPush G x A) scopeSortIdx :=
  .regular (.regular (.regular (.term td_push) hG) hx) hA

theorem applyArgs_term_ne_var (tid i : Nat) (args : List Preterm) :
    Preterm.applyArgs (.term tid) args ≠ .var i := by
  cases args using List.reverseRecOn with
  | nil => simp [Preterm.applyArgs]
  | append_singleton xs x => rw [Preterm.applyArgs_append]; simp [Preterm.applyArgs]

theorem fitsBinder_regular_hasType {sig : TermSignature} {ctx : Context}
    {e : Preterm} {s : Nat} {deps : Finset Nat}
    (h : Preterm.FitsBinder sig ctx e (.regular s deps)) : Preterm.HasType sig ctx e [] s := by
  cases h with | regular ht => exact ht

theorem boundDeps_lam :
    boundDeps [.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0}] {0} = [0] := by
  decide

/-- Clean structural proof that `AlphaEqUnder` on any well-typed term of atomic sort `1..7` is `=`. -/
theorem alphaEqUnder_eq_of_atomic {ctx : Context}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    {s : Nat} (hs : isAtomicSort s = true) {ρ : List (Nat × Nat)} {e₁ e₂ : Preterm}
    (ht : LHasType ctx e₁ s) (hα : LAlphaEqUnder ctx ρ e₁ e₂) : e₁ = e₂ := by
  induction hα generalizing s with
  | @bvar ρ i j s' hi _ _ =>
      cases ht with | var hv =>
        rw [hi] at hv; cases hv
        obtain ⟨info, hinfo, hns⟩ := ctx_wf_bound_info hwf hi
        have htrue := leanAlpha_atomic_sort_strict (s', info) (list_lookup_mem hinfo) hs
        rw [htrue] at hns; cases hns
  | rvar _ _ => rfl
  | @term ρ tid td args₁ args₂ hsig hl1 hl2 _ hreg ih =>
      rcases hasType_head_args ht with ⟨i, _, heq, _, _, _⟩ | ⟨tid', td', args', heq, hf', hrs', pref, hsplit, hfa⟩
      · exact absurd heq (applyArgs_term_ne_var tid i args₁)
      · simp only [List.append_nil] at hsplit; subst hsplit
        have ⟨htid, hargs⟩ := applyArgs_term_inj heq
        subst htid; subst hargs
        rw [hsig] at hf'; cases hf'
        subst hrs'
        have hall := leanAlpha_atomic_term_args (tid, td) (list_lookup_mem hsig) hs
        have hargsEq : args₁ = args₂ := by
          apply List.ext_getElem (by omega)
          intro p hp1 hp2
          have hpTd : p < td.arguments.length := by omega
          cases hb : td.arguments[p]? with
          | none => exact absurd (List.getElem?_eq_none_iff.mp hb) (by omega)
          | some b =>
              have hbMem : b ∈ td.arguments := List.mem_of_getElem? hb
              have hbOk := (List.all_eq_true.mp hall) b hbMem
              cases b with
              | bound _ => simp at hbOk
              | regular sa deps =>
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbOk
                  rcases hbOk with ⟨hsa, hdeps⟩
                  subst hdeps
                  have hfits : Preterm.FitsBinder leanAlphaTheory.termSignature ctx args₁[p] (.regular sa ∅) := by
                    have := forall₂_getElem hfa hp1 hpTd
                    have hget : td.arguments[p] = .regular sa ∅ := by
                      have := List.getElem?_eq_getElem hpTd; rw [hb] at this; exact Option.some.inj this.symm
                    rwa [hget] at this
                  have hta := fitsBinder_regular_hasType hfits
                  have hbp : boundDeps td.arguments ∅ = [] := by simp [boundDeps]
                  have hex : extractBoundPairs args₁ args₂ (boundDeps td.arguments ∅) = some [] := by
                    rw [hbp]; rfl
                  exact ih p sa ∅ args₁[p] args₂[p] [] hb
                    (List.getElem?_eq_getElem hp1) (List.getElem?_eq_getElem hp2) hex hsa hta
        rw [hargsEq]

theorem sizeOf_le_applyArgs (g : Preterm) (xs : List Preterm) :
    sizeOf g ≤ sizeOf (Preterm.applyArgs g xs) := by
  induction xs generalizing g with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
      have hstep : sizeOf g ≤ sizeOf (Preterm.app g b) := by
        simp only [Preterm.app.sizeOf_spec]; omega
      exact Nat.le_trans hstep (ih (Preterm.app g b))

theorem sizeOf_mem_applyArgs {f arg : Preterm} {args : List Preterm} (hm : arg ∈ args) :
    sizeOf arg < sizeOf (Preterm.applyArgs f args) := by
  induction args generalizing f with
  | nil => cases hm
  | cons a rest ih =>
      simp only [Preterm.applyArgs]
      rcases List.mem_cons.mp hm with rfl | hrest
      · have hle := sizeOf_le_applyArgs (Preterm.app f arg) rest
        have hlt : sizeOf arg < sizeOf (Preterm.app f arg) := by
          simp only [Preterm.app.sizeOf_spec]; omega
        omega
      · exact ih hrest

/-- Every variable occurring in a well-typed atomic-sort term is a regular atomic-sort variable. -/
theorem atomic_occurs_isAtomic {ctx : Context}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    {e : Preterm} {s : Nat} (hs : isAtomicSort s = true) (ht : LHasType ctx e s)
    {v : Nat} (hoc : Preterm.Occurs v e) :
    ∃ s' deps, ctx[v]? = some (.regular s' deps) ∧ isAtomicSort s' = true := by
  -- Strong induction on `sizeOf e`
  suffices ∀ n (e : Preterm) (s : Nat), sizeOf e ≤ n →
      isAtomicSort s = true → LHasType ctx e s → Preterm.Occurs v e →
      ∃ s' deps, ctx[v]? = some (.regular s' deps) ∧ isAtomicSort s' = true from
    this (sizeOf e) e s (Nat.le_refl _) hs ht hoc
  intro n
  induction n with
  | zero => intro e _ hsz; cases e <;> simp at hsz
  | succ n ih =>
      intro e s hsz hs ht hoc
      rcases hasType_head_args ht with ⟨i, b, rfl, _, hi, hbs⟩ | ⟨tid, td, args, rfl, hf, hrs, pref, hsplit, hfa⟩
      · cases hoc
        cases b with
        | bound bs =>
            dsimp [Binder.sort] at hbs; subst hbs
            obtain ⟨info, hinfo, hns⟩ := ctx_wf_bound_info hwf hi
            have htrue := leanAlpha_atomic_sort_strict (bs, info) (list_lookup_mem hinfo) hs
            rw [htrue] at hns; cases hns
        | regular rs deps =>
            dsimp [Binder.sort] at hbs; subst hbs
            exact ⟨rs, deps, hi, hs⟩
      · simp only [List.append_nil] at hsplit; subst hsplit; subst hrs
        have hall := leanAlpha_atomic_term_args (tid, td) (list_lookup_mem hf) hs
        obtain ⟨arg, hargMem, hargOcc⟩ := occurs_applyArgs_term_iff.mp hoc
        obtain ⟨p, hp, hget⟩ := List.getElem_of_mem hargMem
        have hpTd : p < td.arguments.length := by have := List.Forall₂.length_eq hfa; omega
        have hbOk := List.all_eq_true.mp hall td.arguments[p] (List.getElem_mem hpTd)
        cases hbp : td.arguments[p] with
        | bound _ => rw [hbp] at hbOk; simp at hbOk
        | regular sa deps =>
            rw [hbp] at hbOk
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hbOk
            have hfits : Preterm.FitsBinder leanAlphaTheory.termSignature ctx args[p] (.regular sa deps) := by
              have := forall₂_getElem hfa hp hpTd
              rwa [hbp] at this
            have hta : LHasType ctx arg sa := by
              have h := fitsBinder_regular_hasType hfits
              rwa [hget] at h
            have hlt : sizeOf arg < sizeOf (Preterm.applyArgs (.term tid) args) :=
              sizeOf_mem_applyArgs hargMem
            exact ih arg sa (by omega) hbOk.1 hta hargOcc

/-- No bound variable ever occurs in a well-typed atomic-sort term. -/
theorem atomic_not_occurs_bound {ctx : Context}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    {s : Nat} (hs : isAtomicSort s = true) {e : Preterm} (ht : LHasType ctx e s)
    {v bs : Nat} (hv : ctx[v]? = some (.bound bs)) :
    ¬ Preterm.Occurs v e := by
  intro hoc
  obtain ⟨_, _, hreg, _⟩ := atomic_occurs_isAtomic hwf hs ht hoc
  rw [hv] at hreg; cases hreg

/-! ## Section 2: Canonicalization `canonAt`, constructive `subst`, and `alpha_of_alphaEq` -/

/-- Environment lookup for bound-variable renaming inside `canonAt`. -/
def substEnv : List (Nat × Nat) → Nat → Nat
  | [], i => i
  | (x, y) :: rest, i => if i == x then y else substEnv rest i

theorem substEnv_eq_self {env : List (Nat × Nat)} {i : Nat} (h : ∀ p ∈ env, i ≠ p.1) :
    substEnv env i = i := by
  induction env with
  | nil => rfl
  | cons p rest ih =>
      simp only [substEnv, beq_iff_eq, h p List.mem_cons_self, ↓reduceIte]
      exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem substEnv_lt {env : List (Nat × Nat)} {i d : Nat}
    (hi : i < d) (henv : ∀ p ∈ env, p.2 < d) : substEnv env i < d := by
  induction env with
  | nil => exact hi
  | cons p rest ih =>
      by_cases hEq : i = p.1
      · subst hEq; simpa [substEnv] using henv p List.mem_cons_self
      · simp only [substEnv, beq_iff_eq, hEq, ↓reduceIte]
        exact ih (fun q hq => henv q (List.mem_cons_of_mem _ hq))

/-- Canonicalize all `lam`/`pi` binders inside an `expr` or `scope` term to fresh indices
`d, d + 1, ...` (with domain binders starting at `d + 1` so no binder ever occurs in its own
domain and no two nested binders ever collide). -/
def canonAt (d : Nat) (env : List (Nat × Nat)) : Preterm → Preterm
  | .var i => .var (substEnv env i)
  | .term tid => .term tid
  | .app (.app (.app (.term tid) (.var x)) A) a =>
      if tid = lamTermIdx ∨ tid = piTermIdx then
        Preterm.applyArgs (.term tid)
          [.var d, canonAt (d + 1) env A, canonAt (d + 1) ((x, d) :: env) a]
      else
        .app (.app (.app (.term tid) (.var (substEnv env x))) (canonAt d env A)) (canonAt d env a)
  | .app f a => .app (canonAt d env f) (canonAt d env a)

theorem canonAt_var (d : Nat) (env : List (Nat × Nat)) (i : Nat) :
    canonAt d env (.var i) = .var (substEnv env i) := rfl

theorem canonAt_term (d : Nat) (env : List (Nat × Nat)) (tid : Nat) :
    canonAt d env (.term tid) = .term tid := rfl

theorem canonAt_mkLam (d : Nat) (env : List (Nat × Nat)) (x : Nat) (A b : Preterm) :
    canonAt d env (mkLam (.var x) A b) =
      mkLam (.var d) (canonAt (d + 1) env A) (canonAt (d + 1) ((x, d) :: env) b) := by
  simp [canonAt, mkLam, Preterm.applyArgs, lamTermIdx]

theorem canonAt_mkPi (d : Nat) (env : List (Nat × Nat)) (x : Nat) (A b : Preterm) :
    canonAt d env (mkPi (.var x) A b) =
      mkPi (.var d) (canonAt (d + 1) env A) (canonAt (d + 1) ((x, d) :: env) b) := by
  simp [canonAt, mkPi, Preterm.applyArgs, piTermIdx]

theorem canonAt_mkApp (d : Nat) (env : List (Nat × Nat)) (f a : Preterm) :
    canonAt d env (mkApp f a) = mkApp (canonAt d env f) (canonAt d env a) := by
  simp [canonAt, mkApp, Preterm.applyArgs, appTermIdx]

theorem canonAt_mkUniv (d : Nat) (env : List (Nat × Nat)) (l : Preterm) :
    canonAt d env (mkUniv l) = mkUniv (canonAt d env l) := by
  simp [canonAt, mkUniv, Preterm.applyArgs, univTermIdx]

theorem canonAt_mkConst (d : Nat) (env : List (Nat × Nat)) (c ls : Preterm) :
    canonAt d env (mkConst c ls) = mkConst (canonAt d env c) (canonAt d env ls) := by
  simp [canonAt, mkConst, Preterm.applyArgs, constTermIdx]

theorem canonAt_mkEmpty (d : Nat) (env : List (Nat × Nat)) :
    canonAt d env mkEmpty = mkEmpty := rfl

theorem canonAt_mkPush (d : Nat) (env : List (Nat × Nat)) (G x A : Preterm) :
    canonAt d env (mkPush G x A) = mkPush (canonAt d env G) (canonAt d env x) (canonAt d env A) := by
  cases G <;> simp [canonAt, mkPush, Preterm.applyArgs, pushTermIdx, lamTermIdx, piTermIdx]

/-- `canonAt` distributes over any non-`lam`, non-`pi` term application. -/
theorem canonAt_applyArgs_of_ne {d : Nat} {env : List (Nat × Nat)} {tid : Nat}
    (hneLam : tid ≠ lamTermIdx) (hnePi : tid ≠ piTermIdx) (xs : List Preterm) :
    canonAt d env (Preterm.applyArgs (.term tid) xs) =
      Preterm.applyArgs (.term tid) (xs.map (canonAt d env)) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
      rw [Preterm.applyArgs_append, List.map_append, Preterm.applyArgs_append]
      simp only [Preterm.applyArgs, List.map_singleton]
      cases hxs : Preterm.applyArgs (.term tid) xs with
      | var i => exact absurd hxs (applyArgs_term_ne_var tid i xs)
      | term t0 =>
          have ht0 : t0 = tid := (applyArgs_term_inj (xs₁ := xs) (xs₂ := []) hxs).1.symm
          subst t0
          rw [hxs] at ih
          simpa [canonAt] using congrArg (Preterm.app · (canonAt d env x)) ih
      | app f1 a1 =>
          rw [hxs] at ih
          cases f1 with
          | var _ | term _ =>
              simpa [canonAt] using congrArg (Preterm.app · (canonAt d env x)) ih
          | app f2 a2 =>
              cases f2 with
              | var _ | app _ _ =>
                  simpa [canonAt] using congrArg (Preterm.app · (canonAt d env x)) ih
              | term t2 =>
                  cases a2 with
                  | term _ | app _ _ =>
                      simpa [canonAt] using congrArg (Preterm.app · (canonAt d env x)) ih
                  | var v2 =>
                      have ht2 : t2 = tid :=
                        (applyArgs_term_inj (xs₁ := xs) (xs₂ := [.var v2, a1]) hxs).1.symm
                      subst t2
                      have hne : ¬ (tid = lamTermIdx ∨ tid = piTermIdx) := fun h =>
                        h.elim hneLam hnePi
                      simp only [canonAt, hne, ↓reduceIte]
                      have ih' : canonAt d env (.app (.app (.term tid) (.var v2)) a1) =
                          .app (.app (.term tid) (.var (substEnv env v2))) (canonAt d env a1) := by
                        simp [canonAt]
                      rw [← ih', ih]

/-- `canonAt` fixes any term that has no `lam`/`pi` subterms and no variable mapped by `env`. -/
theorem canonAt_of_atomic {ctx : Context}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    {d : Nat} {env : List (Nat × Nat)}
    (henv : ∀ p ∈ env, ∃ s, ctx[p.1]? = some (.bound s))
    {s : Nat} (hs : isAtomicSort s = true) {e : Preterm} (ht : LHasType ctx e s) :
    canonAt d env e = e := by
  suffices ∀ n (e : Preterm) (s : Nat), sizeOf e ≤ n →
      isAtomicSort s = true → LHasType ctx e s → canonAt d env e = e from
    this (sizeOf e) e s (Nat.le_refl _) hs ht
  intro n
  induction n with
  | zero => intro e _ hsz; cases e <;> simp at hsz
  | succ n ih =>
      intro e s hsz hs ht
      rcases hasType_head_args ht with ⟨i, b, rfl, _, hi, hbs⟩ | ⟨tid, td, args, rfl, hf, hrs, pref, hsplit, hfa⟩
      · simp only [canonAt_var, Preterm.var.injEq]
        have hnot : ∀ p ∈ env, i ≠ p.1 := by
          intro p hp heq
          subst heq
          obtain ⟨bs, hbs'⟩ := henv p hp
          rw [hi] at hbs'; cases hbs'
          dsimp [Binder.sort] at hbs; subst hbs
          obtain ⟨info, hinfo, hns⟩ := ctx_wf_bound_info hwf hi
          have htrue := leanAlpha_atomic_sort_strict (bs, info) (list_lookup_mem hinfo) hs
          rw [htrue] at hns; cases hns
        exact substEnv_eq_self hnot
      · simp only [List.append_nil] at hsplit; subst hsplit; subst hrs
        have hneLam : tid ≠ lamTermIdx := by
          intro h; subst h; rw [td_lam] at hf; cases hf; simp [isAtomicSort, exprSortIdx] at hs
        have hnePi : tid ≠ piTermIdx := by
          intro h; subst h; rw [td_pi] at hf; cases hf; simp [isAtomicSort, exprSortIdx] at hs
        have hall := leanAlpha_atomic_term_args (tid, td) (list_lookup_mem hf) hs
        have hargEq : ∀ a ∈ args, canonAt d env a = a := by
          intro a haMem
          obtain ⟨p, hp, hget⟩ := List.getElem_of_mem haMem
          have hpTd : p < td.arguments.length := by have := List.Forall₂.length_eq hfa; omega
          have hbOk := List.all_eq_true.mp hall td.arguments[p] (List.getElem_mem hpTd)
          cases hbp : td.arguments[p] with
          | bound _ => rw [hbp] at hbOk; simp at hbOk
          | regular sa deps =>
              rw [hbp] at hbOk
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hbOk
              have hfits : Preterm.FitsBinder leanAlphaTheory.termSignature ctx args[p] (.regular sa deps) := by
                have := forall₂_getElem hfa hp hpTd
                rwa [hbp] at this
              have hta : LHasType ctx a sa := by
                have h := fitsBinder_regular_hasType hfits
                rwa [hget] at h
              have hlt := sizeOf_mem_applyArgs (f := .term tid) haMem
              exact ih a sa (by omega) hbOk.1 hta
        have hmapId : args.map (canonAt d env) = args := by
          clear ht hfa hsz
          induction args with
          | nil => rfl
          | cons a rest ihR =>
              simp only [List.map_cons, hargEq a List.mem_cons_self,
                ihR (fun x hx => hargEq x (List.mem_cons_of_mem _ hx))]
        rw [canonAt_applyArgs_of_ne hneLam hnePi, hmapId]

/-- Pure syntactic variable replacement on preterms (capture-free when all binders in `e`
are disjoint from `x` and from all variables occurring in `a`). -/
def replaceVar (x : Nat) (a : Preterm) : Preterm → Preterm
  | .var i => if i == x then a else .var i
  | .term tid => .term tid
  | .app f u => .app (replaceVar x a f) (replaceVar x a u)

theorem replaceVar_not_occurs {x : Nat} {a e : Preterm} (hn : ¬ Preterm.Occurs x e) :
    replaceVar x a e = e := by
  induction e with
  | var i =>
      have hne : i ≠ x := fun h => hn (h ▸ .var)
      simp [replaceVar, hne]
  | term _ => rfl
  | app f u ihf ihu =>
      simp only [replaceVar]
      rw [ihf (fun h => hn (.function h)), ihu (fun h => hn (.argument h))]

theorem occurs_replaceVar_iff {x v : Nat} {a e : Preterm} :
    Preterm.Occurs v (replaceVar x a e) ↔
      (Preterm.Occurs x e ∧ Preterm.Occurs v a) ∨ (v ≠ x ∧ Preterm.Occurs v e) := by
  induction e with
  | var i =>
      by_cases hix : i = x
      · subst hix
        simp only [replaceVar, beq_self_eq_true, ↓reduceIte]
        constructor
        · intro h; exact Or.inl ⟨.var, h⟩
        · rintro (⟨_, h⟩ | ⟨hne, hv⟩)
          · exact h
          · cases hv; exact absurd rfl hne
      · simp only [replaceVar, beq_iff_eq, hix, ↓reduceIte]
        constructor
        · intro h; cases h; exact Or.inr ⟨hix, .var⟩
        · rintro (⟨hx, _⟩ | ⟨_, hv⟩)
          · cases hx; exact absurd rfl hix
          · exact hv
  | term _ =>
      simp only [replaceVar]
      constructor
      · intro h; cases h
      · rintro (⟨h, _⟩ | ⟨_, h⟩) <;> cases h
  | app f u ihf ihu =>
      simp only [replaceVar]
      constructor
      · intro h
        cases h with
        | function hf =>
            rcases ihf.mp hf with ⟨hx, ha⟩ | ⟨hne, hv⟩
            · exact Or.inl ⟨.function hx, ha⟩
            · exact Or.inr ⟨hne, .function hv⟩
        | argument hu =>
            rcases ihu.mp hu with ⟨hx, ha⟩ | ⟨hne, hv⟩
            · exact Or.inl ⟨.argument hx, ha⟩
            · exact Or.inr ⟨hne, .argument hv⟩
      · rintro (⟨hx, ha⟩ | ⟨hne, hv⟩)
        · cases hx with
          | function hf => exact .function (ihf.mpr (Or.inl ⟨hf, ha⟩))
          | argument hu => exact .argument (ihu.mpr (Or.inl ⟨hu, ha⟩))
        · cases hv with
          | function hf => exact .function (ihf.mpr (Or.inr ⟨hne, hf⟩))
          | argument hu => exact .argument (ihu.mpr (Or.inr ⟨hne, hu⟩))

theorem not_occurs_replaceVar_self {x : Nat} {a e : Preterm} (hn : ¬ Preterm.Occurs x a) :
    ¬ Preterm.Occurs x (replaceVar x a e) := by
  intro h
  rcases occurs_replaceVar_iff.mp h with ⟨_, ha⟩ | ⟨hne, _⟩
  · exact hn ha
  · exact hne rfl

/-- Binder nesting depth of a preterm (upper bound on extra fresh dummies needed by `canonAt`). -/
def binderDepthOf : Preterm → Nat
  | .var _ | .term _ => 0
  | .app (.app (.app (.term tid) (.var _)) A) a =>
      if tid = lamTermIdx ∨ tid = piTermIdx then
        1 + max (binderDepthOf A) (binderDepthOf a)
      else
        max (binderDepthOf A) (binderDepthOf a)
  | .app f a => max (binderDepthOf f) (binderDepthOf a)

theorem binderDepthOf_mkLam (x : Nat) (A b : Preterm) :
    binderDepthOf (mkLam (.var x) A b) = 1 + max (binderDepthOf A) (binderDepthOf b) := by
  simp [binderDepthOf, mkLam, Preterm.applyArgs, lamTermIdx]

theorem binderDepthOf_mkPi (x : Nat) (A b : Preterm) :
    binderDepthOf (mkPi (.var x) A b) = 1 + max (binderDepthOf A) (binderDepthOf b) := by
  simp [binderDepthOf, mkPi, Preterm.applyArgs, piTermIdx]

theorem binderDepthOf_mkApp (f a : Preterm) :
    binderDepthOf (mkApp f a) = max (binderDepthOf f) (binderDepthOf a) := by
  simp [binderDepthOf, mkApp, Preterm.applyArgs, appTermIdx]

/-- Maximum variable index occurring in a preterm (plus 0 if none). -/
def maxVarOf : Preterm → Nat
  | .var i => i
  | .term _ => 0
  | .app f a => max (maxVarOf f) (maxVarOf a)

theorem varsBelow_of_maxVarOf (e : Preterm) : Preterm.VarsBelow (maxVarOf e + 1) e := by
  induction e with
  | var i => simp [Preterm.VarsBelow, maxVarOf]
  | term _ => trivial
  | app f a ihf iha =>
      exact ⟨varsBelow_mono (by simp [maxVarOf]) ihf,
        varsBelow_mono (by simp [maxVarOf]) iha⟩

/-- Every `lam`/`pi` binder inside `e` has index `≥ lim`, does not occur in its own domain,
and all inner binders are strictly larger. -/
def CanonOrdered (lim : Nat) : Preterm → Prop
  | .var _ | .term _ => True
  | .app (.app (.app (.term tid) (.var x)) A) a =>
      if tid = lamTermIdx ∨ tid = piTermIdx then
        lim ≤ x ∧ ¬ Preterm.Occurs x A ∧ CanonOrdered (x + 1) A ∧ CanonOrdered (x + 1) a
      else
        CanonOrdered lim A ∧ CanonOrdered lim a
  | .app f a => CanonOrdered lim f ∧ CanonOrdered lim a

theorem canonOrdered_mono {lim₁ lim₂ : Nat} (hle : lim₁ ≤ lim₂) {e : Preterm}
    (h : CanonOrdered lim₂ e) : CanonOrdered lim₁ e := by
  induction lim₂, e using CanonOrdered.induct generalizing lim₁ with
  | case1 _ _ | case2 _ _ => trivial
  | case3 lim₂ tid x A a hlp _ _ =>
      simp only [CanonOrdered, hlp, ↓reduceIte] at h ⊢
      exact ⟨by omega, h.2.1, h.2.2.1, h.2.2.2⟩
  | case4 lim₂ tid x A a hlp ihA iha =>
      simp only [CanonOrdered, hlp, ↓reduceIte] at h ⊢
      exact ⟨ihA hle h.1, iha hle h.2⟩
  | case5 lim₂ f a hnot ihf iha =>
      have hrew : ∀ lim, CanonOrdered lim (.app f a) = (CanonOrdered lim f ∧ CanonOrdered lim a) := by
        intro lim
        cases f with
        | var _ | term _ => rfl
        | app f1 a1 =>
            cases f1 with
            | var _ | term _ => rfl
            | app f2 a2 =>
                cases f2 with
                | var _ | app _ _ => rfl
                | term tid =>
                    cases a2 with
                    | term _ | app _ _ => rfl
                    | var x => exact absurd rfl (hnot tid x a1)
      rw [hrew lim₂] at h
      rw [hrew lim₁]
      exact ⟨ihf hle h.1, iha hle h.2⟩

/-- Occurrence locality for `canonAt`: if `v < d`, then `Occurs v (canonAt d env e)` implies
`∃ i, Occurs i e ∧ substEnv env i = v`. -/
theorem occurs_canonAt_lt {d v : Nat} {env : List (Nat × Nat)} {e : Preterm}
    (hv : v < d) (hoc : Preterm.Occurs v (canonAt d env e)) :
    ∃ i, Preterm.Occurs i e ∧ substEnv env i = v := by
  induction d, env, e using canonAt.induct with
  | case1 d env i =>
      simp only [canonAt_var] at hoc; cases hoc; exact ⟨i, .var, rfl⟩
  | case2 d env tid =>
      simp only [canonAt_term] at hoc; cases hoc
  | case3 d env tid x A a hlp ihA iha =>
      simp only [canonAt, hlp, ↓reduceIte, Preterm.applyArgs] at hoc
      cases hoc with
      | function hf =>
          cases hf with
          | function hf2 =>
              cases hf2 with
              | function hf3 => cases hf3
              | argument hx => cases hx; omega
          | argument hA =>
              obtain ⟨i, hi, heq⟩ := ihA (by omega) hA
              exact ⟨i, .function (.argument hi), heq⟩
      | argument hb =>
          obtain ⟨i, hi, heq⟩ := iha (by omega) hb
          by_cases hix : i = x
          · subst hix; simp [substEnv] at heq; omega
          · simp only [substEnv, beq_iff_eq, hix, ↓reduceIte] at heq
            exact ⟨i, .argument hi, heq⟩
  | case4 d env tid x A a hlp ihA iha =>
      simp only [canonAt, hlp, ↓reduceIte] at hoc
      cases hoc with
      | function hf =>
          cases hf with
          | function hf2 =>
              cases hf2 with
              | function hf3 => cases hf3
              | argument hx => cases hx; exact ⟨x, .function (.function (.argument .var)), rfl⟩
          | argument hA =>
              obtain ⟨i, hi, heq⟩ := ihA hv hA
              exact ⟨i, .function (.argument hi), heq⟩
      | argument ha =>
          obtain ⟨i, hi, heq⟩ := iha hv ha
          exact ⟨i, .argument hi, heq⟩
  | case5 d env f a hnot ihf iha =>
      have hrew : canonAt d env (.app f a) = .app (canonAt d env f) (canonAt d env a) := by
        cases f with
        | var _ | term _ => rfl
        | app f1 a1 =>
            cases f1 with
            | var _ | term _ => rfl
            | app f2 a2 =>
                cases f2 with
                | var _ | app _ _ => rfl
                | term tid =>
                    cases a2 with
                    | term _ | app _ _ => rfl
                    | var x => exact absurd rfl (hnot tid x a1)
      rw [hrew] at hoc
      cases hoc with
      | function hf =>
          obtain ⟨i, hi, heq⟩ := ihf hv hf
          exact ⟨i, .function hi, heq⟩
      | argument ha =>
          obtain ⟨i, hi, heq⟩ := iha hv ha
          exact ⟨i, .argument hi, heq⟩

/-- **Corollary:** if `v < d` does not occur in `e`, then `v` does not occur in `canonAt d [] e`. -/
theorem not_occurs_canonAt_nil {d v : Nat} {e : Preterm} (hv : v < d)
    (hn : ¬ Preterm.Occurs v e) : ¬ Preterm.Occurs v (canonAt d [] e) := by
  intro hoc
  obtain ⟨i, hi, heq⟩ := occurs_canonAt_lt hv hoc
  simp [substEnv] at heq
  subst heq
  exact hn hi

theorem canonOrdered_of_atomic {ctx : Context}
    {lim s : Nat} (hs : isAtomicSort s = true) {e : Preterm} (ht : LHasType ctx e s) :
    CanonOrdered lim e := by
  suffices ∀ n (e : Preterm) (s : Nat), sizeOf e ≤ n →
      isAtomicSort s = true → LHasType ctx e s → CanonOrdered lim e from
    this (sizeOf e) e s (Nat.le_refl _) hs ht
  intro n
  induction n with
  | zero => intro e _ hsz; cases e <;> simp at hsz
  | succ n ih =>
      intro e s hsz hs ht
      rcases hasType_head_args ht with ⟨i, _, rfl, _, _, _⟩ | ⟨tid, td, args, rfl, hf, hrs, pref, hsplit, hfa⟩
      · trivial
      · simp only [List.append_nil] at hsplit; subst hsplit; subst hrs
        have hneLam : tid ≠ lamTermIdx := by
          intro h; subst h; rw [td_lam] at hf; cases hf; simp [isAtomicSort, exprSortIdx] at hs
        have hnePi : tid ≠ piTermIdx := by
          intro h; subst h; rw [td_pi] at hf; cases hf; simp [isAtomicSort, exprSortIdx] at hs
        have hall := leanAlpha_atomic_term_args (tid, td) (list_lookup_mem hf) hs
        have hargOk : ∀ a ∈ args, CanonOrdered lim a := by
          intro a haMem
          obtain ⟨p, hp, hget⟩ := List.getElem_of_mem haMem
          have hpTd : p < td.arguments.length := by have := List.Forall₂.length_eq hfa; omega
          have hbOk := List.all_eq_true.mp hall td.arguments[p] (List.getElem_mem hpTd)
          cases hbp : td.arguments[p] with
          | bound _ => rw [hbp] at hbOk; simp at hbOk
          | regular sa deps =>
              rw [hbp] at hbOk
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hbOk
              have hfits : Preterm.FitsBinder leanAlphaTheory.termSignature ctx args[p] (.regular sa deps) := by
                have := forall₂_getElem hfa hp hpTd
                rwa [hbp] at this
              have hta : LHasType ctx a sa := by
                have h := fitsBinder_regular_hasType hfits
                rwa [hget] at h
              exact ih a sa (by have := sizeOf_mem_applyArgs (f := .term tid) haMem; omega) hbOk.1 hta
        have happ : ∀ (xs : List Preterm), (∀ a ∈ xs, CanonOrdered lim a) →
            CanonOrdered lim (Preterm.applyArgs (.term tid) xs) := by
          intro xs
          induction xs using List.reverseRecOn with
          | nil => intro _; trivial
          | append_singleton xs x ihX =>
              intro hxs
              rw [Preterm.applyArgs_append]
              simp only [Preterm.applyArgs]
              have hpre := ihX (fun a ha => hxs a (by simp [ha]))
              have hx := hxs x (by simp)
              cases h1 : Preterm.applyArgs (.term tid) xs with
              | var _ | term _ => exact ⟨trivial, hx⟩
              | app f1 a1 =>
                  rw [h1] at hpre
                  cases f1 with
                  | var _ | term _ => exact ⟨hpre, hx⟩
                  | app f2 a2 =>
                      cases f2 with
                      | var _ | app _ _ => exact ⟨hpre, hx⟩
                      | term t2 =>
                          cases a2 with
                          | term _ | app _ _ => exact ⟨hpre, hx⟩
                          | var v2 =>
                              have ht2 : t2 = tid :=
                                (applyArgs_term_inj (xs₁ := xs) (xs₂ := [.var v2, a1]) h1).1.symm
                              subst t2
                              have hne : ¬ (tid = lamTermIdx ∨ tid = piTermIdx) := fun h =>
                                h.elim hneLam hnePi
                              simp only [CanonOrdered, hne, ↓reduceIte]
                              exact ⟨hpre.2, hx⟩
        exact happ args hargOk

/-- `canonAt d env e` is `CanonOrdered d` for any well-typed `expr` with `VarsBelow d e`
and all targets of `env` strictly below `d`. -/
theorem canonAt_canonOrdered_expr {ctx : Context}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    {d : Nat} {env : List (Nat × Nat)} {e : Preterm}
    (henvSrc : ∀ p ∈ env, ctx[p.1]? = some (.bound exprSortIdx))
    (henvLt : ∀ p ∈ env, p.2 < d)
    (hvb : Preterm.VarsBelow d e)
    (ht : LHasType ctx e exprSortIdx) :
    CanonOrdered d (canonAt d env e) := by
  suffices ∀ n (e : Preterm) (d : Nat) (env : List (Nat × Nat)),
      sizeOf e ≤ n →
      (∀ p ∈ env, ctx[p.1]? = some (.bound exprSortIdx)) →
      (∀ p ∈ env, p.2 < d) →
      Preterm.VarsBelow d e →
      LHasType ctx e exprSortIdx →
      CanonOrdered d (canonAt d env e) from
    this (sizeOf e) e d env (Nat.le_refl _) henvSrc henvLt hvb ht
  intro n
  induction n with
  | zero => intro e _ _ hsz; cases e <;> simp at hsz
  | succ n ih =>
      intro e d env hsz henvSrc henvLt hvb ht
      rcases hasType_expr_inv ht with
        ⟨_, _, rfl, _, _⟩ |
        ⟨l, rfl, hl⟩ |
        ⟨c, ls, rfl, hc, hls⟩ |
        ⟨f, a, rfl, hf, ha⟩ |
        ⟨x, A, b, rfl, hx, hA, hb⟩ |
        ⟨x, A, b, rfl, hx, hA, hb⟩
      · trivial
      · rw [canonAt_mkUniv, canonAt_of_atomic hwf (fun p hp => ⟨exprSortIdx, henvSrc p hp⟩) (by decide) hl]
        exact ⟨trivial, canonOrdered_of_atomic (by decide) hl⟩
      · rw [canonAt_mkConst,
          canonAt_of_atomic hwf (fun p hp => ⟨exprSortIdx, henvSrc p hp⟩) (by decide) hc,
          canonAt_of_atomic hwf (fun p hp => ⟨exprSortIdx, henvSrc p hp⟩) (by decide) hls]
        exact ⟨⟨trivial, canonOrdered_of_atomic (by decide) hc⟩, canonOrdered_of_atomic (by decide) hls⟩
      · rw [canonAt_mkApp]
        have hfC := ih f d env (by simp [mkApp, Preterm.applyArgs] at hsz; omega) henvSrc henvLt hvb.1.2 hf
        have haC := ih a d env (by simp [mkApp, Preterm.applyArgs] at hsz; omega) henvSrc henvLt hvb.2 ha
        exact ⟨⟨trivial, hfC⟩, haC⟩
      · rw [canonAt_mkLam]
        simp only [mkLam, Preterm.applyArgs, CanonOrdered, true_or, ↓reduceIte]
        have hvbA : Preterm.VarsBelow d A := hvb.1.2
        have hvbb : Preterm.VarsBelow d b := hvb.2
        have hnotD : ¬ Preterm.Occurs d (canonAt (d + 1) env A) := by
          intro hoc
          obtain ⟨i, hi, heq⟩ := occurs_canonAt_lt (Nat.lt_succ_self d) hoc
          have hilt : i < d := by
            by_contra hge; exact not_occurs_of_varsBelow (by omega) hvbA hi
          have hlt : substEnv env i < d := substEnv_lt hilt henvLt
          omega
        refine ⟨Nat.le_refl d, hnotD,
          ih A (d + 1) env (by simp [mkLam, Preterm.applyArgs] at hsz; omega) henvSrc
            (fun p hp => Nat.lt_succ_of_lt (henvLt p hp)) (varsBelow_mono (Nat.le_succ d) hvbA) hA,
          ih b (d + 1) ((x, d) :: env) (by simp [mkLam, Preterm.applyArgs] at hsz; omega)
            (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact hx; exact henvSrc p hp')
            (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact Nat.lt_succ_self d; exact Nat.lt_succ_of_lt (henvLt p hp'))
            (varsBelow_mono (Nat.le_succ d) hvbb) hb⟩
      · rw [canonAt_mkPi]
        simp only [mkPi, Preterm.applyArgs, CanonOrdered, or_true, ↓reduceIte]
        have hvbA : Preterm.VarsBelow d A := hvb.1.2
        have hvbb : Preterm.VarsBelow d b := hvb.2
        have hnotD : ¬ Preterm.Occurs d (canonAt (d + 1) env A) := by
          intro hoc
          obtain ⟨i, hi, heq⟩ := occurs_canonAt_lt (Nat.lt_succ_self d) hoc
          have hilt : i < d := by
            by_contra hge; exact not_occurs_of_varsBelow (by omega) hvbA hi
          have hlt : substEnv env i < d := substEnv_lt hilt henvLt
          omega
        refine ⟨Nat.le_refl d, hnotD,
          ih A (d + 1) env (by simp [mkPi, Preterm.applyArgs] at hsz; omega) henvSrc
            (fun p hp => Nat.lt_succ_of_lt (henvLt p hp)) (varsBelow_mono (Nat.le_succ d) hvbA) hA,
          ih b (d + 1) ((x, d) :: env) (by simp [mkPi, Preterm.applyArgs] at hsz; omega)
            (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact hx; exact henvSrc p hp')
            (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact Nat.lt_succ_self d; exact Nat.lt_succ_of_lt (henvLt p hp'))
            (varsBelow_mono (Nat.le_succ d) hvbb) hb⟩

/-- Typing preservation for `canonAt d env` on `expr`: every result is well-typed in `extCtx ctx k`
once `d + binderDepthOf e ≤ ctx.length + k`. -/
theorem canonAt_hasType_expr {ctx : Context}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    {d k : Nat} {env : List (Nat × Nat)} {e : Preterm}
    (hctxLen : ctx.length ≤ d)
    (henvSrc : ∀ p ∈ env, ctx[p.1]? = some (.bound exprSortIdx))
    (henvDst : ∀ p ∈ env, (extCtx ctx k)[p.2]? = some (.bound exprSortIdx))
    (hroom : d + binderDepthOf e ≤ ctx.length + k)
    (ht : LHasType ctx e exprSortIdx) :
    LHasType (extCtx ctx k) (canonAt d env e) exprSortIdx := by
  suffices ∀ n (e : Preterm) (d : Nat) (env : List (Nat × Nat)),
      sizeOf e ≤ n → ctx.length ≤ d →
      (∀ p ∈ env, ctx[p.1]? = some (.bound exprSortIdx)) →
      (∀ p ∈ env, (extCtx ctx k)[p.2]? = some (.bound exprSortIdx)) →
      d + binderDepthOf e ≤ ctx.length + k →
      LHasType ctx e exprSortIdx →
      LHasType (extCtx ctx k) (canonAt d env e) exprSortIdx from
    this (sizeOf e) e d env (Nat.le_refl _) hctxLen henvSrc henvDst hroom ht
  intro n
  induction n with
  | zero => intro e _ _ hsz; cases e <;> simp at hsz
  | succ n ih =>
      intro e d env hsz hd henvSrc henvDst hroom ht
      rcases hasType_expr_inv ht with
        ⟨i, b, rfl, hi, hbs⟩ |
        ⟨l, rfl, hl⟩ |
        ⟨c, ls, rfl, hc, hls⟩ |
        ⟨f, a, rfl, hf, ha⟩ |
        ⟨x, A, b, rfl, hx, hA, hb⟩ |
        ⟨x, A, b, rfl, hx, hA, hb⟩
      · simp only [canonAt_var]
        have hres : ∃ b', (extCtx ctx k)[substEnv env i]? = some b' ∧ b'.sort = exprSortIdx := by
          induction env with
          | nil =>
              have hlt : i < ctx.length := (List.getElem?_eq_some_iff.mp hi).1
              simp only [substEnv]
              exact ⟨b, by rw [extCtx_getElem?_lt hlt]; exact hi, hbs⟩
          | cons p rest ihE =>
              by_cases hEq : i = p.1
              · subst hEq
                simp only [substEnv, beq_self_eq_true, ↓reduceIte]
                exact ⟨.bound exprSortIdx, henvDst p List.mem_cons_self, rfl⟩
              · simp only [substEnv, beq_iff_eq, hEq, ↓reduceIte]
                exact ihE (fun q hq => henvSrc q (List.mem_cons_of_mem _ hq))
                  (fun q hq => henvDst q (List.mem_cons_of_mem _ hq))
        obtain ⟨b', hb', hs'⟩ := hres
        exact hs' ▸ Preterm.HasType.var hb'
      · rw [canonAt_mkUniv, canonAt_of_atomic hwf (fun p hp => ⟨exprSortIdx, henvSrc p hp⟩) (by decide) hl]
        exact hasType_mkUniv (hl.weakenContext _)
      · rw [canonAt_mkConst,
          canonAt_of_atomic hwf (fun p hp => ⟨exprSortIdx, henvSrc p hp⟩) (by decide) hc,
          canonAt_of_atomic hwf (fun p hp => ⟨exprSortIdx, henvSrc p hp⟩) (by decide) hls]
        exact hasType_mkConst (hc.weakenContext _) (hls.weakenContext _)
      · rw [canonAt_mkApp]
        rw [binderDepthOf_mkApp] at hroom
        exact hasType_mkApp
          (ih f d env (by simp [mkApp, Preterm.applyArgs] at hsz; omega) hd henvSrc henvDst (by omega) hf)
          (ih a d env (by simp [mkApp, Preterm.applyArgs] at hsz; omega) hd henvSrc henvDst (by omega) ha)
      · rw [canonAt_mkLam]
        rw [binderDepthOf_mkLam] at hroom
        have hdVar : (extCtx ctx k)[d]? = some (.bound exprSortIdx) :=
          extCtx_getElem?_ge hd (by omega)
        refine hasType_mkLam hdVar
          (ih A (d + 1) env (by simp [mkLam, Preterm.applyArgs] at hsz; omega) (by omega) henvSrc henvDst (by omega) hA)
          (ih b (d + 1) ((x, d) :: env) (by simp [mkLam, Preterm.applyArgs] at hsz; omega) (by omega) ?_ ?_ (by omega) hb)
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hx
          · exact henvSrc p hp'
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hdVar
          · exact henvDst p hp'
      · rw [canonAt_mkPi]
        rw [binderDepthOf_mkPi] at hroom
        have hdVar : (extCtx ctx k)[d]? = some (.bound exprSortIdx) :=
          extCtx_getElem?_ge hd (by omega)
        refine hasType_mkPi hdVar
          (ih A (d + 1) env (by simp [mkPi, Preterm.applyArgs] at hsz; omega) (by omega) henvSrc henvDst (by omega) hA)
          (ih b (d + 1) ((x, d) :: env) (by simp [mkPi, Preterm.applyArgs] at hsz; omega) (by omega) ?_ ?_ (by omega) hb)
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hx
          · exact henvSrc p hp'
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hdVar
          · exact henvDst p hp'

theorem substEnv_replaceVar {x y : Nat} {env : List (Nat × Nat)} {i : Nat}
    (henv : ∀ p ∈ env, x < p.2) :
    (if substEnv env i == x then Preterm.var y else Preterm.var (substEnv env i)) =
      Preterm.var (substEnv (env ++ [(x, y)]) i) := by
  induction env with
  | nil => by_cases hix : i = x <;> simp [substEnv, hix]
  | cons p rest ih =>
      by_cases hip : i = p.1
      · subst hip
        have hne : p.2 ≠ x := by have := henv p List.mem_cons_self; omega
        simp [substEnv, hne]
      · simp only [List.cons_append, substEnv, beq_iff_eq, hip, ↓reduceIte]
        have h1 := ih (fun q hq => henv q (List.mem_cons_of_mem _ hq))
        simpa [beq_iff_eq] using h1

/-- **Key commutation lemma:** renaming `x` to `y` on `canonAt d env e` (when `x < d`
and every target of `env` is `> x`) pushes `(x, y)` to the tail of `env`. -/
theorem replaceVar_canonAt {x y d : Nat} {env : List (Nat × Nat)} {e : Preterm}
    (hxd : x < d) (henv : ∀ p ∈ env, x < p.2) :
    replaceVar x (.var y) (canonAt d env e) = canonAt d (env ++ [(x, y)]) e := by
  induction d, env, e using canonAt.induct with
  | case1 d env i =>
      simp only [canonAt_var, replaceVar]
      exact substEnv_replaceVar henv
  | case2 _ _ _ => rfl
  | case3 d env tid z A a hlp ihA iha =>
      simp only [canonAt, hlp, ↓reduceIte, Preterm.applyArgs, replaceVar, beq_iff_eq,
        show d ≠ x by omega]
      rw [ihA (by omega) henv, iha (by omega) (by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hxd
        · exact henv p hp')]
      rfl
  | case4 d env tid z A a hlp ihA iha =>
      simp only [canonAt, hlp, ↓reduceIte, replaceVar]
      rw [substEnv_replaceVar henv, ihA hxd henv, iha hxd henv]
  | case5 d env f a hnot ihf iha =>
      have hrew : ∀ env', canonAt d env' (.app f a) = .app (canonAt d env' f) (canonAt d env' a) := by
        intro env'
        cases f with
        | var _ | term _ => rfl
        | app f1 a1 =>
            cases f1 with
            | var _ | term _ => rfl
            | app f2 a2 =>
                cases f2 with
                | var _ | app _ _ => rfl
                | term tid =>
                    cases a2 with
                    | term _ | app _ _ => rfl
                    | var z => exact absurd rfl (hnot tid z a1)
      rw [hrew env, hrew (env ++ [(x, y)])]
      simp only [replaceVar]
      rw [ihf hxd henv, iha hxd henv]

/-- **Alpha-invariance of `canonAt`**: alpha-equivalent `expr`/`scope` terms (containing no
`subst`) canonicalize to the **exact same `Preterm`**. -/
def NoSubst : Preterm → Prop
  | .var _ => True
  | .term tid => tid ≠ substTermIdx
  | .app f a => NoSubst f ∧ NoSubst a

theorem noSubst_applyArgs {tid : Nat} {args : List Preterm} :
    NoSubst (Preterm.applyArgs (.term tid) args) ↔ tid ≠ substTermIdx ∧ ∀ a ∈ args, NoSubst a := by
  suffices ∀ (f : Preterm) (xs : List Preterm),
      NoSubst (Preterm.applyArgs f xs) ↔ NoSubst f ∧ ∀ a ∈ xs, NoSubst a by
    simpa [NoSubst] using this (.term tid) args
  intro f xs
  induction xs generalizing f with
  | nil => simp [Preterm.applyArgs]
  | cons x rest ih =>
      simp only [Preterm.applyArgs, ih, NoSubst, List.mem_cons, forall_eq_or_imp]
      tauto

theorem canonAt_eq_of_alphaEqUnder {ctx : Context}
    {d : Nat} {ρ env₁ env₂ : List (Nat × Nat)} {e₁ e₂ : Preterm}
    (hns : NoSubst e₁)
    (henv₁ : ∀ p ∈ env₁, ∃ s, ctx[p.1]? = some (.bound s))
    (henv₂ : ∀ p ∈ env₂, ∃ s, ctx[p.1]? = some (.bound s))
    (hmatch : ∀ i j, lookupPair ρ i j → substEnv env₁ i = substEnv env₂ j)
    (hα : LAlphaEqUnder ctx ρ e₁ e₂) :
    canonAt d env₁ e₁ = canonAt d env₂ e₂ := by
  induction hα generalizing d env₁ env₂ with
  | bvar _ _ hlp =>
      simp only [canonAt_var, Preterm.var.injEq]
      exact hmatch _ _ hlp
  | @rvar ρ i s deps hi _ =>
      have hnot : ∀ (env : List (Nat × Nat)),
          (∀ p ∈ env, ∃ s', ctx[p.1]? = some (.bound s')) → substEnv env i = i := by
        intro env he
        induction env with
        | nil => rfl
        | cons p rest ihE =>
            have hne : i ≠ p.1 := by
              intro hEq; subst hEq
              obtain ⟨_, hb⟩ := he p List.mem_cons_self
              rw [hi] at hb; cases hb
            simp only [substEnv, beq_iff_eq, hne, ↓reduceIte]
            exact ihE (fun q hq => he q (List.mem_cons_of_mem _ hq))
      simp only [canonAt_var, Preterm.var.injEq]
      rw [hnot env₁ henv₁, hnot env₂ henv₂]
  | @term ρ tid td args₁ args₂ hsig hl1 hl2 hb hreg ih =>
      obtain ⟨hneSubst, hnsArgs⟩ := noSubst_applyArgs.mp hns
      by_cases hlam : tid = lamTermIdx
      · subst hlam
        rw [td_lam] at hsig; cases hsig
        obtain ⟨x₁, x₂, hx1, hx2, hcx1, hcx2⟩ := hb 0 exprSortIdx rfl
        rcases args₁ with _ | ⟨a10, _ | ⟨a11, _ | ⟨a12, _ | _⟩⟩⟩ <;> simp at hl1
        rcases args₂ with _ | ⟨a20, _ | ⟨a21, _ | ⟨a22, _ | _⟩⟩⟩ <;> simp at hl2
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx1 hx2
        subst hx1; subst hx2
        change canonAt d env₁ (mkLam (.var x₁) a11 a12) = canonAt d env₂ (mkLam (.var x₂) a21 a22)
        rw [canonAt_mkLam, canonAt_mkLam]
        have hA : canonAt (d + 1) env₁ a11 = canonAt (d + 1) env₂ a21 :=
          ih 1 exprSortIdx ∅ a11 a21 [] rfl rfl rfl (by simp [boundDeps, extractBoundPairs])
            (hnsArgs a11 (by simp)) henv₁ henv₂ hmatch
        have hB : canonAt (d + 1) ((x₁, d) :: env₁) a12 = canonAt (d + 1) ((x₂, d) :: env₂) a22 := by
          refine ih 2 exprSortIdx {0} a12 a22 [(x₁, x₂)] rfl rfl rfl
            (by rw [boundDeps_lam]; rfl)
            (hnsArgs a12 (by simp)) ?_ ?_ ?_
          · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
            · exact ⟨exprSortIdx, hcx1⟩
            · exact henv₁ p hp'
          · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
            · exact ⟨exprSortIdx, hcx2⟩
            · exact henv₂ p hp'
          · intro i j hlp
            rcases hlp with ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩
            · simp [substEnv]
            · simp only [substEnv, beq_iff_eq, h1, h2, ↓reduceIte]
              exact hmatch i j h3
        rw [hA, hB]
      · by_cases hpi : tid = piTermIdx
        · subst hpi
          rw [td_pi] at hsig; cases hsig
          obtain ⟨x₁, x₂, hx1, hx2, hcx1, hcx2⟩ := hb 0 exprSortIdx rfl
          rcases args₁ with _ | ⟨a10, _ | ⟨a11, _ | ⟨a12, _ | _⟩⟩⟩ <;> simp at hl1
          rcases args₂ with _ | ⟨a20, _ | ⟨a21, _ | ⟨a22, _ | _⟩⟩⟩ <;> simp at hl2
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx1 hx2
          subst hx1; subst hx2
          change canonAt d env₁ (mkPi (.var x₁) a11 a12) = canonAt d env₂ (mkPi (.var x₂) a21 a22)
          rw [canonAt_mkPi, canonAt_mkPi]
          have hA : canonAt (d + 1) env₁ a11 = canonAt (d + 1) env₂ a21 :=
            ih 1 exprSortIdx ∅ a11 a21 [] rfl rfl rfl (by simp [boundDeps, extractBoundPairs])
              (hnsArgs a11 (by simp)) henv₁ henv₂ hmatch
          have hB : canonAt (d + 1) ((x₁, d) :: env₁) a12 = canonAt (d + 1) ((x₂, d) :: env₂) a22 := by
            refine ih 2 exprSortIdx {0} a12 a22 [(x₁, x₂)] rfl rfl rfl
              (by rw [boundDeps_lam]; rfl)
              (hnsArgs a12 (by simp)) ?_ ?_ ?_
            · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
              · exact ⟨exprSortIdx, hcx1⟩
              · exact henv₁ p hp'
            · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
              · exact ⟨exprSortIdx, hcx2⟩
              · exact henv₂ p hp'
            · intro i j hlp
              rcases hlp with ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩
              · simp [substEnv]
              · simp only [substEnv, beq_iff_eq, h1, h2, ↓reduceIte]
                exact hmatch i j h3
          rw [hA, hB]
        · -- Non-binder constructor: `canonAt` distributes through `applyArgs` and all args match!
          have hall := leanAlpha_bound_terms_only (tid, td) (list_lookup_mem hsig)
            hlam hpi hneSubst
          have hargsEq : args₁.map (canonAt d env₁) = args₂.map (canonAt d env₂) := by
            apply List.ext_getElem (by simp; omega)
            intro p hp1 hp2
            simp only [List.getElem_map]
            have hp1' : p < args₁.length := by simpa using hp1
            have hp2' : p < args₂.length := by simpa using hp2
            have hpTd : p < td.arguments.length := by omega
            have hbOk := List.all_eq_true.mp hall td.arguments[p] (List.getElem_mem hpTd)
            cases hbp : td.arguments[p] with
            | bound _ => rw [hbp] at hbOk; simp at hbOk
            | regular sa deps =>
                rw [hbp] at hbOk
                simp only [decide_eq_true_eq] at hbOk
                subst hbOk
                have hget : td.arguments[p]? = some (.regular sa ∅) := by
                  rw [List.getElem?_eq_getElem hpTd, hbp]
                have hex : extractBoundPairs args₁ args₂ (boundDeps td.arguments ∅) = some [] := by
                  simp [boundDeps, extractBoundPairs]
                exact ih p sa ∅ args₁[p] args₂[p] [] hget
                  (List.getElem?_eq_getElem hp1')
                  (List.getElem?_eq_getElem hp2')
                  hex (hnsArgs args₁[p] (List.getElem_mem hp1')) henv₁ henv₂ hmatch
          rw [canonAt_applyArgs_of_ne hlam hpi, canonAt_applyArgs_of_ne hlam hpi, hargsEq]

theorem canonAt_eq_of_alphaEq {ctx : Context} {d : Nat} {e₁ e₂ : Preterm}
    (hns : NoSubst e₁) (hα : LAlphaEq ctx e₁ e₂) :
    canonAt d [] e₁ = canonAt d [] e₂ :=
  canonAt_eq_of_alphaEqUnder hns (fun _ h => by simp at h) (fun _ h => by simp at h)
    (fun _ _ (h : lookupPair [] _ _) => by simpa [lookupPair, substEnv] using h) hα

theorem noSubst_of_hasType_expr_or_scope {ctx : Context} {e : Preterm} {s : Nat}
    (hs : s ≠ claimSortIdx) (ht : LHasType ctx e s) : NoSubst e := by
  suffices ∀ n (e : Preterm) (s : Nat), sizeOf e ≤ n → s ≠ claimSortIdx → LHasType ctx e s → NoSubst e from
    this (sizeOf e) e s (Nat.le_refl _) hs ht
  intro n
  induction n with
  | zero => intro e _ hsz; cases e <;> simp at hsz
  | succ n ih =>
      intro e s hsz hs ht
      rcases hasType_head_args ht with ⟨_, _, rfl, _, _, _⟩ | ⟨tid, td, args, rfl, hf, hrs, pref, hsplit, hfa⟩
      · trivial
      · simp only [List.append_nil] at hsplit; subst hsplit; subst hrs
        have hneSubst : tid ≠ substTermIdx := by
          intro h; subst h; rw [td_subst] at hf; cases hf; exact hs rfl
        have hallNonClaim : ∀ p ∈ leanAlphaTheory.terms, p.2.resultSort ≠ claimSortIdx →
            p.2.arguments.all (fun b => decide (b.sort ≠ claimSortIdx)) = true := by
          decide +kernel
        have hall := hallNonClaim (tid, td) (list_lookup_mem hf) hs
        refine noSubst_applyArgs.mpr ⟨hneSubst, fun a haMem => ?_⟩
        obtain ⟨p, hp, hget⟩ := List.getElem_of_mem haMem
        have hpTd : p < td.arguments.length := by have := List.Forall₂.length_eq hfa; omega
        have hbOk := List.all_eq_true.mp hall td.arguments[p] (List.getElem_mem hpTd)
        simp only [decide_eq_true_eq] at hbOk
        cases hbp : td.arguments[p] with
        | bound bs =>
            have hfits' : Preterm.FitsBinder leanAlphaTheory.termSignature ctx a (.bound bs) := by
              have := forall₂_getElem hfa hp hpTd
              rw [hget, hbp] at this; exact this
            cases hfits'; trivial
        | regular sa deps =>
            have hfits' : Preterm.FitsBinder leanAlphaTheory.termSignature ctx a (.regular sa deps) := by
              have := forall₂_getElem hfa hp hpTd
              rw [hget, hbp] at this; exact this
            exact ih a sa (by have := sizeOf_mem_applyArgs (f := .term tid) haMem; omega) (by rw [hbp] at hbOk; exact hbOk)
              (fitsBinder_regular_hasType hfits')

/-! ### Section 2b: Admissibility builders, `derives_subst_canon`, `alpha_canon_both`, `alpha_of_alphaEq` -/

theorem replaceVar_inv_var {x y : Nat} {e : Preterm} (hn : ¬ Preterm.Occurs y e) :
    replaceVar y (.var x) (replaceVar x (.var y) e) = e := by
  induction e with
  | var i =>
      by_cases hix : i = x
      · subst hix; simp [replaceVar]
      · have hiy : i ≠ y := fun h => hn (h ▸ .var)
        simp [replaceVar, hix, hiy]
  | term _ => rfl
  | app f a ihf iha =>
      simp only [replaceVar]
      rw [ihf (fun h => hn (.function h)), iha (fun h => hn (.argument h))]

/-- `replaceVar x a e` preserves `LHasType ctx _ exprSortIdx` whenever `x` is a bound `expr`
variable, `a : expr`, and no `lam`/`pi` binder in `e` equals `x` (in particular when `CanonOrdered lim e`
with `x < lim`). -/
theorem replaceVar_hasType_of_canonOrdered {ctx : Context}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    {lim x : Nat} {a e : Preterm}
    (hx : ctx[x]? = some (.bound exprSortIdx)) (hxlim : x < lim)
    (ha : LHasType ctx a exprSortIdx)
    (he : LHasType ctx e exprSortIdx)
    (hord : CanonOrdered lim e) :
    LHasType ctx (replaceVar x a e) exprSortIdx := by
  suffices ∀ n (e : Preterm) (lim : Nat), sizeOf e ≤ n → x < lim →
      LHasType ctx e exprSortIdx → CanonOrdered lim e →
      LHasType ctx (replaceVar x a e) exprSortIdx from
    this (sizeOf e) e lim (Nat.le_refl _) hxlim he hord
  intro n
  induction n with
  | zero => intro e _ hsz; cases e <;> simp at hsz
  | succ n ih =>
      intro e lim hsz hxlim he hord
      rcases hasType_expr_inv he with
        ⟨i, b, rfl, hi, hbs⟩ |
        ⟨l, rfl, hl⟩ |
        ⟨c, ls, rfl, hc, hls⟩ |
        ⟨f, u, rfl, hf, hu⟩ |
        ⟨y, A, b, rfl, hy, hA, hb⟩ |
        ⟨y, A, b, rfl, hy, hA, hb⟩
      · by_cases hix : i = x
        · subst hix; simpa [replaceVar] using ha
        · simp only [replaceVar, beq_iff_eq, hix, ↓reduceIte]
          exact hbs ▸ Preterm.HasType.var hi
      · rw [replaceVar_not_occurs (fun h => by
          cases h with | function hf => cases hf | argument hl' => exact atomic_not_occurs_bound hwf (by decide) hl hx hl')]
        exact hasType_mkUniv hl
      · rw [replaceVar_not_occurs (fun h => by
          cases h with
          | function hf => cases hf with | function h0 => cases h0 | argument hc' => exact atomic_not_occurs_bound hwf (by decide) hc hx hc'
          | argument hls' => exact atomic_not_occurs_bound hwf (by decide) hls hx hls')]
        exact hasType_mkConst hc hls
      · change LHasType ctx (mkApp (replaceVar x a f) (replaceVar x a u)) exprSortIdx
        exact hasType_mkApp
          (ih f lim (by simp [mkApp, Preterm.applyArgs] at hsz; omega) hxlim hf hord.1.2)
          (ih u lim (by simp [mkApp, Preterm.applyArgs] at hsz; omega) hxlim hu hord.2)
      · simp only [mkLam, Preterm.applyArgs, CanonOrdered, true_or, ↓reduceIte] at hord
        have hne : y ≠ x := by omega
        change LHasType ctx (mkLam (if y == x then a else .var y) (replaceVar x a A) (replaceVar x a b)) exprSortIdx
        simp only [beq_iff_eq, hne, ↓reduceIte]
        exact hasType_mkLam hy
          (ih A (y + 1) (by simp [mkLam, Preterm.applyArgs] at hsz; omega) (by omega) hA hord.2.2.1)
          (ih b (y + 1) (by simp [mkLam, Preterm.applyArgs] at hsz; omega) (by omega) hb hord.2.2.2)
      · simp only [mkPi, Preterm.applyArgs, CanonOrdered, or_true, ↓reduceIte] at hord
        have hne : y ≠ x := by omega
        change LHasType ctx (mkPi (if y == x then a else .var y) (replaceVar x a A) (replaceVar x a b)) exprSortIdx
        simp only [beq_iff_eq, hne, ↓reduceIte]
        exact hasType_mkPi hy
          (ih A (y + 1) (by simp [mkPi, Preterm.applyArgs] at hsz; omega) (by omega) hA hord.2.2.1)
          (ih b (y + 1) (by simp [mkPi, Preterm.applyArgs] at hsz; omega) (by omega) hb hord.2.2.2)

def isBoundBinder : Binder → Bool
  | .bound _ => true
  | .regular _ _ => false

/-- General admissibility builder for axioms with NO bound formal variables. -/
theorem admissible_zero_bound {ctx : Context} {formal : Context} {args : List Preterm}
    (hnoBound : ∀ b ∈ formal, isBoundBinder b = false)
    (htyped : List.Forall₂ (Preterm.FitsBinder leanAlphaTheory.termSignature ctx) args formal) :
    Substitution.Admissible leanAlphaTheory.termSignature formal ctx args := by
  refine ⟨htyped, ?_⟩
  intro entry hmem sort image heq
  exfalso
  have hp : entry.1 ∈ formal.zip args := List.fst_mem_of_mem_zipIdx hmem
  have hb : entry.1.1 ∈ formal := (List.of_mem_zip hp).1
  rw [heq] at hb
  have := hnoBound (.bound sort) hb
  simp [isBoundBinder] at this

/-- General admissibility builder for axioms with ONE bound formal `{x}` at slot 0. -/
theorem admissible_one_bound {ctx : Context} (hg : GroundRegular ctx)
    {s₀ x : Nat} {rest : Context} {restArgs : List Preterm}
    (hx : ctx[x]? = some (.bound s₀))
    (hnoBound : ∀ b ∈ rest, isBoundBinder b = false)
    (htyped : List.Forall₂ (Preterm.FitsBinder leanAlphaTheory.termSignature ctx) restArgs rest)
    (hdv : ∀ b e, (b, e) ∈ rest.zip restArgs →
      ∀ s deps, b = .regular s deps → 0 ∉ deps → ¬ Preterm.Occurs x e) :
    Substitution.Admissible leanAlphaTheory.termSignature (.bound s₀ :: rest) ctx (.var x :: restArgs) := by
  refine ⟨.cons (.bound hx) htyped, ?_⟩
  intro entry hmem sort image heq other hoth hndep hhv
  cases hpos : entry.2 with
  | zero =>
      have hfst := List.mem_zipIdx_iff_getElem?.mp hmem
      have h0 : ((Binder.bound s₀ :: rest).zip (Preterm.var x :: restArgs))[0]? = some (.bound s₀, .var x) := rfl
      rw [hpos, h0] at hfst
      have he1 : entry.1 = (.bound s₀, .var x) := Option.some.inj hfst.symm
      rw [he1] at heq
      have ⟨hsEq, hxEq⟩ := Prod.mk.inj heq
      cases hsEq; cases hxEq
      cases hothPos : other.2 with
      | zero =>
          have hof := List.mem_zipIdx_iff_getElem?.mp hoth
          rw [hothPos, h0] at hof
          have hoe : other.1 = (.bound s₀, .var x) := Option.some.inj hof.symm
          exact hndep (by simp [hoe, hpos, hothPos, Binder.DependsOn])
      | succ k =>
          have hof := List.mem_zipIdx_iff_getElem?.mp hoth
          rw [hothPos] at hof
          simp only [List.zip_cons_cons, List.getElem?_cons_succ] at hof
          have hmemZip : other.1 ∈ rest.zip restArgs := List.mem_of_getElem? hof
          cases hb : other.1.1 with
          | bound bs =>
              have := hnoBound (.bound bs) (hb ▸ (List.of_mem_zip hmemZip).1)
              simp [isBoundBinder] at this
          | regular sr deps =>
              have hnot0 : 0 ∉ deps := by
                intro h0in
                exact hndep (by simp [hb, hpos, Binder.DependsOn, h0in])
              have hno := hdv other.1.1 other.1.2 hmemZip sr deps hb hnot0
              exact hno ((hasVar_iff_occurs_of_groundRegular hg hx other.1.2).mp hhv)
  | succ k =>
      have hfst := List.mem_zipIdx_iff_getElem?.mp hmem
      rw [hpos] at hfst
      simp only [List.zip_cons_cons, List.getElem?_cons_succ] at hfst
      have hbMem : entry.1.1 ∈ rest := (List.of_mem_zip (List.mem_of_getElem? hfst)).1
      rw [heq] at hbMem
      have := hnoBound (.bound sort) hbMem
      simp [isBoundBinder] at this

/-- General admissibility builder for axioms with TWO bound formals `{x y}` at slots 0 and 1. -/
theorem admissible_two_bound {ctx : Context} (hg : GroundRegular ctx)
    {s₀ s₁ x y : Nat} {rest : Context} {restArgs : List Preterm}
    (hx : ctx[x]? = some (.bound s₀)) (hy : ctx[y]? = some (.bound s₁))
    (hne : x ≠ y)
    (hnoBound : ∀ b ∈ rest, isBoundBinder b = false)
    (htyped : List.Forall₂ (Preterm.FitsBinder leanAlphaTheory.termSignature ctx) restArgs rest)
    (hdv0 : ∀ b e, (b, e) ∈ rest.zip restArgs →
      ∀ s deps, b = .regular s deps → 0 ∉ deps → ¬ Preterm.Occurs x e)
    (hdv1 : ∀ b e, (b, e) ∈ rest.zip restArgs →
      ∀ s deps, b = .regular s deps → 1 ∉ deps → ¬ Preterm.Occurs y e) :
    Substitution.Admissible leanAlphaTheory.termSignature
      (.bound s₀ :: .bound s₁ :: rest) ctx (.var x :: .var y :: restArgs) := by
  refine ⟨.cons (.bound hx) (.cons (.bound hy) htyped), ?_⟩
  intro entry hmem sort image heq other hoth hndep hhv
  have h0 : ((Binder.bound s₀ :: Binder.bound s₁ :: rest).zip (Preterm.var x :: Preterm.var y :: restArgs))[0]? =
      some (.bound s₀, .var x) := rfl
  have h1 : ((Binder.bound s₀ :: Binder.bound s₁ :: rest).zip (Preterm.var x :: Preterm.var y :: restArgs))[1]? =
      some (.bound s₁, .var y) := rfl
  cases hpos : entry.2 with
  | zero =>
      have hfst := List.mem_zipIdx_iff_getElem?.mp hmem
      rw [hpos, h0] at hfst
      have he1 : entry.1 = (.bound s₀, .var x) := Option.some.inj hfst.symm
      rw [he1] at heq; obtain ⟨hsEq, hxEq⟩ := Prod.mk.inj heq; cases hsEq; cases hxEq
      cases hothPos : other.2 with
      | zero =>
          have hof := List.mem_zipIdx_iff_getElem?.mp hoth; rw [hothPos, h0] at hof
          have hoe : other.1 = (.bound s₀, .var x) := Option.some.inj hof.symm
          exact hndep (by simp [hoe, hpos, hothPos, Binder.DependsOn])
      | succ k =>
          cases k with
          | zero =>
              have hof := List.mem_zipIdx_iff_getElem?.mp hoth; rw [hothPos, h1] at hof
              have hoe : other.1 = (.bound s₁, .var y) := Option.some.inj hof.symm
              rw [hoe] at hhv
              have hoc := (hasVar_iff_occurs_of_groundRegular hg hx (.var y)).mp hhv
              cases hoc; exact hne rfl
          | succ m =>
              have hof := List.mem_zipIdx_iff_getElem?.mp hoth; rw [hothPos] at hof
              simp only [List.zip_cons_cons, List.getElem?_cons_succ] at hof
              have hmemZip : other.1 ∈ rest.zip restArgs := List.mem_of_getElem? hof
              cases hb : other.1.1 with
              | bound bs =>
                  have := hnoBound (.bound bs) (hb ▸ (List.of_mem_zip hmemZip).1)
                  simp [isBoundBinder] at this
              | regular sr deps =>
                  have hnot0 : 0 ∉ deps := fun h0in => hndep (by simp [hb, hpos, Binder.DependsOn, h0in])
                  exact hdv0 other.1.1 other.1.2 hmemZip sr deps hb hnot0
                    ((hasVar_iff_occurs_of_groundRegular hg hx other.1.2).mp hhv)
  | succ k =>
      cases k with
      | zero =>
          have hfst := List.mem_zipIdx_iff_getElem?.mp hmem; rw [hpos, h1] at hfst
          have he1 : entry.1 = (.bound s₁, .var y) := Option.some.inj hfst.symm
          rw [he1] at heq; obtain ⟨hsEq, hyEq⟩ := Prod.mk.inj heq; cases hsEq; cases hyEq
          cases hothPos : other.2 with
          | zero =>
              have hof := List.mem_zipIdx_iff_getElem?.mp hoth; rw [hothPos, h0] at hof
              have hoe : other.1 = (.bound s₀, .var x) := Option.some.inj hof.symm
              rw [hoe] at hhv
              have hoc := (hasVar_iff_occurs_of_groundRegular hg hy (.var x)).mp hhv
              cases hoc; exact hne rfl
          | succ m =>
              cases m with
              | zero =>
                  have hof := List.mem_zipIdx_iff_getElem?.mp hoth; rw [hothPos, h1] at hof
                  have hoe : other.1 = (.bound s₁, .var y) := Option.some.inj hof.symm
                  exact hndep (by simp [hoe, hpos, hothPos, Binder.DependsOn])
              | succ r =>
                  have hof := List.mem_zipIdx_iff_getElem?.mp hoth; rw [hothPos] at hof
                  simp only [List.zip_cons_cons, List.getElem?_cons_succ] at hof
                  have hmemZip : other.1 ∈ rest.zip restArgs := List.mem_of_getElem? hof
                  cases hb : other.1.1 with
                  | bound bs =>
                      have := hnoBound (.bound bs) (hb ▸ (List.of_mem_zip hmemZip).1)
                      simp [isBoundBinder] at this
                  | regular sr deps =>
                      have hnot1 : 1 ∉ deps := fun h1in => hndep (by simp [hb, hpos, Binder.DependsOn, h1in])
                      exact hdv1 other.1.1 other.1.2 hmemZip sr deps hb hnot1
                        ((hasVar_iff_occurs_of_groundRegular hg hy other.1.2).mp hhv)
      | succ m =>
          have hfst := List.mem_zipIdx_iff_getElem?.mp hmem; rw [hpos] at hfst
          simp only [List.zip_cons_cons, List.getElem?_cons_succ] at hfst
          have hbMem : entry.1.1 ∈ rest := (List.of_mem_zip (List.mem_of_getElem? hfst)).1
          rw [heq] at hbMem
          have := hnoBound (.bound sort) hbMem
          simp [isBoundBinder] at this

/-- Bundled `rfl` lookup of the 13 `subst` and `alpha` axioms (`54..58`, `74..81`). -/
private theorem leanAlpha_substAlpha_axioms_bundle :
    (leanAlphaTheory.theoremSignature substVarAxIdx = some
      ⟨[.bound exprSortIdx, .regular exprSortIdx ∅], [],
        mkSubst (.var 0) (.var 1) (.var 0) (.var 1)⟩) ∧
    (leanAlphaTheory.theoremSignature substFreshAxIdx = some
      ⟨[.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx ∅], [],
        mkSubst (.var 0) (.var 1) (.var 2) (.var 2)⟩) ∧
    (leanAlphaTheory.theoremSignature substAppAxIdx = some
      ⟨[.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0},
        .regular exprSortIdx {0}, .regular exprSortIdx ∅, .regular exprSortIdx ∅],
        [mkSubst (.var 0) (.var 1) (.var 2) (.var 4),
         mkSubst (.var 0) (.var 1) (.var 3) (.var 5)],
        mkSubst (.var 0) (.var 1) (mkApp (.var 2) (.var 3)) (mkApp (.var 4) (.var 5))⟩) ∧
    (leanAlphaTheory.theoremSignature substLamAxIdx = some
      ⟨[.bound exprSortIdx, .bound exprSortIdx, .regular exprSortIdx ∅,
        .regular exprSortIdx {0}, .regular exprSortIdx ∅,
        .regular exprSortIdx (insert 0 {1}), .regular exprSortIdx {1}],
        [mkSubst (.var 0) (.var 2) (.var 3) (.var 4),
         mkSubst (.var 0) (.var 2) (.var 5) (.var 6)],
        mkSubst (.var 0) (.var 2) (mkLam (.var 1) (.var 3) (.var 5)) (mkLam (.var 1) (.var 4) (.var 6))⟩) ∧
    (leanAlphaTheory.theoremSignature substPiAxIdx = some
      ⟨[.bound exprSortIdx, .bound exprSortIdx, .regular exprSortIdx ∅,
        .regular exprSortIdx {0}, .regular exprSortIdx ∅,
        .regular exprSortIdx (insert 0 {1}), .regular exprSortIdx {1}],
        [mkSubst (.var 0) (.var 2) (.var 3) (.var 4),
         mkSubst (.var 0) (.var 2) (.var 5) (.var 6)],
        mkSubst (.var 0) (.var 2) (mkPi (.var 1) (.var 3) (.var 5)) (mkPi (.var 1) (.var 4) (.var 6))⟩) ∧
    (leanAlphaTheory.theoremSignature alphaReflAxIdx = some
      ⟨[.regular exprSortIdx ∅], [], mkAlpha (.var 0) (.var 0)⟩) ∧
    (leanAlphaTheory.theoremSignature alphaTransAxIdx = some
      ⟨[.regular exprSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅],
        [mkAlpha (.var 0) (.var 1), mkAlpha (.var 1) (.var 2)],
        mkAlpha (.var 0) (.var 2)⟩) ∧
    (leanAlphaTheory.theoremSignature alphaAppAxIdx = some
      ⟨[.regular exprSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅],
        [mkAlpha (.var 0) (.var 1), mkAlpha (.var 2) (.var 3)],
        mkAlpha (mkApp (.var 0) (.var 2)) (mkApp (.var 1) (.var 3))⟩) ∧
    (leanAlphaTheory.theoremSignature alphaLamCongAxIdx = some
      ⟨[.bound exprSortIdx, .regular exprSortIdx {0}, .regular exprSortIdx {0},
        .regular exprSortIdx {0}, .regular exprSortIdx {0}],
        [mkAlpha (.var 1) (.var 2), mkAlpha (.var 3) (.var 4)],
        mkAlpha (mkLam (.var 0) (.var 1) (.var 3)) (mkLam (.var 0) (.var 2) (.var 4))⟩) ∧
    (leanAlphaTheory.theoremSignature alphaPiCongAxIdx = some
      ⟨[.bound exprSortIdx, .regular exprSortIdx {0}, .regular exprSortIdx {0},
        .regular exprSortIdx {0}, .regular exprSortIdx {0}],
        [mkAlpha (.var 1) (.var 2), mkAlpha (.var 3) (.var 4)],
        mkAlpha (mkPi (.var 0) (.var 1) (.var 3)) (mkPi (.var 0) (.var 2) (.var 4))⟩) ∧
    (leanAlphaTheory.theoremSignature alphaLamRenameAxIdx = some
      ⟨[.bound exprSortIdx, .bound exprSortIdx, .regular exprSortIdx (insert 0 {1}),
        .regular exprSortIdx {0}, .regular exprSortIdx {1}],
        [mkSubst (.var 0) (.var 1) (.var 3) (.var 4)],
        mkAlpha (mkLam (.var 0) (.var 2) (.var 3)) (mkLam (.var 1) (.var 2) (.var 4))⟩) ∧
    (leanAlphaTheory.theoremSignature alphaPiRenameAxIdx = some
      ⟨[.bound exprSortIdx, .bound exprSortIdx, .regular exprSortIdx (insert 0 {1}),
        .regular exprSortIdx {0}, .regular exprSortIdx {1}],
        [mkSubst (.var 0) (.var 1) (.var 3) (.var 4)],
        mkAlpha (mkPi (.var 0) (.var 2) (.var 3)) (mkPi (.var 1) (.var 2) (.var 4))⟩) ∧
    (leanAlphaTheory.theoremSignature eqAlphaAxIdx = some
      ⟨[.regular worldSortIdx ∅, .regular numSortIdx ∅, .regular scopeSortIdx ∅,
        .regular exprSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅,
        .regular exprSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅],
        [mkEq (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 7),
         mkAlpha (.var 3) (.var 5), mkAlpha (.var 4) (.var 6), mkAlpha (.var 7) (.var 8)],
        mkEq (.var 0) (.var 1) (.var 2) (.var 5) (.var 6) (.var 8)⟩) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem fireLeanAlpha {ctx : Context} {hyps : List Preterm}
    {idx : Nat} {decl : TheoremDecl} {args prems : List Preterm} {concl : Preterm}
    (hf : leanAlphaTheory.theoremSignature idx = some decl)
    (hadm : Substitution.Admissible leanAlphaTheory.termSignature decl.arguments ctx args)
    (hprems : List.Forall₂ (Preterm.Substitutes (Substitution.ofList args)) decl.hypotheses prems)
    (hconcl : Preterm.Substitutes (Substitution.ofList args) decl.conclusion concl)
    (hd : Kernel.DerivesList leanAlphaTheory.termSignature leanAlphaTheory.definitionSignature
      leanAlphaTheory.theoremSignature ctx hyps prems) :
    LDerives ctx hyps concl :=
  .theoremApp (instantiation := ⟨prems, concl⟩) hf ⟨hadm, hprems, hconcl⟩ hd

theorem derives_substVar {ctx : Context} {hyps : List Preterm} (hg : GroundRegular ctx)
    {x : Nat} {a : Preterm}
    (hx : ctx[x]? = some (.bound exprSortIdx)) (ha : LHasType ctx a exprSortIdx)
    (hna : ¬ Preterm.Occurs x a) :
    LDerives ctx hyps (mkSubst (.var x) a (.var x) a) := by
  refine fireLeanAlpha leanAlpha_substAlpha_axioms_bundle.1
    (admissible_one_bound hg hx (by simp [isBoundBinder]) (.cons (.regular ha) .nil) ?_)
    .nil ((Preterm.substitute_eq_some_iff _ _ _).mp rfl) .nil
  intro b e hmem s deps hb _
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨_, rfl⟩
  exact hna

theorem derives_substFresh {ctx : Context} {hyps : List Preterm} (hg : GroundRegular ctx)
    {x : Nat} {a b : Preterm}
    (hx : ctx[x]? = some (.bound exprSortIdx))
    (ha : LHasType ctx a exprSortIdx) (hb : LHasType ctx b exprSortIdx)
    (hna : ¬ Preterm.Occurs x a) (hnb : ¬ Preterm.Occurs x b) :
    LDerives ctx hyps (mkSubst (.var x) a b b) := by
  refine fireLeanAlpha leanAlpha_substAlpha_axioms_bundle.2.1
    (admissible_one_bound hg hx (by simp [isBoundBinder])
      (.cons (.regular ha) (.cons (.regular hb) .nil)) ?_)
    .nil ((Preterm.substitute_eq_some_iff _ _ _).mp rfl) .nil
  intro bd e hmem s deps hbd _
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact hna
  · exact hnb

theorem derives_substApp {ctx : Context} {hyps : List Preterm} (hg : GroundRegular ctx)
    {x : Nat} {a f t g u : Preterm}
    (hx : ctx[x]? = some (.bound exprSortIdx))
    (ha : LHasType ctx a exprSortIdx) (hf : LHasType ctx f exprSortIdx)
    (ht : LHasType ctx t exprSortIdx) (hg' : LHasType ctx g exprSortIdx)
    (hu : LHasType ctx u exprSortIdx)
    (hna : ¬ Preterm.Occurs x a) (hng : ¬ Preterm.Occurs x g) (hnu : ¬ Preterm.Occurs x u)
    (d1 : LDerives ctx hyps (mkSubst (.var x) a f g))
    (d2 : LDerives ctx hyps (mkSubst (.var x) a t u)) :
    LDerives ctx hyps (mkSubst (.var x) a (mkApp f t) (mkApp g u)) := by
  refine fireLeanAlpha leanAlpha_substAlpha_axioms_bundle.2.2.1
    (admissible_one_bound hg hx (by simp [isBoundBinder])
      (.cons (.regular ha) (.cons (.regular hf) (.cons (.regular ht) (.cons (.regular hg') (.cons (.regular hu) .nil))))) ?_)
    ((Substitution.substituteList_eq_some_iff _ _ _).mp rfl)
    ((Preterm.substitute_eq_some_iff _ _ _).mp rfl) (.cons d1 (.cons d2 .nil))
  intro bd e hmem s deps hbd h0
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨_, rfl⟩ | ⟨hEq, rfl⟩ | ⟨hEq, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact hna
  · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h0
  · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h0
  · exact hng
  · exact hnu

theorem derives_substLam {ctx : Context} {hyps : List Preterm} (hg : GroundRegular ctx)
    {x y : Nat} {a b c s t : Preterm}
    (hx : ctx[x]? = some (.bound exprSortIdx)) (hy : ctx[y]? = some (.bound exprSortIdx))
    (hne : x ≠ y)
    (ha : LHasType ctx a exprSortIdx) (hb : LHasType ctx b exprSortIdx)
    (hc : LHasType ctx c exprSortIdx) (hs : LHasType ctx s exprSortIdx)
    (ht : LHasType ctx t exprSortIdx)
    (hnxa : ¬ Preterm.Occurs x a) (hnxc : ¬ Preterm.Occurs x c) (hnxt : ¬ Preterm.Occurs x t)
    (hnya : ¬ Preterm.Occurs y a) (hnyb : ¬ Preterm.Occurs y b) (hnyc : ¬ Preterm.Occurs y c)
    (d1 : LDerives ctx hyps (mkSubst (.var x) a b c))
    (d2 : LDerives ctx hyps (mkSubst (.var x) a s t)) :
    LDerives ctx hyps (mkSubst (.var x) a (mkLam (.var y) b s) (mkLam (.var y) c t)) := by
  refine fireLeanAlpha leanAlpha_substAlpha_axioms_bundle.2.2.2.1
    (admissible_two_bound hg hx hy hne (by simp [isBoundBinder])
      (.cons (.regular ha) (.cons (.regular hb) (.cons (.regular hc) (.cons (.regular hs) (.cons (.regular ht) .nil))))) ?_ ?_)
    ((Substitution.substituteList_eq_some_iff _ _ _).mp rfl)
    ((Preterm.substitute_eq_some_iff _ _ _).mp rfl) (.cons d1 (.cons d2 .nil))
  · intro bd e hmem sr deps hbd h0
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩ | ⟨hEq, rfl⟩ | ⟨_, rfl⟩ | ⟨hEq, rfl⟩ | ⟨_, rfl⟩
    · exact hnxa
    · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h0
    · exact hnxc
    · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h0
    · exact hnxt
  · intro bd e hmem sr deps hbd h1
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hEq, rfl⟩ | ⟨hEq, rfl⟩
    · exact hnya
    · exact hnyb
    · exact hnyc
    · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h1
    · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h1

theorem derives_substPi {ctx : Context} {hyps : List Preterm} (hg : GroundRegular ctx)
    {x y : Nat} {a b c s t : Preterm}
    (hx : ctx[x]? = some (.bound exprSortIdx)) (hy : ctx[y]? = some (.bound exprSortIdx))
    (hne : x ≠ y)
    (ha : LHasType ctx a exprSortIdx) (hb : LHasType ctx b exprSortIdx)
    (hc : LHasType ctx c exprSortIdx) (hs : LHasType ctx s exprSortIdx)
    (ht : LHasType ctx t exprSortIdx)
    (hnxa : ¬ Preterm.Occurs x a) (hnxc : ¬ Preterm.Occurs x c) (hnxt : ¬ Preterm.Occurs x t)
    (hnya : ¬ Preterm.Occurs y a) (hnyb : ¬ Preterm.Occurs y b) (hnyc : ¬ Preterm.Occurs y c)
    (d1 : LDerives ctx hyps (mkSubst (.var x) a b c))
    (d2 : LDerives ctx hyps (mkSubst (.var x) a s t)) :
    LDerives ctx hyps (mkSubst (.var x) a (mkPi (.var y) b s) (mkPi (.var y) c t)) := by
  refine fireLeanAlpha leanAlpha_substAlpha_axioms_bundle.2.2.2.2.1
    (admissible_two_bound hg hx hy hne (by simp [isBoundBinder])
      (.cons (.regular ha) (.cons (.regular hb) (.cons (.regular hc) (.cons (.regular hs) (.cons (.regular ht) .nil))))) ?_ ?_)
    ((Substitution.substituteList_eq_some_iff _ _ _).mp rfl)
    ((Preterm.substitute_eq_some_iff _ _ _).mp rfl) (.cons d1 (.cons d2 .nil))
  · intro bd e hmem sr deps hbd h0
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩ | ⟨hEq, rfl⟩ | ⟨_, rfl⟩ | ⟨hEq, rfl⟩ | ⟨_, rfl⟩
    · exact hnxa
    · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h0
    · exact hnxc
    · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h0
    · exact hnxt
  · intro bd e hmem sr deps hbd h1
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hEq, rfl⟩ | ⟨hEq, rfl⟩
    · exact hnya
    · exact hnyb
    · exact hnyc
    · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h1
    · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h1

theorem derives_alphaRefl {ctx : Context} {hyps : List Preterm} {a : Preterm}
    (ha : LHasType ctx a exprSortIdx) : LDerives ctx hyps (mkAlpha a a) :=
  fireLeanAlpha leanAlpha_substAlpha_axioms_bundle.2.2.2.2.2.1
    (admissible_zero_bound (by simp [isBoundBinder]) (.cons (.regular ha) .nil))
    .nil ((Preterm.substitute_eq_some_iff _ _ _).mp rfl) .nil

theorem derives_alphaTrans {ctx : Context} {hyps : List Preterm} {a b c : Preterm}
    (ha : LHasType ctx a exprSortIdx) (hb : LHasType ctx b exprSortIdx)
    (hc : LHasType ctx c exprSortIdx)
    (d1 : LDerives ctx hyps (mkAlpha a b)) (d2 : LDerives ctx hyps (mkAlpha b c)) :
    LDerives ctx hyps (mkAlpha a c) :=
  fireLeanAlpha leanAlpha_substAlpha_axioms_bundle.2.2.2.2.2.2.1
    (admissible_zero_bound (by simp [isBoundBinder])
      (.cons (.regular ha) (.cons (.regular hb) (.cons (.regular hc) .nil))))
    ((Substitution.substituteList_eq_some_iff _ _ _).mp rfl)
    ((Preterm.substitute_eq_some_iff _ _ _).mp rfl) (.cons d1 (.cons d2 .nil))

theorem derives_alphaApp {ctx : Context} {hyps : List Preterm} {f g a b : Preterm}
    (hf : LHasType ctx f exprSortIdx) (hg : LHasType ctx g exprSortIdx)
    (ha : LHasType ctx a exprSortIdx) (hb : LHasType ctx b exprSortIdx)
    (d1 : LDerives ctx hyps (mkAlpha f g)) (d2 : LDerives ctx hyps (mkAlpha a b)) :
    LDerives ctx hyps (mkAlpha (mkApp f a) (mkApp g b)) :=
  fireLeanAlpha leanAlpha_substAlpha_axioms_bundle.2.2.2.2.2.2.2.1
    (admissible_zero_bound (by simp [isBoundBinder])
      (.cons (.regular hf) (.cons (.regular hg) (.cons (.regular ha) (.cons (.regular hb) .nil)))))
    ((Substitution.substituteList_eq_some_iff _ _ _).mp rfl)
    ((Preterm.substitute_eq_some_iff _ _ _).mp rfl) (.cons d1 (.cons d2 .nil))

theorem derives_alphaLamCong {ctx : Context} {hyps : List Preterm} (hg : GroundRegular ctx)
    {x : Nat} {A B b d : Preterm}
    (hx : ctx[x]? = some (.bound exprSortIdx))
    (hA : LHasType ctx A exprSortIdx) (hB : LHasType ctx B exprSortIdx)
    (hb : LHasType ctx b exprSortIdx) (hd : LHasType ctx d exprSortIdx)
    (d1 : LDerives ctx hyps (mkAlpha A B)) (d2 : LDerives ctx hyps (mkAlpha b d)) :
    LDerives ctx hyps (mkAlpha (mkLam (.var x) A b) (mkLam (.var x) B d)) := by
  refine fireLeanAlpha leanAlpha_substAlpha_axioms_bundle.2.2.2.2.2.2.2.2.1
    (admissible_one_bound hg hx (by simp [isBoundBinder])
      (.cons (.regular hA) (.cons (.regular hB) (.cons (.regular hb) (.cons (.regular hd) .nil)))) ?_)
    ((Substitution.substituteList_eq_some_iff _ _ _).mp rfl)
    ((Preterm.substitute_eq_some_iff _ _ _).mp rfl) (.cons d1 (.cons d2 .nil))
  intro bd e hmem sr deps hbd h0
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩ <;>
    (rw [hEq] at hbd; cases hbd; exact absurd (by simp) h0)

theorem derives_alphaPiCong {ctx : Context} {hyps : List Preterm} (hg : GroundRegular ctx)
    {x : Nat} {A B b d : Preterm}
    (hx : ctx[x]? = some (.bound exprSortIdx))
    (hA : LHasType ctx A exprSortIdx) (hB : LHasType ctx B exprSortIdx)
    (hb : LHasType ctx b exprSortIdx) (hd : LHasType ctx d exprSortIdx)
    (d1 : LDerives ctx hyps (mkAlpha A B)) (d2 : LDerives ctx hyps (mkAlpha b d)) :
    LDerives ctx hyps (mkAlpha (mkPi (.var x) A b) (mkPi (.var x) B d)) := by
  refine fireLeanAlpha leanAlpha_substAlpha_axioms_bundle.2.2.2.2.2.2.2.2.2.1
    (admissible_one_bound hg hx (by simp [isBoundBinder])
      (.cons (.regular hA) (.cons (.regular hB) (.cons (.regular hb) (.cons (.regular hd) .nil)))) ?_)
    ((Substitution.substituteList_eq_some_iff _ _ _).mp rfl)
    ((Preterm.substitute_eq_some_iff _ _ _).mp rfl) (.cons d1 (.cons d2 .nil))
  intro bd e hmem sr deps hbd h0
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩ <;>
    (rw [hEq] at hbd; cases hbd; exact absurd (by simp) h0)

theorem derives_alphaLamRename {ctx : Context} {hyps : List Preterm} (hg : GroundRegular ctx)
    {x y : Nat} {A b c : Preterm}
    (hx : ctx[x]? = some (.bound exprSortIdx)) (hy : ctx[y]? = some (.bound exprSortIdx))
    (hne : x ≠ y)
    (hA : LHasType ctx A exprSortIdx) (hb : LHasType ctx b exprSortIdx)
    (hc : LHasType ctx c exprSortIdx)
    (hnyb : ¬ Preterm.Occurs y b) (hnxc : ¬ Preterm.Occurs x c)
    (d1 : LDerives ctx hyps (mkSubst (.var x) (.var y) b c)) :
    LDerives ctx hyps (mkAlpha (mkLam (.var x) A b) (mkLam (.var y) A c)) := by
  refine fireLeanAlpha leanAlpha_substAlpha_axioms_bundle.2.2.2.2.2.2.2.2.2.2.1
    (admissible_two_bound hg hx hy hne (by simp [isBoundBinder])
      (.cons (.regular hA) (.cons (.regular hb) (.cons (.regular hc) .nil))) ?_ ?_)
    ((Substitution.substituteList_eq_some_iff _ _ _).mp rfl)
    ((Preterm.substitute_eq_some_iff _ _ _).mp rfl) (.cons d1 .nil)
  · intro bd e hmem sr deps hbd h0
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨_, rfl⟩
    · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h0
    · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h0
    · exact hnxc
  · intro bd e hmem sr deps hbd h1
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨hEq, _⟩ | ⟨_, rfl⟩ | ⟨hEq, _⟩
    · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h1
    · exact hnyb
    · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h1

theorem derives_alphaPiRename {ctx : Context} {hyps : List Preterm} (hg : GroundRegular ctx)
    {x y : Nat} {A b c : Preterm}
    (hx : ctx[x]? = some (.bound exprSortIdx)) (hy : ctx[y]? = some (.bound exprSortIdx))
    (hne : x ≠ y)
    (hA : LHasType ctx A exprSortIdx) (hb : LHasType ctx b exprSortIdx)
    (hc : LHasType ctx c exprSortIdx)
    (hnyb : ¬ Preterm.Occurs y b) (hnxc : ¬ Preterm.Occurs x c)
    (d1 : LDerives ctx hyps (mkSubst (.var x) (.var y) b c)) :
    LDerives ctx hyps (mkAlpha (mkPi (.var x) A b) (mkPi (.var y) A c)) := by
  refine fireLeanAlpha leanAlpha_substAlpha_axioms_bundle.2.2.2.2.2.2.2.2.2.2.2.1
    (admissible_two_bound hg hx hy hne (by simp [isBoundBinder])
      (.cons (.regular hA) (.cons (.regular hb) (.cons (.regular hc) .nil))) ?_ ?_)
    ((Substitution.substituteList_eq_some_iff _ _ _).mp rfl)
    ((Preterm.substitute_eq_some_iff _ _ _).mp rfl) (.cons d1 .nil)
  · intro bd e hmem sr deps hbd h0
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨_, rfl⟩
    · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h0
    · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h0
    · exact hnxc
  · intro bd e hmem sr deps hbd h1
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨hEq, _⟩ | ⟨_, rfl⟩ | ⟨hEq, _⟩
    · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h1
    · exact hnyb
    · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h1

theorem derives_eqAlpha {ctx : Context} {hyps : List Preterm}
    {E n G a b a₁ b₁ A B : Preterm}
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hG : LHasType ctx G scopeSortIdx)
    (ha : LHasType ctx a exprSortIdx) (hb : LHasType ctx b exprSortIdx)
    (ha1 : LHasType ctx a₁ exprSortIdx) (hb1 : LHasType ctx b₁ exprSortIdx)
    (hA : LHasType ctx A exprSortIdx) (hB : LHasType ctx B exprSortIdx)
    (deq : LDerives ctx hyps (mkEq E n G a b A))
    (da : LDerives ctx hyps (mkAlpha a a₁))
    (db : LDerives ctx hyps (mkAlpha b b₁))
    (dA : LDerives ctx hyps (mkAlpha A B)) :
    LDerives ctx hyps (mkEq E n G a₁ b₁ B) :=
  fireLeanAlpha leanAlpha_substAlpha_axioms_bundle.2.2.2.2.2.2.2.2.2.2.2.2
    (admissible_zero_bound (by simp [isBoundBinder])
      (.cons (.regular hE) (.cons (.regular hn) (.cons (.regular hG)
        (.cons (.regular ha) (.cons (.regular hb) (.cons (.regular ha1)
          (.cons (.regular hb1) (.cons (.regular hA) (.cons (.regular hB) .nil))))))))))
    ((Substitution.substituteList_eq_some_iff _ _ _).mp rfl)
    ((Preterm.substitute_eq_some_iff _ _ _).mp rfl)
    (.cons deq (.cons da (.cons db (.cons dA .nil))))

/-- **Constructive `subst` proof builder**: whenever `b` is a well-typed `CanonOrdered lim`
expression with `x < lim`, `VarsBelow lim a`, and `¬ Occurs x a`, literal `Kernel.Derives`
proves `subst x a b (replaceVar x a b)`. -/
theorem derives_subst_canon {ctx : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {lim x : Nat} {a b : Preterm}
    (hx : ctx[x]? = some (.bound exprSortIdx)) (hxlim : x < lim)
    (ha : LHasType ctx a exprSortIdx) (hvba : Preterm.VarsBelow lim a) (hnxa : ¬ Preterm.Occurs x a)
    (hb : LHasType ctx b exprSortIdx) (hord : CanonOrdered lim b) :
    LDerives ctx hyps (mkSubst (.var x) a b (replaceVar x a b)) := by
  suffices ∀ n (b : Preterm) (lim : Nat), sizeOf b ≤ n → x < lim →
      Preterm.VarsBelow lim a → LHasType ctx b exprSortIdx → CanonOrdered lim b →
      LDerives ctx hyps (mkSubst (.var x) a b (replaceVar x a b)) from
    this (sizeOf b) b lim (Nat.le_refl _) hxlim hvba hb hord
  intro n
  induction n with
  | zero => intro b _ hsz; cases b <;> simp at hsz
  | succ n ih =>
      intro b lim hsz hxlim hvba hb hord
      rcases hasType_expr_inv hb with
        ⟨i, bd, rfl, hi, hbs⟩ |
        ⟨l, rfl, hl⟩ |
        ⟨c, ls, rfl, hc, hls⟩ |
        ⟨f, u, rfl, hf, hu⟩ |
        ⟨y, A, s, rfl, hy, hA, hs⟩ |
        ⟨y, A, s, rfl, hy, hA, hs⟩
      · by_cases hix : i = x
        · subst hix; simpa [replaceVar] using derives_substVar hg hx ha hnxa
        · simp only [replaceVar, beq_iff_eq, hix, ↓reduceIte]
          exact derives_substFresh hg hx ha (hbs ▸ Preterm.HasType.var hi) hnxa
            (fun hoc => by cases hoc; exact hix rfl)
      · have hnl : ¬ Preterm.Occurs x (mkUniv l) := fun hoc => by
          cases hoc with
          | function hf => cases hf
          | argument hl' => exact atomic_not_occurs_bound hwf (by decide) hl hx hl'
        rw [replaceVar_not_occurs hnl]
        exact derives_substFresh hg hx ha (hasType_mkUniv hl) hnxa hnl
      · have hnc : ¬ Preterm.Occurs x (mkConst c ls) := fun hoc => by
          cases hoc with
          | function hf => cases hf with
            | function h0 => cases h0
            | argument hc' => exact atomic_not_occurs_bound hwf (by decide) hc hx hc'
          | argument hls' => exact atomic_not_occurs_bound hwf (by decide) hls hx hls'
        rw [replaceVar_not_occurs hnc]
        exact derives_substFresh hg hx ha (hasType_mkConst hc hls) hnxa hnc
      · change LDerives ctx hyps (mkSubst (.var x) a (mkApp f u) (mkApp (replaceVar x a f) (replaceVar x a u)))
        have hf' := replaceVar_hasType_of_canonOrdered hwf hx hxlim ha hf hord.1.2
        have hu' := replaceVar_hasType_of_canonOrdered hwf hx hxlim ha hu hord.2
        exact derives_substApp hg hx ha hf hu hf' hu' hnxa
          (not_occurs_replaceVar_self hnxa) (not_occurs_replaceVar_self hnxa)
          (ih f lim (by simp [mkApp, Preterm.applyArgs] at hsz; omega) hxlim hvba hf hord.1.2)
          (ih u lim (by simp [mkApp, Preterm.applyArgs] at hsz; omega) hxlim hvba hu hord.2)
      · simp only [mkLam, Preterm.applyArgs, CanonOrdered, true_or, ↓reduceIte] at hord
        have hne : x ≠ y := by omega
        have hne' : y ≠ x := hne.symm
        change LDerives ctx hyps
          (mkSubst (.var x) a (mkLam (.var y) A s)
            (mkLam (if y == x then a else .var y) (replaceVar x a A) (replaceVar x a s)))
        simp only [beq_iff_eq, hne', ↓reduceIte]
        have hnya : ¬ Preterm.Occurs y a := not_occurs_of_varsBelow hord.1 hvba
        have hnyc : ¬ Preterm.Occurs y (replaceVar x a A) := fun hoc => by
          rcases occurs_replaceVar_iff.mp hoc with ⟨_, ha'⟩ | ⟨_, hA'⟩
          · exact hnya ha'
          · exact hord.2.1 hA'
        have hA' := replaceVar_hasType_of_canonOrdered hwf hx (by omega) ha hA hord.2.2.1
        have hs' := replaceVar_hasType_of_canonOrdered hwf hx (by omega) ha hs hord.2.2.2
        exact derives_substLam hg hx hy hne ha hA hA' hs hs'
          hnxa (not_occurs_replaceVar_self hnxa) (not_occurs_replaceVar_self hnxa)
          hnya hord.2.1 hnyc
          (ih A (y + 1) (by simp [mkLam, Preterm.applyArgs] at hsz; omega) (by omega)
            (varsBelow_mono (by omega) hvba) hA hord.2.2.1)
          (ih s (y + 1) (by simp [mkLam, Preterm.applyArgs] at hsz; omega) (by omega)
            (varsBelow_mono (by omega) hvba) hs hord.2.2.2)
      · simp only [mkPi, Preterm.applyArgs, CanonOrdered, or_true, ↓reduceIte] at hord
        have hne : x ≠ y := by omega
        have hne' : y ≠ x := hne.symm
        change LDerives ctx hyps
          (mkSubst (.var x) a (mkPi (.var y) A s)
            (mkPi (if y == x then a else .var y) (replaceVar x a A) (replaceVar x a s)))
        simp only [beq_iff_eq, hne', ↓reduceIte]
        have hnya : ¬ Preterm.Occurs y a := not_occurs_of_varsBelow hord.1 hvba
        have hnyc : ¬ Preterm.Occurs y (replaceVar x a A) := fun hoc => by
          rcases occurs_replaceVar_iff.mp hoc with ⟨_, ha'⟩ | ⟨_, hA'⟩
          · exact hnya ha'
          · exact hord.2.1 hA'
        have hA' := replaceVar_hasType_of_canonOrdered hwf hx (by omega) ha hA hord.2.2.1
        have hs' := replaceVar_hasType_of_canonOrdered hwf hx (by omega) ha hs hord.2.2.2
        exact derives_substPi hg hx hy hne ha hA hA' hs hs'
          hnxa (not_occurs_replaceVar_self hnxa) (not_occurs_replaceVar_self hnxa)
          hnya hord.2.1 hnyc
          (ih A (y + 1) (by simp [mkPi, Preterm.applyArgs] at hsz; omega) (by omega)
            (varsBelow_mono (by omega) hvba) hA hord.2.2.1)
          (ih s (y + 1) (by simp [mkPi, Preterm.applyArgs] at hsz; omega) (by omega)
            (varsBelow_mono (by omega) hvba) hs hord.2.2.2)

/-- **Two-sided canonicalization in `core.mm0 + alpha.mm0` (no `alphaSymm` axiom needed!)**:
for every well-typed `expr` `e` with `VarsBelow d e` and `ctx.length ≤ d`, both
`alpha e (canonAt d [] e)` and `alpha (canonAt d [] e) e` are derivable in `extCtx ctx k`
whenever `d + binderDepthOf e ≤ ctx.length + k`. -/
theorem alpha_canon_both {ctx : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {d k : Nat} {e : Preterm}
    (hd : ctx.length ≤ d) (hroom : d + binderDepthOf e ≤ ctx.length + k)
    (ht : LHasType ctx e exprSortIdx) :
    LDerives (extCtx ctx k) hyps (mkAlpha e (canonAt d [] e)) ∧
    LDerives (extCtx ctx k) hyps (mkAlpha (canonAt d [] e) e) := by
  have hwfK := extCtx_wellFormed hwf k
  have hgK := extCtx_groundRegular hg k
  suffices ∀ n (e : Preterm) (d : Nat), sizeOf e ≤ n → ctx.length ≤ d →
      d + binderDepthOf e ≤ ctx.length + k → LHasType ctx e exprSortIdx →
      LDerives (extCtx ctx k) hyps (mkAlpha e (canonAt d [] e)) ∧
      LDerives (extCtx ctx k) hyps (mkAlpha (canonAt d [] e) e) from
    this (sizeOf e) e d (Nat.le_refl _) hd hroom ht
  intro n
  induction n with
  | zero => intro e _ hsz; cases e <;> simp at hsz
  | succ n ih =>
      intro e d hsz hd hroom ht
      have hvb : Preterm.VarsBelow d e := varsBelow_mono hd ht.varsBelow
      rcases hasType_expr_inv ht with
        ⟨i, b, rfl, hi, hbs⟩ |
        ⟨l, rfl, hl⟩ |
        ⟨c, ls, rfl, hc, hls⟩ |
        ⟨f, a, rfl, hf, ha⟩ |
        ⟨x, A, b, rfl, hx, hA, hb⟩ |
        ⟨x, A, b, rfl, hx, hA, hb⟩
      · have htk : LHasType (extCtx ctx k) (.var i) exprSortIdx := (hbs ▸ Preterm.HasType.var hi).weakenContext _
        exact ⟨derives_alphaRefl htk, derives_alphaRefl htk⟩
      · rw [canonAt_mkUniv, canonAt_of_atomic hwf (fun _ h => by simp at h) (by decide) hl]
        have htk := (hasType_mkUniv hl).weakenContext (List.replicate k (Binder.bound exprSortIdx))
        exact ⟨derives_alphaRefl htk, derives_alphaRefl htk⟩
      · rw [canonAt_mkConst, canonAt_of_atomic hwf (fun _ h => by simp at h) (by decide) hc,
          canonAt_of_atomic hwf (fun _ h => by simp at h) (by decide) hls]
        have htk := (hasType_mkConst hc hls).weakenContext (List.replicate k (Binder.bound exprSortIdx))
        exact ⟨derives_alphaRefl htk, derives_alphaRefl htk⟩
      · rw [canonAt_mkApp]
        rw [binderDepthOf_mkApp] at hroom
        obtain ⟨df1, df2⟩ := ih f d (by simp [mkApp, Preterm.applyArgs] at hsz; omega) hd (by omega) hf
        obtain ⟨da1, da2⟩ := ih a d (by simp [mkApp, Preterm.applyArgs] at hsz; omega) hd (by omega) ha
        have hfK := hf.weakenContext (List.replicate k (Binder.bound exprSortIdx))
        have haK := ha.weakenContext (List.replicate k (Binder.bound exprSortIdx))
        have hfC := canonAt_hasType_expr (d := d) (k := k) (env := []) hwf hd (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hf
        have haC := canonAt_hasType_expr (d := d) (k := k) (env := []) hwf hd (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) ha
        exact ⟨derives_alphaApp hfK hfC haK haC df1 da1, derives_alphaApp hfC hfK haC haK df2 da2⟩
      · rw [canonAt_mkLam]
        rw [binderDepthOf_mkLam] at hroom
        have hxlt : x < ctx.length := (List.getElem?_eq_some_iff.mp hx).1
        have hxK : (extCtx ctx k)[x]? = some (.bound exprSortIdx) := by
          rw [extCtx_getElem?_lt hxlt]; exact hx
        have hdK : (extCtx ctx k)[d]? = some (.bound exprSortIdx) := extCtx_getElem?_ge hd (by omega)
        have hne : x ≠ d := by omega
        obtain ⟨dA1, dA2⟩ := ih A (d + 1) (by simp [mkLam, Preterm.applyArgs] at hsz; omega) (by omega) (by omega) hA
        obtain ⟨db1, db2⟩ := ih b (d + 1) (by simp [mkLam, Preterm.applyArgs] at hsz; omega) (by omega) (by omega) hb
        have hAK := hA.weakenContext (List.replicate k (Binder.bound exprSortIdx))
        have hbK := hb.weakenContext (List.replicate k (Binder.bound exprSortIdx))
        have hAC := canonAt_hasType_expr (d := d + 1) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hA
        have hbC := canonAt_hasType_expr (d := d + 1) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hb
        have hb'Eq : replaceVar x (.var d) (canonAt (d + 1) [] b) = canonAt (d + 1) [(x, d)] b :=
          replaceVar_canonAt (by omega) (fun _ h => by simp at h)
        have hnotDb : ¬ Preterm.Occurs d (canonAt (d + 1) [] b) :=
          not_occurs_canonAt_nil (Nat.lt_succ_self d) (not_occurs_of_varsBelow (Nat.le_refl d) hvb.2)
        have hbBack : replaceVar d (.var x) (canonAt (d + 1) [(x, d)] b) = canonAt (d + 1) [] b := by
          rw [← hb'Eq]; exact replaceVar_inv_var hnotDb
        have hnotXb' : ¬ Preterm.Occurs x (canonAt (d + 1) [(x, d)] b) := by
          rw [← hb'Eq]
          exact not_occurs_replaceVar_self (fun hoc => by cases hoc; exact hne rfl)
        have hordB : CanonOrdered (d + 1) (canonAt (d + 1) [] b) :=
          canonAt_canonOrdered_expr hwf (fun _ h => by simp at h) (fun _ h => by simp at h)
            (varsBelow_mono (Nat.le_succ d) hvb.2) hb
        have hordB' : CanonOrdered (d + 1) (canonAt (d + 1) [(x, d)] b) :=
          canonAt_canonOrdered_expr hwf
            (fun p hp => by simp at hp; subst hp; exact hx)
            (fun p hp => by simp at hp; subst hp; exact Nat.lt_succ_self d)
            (varsBelow_mono (Nat.le_succ d) hvb.2) hb
        have hb'T : LHasType (extCtx ctx k) (canonAt (d + 1) [(x, d)] b) exprSortIdx :=
          canonAt_hasType_expr hwf (by omega)
            (fun p hp => by simp at hp; subst hp; exact hx)
            (fun p hp => by simp at hp; subst hp; exact hdK) (by omega) hb
        have dSub1 : LDerives (extCtx ctx k) hyps
            (mkSubst (.var x) (.var d) (canonAt (d + 1) [] b) (canonAt (d + 1) [(x, d)] b)) := by
          rw [← hb'Eq]
          exact derives_subst_canon hwfK hgK hxK (by omega) (Preterm.HasType.var hdK)
            (by simp [Preterm.VarsBelow]) (fun hoc => by cases hoc; exact hne rfl) hbC hordB
        have dSub2 : LDerives (extCtx ctx k) hyps
            (mkSubst (.var d) (.var x) (canonAt (d + 1) [(x, d)] b) (canonAt (d + 1) [] b)) := by
          rw [← hbBack]
          exact derives_subst_canon hwfK hgK hdK (Nat.lt_succ_self d) (Preterm.HasType.var hxK)
            (by simp [Preterm.VarsBelow]; omega) (fun hoc => by cases hoc; exact hne.symm rfl) hb'T hordB'
        have hCong1 := derives_alphaLamCong hgK hxK hAK hAC hbK hbC dA1 db1
        have hCong2 := derives_alphaLamCong hgK hxK hAC hAK hbC hbK dA2 db2
        have hRen1 := derives_alphaLamRename hgK hxK hdK hne hAC hbC hb'T hnotDb hnotXb' dSub1
        have hRen2 := derives_alphaLamRename hgK hdK hxK hne.symm hAC hb'T hbC hnotXb' hnotDb dSub2
        exact ⟨derives_alphaTrans (hasType_mkLam hxK hAK hbK) (hasType_mkLam hxK hAC hbC)
            (hasType_mkLam hdK hAC hb'T) hCong1 hRen1,
          derives_alphaTrans (hasType_mkLam hdK hAC hb'T) (hasType_mkLam hxK hAC hbC)
            (hasType_mkLam hxK hAK hbK) hRen2 hCong2⟩
      · rw [canonAt_mkPi]
        rw [binderDepthOf_mkPi] at hroom
        have hxlt : x < ctx.length := (List.getElem?_eq_some_iff.mp hx).1
        have hxK : (extCtx ctx k)[x]? = some (.bound exprSortIdx) := by
          rw [extCtx_getElem?_lt hxlt]; exact hx
        have hdK : (extCtx ctx k)[d]? = some (.bound exprSortIdx) := extCtx_getElem?_ge hd (by omega)
        have hne : x ≠ d := by omega
        obtain ⟨dA1, dA2⟩ := ih A (d + 1) (by simp [mkPi, Preterm.applyArgs] at hsz; omega) (by omega) (by omega) hA
        obtain ⟨db1, db2⟩ := ih b (d + 1) (by simp [mkPi, Preterm.applyArgs] at hsz; omega) (by omega) (by omega) hb
        have hAK := hA.weakenContext (List.replicate k (Binder.bound exprSortIdx))
        have hbK := hb.weakenContext (List.replicate k (Binder.bound exprSortIdx))
        have hAC := canonAt_hasType_expr (d := d + 1) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hA
        have hbC := canonAt_hasType_expr (d := d + 1) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hb
        have hb'Eq : replaceVar x (.var d) (canonAt (d + 1) [] b) = canonAt (d + 1) [(x, d)] b :=
          replaceVar_canonAt (by omega) (fun _ h => by simp at h)
        have hnotDb : ¬ Preterm.Occurs d (canonAt (d + 1) [] b) :=
          not_occurs_canonAt_nil (Nat.lt_succ_self d) (not_occurs_of_varsBelow (Nat.le_refl d) hvb.2)
        have hbBack : replaceVar d (.var x) (canonAt (d + 1) [(x, d)] b) = canonAt (d + 1) [] b := by
          rw [← hb'Eq]; exact replaceVar_inv_var hnotDb
        have hnotXb' : ¬ Preterm.Occurs x (canonAt (d + 1) [(x, d)] b) := by
          rw [← hb'Eq]
          exact not_occurs_replaceVar_self (fun hoc => by cases hoc; exact hne rfl)
        have hordB : CanonOrdered (d + 1) (canonAt (d + 1) [] b) :=
          canonAt_canonOrdered_expr hwf (fun _ h => by simp at h) (fun _ h => by simp at h)
            (varsBelow_mono (Nat.le_succ d) hvb.2) hb
        have hordB' : CanonOrdered (d + 1) (canonAt (d + 1) [(x, d)] b) :=
          canonAt_canonOrdered_expr hwf
            (fun p hp => by simp at hp; subst hp; exact hx)
            (fun p hp => by simp at hp; subst hp; exact Nat.lt_succ_self d)
            (varsBelow_mono (Nat.le_succ d) hvb.2) hb
        have hb'T : LHasType (extCtx ctx k) (canonAt (d + 1) [(x, d)] b) exprSortIdx :=
          canonAt_hasType_expr hwf (by omega)
            (fun p hp => by simp at hp; subst hp; exact hx)
            (fun p hp => by simp at hp; subst hp; exact hdK) (by omega) hb
        have dSub1 : LDerives (extCtx ctx k) hyps
            (mkSubst (.var x) (.var d) (canonAt (d + 1) [] b) (canonAt (d + 1) [(x, d)] b)) := by
          rw [← hb'Eq]
          exact derives_subst_canon hwfK hgK hxK (by omega) (Preterm.HasType.var hdK)
            (by simp [Preterm.VarsBelow]) (fun hoc => by cases hoc; exact hne rfl) hbC hordB
        have dSub2 : LDerives (extCtx ctx k) hyps
            (mkSubst (.var d) (.var x) (canonAt (d + 1) [(x, d)] b) (canonAt (d + 1) [] b)) := by
          rw [← hbBack]
          exact derives_subst_canon hwfK hgK hdK (Nat.lt_succ_self d) (Preterm.HasType.var hxK)
            (by simp [Preterm.VarsBelow]; omega) (fun hoc => by cases hoc; exact hne.symm rfl) hb'T hordB'
        have hCong1 := derives_alphaPiCong hgK hxK hAK hAC hbK hbC dA1 db1
        have hCong2 := derives_alphaPiCong hgK hxK hAC hAK hbC hbK dA2 db2
        have hRen1 := derives_alphaPiRename hgK hxK hdK hne hAC hbC hb'T hnotDb hnotXb' dSub1
        have hRen2 := derives_alphaPiRename hgK hdK hxK hne.symm hAC hb'T hbC hnotXb' hnotDb dSub2
        exact ⟨derives_alphaTrans (hasType_mkPi hxK hAK hbK) (hasType_mkPi hxK hAC hbC)
            (hasType_mkPi hdK hAC hb'T) hCong1 hRen1,
          derives_alphaTrans (hasType_mkPi hdK hAC hb'T) (hasType_mkPi hxK hAC hbC)
            (hasType_mkPi hxK hAK hbK) hRen2 hCong2⟩

/-- **Completeness of `alpha.mm0` for syntactic `AlphaEq` on all well-typed `expr`s**
(even arbitrarily shadowed ones, using only `core.mm0 + alpha.mm0` with fresh dummies): -/
theorem alpha_of_alphaEq {ctx : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {e₁ e₂ : Preterm}
    (ht₁ : LHasType ctx e₁ exprSortIdx) (ht₂ : LHasType ctx e₂ exprSortIdx)
    (hα : LAlphaEq ctx e₁ e₂) :
    ∃ k, LDerives (extCtx ctx k) hyps (mkAlpha e₁ e₂) := by
  let k := max (binderDepthOf e₁) (binderDepthOf e₂)
  refine ⟨k, ?_⟩
  have hns₁ : NoSubst e₁ := noSubst_of_hasType_expr_or_scope (by decide) ht₁
  have hcanEq : canonAt ctx.length [] e₁ = canonAt ctx.length [] e₂ :=
    canonAt_eq_of_alphaEq hns₁ hα
  have h1 := (alpha_canon_both (hyps := hyps) hwf hg (d := ctx.length) (k := k)
    (Nat.le_refl _) (by omega) ht₁).1
  have h2 := (alpha_canon_both (hyps := hyps) hwf hg (d := ctx.length) (k := k)
    (Nat.le_refl _) (by omega) ht₂).2
  rw [← hcanEq] at h2
  have hC := canonAt_hasType_expr (env := []) hwf (d := ctx.length) (k := k) (Nat.le_refl _)
    (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) ht₁
  exact derives_alphaTrans (ht₁.weakenContext _) hC (ht₂.weakenContext _) h1 h2

/-! ## Section 3: Eliminating `DerivesAlpha.alphaConv` on `leanAlphaTheory` -/

/-! ### Section 3a: `CanonEq` algebra, `eq_align`, `SubstRel`, `InstReady`, `InstExprAlpha`, and core axiom wrappers -/

def succTermIdx : Nat := 10
def imaxTermIdx : Nat := 12
def equivTermIdx : Nat := 32
def sameLevelsTermIdx : Nat := 34

def mkSucc (l : Preterm) : Preterm := Preterm.applyArgs (.term succTermIdx) [l]
def mkImax (u v : Preterm) : Preterm := Preterm.applyArgs (.term imaxTermIdx) [u, v]
def mkEquiv (n a b : Preterm) : Preterm := Preterm.applyArgs (.term equivTermIdx) [n, a, b]
def mkSameLevels (n k ls ms : Preterm) : Preterm :=
  Preterm.applyArgs (.term sameLevelsTermIdx) [n, k, ls, ms]

/-- Rebase all canonical binder indices `≥ d₁` to `d₂`, keeping free indices `< d₁` fixed. -/
def rebaseCanon (d₁ d₂ : Nat) : Preterm → Preterm
  | .var i => .var (if d₁ ≤ i then i - d₁ + d₂ else i)
  | .term tid => .term tid
  | .app f a => .app (rebaseCanon d₁ d₂ f) (rebaseCanon d₁ d₂ a)

theorem canonAt_varsBelow {d : Nat} {env : List (Nat × Nat)} {e : Preterm}
    (hvb : Preterm.VarsBelow d e) (henv : ∀ p ∈ env, p.2 < d) :
    Preterm.VarsBelow (d + binderDepthOf e) (canonAt d env e) := by
  induction d, env, e using canonAt.induct with
  | case1 d env i =>
      simp only [canonAt_var, binderDepthOf, Nat.add_zero, Preterm.VarsBelow]
      exact substEnv_lt hvb henv
  | case2 _ _ _ => simp [canonAt_term, Preterm.VarsBelow]
  | case3 d env tid x A a hlp ihA iha =>
      simp only [canonAt, hlp, ↓reduceIte, Preterm.applyArgs, binderDepthOf, Preterm.VarsBelow]
      have hA := ihA (varsBelow_mono (Nat.le_succ d) hvb.1.2)
        (fun p hp => Nat.lt_succ_of_lt (henv p hp))
      have ha := iha (varsBelow_mono (Nat.le_succ d) hvb.2) (by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact Nat.lt_succ_self d
        · exact Nat.lt_succ_of_lt (henv p hp'))
      exact ⟨⟨⟨trivial, by omega⟩, varsBelow_mono (by omega) hA⟩, varsBelow_mono (by omega) ha⟩
  | case4 d env tid x A a hlp ihA iha =>
      simp only [canonAt, hlp, ↓reduceIte, binderDepthOf, Preterm.VarsBelow]
      have hA := ihA hvb.1.2 henv
      have ha := iha hvb.2 henv
      exact ⟨⟨⟨trivial, substEnv_lt hvb.1.1.2 henv |> fun h => by omega⟩,
        varsBelow_mono (by omega) hA⟩, varsBelow_mono (by omega) ha⟩
  | case5 d env f a hnot ihf iha =>
      have hrewC : canonAt d env (.app f a) = .app (canonAt d env f) (canonAt d env a) := by
        cases f with
        | var _ | term _ => rfl
        | app f1 a1 =>
            cases f1 with
            | var _ | term _ => rfl
            | app f2 a2 =>
                cases f2 with
                | var _ | app _ _ => rfl
                | term tid =>
                    cases a2 with
                    | term _ | app _ _ => rfl
                    | var x => exact absurd rfl (hnot tid x a1)
      have hrewD : binderDepthOf (.app f a) = max (binderDepthOf f) (binderDepthOf a) := by
        cases f with
        | var _ | term _ => rfl
        | app f1 a1 =>
            cases f1 with
            | var _ | term _ => rfl
            | app f2 a2 =>
                cases f2 with
                | var _ | app _ _ => rfl
                | term tid =>
                    cases a2 with
                    | term _ | app _ _ => rfl
                    | var x => exact absurd rfl (hnot tid x a1)
      rw [hrewC, hrewD]
      exact ⟨varsBelow_mono (by omega) (ihf hvb.1 henv), varsBelow_mono (by omega) (iha hvb.2 henv)⟩

/-- **Canonical equivalence (`CanonEq`)**: `e₁` and `e₂` canonicalize identically at every
base `d` above their free variables. Context-independent equivalence relation! -/
def CanonEq (e₁ e₂ : Preterm) : Prop :=
  ∀ d, Preterm.VarsBelow d e₁ → Preterm.VarsBelow d e₂ → canonAt d [] e₁ = canonAt d [] e₂

theorem canonEq_refl (e : Preterm) : CanonEq e e := fun _ _ _ => rfl

theorem canonEq_symm {e₁ e₂ : Preterm} (h : CanonEq e₁ e₂) : CanonEq e₂ e₁ :=
  fun d h2 h1 => (h d h1 h2).symm

theorem canonEq_of_at_one {d₀ : Nat} {e₁ e₂ : Preterm}
    (h1 : Preterm.VarsBelow d₀ e₁) (h2 : Preterm.VarsBelow d₀ e₂)
    (heq : canonAt d₀ [] e₁ = canonAt d₀ [] e₂) : CanonEq e₁ e₂ := by
  intro d _ _
  have hreb : ∀ (e : Preterm) (d : Nat), Preterm.VarsBelow d₀ e →
      rebaseCanon d₀ d (canonAt d₀ [] e) = canonAt d [] e := by
    intro e d hvb
    suffices ∀ (k : Nat) (env₁ env₂ : List (Nat × Nat)) (e : Preterm),
        Preterm.VarsBelow d₀ e →
        (∀ i < d₀, (if d₀ ≤ substEnv env₁ i then substEnv env₁ i - d₀ + d else substEnv env₁ i) = substEnv env₂ i) →
        rebaseCanon d₀ d (canonAt (d₀ + k) env₁ e) = canonAt (d + k) env₂ e by
      simpa using this 0 [] [] e hvb (fun i hi => by simp [substEnv, show ¬ d₀ ≤ i by omega])
    intro k env₁ env₂ e
    induction d₀_k : d₀ + k, env₁, e using canonAt.induct generalizing k env₂ with
    | case1 _ env₁ i =>
        intro hvb hm
        simp only [canonAt_var, rebaseCanon, Preterm.var.injEq]
        exact hm i hvb
    | case2 _ _ _ => intro _ _; rfl
    | case3 cur env₁ tid x A a hlp ihA iha =>
        intro hvb hm
        subst d₀_k
        simp only [canonAt, hlp, ↓reduceIte, Preterm.applyArgs, rebaseCanon]
        have hcur : (if d₀ ≤ d₀ + k then d₀ + k - d₀ + d else d₀ + k) = d + k := by
          simp; omega
        rw [hcur]
        have hA := ihA (k := k + 1) (env₂ := env₂) (by omega) hvb.1.2 hm
        have ha := iha (k := k + 1) (env₂ := (x, d + k) :: env₂) (by omega) hvb.2 (by
          intro i hi
          by_cases hix : i = x
          · subst hix; simp [substEnv]; omega
          · simp only [substEnv, beq_iff_eq, hix, ↓reduceIte]; exact hm i hi)
        rw [← Nat.add_assoc] at hA ha
        rw [hA, ha]
    | case4 cur env₁ tid x A a hlp ihA iha =>
        intro hvb hm
        subst d₀_k
        simp only [canonAt, hlp, ↓reduceIte, rebaseCanon]
        rw [hm x hvb.1.1.2, ihA k env₂ rfl hvb.1.2 hm, iha k env₂ rfl hvb.2 hm]
    | case5 cur env₁ f a hnot ihf iha =>
        intro hvb hm
        subst d₀_k
        have hrew : ∀ d' env', canonAt d' env' (.app f a) = .app (canonAt d' env' f) (canonAt d' env' a) := by
          intro d' env'
          cases f with
          | var _ | term _ => rfl
          | app f1 a1 =>
              cases f1 with
              | var _ | term _ => rfl
              | app f2 a2 =>
                  cases f2 with
                  | var _ | app _ _ => rfl
                  | term tid =>
                      cases a2 with
                      | term _ | app _ _ => rfl
                      | var x => exact absurd rfl (hnot tid x a1)
        rw [hrew (d₀ + k) env₁, hrew (d + k) env₂, rebaseCanon, ihf k env₂ rfl hvb.1 hm, iha k env₂ rfl hvb.2 hm]
  rw [← hreb e₁ d h1, ← hreb e₂ d h2, heq]

theorem canonEq_trans {e₁ e₂ e₃ : Preterm} (h12 : CanonEq e₁ e₂) (h23 : CanonEq e₂ e₃) :
    CanonEq e₁ e₃ := by
  let d₀ := max (maxVarOf e₁ + 1) (max (maxVarOf e₂ + 1) (maxVarOf e₃ + 1))
  have hb1 : Preterm.VarsBelow d₀ e₁ := varsBelow_mono (by omega) (varsBelow_of_maxVarOf e₁)
  have hb2 : Preterm.VarsBelow d₀ e₂ := varsBelow_mono (by omega) (varsBelow_of_maxVarOf e₂)
  have hb3 : Preterm.VarsBelow d₀ e₃ := varsBelow_mono (by omega) (varsBelow_of_maxVarOf e₃)
  exact canonEq_of_at_one hb1 hb3 ((h12 d₀ hb1 hb2).trans (h23 d₀ hb2 hb3))

theorem canonEq_of_alphaEq {ctx : Context} {e₁ e₂ : Preterm}
    (hns : NoSubst e₁) (hα : LAlphaEq ctx e₁ e₂) : CanonEq e₁ e₂ :=
  fun _ _ _ => canonAt_eq_of_alphaEq hns hα

/-- Canonicalizing a well-typed `expr` yields a `CanonEq` expression. -/
theorem canonEq_canonAt_self_expr {ctx : Context}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    {d₀ : Nat} {e : Preterm} (hvb : Preterm.VarsBelow d₀ e) (ht : LHasType ctx e exprSortIdx) :
    CanonEq (canonAt d₀ [] e) e := by
  let d := d₀ + binderDepthOf e
  have hvbC : Preterm.VarsBelow d (canonAt d₀ [] e) :=
    canonAt_varsBelow hvb (fun _ h => by simp at h)
  have hvbE : Preterm.VarsBelow d e := varsBelow_mono (by omega) hvb
  refine canonEq_of_at_one hvbC hvbE ?_
  suffices ∀ n (e : Preterm) (k : Nat) (envC envE envR : List (Nat × Nat)),
      sizeOf e ≤ n → LHasType ctx e exprSortIdx → Preterm.VarsBelow d₀ e →
      (∀ p ∈ envE, ctx[p.1]? = some (.bound exprSortIdx) ∧ p.2 < d₀ + k) →
      (∀ p ∈ envC, p.1 ≥ d₀) →
      (∀ p ∈ envR, ctx[p.1]? = some (.bound exprSortIdx)) →
      (∀ i < d₀, substEnv envC (substEnv envE i) = substEnv envR i) →
      canonAt (d + k) envC (canonAt (d₀ + k) envE e) = canonAt (d + k) envR e from
    this (sizeOf e) e 0 [] [] [] (Nat.le_refl _) ht hvb
      (fun _ h => by simp at h) (fun _ h => by simp at h) (fun _ h => by simp at h) (fun _ _ => rfl)
  intro n
  induction n with
  | zero => intro e _ _ _ _ hsz; cases e <;> simp at hsz
  | succ n ih =>
      intro e k envC envE envR hsz ht hvbE' henvE henvC henvR hm
      rcases hasType_expr_inv ht with
        ⟨i, _, rfl, _, _⟩ |
        ⟨l, rfl, hl⟩ |
        ⟨c, ls, rfl, hc, hls⟩ |
        ⟨f, a, rfl, hf, ha⟩ |
        ⟨x, A, b, rfl, hx, hA, hb⟩ |
        ⟨x, A, b, rfl, hx, hA, hb⟩
      · simp only [canonAt_var, Preterm.var.injEq]; exact hm i hvbE'
      · have h1 := canonAt_of_atomic hwf (d := d₀ + k) (fun p hp => ⟨exprSortIdx, (henvE p hp).1⟩) (by decide) hl
        have h2 := canonAt_of_atomic hwf (d := d + k) (fun p hp => ⟨exprSortIdx, henvR p hp⟩) (by decide) hl
        have h3 : canonAt (d + k) envC l = l := by
          have hlV : Preterm.VarsBelow d₀ l := hvbE'.2
          have hfix : ∀ (u : Preterm) (s : Nat), isAtomicSort s = true → LHasType ctx u s →
              Preterm.VarsBelow d₀ u → canonAt (d + k) envC u = u := by
            intro u s hs hu hvu
            suffices ∀ m (u : Preterm) (s : Nat), sizeOf u ≤ m → isAtomicSort s = true →
                LHasType ctx u s → Preterm.VarsBelow d₀ u → canonAt (d + k) envC u = u from
              this (sizeOf u) u s (Nat.le_refl _) hs hu hvu
            intro m
            induction m with
            | zero => intro u _ hsm; cases u <;> simp at hsm
            | succ m ihm =>
                intro u s hsm hs hu hvu
                rcases hasType_head_args hu with ⟨j, _, rfl, _, _, _⟩ | ⟨tid, td, args, rfl, hf', hrs', pref, hsplit, hfa⟩
                · simp only [canonAt_var, Preterm.var.injEq]
                  exact substEnv_eq_self (fun p hp heq => by have := henvC p hp; have : j < d₀ := hvu; omega)
                · simp only [List.append_nil] at hsplit; subst hsplit; subst hrs'
                  have hneLam : tid ≠ lamTermIdx := by
                    intro h; subst h; rw [td_lam] at hf'; cases hf'; simp [isAtomicSort, exprSortIdx] at hs
                  have hnePi : tid ≠ piTermIdx := by
                    intro h; subst h; rw [td_pi] at hf'; cases hf'; simp [isAtomicSort, exprSortIdx] at hs
                  have hall := leanAlpha_atomic_term_args (tid, td) (list_lookup_mem hf') hs
                  have hvbArgs : ∀ a ∈ args, Preterm.VarsBelow d₀ a := (varsBelow_applyArgs_args hvu)
                  have hargEq : ∀ a ∈ args, canonAt (d + k) envC a = a := by
                    intro a haMem
                    obtain ⟨p, hp, hget⟩ := List.getElem_of_mem haMem
                    have hpTd : p < td.arguments.length := by have := List.Forall₂.length_eq hfa; omega
                    have hbOk := List.all_eq_true.mp hall td.arguments[p] (List.getElem_mem hpTd)
                    cases hbp : td.arguments[p] with
                    | bound _ => rw [hbp] at hbOk; simp at hbOk
                    | regular sa deps =>
                        rw [hbp] at hbOk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbOk
                        have hfits : Preterm.FitsBinder leanAlphaTheory.termSignature ctx args[p] (.regular sa deps) := by
                          have := forall₂_getElem hfa hp hpTd; rwa [hbp] at this
                        have hta : LHasType ctx a sa := by have h := fitsBinder_regular_hasType hfits; rwa [hget] at h
                        exact ihm a sa (by have := sizeOf_mem_applyArgs (f := .term tid) haMem; omega) hbOk.1 hta
                          (hvbArgs a haMem)
                  have hmap : args.map (canonAt (d + k) envC) = args := by
                    clear hfa hsm hu hvu hvbArgs
                    induction args with
                    | nil => rfl
                    | cons a rs ihr =>
                        simp only [List.map_cons, hargEq a List.mem_cons_self,
                          ihr (fun x hx => hargEq x (List.mem_cons_of_mem _ hx))]
                  rw [canonAt_applyArgs_of_ne hneLam hnePi, hmap]
          exact hfix l levelSortIdx (by decide) hl hlV
        rw [canonAt_mkUniv, h1, canonAt_mkUniv, h3, canonAt_mkUniv, h2]
      · have hfix : ∀ (u : Preterm) (s : Nat), isAtomicSort s = true → LHasType ctx u s →
            Preterm.VarsBelow d₀ u → canonAt (d + k) envC u = u := by
          intro u s hs hu hvu
          suffices ∀ m (u : Preterm) (s : Nat), sizeOf u ≤ m → isAtomicSort s = true →
              LHasType ctx u s → Preterm.VarsBelow d₀ u → canonAt (d + k) envC u = u from
            this (sizeOf u) u s (Nat.le_refl _) hs hu hvu
          intro m
          induction m with
          | zero => intro u _ hsm; cases u <;> simp at hsm
          | succ m ihm =>
              intro u s hsm hs hu hvu
              rcases hasType_head_args hu with ⟨j, _, rfl, _, _, _⟩ | ⟨tid, td, args, rfl, hf', hrs', pref, hsplit, hfa⟩
              · simp only [canonAt_var, Preterm.var.injEq]
                exact substEnv_eq_self (fun p hp heq => by have := henvC p hp; have : j < d₀ := hvu; omega)
              · simp only [List.append_nil] at hsplit; subst hsplit; subst hrs'
                have hneLam : tid ≠ lamTermIdx := by
                  intro h; subst h; rw [td_lam] at hf'; cases hf'; simp [isAtomicSort, exprSortIdx] at hs
                have hnePi : tid ≠ piTermIdx := by
                  intro h; subst h; rw [td_pi] at hf'; cases hf'; simp [isAtomicSort, exprSortIdx] at hs
                have hall := leanAlpha_atomic_term_args (tid, td) (list_lookup_mem hf') hs
                have hvbArgs : ∀ a ∈ args, Preterm.VarsBelow d₀ a := (varsBelow_applyArgs_args hvu)
                have hargEq : ∀ a ∈ args, canonAt (d + k) envC a = a := by
                  intro a haMem
                  obtain ⟨p, hp, hget⟩ := List.getElem_of_mem haMem
                  have hpTd : p < td.arguments.length := by have := List.Forall₂.length_eq hfa; omega
                  have hbOk := List.all_eq_true.mp hall td.arguments[p] (List.getElem_mem hpTd)
                  cases hbp : td.arguments[p] with
                  | bound _ => rw [hbp] at hbOk; simp at hbOk
                  | regular sa deps =>
                      rw [hbp] at hbOk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbOk
                      have hfits : Preterm.FitsBinder leanAlphaTheory.termSignature ctx args[p] (.regular sa deps) := by
                        have := forall₂_getElem hfa hp hpTd; rwa [hbp] at this
                      have hta : LHasType ctx a sa := by have h := fitsBinder_regular_hasType hfits; rwa [hget] at h
                      exact ihm a sa (by have := sizeOf_mem_applyArgs (f := .term tid) haMem; omega) hbOk.1 hta
                        (hvbArgs a haMem)
                have hmap : args.map (canonAt (d + k) envC) = args := by
                  clear hfa hsm hu hvu hvbArgs
                  induction args with
                  | nil => rfl
                  | cons a rs ihr =>
                      simp only [List.map_cons, hargEq a List.mem_cons_self,
                        ihr (fun x hx => hargEq x (List.mem_cons_of_mem _ hx))]
                rw [canonAt_applyArgs_of_ne hneLam hnePi, hmap]
        rw [canonAt_mkConst,
          canonAt_of_atomic hwf (d := d₀ + k) (fun p hp => ⟨exprSortIdx, (henvE p hp).1⟩) (by decide) hc,
          canonAt_of_atomic hwf (d := d₀ + k) (fun p hp => ⟨exprSortIdx, (henvE p hp).1⟩) (by decide) hls,
          canonAt_mkConst, hfix c nameSortIdx (by decide) hc hvbE'.1.2, hfix ls levelsSortIdx (by decide) hls hvbE'.2,
          canonAt_mkConst,
          canonAt_of_atomic hwf (d := d + k) (fun p hp => ⟨exprSortIdx, henvR p hp⟩) (by decide) hc,
          canonAt_of_atomic hwf (d := d + k) (fun p hp => ⟨exprSortIdx, henvR p hp⟩) (by decide) hls]
      · rw [canonAt_mkApp, canonAt_mkApp, canonAt_mkApp,
          ih f k envC envE envR (by simp [mkApp, Preterm.applyArgs] at hsz; omega) hf hvbE'.1.2 henvE henvC henvR hm,
          ih a k envC envE envR (by simp [mkApp, Preterm.applyArgs] at hsz; omega) ha hvbE'.2 henvE henvC henvR hm]
      · rw [canonAt_mkLam, canonAt_mkLam, canonAt_mkLam]
        have hA := ih A (k + 1) envC envE envR (by simp [mkLam, Preterm.applyArgs] at hsz; omega) hA hvbE'.1.2
          (fun p hp => ⟨(henvE p hp).1, Nat.lt_succ_of_lt (henvE p hp).2⟩) henvC henvR hm
        have hb' := ih b (k + 1) ((d₀ + k, d + k) :: envC) ((x, d₀ + k) :: envE) ((x, d + k) :: envR)
          (by simp [mkLam, Preterm.applyArgs] at hsz; omega) hb hvbE'.2
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact ⟨hx, Nat.lt_succ_self _⟩; exact ⟨(henvE p hp').1, Nat.lt_succ_of_lt (henvE p hp').2⟩)
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact Nat.le_add_right _ _; exact henvC p hp')
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact hx; exact henvR p hp')
          (fun i hi => by
            by_cases hix : i = x
            · subst hix; simp [substEnv]
            · simp only [substEnv, beq_iff_eq, hix, ↓reduceIte]
              have hlt : substEnv envE i < d₀ + k :=
                substEnv_lt (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)) (fun p hp => (henvE p hp).2)
              have hne : substEnv envE i ≠ d₀ + k := by omega
              simp only [hne, ↓reduceIte]; exact hm i hi)
        rw [← Nat.add_assoc, ← Nat.add_assoc] at hA hb'
        rw [hA, hb']
      · rw [canonAt_mkPi, canonAt_mkPi, canonAt_mkPi]
        have hA := ih A (k + 1) envC envE envR (by simp [mkPi, Preterm.applyArgs] at hsz; omega) hA hvbE'.1.2
          (fun p hp => ⟨(henvE p hp).1, Nat.lt_succ_of_lt (henvE p hp).2⟩) henvC henvR hm
        have hb' := ih b (k + 1) ((d₀ + k, d + k) :: envC) ((x, d₀ + k) :: envE) ((x, d + k) :: envR)
          (by simp [mkPi, Preterm.applyArgs] at hsz; omega) hb hvbE'.2
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact ⟨hx, Nat.lt_succ_self _⟩; exact ⟨(henvE p hp').1, Nat.lt_succ_of_lt (henvE p hp').2⟩)
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact Nat.le_add_right _ _; exact henvC p hp')
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact hx; exact henvR p hp')
          (fun i hi => by
            by_cases hix : i = x
            · subst hix; simp [substEnv]
            · simp only [substEnv, beq_iff_eq, hix, ↓reduceIte]
              have hlt : substEnv envE i < d₀ + k :=
                substEnv_lt (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)) (fun p hp => (henvE p hp).2)
              have hne : substEnv envE i ≠ d₀ + k := by omega
              simp only [hne, ↓reduceIte]; exact hm i hi)
        rw [← Nat.add_assoc, ← Nat.add_assoc] at hA hb'
        rw [hA, hb']

theorem canonEq_mkApp {f₁ f₂ a₁ a₂ : Preterm} (hf : CanonEq f₁ f₂) (ha : CanonEq a₁ a₂) :
    CanonEq (mkApp f₁ a₁) (mkApp f₂ a₂) := by
  intro d h1 h2
  rw [canonAt_mkApp, canonAt_mkApp, hf d h1.1.2 h2.1.2, ha d h1.2 h2.2]

theorem canonEq_mkLam {x : Nat} {A₁ A₂ b₁ b₂ : Preterm}
    (hA : CanonEq A₁ A₂) (hb : CanonEq b₁ b₂) :
    CanonEq (mkLam (.var x) A₁ b₁) (mkLam (.var x) A₂ b₂) := by
  intro d h1 h2
  have hxd : x < d := h1.1.1.2
  have hr1 : replaceVar x (.var d) (canonAt (d + 1) [] b₁) = canonAt (d + 1) [(x, d)] b₁ := by
    simpa using replaceVar_canonAt (x := x) (y := d) (d := d + 1) (env := []) (e := b₁)
      (by omega) (fun _ h => by simp at h)
  have hr2 : replaceVar x (.var d) (canonAt (d + 1) [] b₂) = canonAt (d + 1) [(x, d)] b₂ := by
    simpa using replaceVar_canonAt (x := x) (y := d) (d := d + 1) (env := []) (e := b₂)
      (by omega) (fun _ h => by simp at h)
  rw [canonAt_mkLam, canonAt_mkLam,
    hA (d + 1) (varsBelow_mono (Nat.le_succ d) h1.1.2) (varsBelow_mono (Nat.le_succ d) h2.1.2),
    ← hr1, ← hr2,
    hb (d + 1) (varsBelow_mono (Nat.le_succ d) h1.2) (varsBelow_mono (Nat.le_succ d) h2.2)]

theorem canonEq_mkPi {x : Nat} {A₁ A₂ b₁ b₂ : Preterm}
    (hA : CanonEq A₁ A₂) (hb : CanonEq b₁ b₂) :
    CanonEq (mkPi (.var x) A₁ b₁) (mkPi (.var x) A₂ b₂) := by
  intro d h1 h2
  have hxd : x < d := h1.1.1.2
  have hr1 : replaceVar x (.var d) (canonAt (d + 1) [] b₁) = canonAt (d + 1) [(x, d)] b₁ := by
    simpa using replaceVar_canonAt (x := x) (y := d) (d := d + 1) (env := []) (e := b₁)
      (by omega) (fun _ h => by simp at h)
  have hr2 : replaceVar x (.var d) (canonAt (d + 1) [] b₂) = canonAt (d + 1) [(x, d)] b₂ := by
    simpa using replaceVar_canonAt (x := x) (y := d) (d := d + 1) (env := []) (e := b₂)
      (by omega) (fun _ h => by simp at h)
  rw [canonAt_mkPi, canonAt_mkPi,
    hA (d + 1) (varsBelow_mono (Nat.le_succ d) h1.1.2) (varsBelow_mono (Nat.le_succ d) h2.1.2),
    ← hr1, ← hr2,
    hb (d + 1) (varsBelow_mono (Nat.le_succ d) h1.2) (varsBelow_mono (Nat.le_succ d) h2.2)]

theorem replaceVar_comp_fresh {x y z : Nat} {e : Preterm} (hny : ¬ Preterm.Occurs y e) :
    replaceVar y (.var z) (replaceVar x (.var y) e) = replaceVar x (.var z) e := by
  induction e with
  | var i =>
      by_cases hix : i = x
      · subst hix; simp [replaceVar]
      · have hiy : i ≠ y := fun h => hny (h ▸ .var)
        simp [replaceVar, hix, hiy]
  | term _ => rfl
  | app f a ihf iha =>
      simp only [replaceVar]
      rw [ihf (fun h => hny (.function h)), iha (fun h => hny (.argument h))]

theorem replaceVar_comm {x y : Nat} {a e : Preterm} (hne : x ≠ y)
    {z : Nat} (hxz : x ≠ z) (hnya : ¬ Preterm.Occurs y a) :
    replaceVar x a (replaceVar y (.var z) e) = replaceVar y (.var z) (replaceVar x a e) := by
  induction e with
  | var i =>
      by_cases hiy : i = y
      · subst hiy
        simp [replaceVar, hne.symm, hxz.symm]
      · by_cases hix : i = x
        · subst hix
          simp only [replaceVar, hiy, beq_iff_eq, ↓reduceIte, beq_self_eq_true]
          exact (replaceVar_not_occurs hnya).symm
        · simp [replaceVar, hiy, hix]
  | term _ => rfl
  | app f u ihf ihu =>
      simp only [replaceVar]
      rw [ihf, ihu]

/-- **Two-sided `alpha` derivation directly from `CanonEq`!** -/
theorem alpha_of_canonEq {ctx : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {e₁ e₂ : Preterm}
    (ht₁ : LHasType ctx e₁ exprSortIdx) (ht₂ : LHasType ctx e₂ exprSortIdx)
    (hc : CanonEq e₁ e₂) :
    ∃ k, LDerives (extCtx ctx k) hyps (mkAlpha e₁ e₂) := by
  let k := max (binderDepthOf e₁) (binderDepthOf e₂)
  refine ⟨k, ?_⟩
  have hcanEq : canonAt ctx.length [] e₁ = canonAt ctx.length [] e₂ :=
    hc ctx.length ht₁.varsBelow ht₂.varsBelow
  have h1 := (alpha_canon_both (hyps := hyps) hwf hg (d := ctx.length) (k := k)
    (Nat.le_refl _) (by omega) ht₁).1
  have h2 := (alpha_canon_both (hyps := hyps) hwf hg (d := ctx.length) (k := k)
    (Nat.le_refl _) (by omega) ht₂).2
  rw [← hcanEq] at h2
  have hC := canonAt_hasType_expr (d := ctx.length) (k := k) (env := []) hwf (Nat.le_refl _)
    (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) ht₁
  exact derives_alphaTrans (ht₁.weakenContext _) hC (ht₂.weakenContext _) h1 h2

/-- Align an `eq` derivation's `a, b, A` to any `CanonEq` well-typed `a₁, b₁, A₁` using `eqAlpha`. -/
theorem eq_align {ctx : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {E n G a b A a₁ b₁ A₁ : Preterm}
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hG : LHasType ctx G scopeSortIdx)
    (ha : LHasType ctx a exprSortIdx) (hb : LHasType ctx b exprSortIdx)
    (hA : LHasType ctx A exprSortIdx)
    (ha1 : LHasType ctx a₁ exprSortIdx) (hb1 : LHasType ctx b₁ exprSortIdx)
    (hA1 : LHasType ctx A₁ exprSortIdx)
    (hca : CanonEq a a₁) (hcb : CanonEq b b₁) (hcA : CanonEq A A₁)
    (deq : LDerives ctx hyps (mkEq E n G a b A)) :
    ∃ k, LDerives (extCtx ctx k) hyps (mkEq E n G a₁ b₁ A₁) := by
  obtain ⟨ka, da⟩ := alpha_of_canonEq (hyps := hyps) hwf hg ha ha1 hca
  obtain ⟨kb, db⟩ := alpha_of_canonEq (hyps := hyps) hwf hg hb hb1 hcb
  obtain ⟨kA, dA⟩ := alpha_of_canonEq (hyps := hyps) hwf hg hA hA1 hcA
  let k := max ka (max kb kA)
  refine ⟨k, derives_eqAlpha (hE.weakenContext _) (hn.weakenContext _) (hG.weakenContext _)
    (ha.weakenContext _) (hb.weakenContext _) (ha1.weakenContext _) (hb1.weakenContext _)
    (hA.weakenContext _) (hA1.weakenContext _)
    (derives_weakenContext leanAlphaTheory_tableWF deq _)
    (extCtx_derives_mono (by omega) da)
    (extCtx_derives_mono (by omega) db)
    (extCtx_derives_mono (by omega) dA)⟩

/-! ### Semantic invariants for `subst`, `instExpr`, `has`, `equation`, `lookup`, `eq` -/

/-- Semantic capture-avoiding substitution invariant for `subst x a b r`:
for every `d` above `x, a, b, r` and every `dB ≥ d + binderDepthOf a`,
replacing `x` by `canonAt d [] a` inside `canonAt dB [] b` is `CanonEq` to `r`. -/
def SubstRel (x : Nat) (a b r : Preterm) : Prop :=
  ∀ d dB, x < d → Preterm.VarsBelow d a → Preterm.VarsBelow d b → Preterm.VarsBelow d r →
    d + binderDepthOf a ≤ dB →
    CanonEq (replaceVar x (canonAt d [] a) (canonAt dB [] b)) r

/-- Predicate characterizing when `core.mm0`'s `instExpr` rules can traverse a closed world
expression `A` without a domain self-binding DV clash (`instLam`/`instPi` require `x ∉ domain`). -/
inductive InstReady (ctx : Context) : Preterm → Prop where
  | var {x : Nat} : ctx[x]? = some (.bound exprSortIdx) → InstReady ctx (.var x)
  | univ {l : Preterm} : LHasType ctx l levelSortIdx → InstReady ctx (mkUniv l)
  | const {c ls : Preterm} : LHasType ctx c nameSortIdx → LHasType ctx ls levelsSortIdx →
      InstReady ctx (mkConst c ls)
  | app {f a : Preterm} : InstReady ctx f → InstReady ctx a → InstReady ctx (mkApp f a)
  | lam {x : Nat} {A b : Preterm} : ctx[x]? = some (.bound exprSortIdx) →
      ¬ Preterm.Occurs x A → InstReady ctx A → InstReady ctx b →
      InstReady ctx (mkLam (.var x) A b)
  | pi {x : Nat} {A b : Preterm} : ctx[x]? = some (.bound exprSortIdx) →
      ¬ Preterm.Occurs x A → InstReady ctx A → InstReady ctx b →
      InstReady ctx (mkPi (.var x) A b)

theorem InstReady.hasType {ctx : Context} {e : Preterm} (h : InstReady ctx e) :
    LHasType ctx e exprSortIdx := by
  induction h with
  | var hx => exact .var hx
  | univ hl => exact hasType_mkUniv hl
  | const hc hls => exact hasType_mkConst hc hls
  | app _ _ ihf iha => exact hasType_mkApp ihf iha
  | lam hx _ _ _ ihA ihb => exact hasType_mkLam hx ihA ihb
  | pi hx _ _ _ ihA ihb => exact hasType_mkPi hx ihA ihb

theorem InstReady.weakenContext {ctx : Context} (extra : Context) {e : Preterm}
    (h : InstReady ctx e) : InstReady (ctx ++ extra) e := by
  induction h with
  | var hx =>
      have hlt := (List.getElem?_eq_some_iff.mp hx).1
      exact .var (by rw [List.getElem?_append_left hlt]; exact hx)
  | univ hl => exact .univ (hl.weakenContext extra)
  | const hc hls => exact .const (hc.weakenContext extra) (hls.weakenContext extra)
  | app _ _ ihf iha => exact .app ihf iha
  | lam hx hnx _ _ ihA ihb =>
      have hlt := (List.getElem?_eq_some_iff.mp hx).1
      exact .lam (by rw [List.getElem?_append_left hlt]; exact hx) hnx ihA ihb
  | pi hx hnx _ _ ihA ihb =>
      have hlt := (List.getElem?_eq_some_iff.mp hx).1
      exact .pi (by rw [List.getElem?_append_left hlt]; exact hx) hnx ihA ihb

/-- World hypothesis readiness: `has E c k A` (with `InstReady ctx A`) or `equation E k a b T`
(with `InstReady ctx a, b, T`). Empty `hyps = []` satisfies this vacuously. -/
inductive WorldHypReady (ctx : Context) : Preterm → Prop where
  | has {E c k A : Preterm} :
      LHasType ctx E worldSortIdx → LHasType ctx c nameSortIdx → LHasType ctx k numSortIdx →
      InstReady ctx A → WorldHypReady ctx (mkHas E c k A)
  | equation {E k a b T : Preterm} :
      LHasType ctx E worldSortIdx → LHasType ctx k numSortIdx →
      InstReady ctx a → InstReady ctx b → InstReady ctx T →
      WorldHypReady ctx (mkEquation E k a b T)

theorem WorldHypReady.weakenContext {ctx : Context} (extra : Context) {h : Preterm}
    (hr : WorldHypReady ctx h) : WorldHypReady (ctx ++ extra) h := by
  cases hr with
  | has hE hc hk hA =>
      exact .has (hE.weakenContext extra) (hc.weakenContext extra) (hk.weakenContext extra)
        (hA.weakenContext extra)
  | equation hE hk ha hb hT =>
      exact .equation (hE.weakenContext extra) (hk.weakenContext extra)
        (ha.weakenContext extra) (hb.weakenContext extra) (hT.weakenContext extra)

/-- Structural level-instantiation relation up to binder pairing `ρ` (invariant for `instExpr`). -/
inductive InstExprAlpha (ctx : Context) (hyps : List Preterm) (ls : Preterm) :
    List (Nat × Nat) → Preterm → Preterm → Prop where
  | var {ρ : List (Nat × Nat)} {i j : Nat} :
      ctx[i]? = some (.bound exprSortIdx) → ctx[j]? = some (.bound exprSortIdx) →
      lookupPair ρ i j → InstExprAlpha ctx hyps ls ρ (.var i) (.var j)
  | univ {ρ : List (Nat × Nat)} {l₁ l₂ : Preterm} :
      LHasType ctx l₁ levelSortIdx → LHasType ctx l₂ levelSortIdx →
      (∃ k, LDerives (extCtx ctx k) hyps (mkInst ls l₁ l₂)) →
      InstExprAlpha ctx hyps ls ρ (mkUniv l₁) (mkUniv l₂)
  | const {ρ : List (Nat × Nat)} {c xs ys : Preterm} :
      LHasType ctx c nameSortIdx → LHasType ctx xs levelsSortIdx → LHasType ctx ys levelsSortIdx →
      (∃ k, LDerives (extCtx ctx k) hyps (mkInstList ls xs ys)) →
      InstExprAlpha ctx hyps ls ρ (mkConst c xs) (mkConst c ys)
  | app {ρ : List (Nat × Nat)} {f₁ f₂ a₁ a₂ : Preterm} :
      InstExprAlpha ctx hyps ls ρ f₁ f₂ → InstExprAlpha ctx hyps ls ρ a₁ a₂ →
      InstExprAlpha ctx hyps ls ρ (mkApp f₁ a₁) (mkApp f₂ a₂)
  | lam {ρ : List (Nat × Nat)} {x y : Nat} {A₁ A₂ b₁ b₂ : Preterm} :
      ctx[x]? = some (.bound exprSortIdx) → ctx[y]? = some (.bound exprSortIdx) →
      InstExprAlpha ctx hyps ls ρ A₁ A₂ →
      InstExprAlpha ctx hyps ls ((x, y) :: ρ) b₁ b₂ →
      InstExprAlpha ctx hyps ls ρ (mkLam (.var x) A₁ b₁) (mkLam (.var y) A₂ b₂)
  | pi {ρ : List (Nat × Nat)} {x y : Nat} {A₁ A₂ b₁ b₂ : Preterm} :
      ctx[x]? = some (.bound exprSortIdx) → ctx[y]? = some (.bound exprSortIdx) →
      InstExprAlpha ctx hyps ls ρ A₁ A₂ →
      InstExprAlpha ctx hyps ls ((x, y) :: ρ) b₁ b₂ →
      InstExprAlpha ctx hyps ls ρ (mkPi (.var x) A₁ b₁) (mkPi (.var y) A₂ b₂)

/-- Bundled `rfl` lookup of the 21 remaining axioms (`instVar..instPi`, `here..there`, `var..extra`). -/
private theorem leanAlpha_core_axioms_bundle :
    (leanAlphaTheory.theoremSignature instVarAxIdx = some
      ⟨[.bound exprSortIdx, .regular levelsSortIdx ∅], [],
        mkInstExpr (.var 1) (.var 0) (.var 0)⟩) ∧
    (leanAlphaTheory.theoremSignature instSortAxIdx = some
      ⟨[.regular levelsSortIdx ∅, .regular levelSortIdx ∅, .regular levelSortIdx ∅],
        [mkInst (.var 0) (.var 1) (.var 2)],
        mkInstExpr (.var 0) (mkUniv (.var 1)) (mkUniv (.var 2))⟩) ∧
    (leanAlphaTheory.theoremSignature instConstAxIdx = some
      ⟨[.regular levelsSortIdx ∅, .regular nameSortIdx ∅, .regular levelsSortIdx ∅, .regular levelsSortIdx ∅],
        [mkInstList (.var 0) (.var 2) (.var 3)],
        mkInstExpr (.var 0) (mkConst (.var 1) (.var 2)) (mkConst (.var 1) (.var 3))⟩) ∧
    (leanAlphaTheory.theoremSignature instAppAxIdx = some
      ⟨[.regular levelsSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅,
        .regular exprSortIdx ∅, .regular exprSortIdx ∅],
        [mkInstExpr (.var 0) (.var 1) (.var 2), mkInstExpr (.var 0) (.var 3) (.var 4)],
        mkInstExpr (.var 0) (mkApp (.var 1) (.var 3)) (mkApp (.var 2) (.var 4))⟩) ∧
    (leanAlphaTheory.theoremSignature instLamAxIdx = some
      ⟨[.bound exprSortIdx, .regular levelsSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅,
        .regular exprSortIdx {0}, .regular exprSortIdx {0}],
        [mkInstExpr (.var 1) (.var 2) (.var 3), mkInstExpr (.var 1) (.var 4) (.var 5)],
        mkInstExpr (.var 1) (mkLam (.var 0) (.var 2) (.var 4)) (mkLam (.var 0) (.var 3) (.var 5))⟩) ∧
    (leanAlphaTheory.theoremSignature instPiAxIdx = some
      ⟨[.bound exprSortIdx, .regular levelsSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅,
        .regular exprSortIdx {0}, .regular exprSortIdx {0}],
        [mkInstExpr (.var 1) (.var 2) (.var 3), mkInstExpr (.var 1) (.var 4) (.var 5)],
        mkInstExpr (.var 1) (mkPi (.var 0) (.var 2) (.var 4)) (mkPi (.var 0) (.var 3) (.var 5))⟩) ∧
    (leanAlphaTheory.theoremSignature hereAxIdx = some
      ⟨[.bound exprSortIdx, .regular scopeSortIdx ∅, .regular exprSortIdx ∅], [],
        mkLookup (mkPush (.var 1) (.var 0) (.var 2)) (.var 0) (.var 2)⟩) ∧
    (leanAlphaTheory.theoremSignature thereAxIdx = some
      ⟨[.bound exprSortIdx, .bound exprSortIdx, .regular scopeSortIdx {0},
        .regular exprSortIdx {0}, .regular exprSortIdx {0}],
        [mkLookup (.var 2) (.var 0) (.var 3)],
        mkLookup (mkPush (.var 2) (.var 1) (.var 4)) (.var 0) (.var 3)⟩) ∧
    (leanAlphaTheory.theoremSignature varAxIdx = some
      ⟨[.bound exprSortIdx, .regular worldSortIdx ∅, .regular numSortIdx ∅,
        .regular scopeSortIdx {0}, .regular exprSortIdx {0}],
        [mkLookup (.var 3) (.var 0) (.var 4)],
        mkEq (.var 1) (.var 2) (.var 3) (.var 0) (.var 0) (.var 4)⟩) ∧
    (leanAlphaTheory.theoremSignature symmAxIdx = some
      ⟨[.regular worldSortIdx ∅, .regular numSortIdx ∅, .regular scopeSortIdx ∅,
        .regular exprSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅],
        [mkEq (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)],
        mkEq (.var 0) (.var 1) (.var 2) (.var 4) (.var 3) (.var 5)⟩) ∧
    (leanAlphaTheory.theoremSignature transAxIdx = some
      ⟨[.regular worldSortIdx ∅, .regular numSortIdx ∅, .regular scopeSortIdx ∅,
        .regular exprSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅],
        [mkEq (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 6),
         mkEq (.var 0) (.var 1) (.var 2) (.var 4) (.var 5) (.var 6)],
        mkEq (.var 0) (.var 1) (.var 2) (.var 3) (.var 5) (.var 6)⟩) ∧
    (leanAlphaTheory.theoremSignature sortEqAxIdx = some
      ⟨[.regular worldSortIdx ∅, .regular numSortIdx ∅, .regular scopeSortIdx ∅,
        .regular levelSortIdx ∅, .regular levelSortIdx ∅],
        [mkEquiv (.var 1) (.var 3) (.var 4)],
        mkEq (.var 0) (.var 1) (.var 2) (mkUniv (.var 3)) (mkUniv (.var 4)) (mkUniv (mkSucc (.var 3)))⟩) ∧
    (leanAlphaTheory.theoremSignature constEqAxIdx = some
      ⟨[.regular worldSortIdx ∅, .regular numSortIdx ∅, .regular scopeSortIdx ∅,
        .regular nameSortIdx ∅, .regular numSortIdx ∅, .regular exprSortIdx ∅,
        .regular exprSortIdx ∅, .regular levelsSortIdx ∅, .regular levelsSortIdx ∅],
        [mkHas (.var 0) (.var 3) (.var 4) (.var 5),
         mkSameLevels (.var 1) (.var 4) (.var 7) (.var 8),
         mkInstExpr (.var 7) (.var 5) (.var 6)],
        mkEq (.var 0) (.var 1) (.var 2) (mkConst (.var 3) (.var 7)) (mkConst (.var 3) (.var 8)) (.var 6)⟩) ∧
    (leanAlphaTheory.theoremSignature appEqAxIdx = some
      ⟨[.bound exprSortIdx, .regular worldSortIdx ∅, .regular numSortIdx ∅, .regular scopeSortIdx ∅,
        .regular exprSortIdx {0}, .regular exprSortIdx {0}, .regular exprSortIdx ∅,
        .regular exprSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx {0}, .regular exprSortIdx ∅],
        [mkEq (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (mkPi (.var 0) (.var 8) (.var 9)),
         mkEq (.var 1) (.var 2) (.var 3) (.var 6) (.var 7) (.var 8),
         mkSubst (.var 0) (.var 6) (.var 9) (.var 10)],
        mkEq (.var 1) (.var 2) (.var 3) (mkApp (.var 4) (.var 6)) (mkApp (.var 5) (.var 7)) (.var 10)⟩) ∧
    (leanAlphaTheory.theoremSignature lamEqAxIdx = some
      ⟨[.bound exprSortIdx, .regular worldSortIdx ∅, .regular numSortIdx ∅, .regular scopeSortIdx ∅,
        .regular exprSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx {0},
        .regular exprSortIdx {0}, .regular exprSortIdx {0}, .regular levelSortIdx ∅],
        [mkEq (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (mkUniv (.var 9)),
         mkEq (.var 1) (.var 2) (mkPush (.var 3) (.var 0) (.var 4)) (.var 6) (.var 7) (.var 8)],
        mkEq (.var 1) (.var 2) (.var 3)
          (mkLam (.var 0) (.var 4) (.var 6)) (mkLam (.var 0) (.var 5) (.var 7))
          (mkPi (.var 0) (.var 4) (.var 8))⟩) ∧
    (leanAlphaTheory.theoremSignature piEqAxIdx = some
      ⟨[.bound exprSortIdx, .regular worldSortIdx ∅, .regular numSortIdx ∅, .regular scopeSortIdx ∅,
        .regular exprSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx {0},
        .regular exprSortIdx {0}, .regular levelSortIdx ∅, .regular levelSortIdx ∅],
        [mkEq (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (mkUniv (.var 8)),
         mkEq (.var 1) (.var 2) (mkPush (.var 3) (.var 0) (.var 4)) (.var 6) (.var 7) (mkUniv (.var 9))],
        mkEq (.var 1) (.var 2) (.var 3)
          (mkPi (.var 0) (.var 4) (.var 6)) (mkPi (.var 0) (.var 5) (.var 7))
          (mkUniv (mkImax (.var 8) (.var 9)))⟩) ∧
    (leanAlphaTheory.theoremSignature convAxIdx = some
      ⟨[.regular worldSortIdx ∅, .regular numSortIdx ∅, .regular scopeSortIdx ∅,
        .regular exprSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅,
        .regular exprSortIdx ∅, .regular levelSortIdx ∅],
        [mkEq (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (mkUniv (.var 7)),
         mkEq (.var 0) (.var 1) (.var 2) (.var 5) (.var 6) (.var 3)],
        mkEq (.var 0) (.var 1) (.var 2) (.var 5) (.var 6) (.var 4)⟩) ∧
    (leanAlphaTheory.theoremSignature betaAxIdx = some
      ⟨[.bound exprSortIdx, .regular worldSortIdx ∅, .regular numSortIdx ∅, .regular scopeSortIdx ∅,
        .regular exprSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx {0},
        .regular exprSortIdx {0}, .regular exprSortIdx ∅, .regular exprSortIdx ∅],
        [mkEq (.var 1) (.var 2) (mkPush (.var 3) (.var 0) (.var 4)) (.var 6) (.var 6) (.var 7),
         mkEq (.var 1) (.var 2) (.var 3) (.var 5) (.var 5) (.var 4),
         mkSubst (.var 0) (.var 5) (.var 6) (.var 8),
         mkSubst (.var 0) (.var 5) (.var 7) (.var 9)],
        mkEq (.var 1) (.var 2) (.var 3) (mkApp (mkLam (.var 0) (.var 4) (.var 6)) (.var 5)) (.var 8) (.var 9)⟩) ∧
    (leanAlphaTheory.theoremSignature etaAxIdx = some
      ⟨[.bound exprSortIdx, .regular worldSortIdx ∅, .regular numSortIdx ∅, .regular scopeSortIdx {0},
        .regular exprSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx {0}],
        [mkEq (.var 1) (.var 2) (.var 3) (.var 5) (.var 5) (mkPi (.var 0) (.var 4) (.var 6))],
        mkEq (.var 1) (.var 2) (.var 3)
          (mkLam (.var 0) (.var 4) (mkApp (.var 5) (.var 0))) (.var 5) (mkPi (.var 0) (.var 4) (.var 6))⟩) ∧
    (leanAlphaTheory.theoremSignature proofIrrelAxIdx = some
      ⟨[.regular worldSortIdx ∅, .regular numSortIdx ∅, .regular scopeSortIdx ∅,
        .regular exprSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅],
        [mkEq (.var 0) (.var 1) (.var 2) (.var 3) (.var 3) (mkUniv (.term baseTermIdx)),
         mkEq (.var 0) (.var 1) (.var 2) (.var 4) (.var 4) (.var 3),
         mkEq (.var 0) (.var 1) (.var 2) (.var 5) (.var 5) (.var 3)],
        mkEq (.var 0) (.var 1) (.var 2) (.var 4) (.var 5) (.var 3)⟩) ∧
    (leanAlphaTheory.theoremSignature extraAxIdx = some
      ⟨[.regular worldSortIdx ∅, .regular numSortIdx ∅, .regular scopeSortIdx ∅,
        .regular numSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅,
        .regular exprSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅,
        .regular exprSortIdx ∅, .regular levelsSortIdx ∅],
        [mkEquation (.var 0) (.var 3) (.var 4) (.var 5) (.var 6),
         mkSameLevels (.var 1) (.var 3) (.var 10) (.var 10),
         mkInstExpr (.var 10) (.var 4) (.var 7),
         mkInstExpr (.var 10) (.var 5) (.var 8),
         mkInstExpr (.var 10) (.var 6) (.var 9)],
        mkEq (.var 0) (.var 1) (.var 2) (.var 7) (.var 8) (.var 9)⟩) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Wrappers for `instExpr`, `lookup`, and `eq` axioms (`48..53`, `59..73`) -/

theorem derives_instVar {ctx : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {x : Nat} {ls : Preterm}
    (hx : ctx[x]? = some (.bound exprSortIdx)) (hls : LHasType ctx ls levelsSortIdx) :
    LDerives ctx hyps (mkInstExpr ls (.var x) (.var x)) := by
  refine fireLeanAlpha leanAlpha_core_axioms_bundle.1
    (admissible_one_bound hg hx (by simp [isBoundBinder]) (.cons (.regular hls) .nil) ?_)
    .nil ((Preterm.substitute_eq_some_iff _ _ _).mp rfl) .nil
  intro bd e hmem s deps _ _
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨_, rfl⟩
  exact atomic_not_occurs_bound hwf (by decide) hls hx

theorem derives_instSort {ctx : Context} {hyps : List Preterm} {ls a b : Preterm}
    (hls : LHasType ctx ls levelsSortIdx) (ha : LHasType ctx a levelSortIdx)
    (hb : LHasType ctx b levelSortIdx) (d1 : LDerives ctx hyps (mkInst ls a b)) :
    LDerives ctx hyps (mkInstExpr ls (mkUniv a) (mkUniv b)) :=
  fireLeanAlpha leanAlpha_core_axioms_bundle.2.1
    (admissible_zero_bound (by simp [isBoundBinder])
      (.cons (.regular hls) (.cons (.regular ha) (.cons (.regular hb) .nil))))
    ((Substitution.substituteList_eq_some_iff _ _ _).mp rfl)
    ((Preterm.substitute_eq_some_iff _ _ _).mp rfl) (.cons d1 .nil)

theorem derives_instConst {ctx : Context} {hyps : List Preterm} {ls c xs ys : Preterm}
    (hls : LHasType ctx ls levelsSortIdx) (hc : LHasType ctx c nameSortIdx)
    (hxs : LHasType ctx xs levelsSortIdx) (hys : LHasType ctx ys levelsSortIdx)
    (d1 : LDerives ctx hyps (mkInstList ls xs ys)) :
    LDerives ctx hyps (mkInstExpr ls (mkConst c xs) (mkConst c ys)) :=
  fireLeanAlpha leanAlpha_core_axioms_bundle.2.2.1
    (admissible_zero_bound (by simp [isBoundBinder])
      (.cons (.regular hls) (.cons (.regular hc) (.cons (.regular hxs) (.cons (.regular hys) .nil)))))
    ((Substitution.substituteList_eq_some_iff _ _ _).mp rfl)
    ((Preterm.substitute_eq_some_iff _ _ _).mp rfl) (.cons d1 .nil)

theorem derives_instApp {ctx : Context} {hyps : List Preterm} {ls a b c d : Preterm}
    (hls : LHasType ctx ls levelsSortIdx) (ha : LHasType ctx a exprSortIdx)
    (hb : LHasType ctx b exprSortIdx) (hc : LHasType ctx c exprSortIdx)
    (hd : LHasType ctx d exprSortIdx)
    (d1 : LDerives ctx hyps (mkInstExpr ls a b))
    (d2 : LDerives ctx hyps (mkInstExpr ls c d)) :
    LDerives ctx hyps (mkInstExpr ls (mkApp a c) (mkApp b d)) :=
  fireLeanAlpha leanAlpha_core_axioms_bundle.2.2.2.1
    (admissible_zero_bound (by simp [isBoundBinder])
      (.cons (.regular hls) (.cons (.regular ha) (.cons (.regular hb) (.cons (.regular hc) (.cons (.regular hd) .nil))))))
    ((Substitution.substituteList_eq_some_iff _ _ _).mp rfl)
    ((Preterm.substitute_eq_some_iff _ _ _).mp rfl) (.cons d1 (.cons d2 .nil))

theorem derives_instLam {ctx : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {x : Nat} {ls a b c d : Preterm}
    (hx : ctx[x]? = some (.bound exprSortIdx))
    (hls : LHasType ctx ls levelsSortIdx) (ha : LHasType ctx a exprSortIdx)
    (hb : LHasType ctx b exprSortIdx) (hc : LHasType ctx c exprSortIdx)
    (hd : LHasType ctx d exprSortIdx)
    (hna : ¬ Preterm.Occurs x a) (hnb : ¬ Preterm.Occurs x b)
    (d1 : LDerives ctx hyps (mkInstExpr ls a b))
    (d2 : LDerives ctx hyps (mkInstExpr ls c d)) :
    LDerives ctx hyps (mkInstExpr ls (mkLam (.var x) a c) (mkLam (.var x) b d)) := by
  refine fireLeanAlpha leanAlpha_core_axioms_bundle.2.2.2.2.1
    (admissible_one_bound hg hx (by simp [isBoundBinder])
      (.cons (.regular hls) (.cons (.regular ha) (.cons (.regular hb) (.cons (.regular hc) (.cons (.regular hd) .nil))))) ?_)
    ((Substitution.substituteList_eq_some_iff _ _ _).mp rfl)
    ((Preterm.substitute_eq_some_iff _ _ _).mp rfl) (.cons d1 (.cons d2 .nil))
  intro bd e hmem s deps hbd h0
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩
  · exact atomic_not_occurs_bound hwf (by decide) hls hx
  · exact hna
  · exact hnb
  · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h0
  · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h0

theorem derives_instPi {ctx : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {x : Nat} {ls a b c d : Preterm}
    (hx : ctx[x]? = some (.bound exprSortIdx))
    (hls : LHasType ctx ls levelsSortIdx) (ha : LHasType ctx a exprSortIdx)
    (hb : LHasType ctx b exprSortIdx) (hc : LHasType ctx c exprSortIdx)
    (hd : LHasType ctx d exprSortIdx)
    (hna : ¬ Preterm.Occurs x a) (hnb : ¬ Preterm.Occurs x b)
    (d1 : LDerives ctx hyps (mkInstExpr ls a b))
    (d2 : LDerives ctx hyps (mkInstExpr ls c d)) :
    LDerives ctx hyps (mkInstExpr ls (mkPi (.var x) a c) (mkPi (.var x) b d)) := by
  refine fireLeanAlpha leanAlpha_core_axioms_bundle.2.2.2.2.2.1
    (admissible_one_bound hg hx (by simp [isBoundBinder])
      (.cons (.regular hls) (.cons (.regular ha) (.cons (.regular hb) (.cons (.regular hc) (.cons (.regular hd) .nil))))) ?_)
    ((Substitution.substituteList_eq_some_iff _ _ _).mp rfl)
    ((Preterm.substitute_eq_some_iff _ _ _).mp rfl) (.cons d1 (.cons d2 .nil))
  intro bd e hmem s deps hbd h0
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩
  · exact atomic_not_occurs_bound hwf (by decide) hls hx
  · exact hna
  · exact hnb
  · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h0
  · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h0

theorem derives_here {ctx : Context} {hyps : List Preterm} (hg : GroundRegular ctx)
    {x : Nat} {G A : Preterm}
    (hx : ctx[x]? = some (.bound exprSortIdx))
    (hG : LHasType ctx G scopeSortIdx) (hA : LHasType ctx A exprSortIdx)
    (hnG : ¬ Preterm.Occurs x G) (hnA : ¬ Preterm.Occurs x A) :
    LDerives ctx hyps (mkLookup (mkPush G (.var x) A) (.var x) A) := by
  refine fireLeanAlpha leanAlpha_core_axioms_bundle.2.2.2.2.2.2.1
    (admissible_one_bound hg hx (by simp [isBoundBinder])
      (.cons (.regular hG) (.cons (.regular hA) .nil)) ?_)
    .nil ((Preterm.substitute_eq_some_iff _ _ _).mp rfl) .nil
  intro bd e hmem s deps _ _
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact hnG
  · exact hnA

theorem derives_there {ctx : Context} {hyps : List Preterm} (hg : GroundRegular ctx)
    {x y : Nat} {G A B : Preterm}
    (hx : ctx[x]? = some (.bound exprSortIdx)) (hy : ctx[y]? = some (.bound exprSortIdx))
    (hne : x ≠ y)
    (hG : LHasType ctx G scopeSortIdx) (hA : LHasType ctx A exprSortIdx)
    (hB : LHasType ctx B exprSortIdx)
    (hnG : ¬ Preterm.Occurs y G) (hnA : ¬ Preterm.Occurs y A) (hnB : ¬ Preterm.Occurs y B)
    (d1 : LDerives ctx hyps (mkLookup G (.var x) A)) :
    LDerives ctx hyps (mkLookup (mkPush G (.var y) B) (.var x) A) := by
  refine fireLeanAlpha leanAlpha_core_axioms_bundle.2.2.2.2.2.2.2.1
    (admissible_two_bound hg hx hy hne (by simp [isBoundBinder])
      (.cons (.regular hG) (.cons (.regular hA) (.cons (.regular hB) .nil))) ?_ ?_)
    ((Substitution.substituteList_eq_some_iff _ _ _).mp rfl)
    ((Preterm.substitute_eq_some_iff _ _ _).mp rfl) (.cons d1 .nil)
  · intro bd e hmem s deps hbd h0
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩ <;>
      (rw [hEq] at hbd; cases hbd; exact absurd (by simp) h0)
  · intro bd e hmem s deps _ _
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hnG
    · exact hnA
    · exact hnB

theorem derives_var {ctx : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {x : Nat} {E n G A : Preterm}
    (hx : ctx[x]? = some (.bound exprSortIdx))
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hG : LHasType ctx G scopeSortIdx) (hA : LHasType ctx A exprSortIdx)
    (d1 : LDerives ctx hyps (mkLookup G (.var x) A)) :
    LDerives ctx hyps (mkEq E n G (.var x) (.var x) A) := by
  refine fireLeanAlpha leanAlpha_core_axioms_bundle.2.2.2.2.2.2.2.2.1
    (admissible_one_bound hg hx (by simp [isBoundBinder])
      (.cons (.regular hE) (.cons (.regular hn) (.cons (.regular hG) (.cons (.regular hA) .nil)))) ?_)
    ((Substitution.substituteList_eq_some_iff _ _ _).mp rfl)
    ((Preterm.substitute_eq_some_iff _ _ _).mp rfl) (.cons d1 .nil)
  intro bd e hmem s deps hbd h0
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩
  · exact atomic_not_occurs_bound hwf (by decide) hE hx
  · exact atomic_not_occurs_bound hwf (by decide) hn hx
  · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h0
  · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h0

theorem derives_symm {ctx : Context} {hyps : List Preterm} {E n G a b A : Preterm}
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hG : LHasType ctx G scopeSortIdx) (ha : LHasType ctx a exprSortIdx)
    (hb : LHasType ctx b exprSortIdx) (hA : LHasType ctx A exprSortIdx)
    (d1 : LDerives ctx hyps (mkEq E n G a b A)) :
    LDerives ctx hyps (mkEq E n G b a A) :=
  fireLeanAlpha leanAlpha_core_axioms_bundle.2.2.2.2.2.2.2.2.2.1
    (admissible_zero_bound (by simp [isBoundBinder])
      (.cons (.regular hE) (.cons (.regular hn) (.cons (.regular hG)
        (.cons (.regular ha) (.cons (.regular hb) (.cons (.regular hA) .nil)))))))
    ((Substitution.substituteList_eq_some_iff _ _ _).mp rfl)
    ((Preterm.substitute_eq_some_iff _ _ _).mp rfl) (.cons d1 .nil)

theorem derives_trans {ctx : Context} {hyps : List Preterm} {E n G a b c A : Preterm}
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hG : LHasType ctx G scopeSortIdx) (ha : LHasType ctx a exprSortIdx)
    (hb : LHasType ctx b exprSortIdx) (hc : LHasType ctx c exprSortIdx)
    (hA : LHasType ctx A exprSortIdx)
    (d1 : LDerives ctx hyps (mkEq E n G a b A))
    (d2 : LDerives ctx hyps (mkEq E n G b c A)) :
    LDerives ctx hyps (mkEq E n G a c A) :=
  fireLeanAlpha leanAlpha_core_axioms_bundle.2.2.2.2.2.2.2.2.2.2.1
    (admissible_zero_bound (by simp [isBoundBinder])
      (.cons (.regular hE) (.cons (.regular hn) (.cons (.regular hG)
        (.cons (.regular ha) (.cons (.regular hb) (.cons (.regular hc) (.cons (.regular hA) .nil))))))))
    ((Substitution.substituteList_eq_some_iff _ _ _).mp rfl)
    ((Preterm.substitute_eq_some_iff _ _ _).mp rfl) (.cons d1 (.cons d2 .nil))

theorem derives_sortEq {ctx : Context} {hyps : List Preterm} {E n G a b : Preterm}
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hG : LHasType ctx G scopeSortIdx) (ha : LHasType ctx a levelSortIdx)
    (hb : LHasType ctx b levelSortIdx)
    (d1 : LDerives ctx hyps (mkEquiv n a b)) :
    LDerives ctx hyps (mkEq E n G (mkUniv a) (mkUniv b) (mkUniv (mkSucc a))) :=
  fireLeanAlpha leanAlpha_core_axioms_bundle.2.2.2.2.2.2.2.2.2.2.2.1
    (admissible_zero_bound (by simp [isBoundBinder])
      (.cons (.regular hE) (.cons (.regular hn) (.cons (.regular hG)
        (.cons (.regular ha) (.cons (.regular hb) .nil))))))
    ((Substitution.substituteList_eq_some_iff _ _ _).mp rfl)
    ((Preterm.substitute_eq_some_iff _ _ _).mp rfl) (.cons d1 .nil)

theorem derives_constEq {ctx : Context} {hyps : List Preterm} {E n G c k A T ls ms : Preterm}
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hG : LHasType ctx G scopeSortIdx) (hc : LHasType ctx c nameSortIdx)
    (hk : LHasType ctx k numSortIdx) (hA : LHasType ctx A exprSortIdx)
    (hT : LHasType ctx T exprSortIdx) (hls : LHasType ctx ls levelsSortIdx)
    (hms : LHasType ctx ms levelsSortIdx)
    (d1 : LDerives ctx hyps (mkHas E c k A))
    (d2 : LDerives ctx hyps (mkSameLevels n k ls ms))
    (d3 : LDerives ctx hyps (mkInstExpr ls A T)) :
    LDerives ctx hyps (mkEq E n G (mkConst c ls) (mkConst c ms) T) :=
  fireLeanAlpha leanAlpha_core_axioms_bundle.2.2.2.2.2.2.2.2.2.2.2.2.1
    (admissible_zero_bound (by simp [isBoundBinder])
      (.cons (.regular hE) (.cons (.regular hn) (.cons (.regular hG)
        (.cons (.regular hc) (.cons (.regular hk) (.cons (.regular hA)
          (.cons (.regular hT) (.cons (.regular hls) (.cons (.regular hms) .nil))))))))))
    ((Substitution.substituteList_eq_some_iff _ _ _).mp rfl)
    ((Preterm.substitute_eq_some_iff _ _ _).mp rfl) (.cons d1 (.cons d2 (.cons d3 .nil)))

theorem derives_appEq {ctx : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {x : Nat} {E n G f g a b A B R : Preterm}
    (hx : ctx[x]? = some (.bound exprSortIdx))
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hG : LHasType ctx G scopeSortIdx)
    (hf : LHasType ctx f exprSortIdx) (hg' : LHasType ctx g exprSortIdx)
    (ha : LHasType ctx a exprSortIdx) (hb : LHasType ctx b exprSortIdx)
    (hA : LHasType ctx A exprSortIdx) (hB : LHasType ctx B exprSortIdx)
    (hR : LHasType ctx R exprSortIdx)
    (hnG : ¬ Preterm.Occurs x G) (hna : ¬ Preterm.Occurs x a)
    (hnb : ¬ Preterm.Occurs x b) (hnA : ¬ Preterm.Occurs x A) (hnR : ¬ Preterm.Occurs x R)
    (d1 : LDerives ctx hyps (mkEq E n G f g (mkPi (.var x) A B)))
    (d2 : LDerives ctx hyps (mkEq E n G a b A))
    (d3 : LDerives ctx hyps (mkSubst (.var x) a B R)) :
    LDerives ctx hyps (mkEq E n G (mkApp f a) (mkApp g b) R) := by
  refine fireLeanAlpha leanAlpha_core_axioms_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (admissible_one_bound hg hx (by simp [isBoundBinder])
      (.cons (.regular hE) (.cons (.regular hn) (.cons (.regular hG)
        (.cons (.regular hf) (.cons (.regular hg') (.cons (.regular ha)
          (.cons (.regular hb) (.cons (.regular hA) (.cons (.regular hB) (.cons (.regular hR) .nil)))))))))) ?_)
    ((Substitution.substituteList_eq_some_iff _ _ _).mp rfl)
    ((Preterm.substitute_eq_some_iff _ _ _).mp rfl) (.cons d1 (.cons d2 (.cons d3 .nil)))
  intro bd e hmem s deps hbd h0
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩ |
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hEq, _⟩ | ⟨_, rfl⟩
  · exact atomic_not_occurs_bound hwf (by decide) hE hx
  · exact atomic_not_occurs_bound hwf (by decide) hn hx
  · exact hnG
  · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h0
  · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h0
  · exact hna
  · exact hnb
  · exact hnA
  · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h0
  · exact hnR

theorem derives_lamEq {ctx : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {x : Nat} {E n G A C b d B u : Preterm}
    (hx : ctx[x]? = some (.bound exprSortIdx))
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hG : LHasType ctx G scopeSortIdx)
    (hA : LHasType ctx A exprSortIdx) (hC : LHasType ctx C exprSortIdx)
    (hb : LHasType ctx b exprSortIdx) (hd : LHasType ctx d exprSortIdx)
    (hB : LHasType ctx B exprSortIdx) (hu : LHasType ctx u levelSortIdx)
    (hnG : ¬ Preterm.Occurs x G) (hnA : ¬ Preterm.Occurs x A) (hnC : ¬ Preterm.Occurs x C)
    (d1 : LDerives ctx hyps (mkEq E n G A C (mkUniv u)))
    (d2 : LDerives ctx hyps (mkEq E n (mkPush G (.var x) A) b d B)) :
    LDerives ctx hyps (mkEq E n G (mkLam (.var x) A b) (mkLam (.var x) C d) (mkPi (.var x) A B)) := by
  refine fireLeanAlpha leanAlpha_core_axioms_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (admissible_one_bound hg hx (by simp [isBoundBinder])
      (.cons (.regular hE) (.cons (.regular hn) (.cons (.regular hG)
        (.cons (.regular hA) (.cons (.regular hC) (.cons (.regular hb)
          (.cons (.regular hd) (.cons (.regular hB) (.cons (.regular hu) .nil))))))))) ?_)
    ((Substitution.substituteList_eq_some_iff _ _ _).mp rfl)
    ((Preterm.substitute_eq_some_iff _ _ _).mp rfl) (.cons d1 (.cons d2 .nil))
  intro bd e hmem s deps hbd h0
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨_, rfl⟩
  · exact atomic_not_occurs_bound hwf (by decide) hE hx
  · exact atomic_not_occurs_bound hwf (by decide) hn hx
  · exact hnG
  · exact hnA
  · exact hnC
  · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h0
  · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h0
  · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h0
  · exact atomic_not_occurs_bound hwf (by decide) hu hx

theorem derives_piEq {ctx : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {x : Nat} {E n G A C b d u v : Preterm}
    (hx : ctx[x]? = some (.bound exprSortIdx))
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hG : LHasType ctx G scopeSortIdx)
    (hA : LHasType ctx A exprSortIdx) (hC : LHasType ctx C exprSortIdx)
    (hb : LHasType ctx b exprSortIdx) (hd : LHasType ctx d exprSortIdx)
    (hu : LHasType ctx u levelSortIdx) (hv : LHasType ctx v levelSortIdx)
    (hnG : ¬ Preterm.Occurs x G) (hnA : ¬ Preterm.Occurs x A) (hnC : ¬ Preterm.Occurs x C)
    (d1 : LDerives ctx hyps (mkEq E n G A C (mkUniv u)))
    (d2 : LDerives ctx hyps (mkEq E n (mkPush G (.var x) A) b d (mkUniv v))) :
    LDerives ctx hyps (mkEq E n G (mkPi (.var x) A b) (mkPi (.var x) C d) (mkUniv (mkImax u v))) := by
  refine fireLeanAlpha leanAlpha_core_axioms_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (admissible_one_bound hg hx (by simp [isBoundBinder])
      (.cons (.regular hE) (.cons (.regular hn) (.cons (.regular hG)
        (.cons (.regular hA) (.cons (.regular hC) (.cons (.regular hb)
          (.cons (.regular hd) (.cons (.regular hu) (.cons (.regular hv) .nil))))))))) ?_)
    ((Substitution.substituteList_eq_some_iff _ _ _).mp rfl)
    ((Preterm.substitute_eq_some_iff _ _ _).mp rfl) (.cons d1 (.cons d2 .nil))
  intro bd e hmem s deps hbd h0
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact atomic_not_occurs_bound hwf (by decide) hE hx
  · exact atomic_not_occurs_bound hwf (by decide) hn hx
  · exact hnG
  · exact hnA
  · exact hnC
  · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h0
  · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h0
  · exact atomic_not_occurs_bound hwf (by decide) hu hx
  · exact atomic_not_occurs_bound hwf (by decide) hv hx

theorem derives_conv {ctx : Context} {hyps : List Preterm} {E n G A B a b u : Preterm}
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hG : LHasType ctx G scopeSortIdx) (hA : LHasType ctx A exprSortIdx)
    (hB : LHasType ctx B exprSortIdx) (ha : LHasType ctx a exprSortIdx)
    (hb : LHasType ctx b exprSortIdx) (hu : LHasType ctx u levelSortIdx)
    (d1 : LDerives ctx hyps (mkEq E n G A B (mkUniv u)))
    (d2 : LDerives ctx hyps (mkEq E n G a b A)) :
    LDerives ctx hyps (mkEq E n G a b B) :=
  fireLeanAlpha leanAlpha_core_axioms_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (admissible_zero_bound (by simp [isBoundBinder])
      (.cons (.regular hE) (.cons (.regular hn) (.cons (.regular hG)
        (.cons (.regular hA) (.cons (.regular hB) (.cons (.regular ha)
          (.cons (.regular hb) (.cons (.regular hu) .nil)))))))))
    ((Substitution.substituteList_eq_some_iff _ _ _).mp rfl)
    ((Preterm.substitute_eq_some_iff _ _ _).mp rfl) (.cons d1 (.cons d2 .nil))

theorem derives_beta {ctx : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {x : Nat} {E n G A a b B r T : Preterm}
    (hx : ctx[x]? = some (.bound exprSortIdx))
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hG : LHasType ctx G scopeSortIdx)
    (hA : LHasType ctx A exprSortIdx) (ha : LHasType ctx a exprSortIdx)
    (hb : LHasType ctx b exprSortIdx) (hB : LHasType ctx B exprSortIdx)
    (hr : LHasType ctx r exprSortIdx) (hT : LHasType ctx T exprSortIdx)
    (hnG : ¬ Preterm.Occurs x G) (hnA : ¬ Preterm.Occurs x A) (hna : ¬ Preterm.Occurs x a)
    (hnr : ¬ Preterm.Occurs x r) (hnT : ¬ Preterm.Occurs x T)
    (d1 : LDerives ctx hyps (mkEq E n (mkPush G (.var x) A) b b B))
    (d2 : LDerives ctx hyps (mkEq E n G a a A))
    (d3 : LDerives ctx hyps (mkSubst (.var x) a b r))
    (d4 : LDerives ctx hyps (mkSubst (.var x) a B T)) :
    LDerives ctx hyps (mkEq E n G (mkApp (mkLam (.var x) A b) a) r T) := by
  refine fireLeanAlpha leanAlpha_core_axioms_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (admissible_one_bound hg hx (by simp [isBoundBinder])
      (.cons (.regular hE) (.cons (.regular hn) (.cons (.regular hG)
        (.cons (.regular hA) (.cons (.regular ha) (.cons (.regular hb)
          (.cons (.regular hB) (.cons (.regular hr) (.cons (.regular hT) .nil))))))))) ?_)
    ((Substitution.substituteList_eq_some_iff _ _ _).mp rfl)
    ((Preterm.substitute_eq_some_iff _ _ _).mp rfl) (.cons d1 (.cons d2 (.cons d3 (.cons d4 .nil))))
  intro bd e hmem s deps hbd h0
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact atomic_not_occurs_bound hwf (by decide) hE hx
  · exact atomic_not_occurs_bound hwf (by decide) hn hx
  · exact hnG
  · exact hnA
  · exact hna
  · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h0
  · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h0
  · exact hnr
  · exact hnT

theorem derives_eta {ctx : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {x : Nat} {E n G A f B : Preterm}
    (hx : ctx[x]? = some (.bound exprSortIdx))
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hG : LHasType ctx G scopeSortIdx)
    (hA : LHasType ctx A exprSortIdx) (hf : LHasType ctx f exprSortIdx)
    (hB : LHasType ctx B exprSortIdx)
    (hnA : ¬ Preterm.Occurs x A) (hnf : ¬ Preterm.Occurs x f)
    (d1 : LDerives ctx hyps (mkEq E n G f f (mkPi (.var x) A B))) :
    LDerives ctx hyps (mkEq E n G (mkLam (.var x) A (mkApp f (.var x))) f (mkPi (.var x) A B)) := by
  refine fireLeanAlpha leanAlpha_core_axioms_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (admissible_one_bound hg hx (by simp [isBoundBinder])
      (.cons (.regular hE) (.cons (.regular hn) (.cons (.regular hG)
        (.cons (.regular hA) (.cons (.regular hf) (.cons (.regular hB) .nil)))))) ?_)
    ((Substitution.substituteList_eq_some_iff _ _ _).mp rfl)
    ((Preterm.substitute_eq_some_iff _ _ _).mp rfl) (.cons d1 .nil)
  intro bd e hmem s deps hbd h0
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hEq, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hEq, _⟩
  · exact atomic_not_occurs_bound hwf (by decide) hE hx
  · exact atomic_not_occurs_bound hwf (by decide) hn hx
  · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h0
  · exact hnA
  · exact hnf
  · rw [hEq] at hbd; cases hbd; exact absurd (by simp) h0

theorem derives_proofIrrel {ctx : Context} {hyps : List Preterm} {E n G p h k : Preterm}
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hG : LHasType ctx G scopeSortIdx) (hp : LHasType ctx p exprSortIdx)
    (hh : LHasType ctx h exprSortIdx) (hk : LHasType ctx k exprSortIdx)
    (d1 : LDerives ctx hyps (mkEq E n G p p (mkUniv (.term baseTermIdx))))
    (d2 : LDerives ctx hyps (mkEq E n G h h p))
    (d3 : LDerives ctx hyps (mkEq E n G k k p)) :
    LDerives ctx hyps (mkEq E n G h k p) :=
  fireLeanAlpha leanAlpha_core_axioms_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (admissible_zero_bound (by simp [isBoundBinder])
      (.cons (.regular hE) (.cons (.regular hn) (.cons (.regular hG)
        (.cons (.regular hp) (.cons (.regular hh) (.cons (.regular hk) .nil)))))))
    ((Substitution.substituteList_eq_some_iff _ _ _).mp rfl)
    ((Preterm.substitute_eq_some_iff _ _ _).mp rfl) (.cons d1 (.cons d2 (.cons d3 .nil)))

theorem derives_extra {ctx : Context} {hyps : List Preterm} {E n G k a b T l r A ls : Preterm}
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hG : LHasType ctx G scopeSortIdx) (hk : LHasType ctx k numSortIdx)
    (ha : LHasType ctx a exprSortIdx) (hb : LHasType ctx b exprSortIdx)
    (hT : LHasType ctx T exprSortIdx) (hl : LHasType ctx l exprSortIdx)
    (hr : LHasType ctx r exprSortIdx) (hA : LHasType ctx A exprSortIdx)
    (hls : LHasType ctx ls levelsSortIdx)
    (d1 : LDerives ctx hyps (mkEquation E k a b T))
    (d2 : LDerives ctx hyps (mkSameLevels n k ls ls))
    (d3 : LDerives ctx hyps (mkInstExpr ls a l))
    (d4 : LDerives ctx hyps (mkInstExpr ls b r))
    (d5 : LDerives ctx hyps (mkInstExpr ls T A)) :
    LDerives ctx hyps (mkEq E n G l r A) :=
  fireLeanAlpha leanAlpha_core_axioms_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    (admissible_zero_bound (by simp [isBoundBinder])
      (.cons (.regular hE) (.cons (.regular hn) (.cons (.regular hG)
        (.cons (.regular hk) (.cons (.regular ha) (.cons (.regular hb)
          (.cons (.regular hT) (.cons (.regular hl) (.cons (.regular hr)
            (.cons (.regular hA) (.cons (.regular hls) .nil))))))))))))
    ((Substitution.substituteList_eq_some_iff _ _ _).mp rfl)
    ((Preterm.substitute_eq_some_iff _ _ _).mp rfl)
    (.cons d1 (.cons d2 (.cons d3 (.cons d4 (.cons d5 .nil)))))

/-! ### Helper lemmas for `canonAt` on `scope`, `InstExprAlpha`, and `SubstRel` -/

theorem hasType_scope_inv {ctx : Context} {G : Preterm} (ht : LHasType ctx G scopeSortIdx) :
    (∃ i b, G = .var i ∧ ctx[i]? = some b ∧ b.sort = scopeSortIdx) ∨
    G = mkEmpty ∨
    (∃ G₀ x A, G = mkPush G₀ x A ∧ LHasType ctx G₀ scopeSortIdx ∧
      LHasType ctx x exprSortIdx ∧ LHasType ctx A exprSortIdx) := by
  rcases hasType_head_args ht with ⟨i, b, rfl, _, hi, hs⟩ | ⟨tid, td, args, rfl, hf, hrs, pref, hsplit, hfa⟩
  · exact Or.inl ⟨i, b, rfl, hi, hs⟩
  · simp only [List.append_nil] at hsplit; subst hsplit
    rcases leanAlpha_scope_terms (tid, td) (list_lookup_mem hf) hrs with rfl | rfl
    · rw [td_empty] at hf; cases hf
      rcases hfa with _ | _
      exact Or.inr (Or.inl rfl)
    · rw [td_push] at hf; cases hf
      rcases hfa with _ | ⟨ha1, _ | ⟨ha2, _ | ⟨ha3, _ | _⟩⟩⟩
      exact Or.inr (Or.inr ⟨_, _, _, rfl, fitsBinder_regular_hasType ha1,
        fitsBinder_regular_hasType ha2, fitsBinder_regular_hasType ha3⟩)

theorem binderDepthOf_mkPush (G x A : Preterm) :
    binderDepthOf (mkPush G x A) = max (max (binderDepthOf G) (binderDepthOf x)) (binderDepthOf A) := by
  cases G <;> simp [binderDepthOf, mkPush, Preterm.applyArgs, pushTermIdx, lamTermIdx, piTermIdx]

theorem canonAt_hasType_scope {ctx : Context}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    {d k : Nat} {G : Preterm}
    (hd : ctx.length ≤ d) (hroom : d + binderDepthOf G ≤ ctx.length + k)
    (ht : LHasType ctx G scopeSortIdx) :
    LHasType (extCtx ctx k) (canonAt d [] G) scopeSortIdx := by
  suffices ∀ n (G : Preterm), sizeOf G ≤ n → d + binderDepthOf G ≤ ctx.length + k →
      LHasType ctx G scopeSortIdx → LHasType (extCtx ctx k) (canonAt d [] G) scopeSortIdx from
    this (sizeOf G) G (Nat.le_refl _) hroom ht
  intro n
  induction n with
  | zero => intro G hsz; cases G <;> simp at hsz
  | succ n ih =>
      intro G hsz hroom ht
      rcases hasType_scope_inv ht with ⟨i, b, rfl, hi, hbs⟩ | rfl | ⟨G₀, x, A, rfl, hG₀, hx, hA⟩
      · exact (hbs ▸ Preterm.HasType.var hi).weakenContext _
      · exact hasType_mkEmpty
      · rw [canonAt_mkPush]
        rw [binderDepthOf_mkPush] at hroom
        exact hasType_mkPush
          (ih G₀ (by simp [mkPush, Preterm.applyArgs] at hsz; omega) (by omega) hG₀)
          (canonAt_hasType_expr (d := d) (k := k) (env := []) hwf hd (fun _ h => by simp at h)
            (fun _ h => by simp at h) (by omega) hx)
          (canonAt_hasType_expr (d := d) (k := k) (env := []) hwf hd (fun _ h => by simp at h)
            (fun _ h => by simp at h) (by omega) hA)

/-! ### Section 3b: `headTermIdx`, `dropExt`, `Admissible` extraction, `InstExprAlpha`, and `SubstRel` -/

theorem headTermIdx_applyArgs (tid : Nat) (args : List Preterm) :
    headTermIdx (Preterm.applyArgs (.term tid) args) = some tid := by
  induction args using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
      rw [Preterm.applyArgs_append]
      exact ih

theorem headTermIdx_subst {σ : Substitution} {e e' : Preterm} {tid : Nat}
    (hs : Preterm.Substitutes σ e e') (hh : headTermIdx e = some tid) :
    headTermIdx e' = some tid := by
  induction hs with
  | var _ => simp [headTermIdx] at hh
  | term _ => exact hh
  | app _ _ ihf _ => exact ihf hh

theorem isAtomicClaimHead_subst {σ : Substitution} {e e' : Preterm}
    (hs : Preterm.Substitutes σ e e') (hh : isAtomicClaimHead e = true) :
    isAtomicClaimHead e' = true := by
  unfold isAtomicClaimHead at hh ⊢
  cases h : headTermIdx e with
  | none => rw [h] at hh; simp at hh
  | some tid =>
      rw [h] at hh
      rw [headTermIdx_subst hs h]
      exact hh

theorem hasType_dropExt {sig : TermSignature} {ctx extra : Context} {e : Preterm} {rem : Context} {s : Nat}
    (ht : Preterm.HasType sig (ctx ++ extra) e rem s) (hvb : Preterm.VarsBelow ctx.length e) :
    Preterm.HasType sig ctx e rem s := by
  induction ht with
  | var hi =>
      have hlt : _ < ctx.length := hvb
      rw [List.getElem?_append_left hlt] at hi
      exact .var hi
  | term hsig => exact .term hsig
  | bound _ hctx ih =>
      have hlt : _ < ctx.length := hvb.2
      rw [List.getElem?_append_left hlt] at hctx
      exact .bound (ih hvb.1) hctx
  | regular _ _ ihf iha =>
      exact .regular (ihf hvb.1) (iha hvb.2)

theorem alphaEqUnder_dropExt {ctx extra : Context} (hg : GroundRegular (ctx ++ extra))
    {ρ : List (Nat × Nat)} {e₁ e₂ : Preterm}
    (hα : LAlphaEqUnder (ctx ++ extra) ρ e₁ e₂)
    (hb₁ : Preterm.VarsBelow ctx.length e₁) (hb₂ : Preterm.VarsBelow ctx.length e₂) :
    LAlphaEqUnder ctx ρ e₁ e₂ := by
  induction hα with
  | bvar hi hj hlp =>
      have h1 : _ < ctx.length := hb₁
      have h2 : _ < ctx.length := hb₂
      rw [List.getElem?_append_left h1] at hi
      rw [List.getElem?_append_left h2] at hj
      exact .bvar hi hj hlp
  | @rvar ρ i s deps hi hbd =>
      have h1 : _ < ctx.length := hb₁
      have hdeps : deps = ∅ := hg (.regular s deps) (List.mem_of_getElem? hi) s deps rfl
      subst hdeps
      rw [List.getElem?_append_left h1] at hi
      exact .rvar hi (fun d hd => by simp [boundDeps] at hd)
  | @term ρ tid td args₁ args₂ hsig hl1 hl2 hb hreg ih =>
      have hvb1 : ∀ a ∈ args₁, Preterm.VarsBelow ctx.length a := varsBelow_applyArgs_args hb₁
      have hvb2 : ∀ a ∈ args₂, Preterm.VarsBelow ctx.length a := varsBelow_applyArgs_args hb₂
      refine .term hsig hl1 hl2 ?_ ?_
      · intro p s hp
        obtain ⟨x₁, x₂, hx1, hx2, hcx1, hcx2⟩ := hb p s hp
        have hlt1 : x₁ < ctx.length := hvb1 (.var x₁) (List.mem_of_getElem? hx1)
        have hlt2 : x₂ < ctx.length := hvb2 (.var x₂) (List.mem_of_getElem? hx2)
        rw [List.getElem?_append_left hlt1] at hcx1
        rw [List.getElem?_append_left hlt2] at hcx2
        exact ⟨x₁, x₂, hx1, hx2, hcx1, hcx2⟩
      · intro p s deps a₁ a₂ pairs hp ha1 ha2 hext
        exact ih p s deps a₁ a₂ pairs hp ha1 ha2 hext
          (hvb1 a₁ (List.mem_of_getElem? ha1)) (hvb2 a₂ (List.mem_of_getElem? ha2))

theorem alphaEqUnder_eq_of_atomic_claim {ctx : Context}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    {c₁ c₂ : Preterm} (hhead : isAtomicClaimHead c₁ = true)
    (ht : LHasType ctx c₁ claimSortIdx) (hα : LAlphaEq ctx c₁ c₂) :
    c₁ = c₂ := by
  rcases hasType_head_args ht with ⟨i, b, rfl, _, _, _⟩ | ⟨tid, td, args₁, rfl, hf, hrs, pref, hsplit, hfa⟩
  · simp [isAtomicClaimHead, headTermIdx] at hhead
  · simp only [List.append_nil] at hsplit; subst hsplit
    rw [isAtomicClaimHead, headTermIdx_applyArgs] at hhead
    have hlt38 : tid < 38 := by simpa using hhead
    have hall := leanAlpha_nonExpr_claim_terms (tid, td) (list_lookup_mem hf) hrs hlt38
    generalize heq : Preterm.applyArgs (.term tid) args₁ = e₁ at hα
    cases hα with
    | bvar => exact absurd (heq ▸ headTermIdx_applyArgs tid args₁) (by simp [headTermIdx])
    | rvar => exact absurd (heq ▸ headTermIdx_applyArgs tid args₁) (by simp [headTermIdx])
    | @term _ tid' td' args₁' args₂ hsig hl1 hl2 _ hreg =>
        have hinj := applyArgs_term_inj heq
        rcases hinj with ⟨rfl, rfl⟩
        rw [hf] at hsig; cases hsig
        have hargsEq : args₁ = args₂ := by
          apply List.ext_getElem (by omega)
          intro p hp1 hp2
          have hpTd : p < td.arguments.length := by omega
          have hbOk := List.all_eq_true.mp hall td.arguments[p] (List.getElem_mem hpTd)
          cases hbp : td.arguments[p] with
          | bound _ => rw [hbp] at hbOk; simp at hbOk
          | regular sa deps =>
              rw [hbp] at hbOk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbOk
              obtain ⟨hsa, hdeps⟩ := hbOk
              subst hdeps
              have hfits : Preterm.FitsBinder leanAlphaTheory.termSignature ctx args₁[p] (.regular sa ∅) := by
                have := forall₂_getElem hfa hp1 hpTd; rwa [hbp] at this
              have haT : LHasType ctx args₁[p] sa := fitsBinder_regular_hasType hfits
              have hαp : LAlphaEqUnder ctx [] args₁[p] args₂[p] := by
                have := hreg p sa ∅ args₁[p] args₂[p] [] (by rw [List.getElem?_eq_getElem hpTd, hbp])
                  (List.getElem?_eq_getElem hp1) (List.getElem?_eq_getElem hp2)
                  (by simp [boundDeps_empty, extractBoundPairs])
                simpa using this
              exact alphaEqUnder_eq_of_atomic hwf hsa haT hαp
        rw [hargsEq]

theorem alphaEqUnder_refl_of_atomic {ctx : Context}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {ρ : List (Nat × Nat)} {e : Preterm} {s : Nat}
    (hs : isAtomicSort s = true) (ht : LHasType ctx e s) :
    LAlphaEqUnder ctx ρ e e := by
  suffices ∀ n (e : Preterm) (s : Nat), sizeOf e ≤ n → isAtomicSort s = true →
      LHasType ctx e s → LAlphaEqUnder ctx ρ e e from
    this (sizeOf e) e s (Nat.le_refl _) hs ht
  intro n
  induction n with
  | zero => intro e _ hsz; cases e <;> simp at hsz
  | succ n ih =>
      intro e s hsz hs ht
      rcases hasType_head_args ht with ⟨i, b, rfl, _, hi, hbs⟩ | ⟨tid, td, args, rfl, hf, hrs, pref, hsplit, hfa⟩
      · cases b with
        | bound s' =>
            simp only [Binder.sort] at hbs; subst hbs
            obtain ⟨info, hinfo, hns⟩ := ctx_wf_bound_info hwf hi
            have hst := leanAlpha_atomic_sort_strict (s', info) (list_lookup_mem hinfo) hs
            rw [hst] at hns; cases hns
        | regular s' deps =>
            have hdeps : deps = ∅ := hg (.regular s' deps) (List.mem_of_getElem? hi) s' deps rfl
            subst hdeps
            exact .rvar hi (fun d hd => by simp [boundDeps] at hd)
      · simp only [List.append_nil] at hsplit; subst hsplit; subst hrs
        have hall := leanAlpha_atomic_term_args (tid, td) (list_lookup_mem hf) hs
        refine .term hf (List.Forall₂.length_eq hfa) (List.Forall₂.length_eq hfa) ?_ ?_
        · intro p s' hp
          have hbOk := List.all_eq_true.mp hall (.bound s') (List.mem_of_getElem? hp)
          simp at hbOk
        · intro p s' deps a₁ a₂ pairs hp ha1 ha2 hext
          rw [ha1] at ha2; cases ha2
          have hbOk := List.all_eq_true.mp hall (.regular s' deps) (List.mem_of_getElem? hp)
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbOk
          obtain ⟨hs', hdeps⟩ := hbOk
          subst hdeps
          have hpairs : pairs = [] := by
            simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext
            exact hext.symm
          subst hpairs
          have hpLt : p < args.length := (List.getElem?_eq_some_iff.mp ha1).1
          have hpTd : p < td.arguments.length := (List.getElem?_eq_some_iff.mp hp).1
          have hfits : Preterm.FitsBinder leanAlphaTheory.termSignature ctx args[p] (.regular s' ∅) := by
            have := forall₂_getElem hfa hpLt hpTd
            have hbp : td.arguments[p] = .regular s' ∅ := by
              rw [List.getElem?_eq_getElem hpTd] at hp; exact Option.some.inj hp
            rwa [hbp] at this
          have haT : LHasType ctx a₁ s' := by
            have h := fitsBinder_regular_hasType hfits
            have : args[p] = a₁ := by rw [List.getElem?_eq_getElem hpLt] at ha1; exact Option.some.inj ha1
            rwa [this] at h
          have haMem : a₁ ∈ args := List.mem_of_getElem? ha1
          simpa using ih a₁ s' (by have := sizeOf_mem_applyArgs (f := .term tid) haMem; omega) hs' haT

/-- Extract typing fit at position `p` from `Substitution.Admissible`. -/
theorem admissible_fits_at {sig : TermSignature} {binders ctx : Context} {args : List Preterm}
    (hadm : Substitution.Admissible sig binders ctx args)
    {p : Nat} {b : Binder} {a : Preterm}
    (hb : binders[p]? = some b) (ha : args[p]? = some a) :
    Preterm.FitsBinder sig ctx a b := by
  have hp1 : p < args.length := (List.getElem?_eq_some_iff.mp ha).1
  have hp2 : p < binders.length := (List.getElem?_eq_some_iff.mp hb).1
  have h1 : args[p] = a := by rw [List.getElem?_eq_getElem hp1] at ha; exact Option.some.inj ha
  have h2 : binders[p] = b := by rw [List.getElem?_eq_getElem hp2] at hb; exact Option.some.inj hb
  have := forall₂_getElem hadm.1 hp1 hp2
  rwa [h1, h2] at this

/-- Extract a `¬ Preterm.Occurs x e` disjointness condition from `Substitution.Admissible`. -/
theorem admissible_dv_bound_regular {ctx : Context} (hg : GroundRegular ctx)
    {binders : Context} {args : List Preterm}
    (hadm : Substitution.Admissible leanAlphaTheory.termSignature binders ctx args)
    {i j s_b s_r x : Nat} {deps : Finset Nat} {e : Preterm}
    (hbi : binders[i]? = some (.bound s_b)) (hai : args[i]? = some (.var x))
    (hbj : binders[j]? = some (.regular s_r deps)) (haj : args[j]? = some e)
    (hnot : i ∉ deps) :
    ¬ Preterm.Occurs x e := by
  have hfit_i := admissible_fits_at hadm hbi hai
  cases hfit_i with
  | bound hx =>
      intro hoc
      have hhv := (hasVar_iff_occurs_of_groundRegular hg hx e).mpr hoc
      have hzip_i : (binders.zip args)[i]? = some (.bound s_b, .var x) := getElem?_zip_of_getElem? hbi hai
      have hzip_j : (binders.zip args)[j]? = some (.regular s_r deps, e) := getElem?_zip_of_getElem? hbj haj
      have hmem_i : ((Binder.bound s_b, Preterm.var x), i) ∈ (binders.zip args).zipIdx :=
        List.mem_zipIdx_iff_getElem?.mpr hzip_i
      have hmem_j : ((Binder.regular s_r deps, e), j) ∈ (binders.zip args).zipIdx :=
        List.mem_zipIdx_iff_getElem?.mpr hzip_j
      exact hadm.2 ((.bound s_b, .var x), i) hmem_i s_b x rfl ((.regular s_r deps, e), j) hmem_j
        (by simp [Binder.DependsOn, hnot]) hhv

/-- Extract `x ≠ y` for two distinct bound formals from `Substitution.Admissible`. -/
theorem admissible_dv_bound_bound {ctx : Context} (hg : GroundRegular ctx)
    {binders : Context} {args : List Preterm}
    (hadm : Substitution.Admissible leanAlphaTheory.termSignature binders ctx args)
    {i j s₁ s₂ x y : Nat} (hne : i ≠ j)
    (hbi : binders[i]? = some (.bound s₁)) (hai : args[i]? = some (.var x))
    (hbj : binders[j]? = some (.bound s₂)) (haj : args[j]? = some (.var y)) :
    x ≠ y := by
  have hfit_i := admissible_fits_at hadm hbi hai
  cases hfit_i with
  | bound hx =>
      intro hxy; subst hxy
      have hhv := (hasVar_iff_occurs_of_groundRegular hg hx (.var x)).mpr .var
      have hzip_i : (binders.zip args)[i]? = some (.bound s₁, .var x) := getElem?_zip_of_getElem? hbi hai
      have hzip_j : (binders.zip args)[j]? = some (.bound s₂, .var x) := getElem?_zip_of_getElem? hbj haj
      have hmem_i : ((Binder.bound s₁, Preterm.var x), i) ∈ (binders.zip args).zipIdx :=
        List.mem_zipIdx_iff_getElem?.mpr hzip_i
      have hmem_j : ((Binder.bound s₂, Preterm.var x), j) ∈ (binders.zip args).zipIdx :=
        List.mem_zipIdx_iff_getElem?.mpr hzip_j
      exact hadm.2 ((.bound s₁, .var x), i) hmem_i s₁ x rfl ((.bound s₂, .var x), j) hmem_j
        (by simp [Binder.DependsOn, hne]) hhv

/-- Admissibility for atomic-argument axioms (`index < 48`) weakens cleanly to `extCtx ctx k`. -/
theorem admissible_weakenContext_atomic {ctx : Context} {binders : Context} {args : List Preterm}
    (hall : binders.all (fun b => match b with
      | .bound _ => false
      | .regular s deps => isAtomicSort s && decide (deps = ∅)) = true)
    (hadm : Substitution.Admissible leanAlphaTheory.termSignature binders ctx args) (k : Nat) :
    Substitution.Admissible leanAlphaTheory.termSignature binders (extCtx ctx k) args := by
  refine admissible_zero_bound ?_ ?_
  · intro b hb
    have h1 := List.all_eq_true.mp hall b hb
    cases b with
    | bound _ => simp at h1
    | regular _ _ => rfl
  · have htyped := hadm.1
    clear hall hadm
    induction htyped with
    | nil => exact .nil
    | cons hfit _ ih =>
        refine .cons ?_ ih
        cases hfit with
        | bound hx =>
            have hlt := (List.getElem?_eq_some_iff.mp hx).1
            exact .bound (by rw [extCtx_getElem?_lt hlt]; exact hx)
        | regular ht => exact .regular (ht.weakenContext _)

/-- `InstExprAlpha` yields typing of both endpoints. -/
theorem InstExprAlpha.hasType {ctx : Context} {hyps : List Preterm} {ls : Preterm}
    {ρ : List (Nat × Nat)} {a b : Preterm}
    (h : InstExprAlpha ctx hyps ls ρ a b) :
    LHasType ctx a exprSortIdx ∧ LHasType ctx b exprSortIdx := by
  induction h with
  | var hi hj _ => exact ⟨.var hi, .var hj⟩
  | univ hl₁ hl₂ _ => exact ⟨hasType_mkUniv hl₁, hasType_mkUniv hl₂⟩
  | const hc hxs hys _ => exact ⟨hasType_mkConst hc hxs, hasType_mkConst hc hys⟩
  | app _ _ ihf iha => exact ⟨hasType_mkApp ihf.1 iha.1, hasType_mkApp ihf.2 iha.2⟩
  | lam hx hy _ _ ihA ihb => exact ⟨hasType_mkLam hx ihA.1 ihb.1, hasType_mkLam hy ihA.2 ihb.2⟩
  | pi hx hy _ _ ihA ihb => exact ⟨hasType_mkPi hx ihA.1 ihb.1, hasType_mkPi hy ihA.2 ihb.2⟩

theorem lookupPair_comp_cons {x y z : Nat} {ρ₁ ρ₂ ρ : List (Nat × Nat)}
    (hcomp : ∀ i j k, lookupPair ρ₁ i j → lookupPair ρ₂ j k → lookupPair ρ i k) :
    ∀ i j k, lookupPair ((x, y) :: ρ₁) i j → lookupPair ((y, z) :: ρ₂) j k →
      lookupPair ((x, z) :: ρ) i k := by
  intro i j k h1 h2
  rcases h1 with ⟨rfl, rfl⟩ | ⟨hix, hjy, h1'⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨hyy, _, _⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact absurd rfl hyy
  · rcases h2 with ⟨rfl, _⟩ | ⟨_, hkz, h2'⟩
    · exact absurd rfl hjy
    · exact Or.inr ⟨hix, hkz, hcomp i j k h1' h2'⟩

theorem InstExprAlpha.alpha_left {ctx : Context} {hyps : List Preterm} {ls : Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    {ρ₁ ρ₂ ρ : List (Nat × Nat)} {a₁ a₂ b : Preterm}
    (hcomp : ∀ i j k, lookupPair ρ₁ i j → lookupPair ρ₂ j k → lookupPair ρ i k)
    (hα : LAlphaEqUnder ctx ρ₁ a₁ a₂)
    (hie : InstExprAlpha ctx hyps ls ρ₂ a₂ b) :
    InstExprAlpha ctx hyps ls ρ a₁ b := by
  induction hie generalizing ρ₁ ρ a₁ with
  | @var ρ₂ i j hi hj hlp =>
      generalize heq : Preterm.var i = e at hα
      cases hα with
      | bvar hci hcj hlp1 =>
          cases heq
          rw [hi] at hcj; cases hcj
          exact .var hci hj (hcomp _ _ _ hlp1 hlp)
      | rvar hci _ => cases heq; rw [hi] at hci; cases hci
      | @term _ tid td args₁ args₂ _ _ _ _ _ =>
          cases args₂ using List.reverseRecOn with
          | nil => simp [Preterm.applyArgs] at heq
          | append_singleton xs x => rw [Preterm.applyArgs_append] at heq; simp [Preterm.applyArgs] at heq
  | @univ ρ₂ l₁ l₂ hl₁ hl₂ hd =>
      generalize heq : mkUniv l₁ = e at hα
      cases hα with
      | bvar => simp [mkUniv, Preterm.applyArgs] at heq
      | rvar => simp [mkUniv, Preterm.applyArgs] at heq
      | @term _ tid td args₁ args₂ hsig hl1 hl2 _ hreg =>
          have hinj := applyArgs_term_inj heq
          rcases hinj with ⟨rfl, hargs2⟩
          subst hargs2
          rw [td_univ] at hsig; cases hsig
          rcases args₁ with _ | ⟨l₁', _ | _⟩ <;> simp at hl1
          have hαl : LAlphaEqUnder ctx ρ₁ l₁' l₁ := by
            have := hreg 0 levelSortIdx ∅ l₁' l₁ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
            simpa using this
          have hEq := alphaEqUnder_eq_of_atomic hwf (by decide) hl₁ (alphaEqUnder_symm hαl)
          have hEq' : l₁' = l₁ := hEq.symm
          subst hEq'
          exact .univ hl₁ hl₂ hd
  | @const ρ₂ c xs ys hc hxs hys hd =>
      generalize heq : mkConst c xs = e at hα
      cases hα with
      | bvar => simp [mkConst, Preterm.applyArgs] at heq
      | rvar => simp [mkConst, Preterm.applyArgs] at heq
      | @term _ tid td args₁ args₂ hsig hl1 hl2 _ hreg =>
          have hinj := applyArgs_term_inj heq
          rcases hinj with ⟨rfl, hargs2⟩
          subst hargs2
          rw [td_const] at hsig; cases hsig
          rcases args₁ with _ | ⟨c', _ | ⟨xs', _ | _⟩⟩ <;> simp at hl1
          have hαc : LAlphaEqUnder ctx ρ₁ c' c := by
            have := hreg 0 nameSortIdx ∅ c' c [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
            simpa using this
          have hαxs : LAlphaEqUnder ctx ρ₁ xs' xs := by
            have := hreg 1 levelsSortIdx ∅ xs' xs [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
            simpa using this
          have hEqc : c' = c := (alphaEqUnder_eq_of_atomic hwf (by decide) hc (alphaEqUnder_symm hαc)).symm
          have hEqxs : xs' = xs := (alphaEqUnder_eq_of_atomic hwf (by decide) hxs (alphaEqUnder_symm hαxs)).symm
          subst hEqc; subst hEqxs
          exact .const hc hxs hys hd
  | @app ρ₂ f₁ f₂ u₁ u₂ hf hu ihf ihu =>
      generalize heq : mkApp f₁ u₁ = e at hα
      cases hα with
      | bvar => simp [mkApp, Preterm.applyArgs] at heq
      | rvar => simp [mkApp, Preterm.applyArgs] at heq
      | @term _ tid td args₁ args₂ hsig hl1 hl2 _ hreg =>
          have hinj := applyArgs_term_inj heq
          rcases hinj with ⟨rfl, hargs2⟩
          subst hargs2
          rw [td_app] at hsig; cases hsig
          rcases args₁ with _ | ⟨f₀, _ | ⟨u₀, _ | _⟩⟩ <;> simp at hl1
          have hαf : LAlphaEqUnder ctx ρ₁ f₀ f₁ := by
            have := hreg 0 exprSortIdx ∅ f₀ f₁ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
            simpa using this
          have hαu : LAlphaEqUnder ctx ρ₁ u₀ u₁ := by
            have := hreg 1 exprSortIdx ∅ u₀ u₁ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
            simpa using this
          exact .app (ihf hcomp hαf) (ihu hcomp hαu)
  | @lam ρ₂ x y A₁ A₂ b₁ b₂ hx hy hA hb ihA ihb =>
      generalize heq : mkLam (.var x) A₁ b₁ = e at hα
      cases hα with
      | bvar => simp [mkLam, Preterm.applyArgs] at heq
      | rvar => simp [mkLam, Preterm.applyArgs] at heq
      | @term _ tid td args₁ args₂ hsig hl1 hl2 hbd hreg =>
          have hinj := applyArgs_term_inj heq
          rcases hinj with ⟨rfl, hargs2⟩
          subst hargs2
          rw [td_lam] at hsig; cases hsig
          obtain ⟨x₀, x', hx0, hx', hcx0, _⟩ := hbd 0 exprSortIdx rfl
          rcases args₁ with _ | ⟨a10, _ | ⟨A₀, _ | ⟨b₀, _ | _⟩⟩⟩ <;> simp at hl1
          simp only [List.getElem?_cons_zero, Option.some.injEq, Preterm.var.injEq] at hx0 hx'
          subst hx0; subst hx'
          have hαA : LAlphaEqUnder ctx ρ₁ A₀ A₁ := by
            have := hreg 1 exprSortIdx ∅ A₀ A₁ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
            simpa using this
          have hαb : LAlphaEqUnder ctx ((x₀, x) :: ρ₁) b₀ b₁ := by
            have := hreg 2 exprSortIdx {0} b₀ b₁ [(x₀, x)] rfl rfl rfl (by rw [boundDeps_lam]; rfl)
            simpa using this
          exact .lam hcx0 hy (ihA hcomp hαA) (ihb (lookupPair_comp_cons hcomp) hαb)
  | @pi ρ₂ x y A₁ A₂ b₁ b₂ hx hy hA hb ihA ihb =>
      generalize heq : mkPi (.var x) A₁ b₁ = e at hα
      cases hα with
      | bvar => simp [mkPi, Preterm.applyArgs] at heq
      | rvar => simp [mkPi, Preterm.applyArgs] at heq
      | @term _ tid td args₁ args₂ hsig hl1 hl2 hbd hreg =>
          have hinj := applyArgs_term_inj heq
          rcases hinj with ⟨rfl, hargs2⟩
          subst hargs2
          rw [td_pi] at hsig; cases hsig
          obtain ⟨x₀, x', hx0, hx', hcx0, _⟩ := hbd 0 exprSortIdx rfl
          rcases args₁ with _ | ⟨a10, _ | ⟨A₀, _ | ⟨b₀, _ | _⟩⟩⟩ <;> simp at hl1
          simp only [List.getElem?_cons_zero, Option.some.injEq, Preterm.var.injEq] at hx0 hx'
          subst hx0; subst hx'
          have hαA : LAlphaEqUnder ctx ρ₁ A₀ A₁ := by
            have := hreg 1 exprSortIdx ∅ A₀ A₁ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
            simpa using this
          have hαb : LAlphaEqUnder ctx ((x₀, x) :: ρ₁) b₀ b₁ := by
            have := hreg 2 exprSortIdx {0} b₀ b₁ [(x₀, x)] rfl rfl rfl (by rw [boundDeps_lam]; rfl)
            simpa using this
          exact .pi hcx0 hy (ihA hcomp hαA) (ihb (lookupPair_comp_cons hcomp) hαb)

theorem InstExprAlpha.alpha_right {ctx : Context} {hyps : List Preterm} {ls : Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    {ρ₁ ρ₂ ρ : List (Nat × Nat)} {a b₁ b₂ : Preterm}
    (hcomp : ∀ i j k, lookupPair ρ₁ i j → lookupPair ρ₂ j k → lookupPair ρ i k)
    (hie : InstExprAlpha ctx hyps ls ρ₁ a b₁)
    (hα : LAlphaEqUnder ctx ρ₂ b₁ b₂) :
    InstExprAlpha ctx hyps ls ρ a b₂ := by
  induction hie generalizing ρ₂ ρ b₂ with
  | @var ρ₁ i j hi hj hlp =>
      generalize heq : Preterm.var j = e at hα
      cases hα with
      | bvar hci hcj hlp2 =>
          cases heq
          rw [hj] at hci; cases hci
          exact .var hi hcj (hcomp _ _ _ hlp hlp2)
      | rvar hci _ => cases heq; rw [hj] at hci; cases hci
      | @term _ tid td args₁ args₂ _ _ _ _ _ =>
          cases args₁ using List.reverseRecOn with
          | nil => simp [Preterm.applyArgs] at heq
          | append_singleton xs x => rw [Preterm.applyArgs_append] at heq; simp [Preterm.applyArgs] at heq
  | @univ ρ₁ l₁ l₂ hl₁ hl₂ hd =>
      generalize heq : mkUniv l₂ = e at hα
      cases hα with
      | bvar => simp [mkUniv, Preterm.applyArgs] at heq
      | rvar => simp [mkUniv, Preterm.applyArgs] at heq
      | @term _ tid td args₁ args₂ hsig hl1 hl2 _ hreg =>
          have hinj := applyArgs_term_inj heq
          rcases hinj with ⟨rfl, hargs1⟩
          subst hargs1
          rw [td_univ] at hsig; cases hsig
          rcases args₂ with _ | ⟨l₂', _ | _⟩ <;> simp at hl2
          have hαl : LAlphaEqUnder ctx ρ₂ l₂ l₂' := by
            have := hreg 0 levelSortIdx ∅ l₂ l₂' [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
            simpa using this
          have hEq := alphaEqUnder_eq_of_atomic hwf (by decide) hl₂ hαl
          subst hEq
          exact .univ hl₁ hl₂ hd
  | @const ρ₁ c xs ys hc hxs hys hd =>
      generalize heq : mkConst c ys = e at hα
      cases hα with
      | bvar => simp [mkConst, Preterm.applyArgs] at heq
      | rvar => simp [mkConst, Preterm.applyArgs] at heq
      | @term _ tid td args₁ args₂ hsig hl1 hl2 _ hreg =>
          have hinj := applyArgs_term_inj heq
          rcases hinj with ⟨rfl, hargs1⟩
          subst hargs1
          rw [td_const] at hsig; cases hsig
          rcases args₂ with _ | ⟨c', _ | ⟨ys', _ | _⟩⟩ <;> simp at hl2
          have hαc : LAlphaEqUnder ctx ρ₂ c c' := by
            have := hreg 0 nameSortIdx ∅ c c' [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
            simpa using this
          have hαys : LAlphaEqUnder ctx ρ₂ ys ys' := by
            have := hreg 1 levelsSortIdx ∅ ys ys' [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
            simpa using this
          have hEqc := alphaEqUnder_eq_of_atomic hwf (by decide) hc hαc
          have hEqys := alphaEqUnder_eq_of_atomic hwf (by decide) hys hαys
          subst hEqc; subst hEqys
          exact .const hc hxs hys hd
  | @app ρ₁ f₁ f₂ u₁ u₂ hf hu ihf ihu =>
      generalize heq : mkApp f₂ u₂ = e at hα
      cases hα with
      | bvar => simp [mkApp, Preterm.applyArgs] at heq
      | rvar => simp [mkApp, Preterm.applyArgs] at heq
      | @term _ tid td args₁ args₂ hsig hl1 hl2 _ hreg =>
          have hinj := applyArgs_term_inj heq
          rcases hinj with ⟨rfl, hargs1⟩
          subst hargs1
          rw [td_app] at hsig; cases hsig
          rcases args₂ with _ | ⟨f₃, _ | ⟨u₃, _ | _⟩⟩ <;> simp at hl2
          have hαf : LAlphaEqUnder ctx ρ₂ f₂ f₃ := by
            have := hreg 0 exprSortIdx ∅ f₂ f₃ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
            simpa using this
          have hαu : LAlphaEqUnder ctx ρ₂ u₂ u₃ := by
            have := hreg 1 exprSortIdx ∅ u₂ u₃ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
            simpa using this
          exact .app (ihf hcomp hαf) (ihu hcomp hαu)
  | @lam ρ₁ x y A₁ A₂ b₁ b₂_in hx hy hA hb ihA ihb =>
      generalize heq : mkLam (.var y) A₂ b₂_in = e at hα
      cases hα with
      | bvar => simp [mkLam, Preterm.applyArgs] at heq
      | rvar => simp [mkLam, Preterm.applyArgs] at heq
      | @term _ tid td args₁ args₂ hsig hl1 hl2 hbd hreg =>
          have hinj := applyArgs_term_inj heq
          rcases hinj with ⟨rfl, hargs1⟩
          subst hargs1
          rw [td_lam] at hsig; cases hsig
          obtain ⟨y', z, hy', hz, _, hcz⟩ := hbd 0 exprSortIdx rfl
          rcases args₂ with _ | ⟨a20, _ | ⟨A₃, _ | ⟨b₃, _ | _⟩⟩⟩ <;> simp at hl2
          simp only [List.getElem?_cons_zero, Option.some.injEq, Preterm.var.injEq] at hy' hz
          subst hy'; subst hz
          have hαA : LAlphaEqUnder ctx ρ₂ A₂ A₃ := by
            have := hreg 1 exprSortIdx ∅ A₂ A₃ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
            simpa using this
          have hαb : LAlphaEqUnder ctx ((y, z) :: ρ₂) b₂_in b₃ := by
            have := hreg 2 exprSortIdx {0} b₂_in b₃ [(y, z)] rfl rfl rfl (by rw [boundDeps_lam]; rfl)
            simpa using this
          exact .lam hx hcz (ihA hcomp hαA) (ihb (lookupPair_comp_cons hcomp) hαb)
  | @pi ρ₁ x y A₁ A₂ b₁ b₂_in hx hy hA hb ihA ihb =>
      generalize heq : mkPi (.var y) A₂ b₂_in = e at hα
      cases hα with
      | bvar => simp [mkPi, Preterm.applyArgs] at heq
      | rvar => simp [mkPi, Preterm.applyArgs] at heq
      | @term _ tid td args₁ args₂ hsig hl1 hl2 hbd hreg =>
          have hinj := applyArgs_term_inj heq
          rcases hinj with ⟨rfl, hargs1⟩
          subst hargs1
          rw [td_pi] at hsig; cases hsig
          obtain ⟨y', z, hy', hz, _, hcz⟩ := hbd 0 exprSortIdx rfl
          rcases args₂ with _ | ⟨a20, _ | ⟨A₃, _ | ⟨b₃, _ | _⟩⟩⟩ <;> simp at hl2
          simp only [List.getElem?_cons_zero, Option.some.injEq, Preterm.var.injEq] at hy' hz
          subst hy'; subst hz
          have hαA : LAlphaEqUnder ctx ρ₂ A₂ A₃ := by
            have := hreg 1 exprSortIdx ∅ A₂ A₃ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
            simpa using this
          have hαb : LAlphaEqUnder ctx ((y, z) :: ρ₂) b₂_in b₃ := by
            have := hreg 2 exprSortIdx {0} b₂_in b₃ [(y, z)] rfl rfl rfl (by rw [boundDeps_lam]; rfl)
            simpa using this
          exact .pi hx hcz (ihA hcomp hαA) (ihb (lookupPair_comp_cons hcomp) hαb)

theorem InstExprAlpha.peelDummy {ctx : Context} {hyps : List Preterm} {ls : Preterm}
    {ρ : List (Nat × Nat)} {a b : Preterm}
    (hie : InstExprAlpha (extCtx ctx 1) hyps ls ρ a b)
    (hva : Preterm.VarsBelow ctx.length a) (hvb : Preterm.VarsBelow ctx.length b) :
    InstExprAlpha ctx hyps ls ρ a b := by
  induction hie with
  | var hi hj hlp =>
      have h1 : _ < ctx.length := hva
      have h2 : _ < ctx.length := hvb
      rw [extCtx_getElem?_lt h1] at hi
      rw [extCtx_getElem?_lt h2] at hj
      exact .var hi hj hlp
  | univ hl₁ hl₂ hd =>
      obtain ⟨k, dk⟩ := hd
      rw [extCtx_add] at dk
      exact .univ (hasType_dropExt hl₁ hva.2) (hasType_dropExt hl₂ hvb.2) ⟨1 + k, dk⟩
  | const hc hxs hys hd =>
      obtain ⟨k, dk⟩ := hd
      rw [extCtx_add] at dk
      exact .const (hasType_dropExt hc hva.1.2) (hasType_dropExt hxs hva.2)
        (hasType_dropExt hys hvb.2) ⟨1 + k, dk⟩
  | app _ _ ihf iha =>
      exact .app (ihf hva.1.2 hvb.1.2) (iha hva.2 hvb.2)
  | lam hx hy _ _ ihA ihb =>
      have h1 : _ < ctx.length := hva.1.1.2
      have h2 : _ < ctx.length := hvb.1.1.2
      rw [extCtx_getElem?_lt h1] at hx
      rw [extCtx_getElem?_lt h2] at hy
      exact .lam hx hy (ihA hva.1.2 hvb.1.2) (ihb hva.2 hvb.2)
  | pi hx hy _ _ ihA ihb =>
      have h1 : _ < ctx.length := hva.1.1.2
      have h2 : _ < ctx.length := hvb.1.1.2
      rw [extCtx_getElem?_lt h1] at hx
      rw [extCtx_getElem?_lt h2] at hy
      exact .pi hx hy (ihA hva.1.2 hvb.1.2) (ihb hva.2 hvb.2)

/-- Realize any `InstExprAlpha` judgment whose LHS satisfies `InstReady ctx a` into a literal
`Kernel.Derives` proof of `instExpr ls a b'` for an alpha-equivalent `b'`. -/
theorem InstExprAlpha.realize {ctx : Context} {hyps : List Preterm} {ls : Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    (hls : LHasType ctx ls levelsSortIdx)
    {ρ : List (Nat × Nat)} {a b : Preterm}
    (hr : InstReady ctx a) (hie : InstExprAlpha ctx hyps ls ρ a b) :
    ∃ b', LHasType ctx b' exprSortIdx ∧
      LAlphaEqUnder ctx ρ b' b ∧
      (∀ v, ctx[v]? = some (.bound exprSortIdx) → Preterm.Occurs v b' → Preterm.Occurs v a) ∧
      ∃ k, LDerives (extCtx ctx k) hyps (mkInstExpr ls a b') := by
  induction hie with
  | @var ρ i j hi hj hlp =>
      refine ⟨.var i, .var hi, .bvar hi hj hlp, fun _ _ hoc => hoc, 0, ?_⟩
      simpa [extCtx_zero] using derives_instVar hwf hg hi hls
  | @univ ρ l₁ l₂ hl₁ hl₂ hd =>
      obtain ⟨k, dk⟩ := hd
      refine ⟨mkUniv l₂, hasType_mkUniv hl₂, ?_, ?_, k, ?_⟩
      · refine .term td_univ rfl rfl (fun p s hp => by
          rcases p with _ | p <;> simp at hp) ?_
        intro p s deps a₁ a₂ pairs hp ha1 ha2 hext
        rcases p with _ | p
        · simp only [List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
          obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
          have hpairs : pairs = [] := by
            simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; exact hext.symm
          subst hpairs
          simpa using alphaEqUnder_refl_of_atomic hwf hg (by decide) hl₂
        · simp at hp
      · intro v hv hoc
        cases hoc with
        | function hf => cases hf
        | argument hl => exact absurd hl (atomic_not_occurs_bound hwf (by decide) hl₂ hv)
      · exact derives_instSort (hls.weakenContext _) (hl₁.weakenContext _) (hl₂.weakenContext _) dk
  | @const ρ c xs ys hc hxs hys hd =>
      obtain ⟨k, dk⟩ := hd
      refine ⟨mkConst c ys, hasType_mkConst hc hys, ?_, ?_, k, ?_⟩
      · refine .term td_const rfl rfl (fun p s hp => by
          rcases p with _ | _ | p <;> simp at hp) ?_
        intro p s deps a₁ a₂ pairs hp ha1 ha2 hext
        rcases p with _ | _ | p
        · simp only [List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
          obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
          have hpairs : pairs = [] := by
            simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; exact hext.symm
          subst hpairs
          simpa using alphaEqUnder_refl_of_atomic hwf hg (by decide) hc
        · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Binder.regular.injEq] at hp ha1 ha2
          obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
          have hpairs : pairs = [] := by
            simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; exact hext.symm
          subst hpairs
          simpa using alphaEqUnder_refl_of_atomic hwf hg (by decide) hys
        · simp at hp
      · intro v hv hoc
        cases hoc with
        | function hf =>
            cases hf with
            | function h0 => cases h0
            | argument hc' => exact absurd hc' (atomic_not_occurs_bound hwf (by decide) hc hv)
        | argument hys' => exact absurd hys' (atomic_not_occurs_bound hwf (by decide) hys hv)
      · exact derives_instConst (hls.weakenContext _) (hc.weakenContext _)
          (hxs.weakenContext _) (hys.weakenContext _) dk
  | @app ρ f₁ f₂ a₁ a₂ hf ha ihf iha =>
      cases hr with
      | app hrf hra =>
          obtain ⟨f', htf', hαf', hoccf', kf, df⟩ := ihf hrf
          obtain ⟨a', hta', hαa', hocca', ka, da⟩ := iha hra
          refine ⟨mkApp f' a', hasType_mkApp htf' hta', ?_, ?_, max kf ka, ?_⟩
          · refine .term td_app rfl rfl (fun p s hp => by
              rcases p with _ | _ | p <;> simp at hp) ?_
            intro p s deps u₁ u₂ pairs hp hu1 hu2 hext
            rcases p with _ | _ | p
            · simp only [List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp hu1 hu2
              obtain ⟨rfl, rfl⟩ := hp; subst hu1; subst hu2
              have hpairs : pairs = [] := by
                simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; exact hext.symm
              subst hpairs; simpa using hαf'
            · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
                Binder.regular.injEq] at hp hu1 hu2
              obtain ⟨rfl, rfl⟩ := hp; subst hu1; subst hu2
              have hpairs : pairs = [] := by
                simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; exact hext.symm
              subst hpairs; simpa using hαa'
            · simp at hp
          · intro v hv hoc
            cases hoc with
            | function hf0 =>
                cases hf0 with
                | function h0 => cases h0
                | argument hf1 => exact .function (.argument (hoccf' v hv hf1))
            | argument ha1 => exact .argument (hocca' v hv ha1)
          · exact derives_instApp (hls.weakenContext _) (hrf.hasType.weakenContext _)
              (htf'.weakenContext _) (hra.hasType.weakenContext _) (hta'.weakenContext _)
              (extCtx_derives_mono (Nat.le_max_left _ _) df)
              (extCtx_derives_mono (Nat.le_max_right _ _) da)
  | @lam ρ x y A₁ A₂ b₁ b₂ hx hy hA hb ihA ihb =>
      cases hr with
      | lam _ hnxA hrA hrb =>
          obtain ⟨A', htA', hαA', hoccA', kA, dA⟩ := ihA hrA
          obtain ⟨b', htb', hαb', hoccb', kb, db⟩ := ihb hrb
          have hnxA' : ¬ Preterm.Occurs x A' := fun hoc => hnxA (hoccA' x hx hoc)
          let k := max kA kb
          refine ⟨mkLam (.var x) A' b', hasType_mkLam hx htA' htb', ?_, ?_, k, ?_⟩
          · refine .term td_lam rfl rfl (fun p s hp => by
              rcases p with _ | _ | _ | p <;> simp at hp
              subst hp; exact ⟨x, y, rfl, rfl, hx, hy⟩) ?_
            intro p s deps u₁ u₂ pairs hp hu1 hu2 hext
            rcases p with _ | _ | _ | p
            · simp at hp
            · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
                Binder.regular.injEq] at hp hu1 hu2
              obtain ⟨rfl, rfl⟩ := hp; subst hu1; subst hu2
              have hpairs : pairs = [] := by
                simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; exact hext.symm
              subst hpairs; simpa using hαA'
            · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
                Binder.regular.injEq] at hp hu1 hu2
              obtain ⟨rfl, rfl⟩ := hp; subst hu1; subst hu2
              have hpairs : pairs = [(x, y)] := by
                rw [boundDeps_lam] at hext; simp [extractBoundPairs] at hext; exact hext.symm
              subst hpairs; simpa using hαb'
            · simp at hp
          · intro v hv hoc
            cases hoc with
            | function hf1 =>
                cases hf1 with
                | function hf2 =>
                    cases hf2 with
                    | function h0 => cases h0
                    | argument hx' => exact .function (.function (.argument hx'))
                | argument hA0 => exact .function (.argument (hoccA' v hv hA0))
            | argument hb0 => exact .argument (hoccb' v hv hb0)
          · have hxk : (extCtx ctx k)[x]? = some (.bound exprSortIdx) := by
              rw [extCtx_getElem?_lt (List.getElem?_eq_some_iff.mp hx).1]; exact hx
            exact derives_instLam (extCtx_wellFormed hwf k) (extCtx_groundRegular hg k) hxk
              (hls.weakenContext _) (hrA.hasType.weakenContext _) (htA'.weakenContext _)
              (hrb.hasType.weakenContext _) (htb'.weakenContext _) hnxA hnxA'
              (extCtx_derives_mono (Nat.le_max_left _ _) dA)
              (extCtx_derives_mono (Nat.le_max_right _ _) db)
  | @pi ρ x y A₁ A₂ b₁ b₂ hx hy hA hb ihA ihb =>
      cases hr with
      | pi _ hnxA hrA hrb =>
          obtain ⟨A', htA', hαA', hoccA', kA, dA⟩ := ihA hrA
          obtain ⟨b', htb', hαb', hoccb', kb, db⟩ := ihb hrb
          have hnxA' : ¬ Preterm.Occurs x A' := fun hoc => hnxA (hoccA' x hx hoc)
          let k := max kA kb
          refine ⟨mkPi (.var x) A' b', hasType_mkPi hx htA' htb', ?_, ?_, k, ?_⟩
          · refine .term td_pi rfl rfl (fun p s hp => by
              rcases p with _ | _ | _ | p <;> simp at hp
              subst hp; exact ⟨x, y, rfl, rfl, hx, hy⟩) ?_
            intro p s deps u₁ u₂ pairs hp hu1 hu2 hext
            rcases p with _ | _ | _ | p
            · simp at hp
            · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
                Binder.regular.injEq] at hp hu1 hu2
              obtain ⟨rfl, rfl⟩ := hp; subst hu1; subst hu2
              have hpairs : pairs = [] := by
                simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; exact hext.symm
              subst hpairs; simpa using hαA'
            · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
                Binder.regular.injEq] at hp hu1 hu2
              obtain ⟨rfl, rfl⟩ := hp; subst hu1; subst hu2
              have hpairs : pairs = [(x, y)] := by
                rw [boundDeps_lam] at hext; simp [extractBoundPairs] at hext; exact hext.symm
              subst hpairs; simpa using hαb'
            · simp at hp
          · intro v hv hoc
            cases hoc with
            | function hf1 =>
                cases hf1 with
                | function hf2 =>
                    cases hf2 with
                    | function h0 => cases h0
                    | argument hx' => exact .function (.function (.argument hx'))
                | argument hA0 => exact .function (.argument (hoccA' v hv hA0))
            | argument hb0 => exact .argument (hoccb' v hv hb0)
          · have hxk : (extCtx ctx k)[x]? = some (.bound exprSortIdx) := by
              rw [extCtx_getElem?_lt (List.getElem?_eq_some_iff.mp hx).1]; exact hx
            exact derives_instPi (extCtx_wellFormed hwf k) (extCtx_groundRegular hg k) hxk
              (hls.weakenContext _) (hrA.hasType.weakenContext _) (htA'.weakenContext _)
              (hrb.hasType.weakenContext _) (htb'.weakenContext _) hnxA hnxA'
              (extCtx_derives_mono (Nat.le_max_left _ _) dA)
              (extCtx_derives_mono (Nat.le_max_right _ _) db)

/-! ### `SubstRel` lemmas -/

theorem boundDeps_subst :
    boundDeps [.bound exprSortIdx, .regular exprSortIdx ∅,
      .regular exprSortIdx {0}, .regular exprSortIdx ∅] {0} = [0] := by
  decide

/-- Renaming a variable `y` to a fresh variable `dB` before canonicalizing matches binding `y`
directly at `env₂`. -/
theorem canonAt_replaceVar_var {y dB : Nat} {d : Nat} {env₁ env₂ : List (Nat × Nat)} {e : Preterm}
    (hndB : ¬ Preterm.Occurs dB e)
    (hmatch : ∀ i, i ≠ dB → substEnv env₁ (if i == y then dB else i) = substEnv env₂ i) :
    canonAt d env₁ (replaceVar y (.var dB) e) = canonAt d env₂ e := by
  induction d, env₂, e using canonAt.induct generalizing env₁ with
  | case1 d env₂ i =>
      have hne : i ≠ dB := fun h => hndB (h ▸ .var)
      by_cases hiy : i = y
      · subst hiy
        simpa [replaceVar, canonAt_var] using hmatch i hne
      · simpa [replaceVar, hiy, canonAt_var] using hmatch i hne
  | case2 _ _ _ => rfl
  | case3 d env₂ tid x A a hlp ihA iha =>
      have hnx : x ≠ dB := fun h => hndB (h ▸ .function (.function (.argument .var)))
      have hnA : ¬ Preterm.Occurs dB A := fun h => hndB (.function (.argument h))
      have hna : ¬ Preterm.Occurs dB a := fun h => hndB (.argument h)
      have hrep : replaceVar y (.var dB) (Preterm.app (Preterm.app (Preterm.app (Preterm.term tid) (Preterm.var x)) A) a) =
          Preterm.app (Preterm.app (Preterm.app (Preterm.term tid) (Preterm.var (if x == y then dB else x)))
            (replaceVar y (.var dB) A)) (replaceVar y (.var dB) a) := by
        by_cases hxy : x = y <;> simp [replaceVar, hxy]
      rw [hrep]
      simp only [canonAt, hlp, ↓reduceIte, Preterm.applyArgs]
      rw [ihA hnA hmatch]
      have hbody := iha (env₁ := ((if x == y then dB else x), d) :: env₁) hna (by
        intro i hidB
        by_cases hix : i = x
        · subst hix; simp [substEnv]
        · have hne1 : (if i == y then dB else i) ≠ (if x == y then dB else x) := by
            by_cases hiy : i = y
            · by_cases hxy : x = y
              · exact absurd (hiy.trans hxy.symm) hix
              · simp [hiy, hxy, hnx.symm]
            · by_cases hxy : x = y
              · simp [hiy, hxy, hidB]
              · simp [hiy, hxy, hix]
          simp only [substEnv, beq_iff_eq, hix, ↓reduceIte]
          simp only [beq_iff_eq] at hne1
          rw [ite_eq_right (fun h => absurd h hne1)]
          simpa [beq_iff_eq] using hmatch i hidB)
      rw [hbody]
  | case4 d env₂ tid x A a hlp ihA iha =>
      have hnx : x ≠ dB := fun h => hndB (h ▸ .function (.function (.argument .var)))
      have hnA : ¬ Preterm.Occurs dB A := fun h => hndB (.function (.argument h))
      have hna : ¬ Preterm.Occurs dB a := fun h => hndB (.argument h)
      have hrep : replaceVar y (.var dB) (Preterm.app (Preterm.app (Preterm.app (Preterm.term tid) (Preterm.var x)) A) a) =
          Preterm.app (Preterm.app (Preterm.app (Preterm.term tid) (Preterm.var (if x == y then dB else x)))
            (replaceVar y (.var dB) A)) (replaceVar y (.var dB) a) := by
        by_cases hxy : x = y <;> simp [replaceVar, hxy]
      rw [hrep]
      simp only [canonAt, hlp, ↓reduceIte]
      rw [hmatch x hnx, ihA hnA hmatch, iha hna hmatch]
  | case5 d env₂ f a hnot ihf iha =>
      have hnf : ¬ Preterm.Occurs dB f := fun h => hndB (.function h)
      have hna : ¬ Preterm.Occurs dB a := fun h => hndB (.argument h)
      have hnot' : ∀ tid x A, replaceVar y (.var dB) f ≠ ((Preterm.term tid).app (.var x)).app A := by
        intro tid x A heq
        cases f with
        | var i =>
            by_cases hiy : i = y <;> simp [replaceVar, hiy] at heq
        | term _ => simp [replaceVar] at heq
        | app f1 a1 =>
            simp only [replaceVar, Preterm.app.injEq] at heq
            cases f1 with
            | var i =>
                by_cases hiy : i = y <;> simp [replaceVar, hiy] at heq
            | term _ => simp [replaceVar] at heq
            | app f2 a2 =>
                simp only [replaceVar, Preterm.app.injEq] at heq
                cases f2 with
                | var i =>
                    by_cases hiy : i = y <;> simp [replaceVar, hiy] at heq
                | app _ _ => simp [replaceVar] at heq
                | term tid0 =>
                    simp only [replaceVar, Preterm.term.injEq] at heq
                    cases a2 with
                    | term _ | app _ _ => simp [replaceVar] at heq
                    | var x0 => exact hnot tid0 x0 a1 rfl
      have hrew : ∀ (e1 e2 : Preterm) (env : List (Nat × Nat)),
          (∀ tid x A, e1 ≠ ((Preterm.term tid).app (.var x)).app A) →
          canonAt d env (.app e1 e2) = .app (canonAt d env e1) (canonAt d env e2) := by
        intro e1 e2 env hno
        cases e1 with
        | var _ | term _ => rfl
        | app f1 a1 =>
            cases f1 with
            | var _ | term _ => rfl
            | app f2 a2 =>
                cases f2 with
                | var _ | app _ _ => rfl
                | term tid =>
                    cases a2 with
                    | term _ | app _ _ => rfl
                    | var x => exact absurd rfl (hno tid x a1)
      simp only [replaceVar]
      rw [hrew _ _ env₁ hnot', hrew _ _ env₂ hnot, ihf hnf hmatch, iha hna hmatch]

/-- If `v` occurs in neither `a` nor `e`, then `v` does not occur in `replaceVar x a e`. -/
theorem not_occurs_replaceVar {x v : Nat} {a e : Preterm}
    (hna : ¬ Preterm.Occurs v a) (hne : ¬ Preterm.Occurs v e) :
    ¬ Preterm.Occurs v (replaceVar x a e) := by
  induction e with
  | var i =>
      by_cases hix : i = x
      · subst hix; simpa [replaceVar] using hna
      · simpa [replaceVar, hix] using hne
  | term _ => simp [replaceVar]; intro h; cases h
  | app f u ihf ihu =>
      simp only [replaceVar]
      intro hoc
      cases hoc with
      | function hf => exact ihf (fun h => hne (.function h)) hf
      | argument hu => exact ihu (fun h => hne (.argument h)) hu

/-- Exact syntactic invariance of `replaceVar x a' (canonAt dB [] b)` under one-binder
alpha-equivalence `AlphaEqUnder leanAlphaTheory ctx [(x₁, x₂)] b₁ b₂`. -/
theorem replaceVar_canonAt_eq_of_alphaEqUnder_one {ctx : Context}
    {x₁ x₂ dB : Nat} {a' b₁ b₂ : Preterm}
    (hns : NoSubst b₁)
    (hcx1 : ctx[x₁]? = some (.bound exprSortIdx)) (hcx2 : ctx[x₂]? = some (.bound exprSortIdx))
    (hx1 : x₁ < dB) (hx2 : x₂ < dB)
    (hα : LAlphaEqUnder ctx [(x₁, x₂)] b₁ b₂) :
    replaceVar x₁ a' (canonAt dB [] b₁) = replaceVar x₂ a' (canonAt dB [] b₂) := by
  suffices ∀ {d : Nat} {ρ env₁ env₂ : List (Nat × Nat)} {e₁ e₂ : Preterm},
      dB ≤ d → NoSubst e₁ →
      (∀ p ∈ env₁, ∃ s, ctx[p.1]? = some (.bound s)) →
      (∀ p ∈ env₂, ∃ s, ctx[p.1]? = some (.bound s)) →
      (∀ i j, lookupPair ρ i j →
        replaceVar x₁ a' (.var (substEnv env₁ i)) = replaceVar x₂ a' (.var (substEnv env₂ j))) →
      LAlphaEqUnder ctx ρ e₁ e₂ →
      replaceVar x₁ a' (canonAt d env₁ e₁) = replaceVar x₂ a' (canonAt d env₂ e₂) by
    refine this (Nat.le_refl dB) hns (fun _ h => by simp at h) (fun _ h => by simp at h) ?_ hα
    intro i j hlp
    rcases hlp with ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩
    · simp [substEnv, replaceVar]
    · cases h3; simp [substEnv, replaceVar, h1, h2]
  intro d ρ env₁ env₂ e₁ e₂ hd hns henv₁ henv₂ hmatch hα
  induction hα generalizing d env₁ env₂ with
  | bvar _ _ hlp =>
      simp only [canonAt_var]
      exact hmatch _ _ hlp
  | @rvar ρ i s deps hi _ =>
      have hnot : ∀ (env : List (Nat × Nat)),
          (∀ p ∈ env, ∃ s', ctx[p.1]? = some (.bound s')) → substEnv env i = i := by
        intro env he
        induction env with
        | nil => rfl
        | cons p rest ihE =>
            have hne : i ≠ p.1 := by
              intro hEq; subst hEq
              obtain ⟨_, hb⟩ := he p List.mem_cons_self
              rw [hi] at hb; cases hb
            simp only [substEnv, beq_iff_eq, hne, ↓reduceIte]
            exact ihE (fun q hq => he q (List.mem_cons_of_mem _ hq))
      have hne1 : i ≠ x₁ := fun h => by subst h; rw [hi] at hcx1; cases hcx1
      have hne2 : i ≠ x₂ := fun h => by subst h; rw [hi] at hcx2; cases hcx2
      simp only [canonAt_var, hnot env₁ henv₁, hnot env₂ henv₂, replaceVar, beq_iff_eq, hne1, hne2, ↓reduceIte]
  | @term ρ tid td args₁ args₂ hsig hl1 hl2 hb hreg ih =>
      obtain ⟨hneSubst, hnsArgs⟩ := noSubst_applyArgs.mp hns
      by_cases hlam : tid = lamTermIdx
      · subst hlam
        rw [td_lam] at hsig; cases hsig
        obtain ⟨u₁, u₂, hu1, hu2, hcu1, hcu2⟩ := hb 0 exprSortIdx rfl
        rcases args₁ with _ | ⟨a10, _ | ⟨a11, _ | ⟨a12, _ | _⟩⟩⟩ <;> simp at hl1
        rcases args₂ with _ | ⟨a20, _ | ⟨a21, _ | ⟨a22, _ | _⟩⟩⟩ <;> simp at hl2
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hu1 hu2
        subst hu1; subst hu2
        change replaceVar x₁ a' (canonAt d env₁ (mkLam (.var u₁) a11 a12)) =
          replaceVar x₂ a' (canonAt d env₂ (mkLam (.var u₂) a21 a22))
        rw [canonAt_mkLam, canonAt_mkLam]
        have hdx1 : d ≠ x₁ := by omega
        have hdx2 : d ≠ x₂ := by omega
        simp only [mkLam, Preterm.applyArgs, replaceVar, beq_iff_eq, hdx1, hdx2, ↓reduceIte]
        have hA := ih 1 exprSortIdx ∅ a11 a21 [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
          (d := d + 1) (env₁ := env₁) (env₂ := env₂) (by omega) (hnsArgs a11 (by simp)) henv₁ henv₂ hmatch
        have hB := ih 2 exprSortIdx {0} a12 a22 [(u₁, u₂)] rfl rfl rfl (by rw [boundDeps_lam]; rfl)
          (d := d + 1) (env₁ := (u₁, d) :: env₁) (env₂ := (u₂, d) :: env₂)
          (by omega) (hnsArgs a12 (by simp))
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact ⟨exprSortIdx, hcu1⟩; exact henv₁ p hp')
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact ⟨exprSortIdx, hcu2⟩; exact henv₂ p hp')
          (fun i j hlp => by
            rcases hlp with ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩
            · simp [substEnv, replaceVar, hdx1, hdx2]
            · simp only [substEnv, beq_iff_eq, h1, h2, ↓reduceIte]
              exact hmatch i j h3)
        rw [hA, hB]
      · by_cases hpi : tid = piTermIdx
        · subst hpi
          rw [td_pi] at hsig; cases hsig
          obtain ⟨u₁, u₂, hu1, hu2, hcu1, hcu2⟩ := hb 0 exprSortIdx rfl
          rcases args₁ with _ | ⟨a10, _ | ⟨a11, _ | ⟨a12, _ | _⟩⟩⟩ <;> simp at hl1
          rcases args₂ with _ | ⟨a20, _ | ⟨a21, _ | ⟨a22, _ | _⟩⟩⟩ <;> simp at hl2
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hu1 hu2
          subst hu1; subst hu2
          change replaceVar x₁ a' (canonAt d env₁ (mkPi (.var u₁) a11 a12)) =
            replaceVar x₂ a' (canonAt d env₂ (mkPi (.var u₂) a21 a22))
          rw [canonAt_mkPi, canonAt_mkPi]
          have hdx1 : d ≠ x₁ := by omega
          have hdx2 : d ≠ x₂ := by omega
          simp only [mkPi, Preterm.applyArgs, replaceVar, beq_iff_eq, hdx1, hdx2, ↓reduceIte]
          have hA := ih 1 exprSortIdx ∅ a11 a21 [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
            (d := d + 1) (env₁ := env₁) (env₂ := env₂) (by omega) (hnsArgs a11 (by simp)) henv₁ henv₂ hmatch
          have hB := ih 2 exprSortIdx {0} a12 a22 [(u₁, u₂)] rfl rfl rfl (by rw [boundDeps_lam]; rfl)
            (d := d + 1) (env₁ := (u₁, d) :: env₁) (env₂ := (u₂, d) :: env₂)
            (by omega) (hnsArgs a12 (by simp))
            (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact ⟨exprSortIdx, hcu1⟩; exact henv₁ p hp')
            (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact ⟨exprSortIdx, hcu2⟩; exact henv₂ p hp')
            (fun i j hlp => by
              rcases hlp with ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩
              · simp [substEnv, replaceVar, hdx1, hdx2]
              · simp only [substEnv, beq_iff_eq, h1, h2, ↓reduceIte]
                exact hmatch i j h3)
          rw [hA, hB]
        · have hall := leanAlpha_bound_terms_only (tid, td) (list_lookup_mem hsig) hlam hpi hneSubst
          have hrepApply : ∀ x u (xs : List Preterm),
              replaceVar x u (Preterm.applyArgs (.term tid) xs) =
                Preterm.applyArgs (.term tid) (xs.map (replaceVar x u)) := by
            intro x u xs
            induction xs using List.reverseRecOn with
            | nil => rfl
            | append_singleton ys y ihy =>
                rw [Preterm.applyArgs_append, List.map_append, Preterm.applyArgs_append]
                simp [Preterm.applyArgs, replaceVar, ihy]
          rw [canonAt_applyArgs_of_ne hlam hpi, canonAt_applyArgs_of_ne hlam hpi,
            hrepApply, hrepApply]
          congr 1
          apply List.ext_getElem (by simp; omega)
          intro p hp1 hp2
          simp only [List.getElem_map]
          have hp1' : p < args₁.length := by simpa using hp1
          have hp2' : p < args₂.length := by simpa using hp2
          have hpTd : p < td.arguments.length := by omega
          have hbOk := List.all_eq_true.mp hall td.arguments[p] (List.getElem_mem hpTd)
          cases hbp : td.arguments[p] with
          | bound _ => rw [hbp] at hbOk; simp at hbOk
          | regular sa deps =>
              rw [hbp] at hbOk; simp only [decide_eq_true_eq] at hbOk; subst hbOk
              exact ih p sa ∅ args₁[p] args₂[p] [] (by rw [List.getElem?_eq_getElem hpTd, hbp])
                (List.getElem?_eq_getElem hp1') (List.getElem?_eq_getElem hp2')
                (by simp [boundDeps, extractBoundPairs]) hd
                (hnsArgs args₁[p] (List.getElem_mem hp1')) henv₁ henv₂ hmatch

/-- `AlphaEqUnder` preserves `binderDepthOf` on `NoSubst` expressions. -/
theorem binderDepthOf_eq_of_alphaEqUnder {ctx : Context} {ρ : List (Nat × Nat)} {e₁ e₂ : Preterm}
    (hns : NoSubst e₁) (hα : LAlphaEqUnder ctx ρ e₁ e₂) :
    binderDepthOf e₁ = binderDepthOf e₂ := by
  induction hα with
  | bvar _ _ _ => rfl
  | rvar _ _ => rfl
  | @term ρ tid td args₁ args₂ hsig hl1 hl2 hb hreg ih =>
      obtain ⟨hneSubst, hnsArgs⟩ := noSubst_applyArgs.mp hns
      by_cases hlam : tid = lamTermIdx
      · subst hlam; rw [td_lam] at hsig; cases hsig
        obtain ⟨u₁, u₂, hu1, hu2, _, _⟩ := hb 0 exprSortIdx rfl
        rcases args₁ with _ | ⟨a10, _ | ⟨a11, _ | ⟨a12, _ | _⟩⟩⟩ <;> simp at hl1
        rcases args₂ with _ | ⟨a20, _ | ⟨a21, _ | ⟨a22, _ | _⟩⟩⟩ <;> simp at hl2
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hu1 hu2
        subst hu1; subst hu2
        change binderDepthOf (mkLam (.var u₁) a11 a12) = binderDepthOf (mkLam (.var u₂) a21 a22)
        rw [binderDepthOf_mkLam, binderDepthOf_mkLam,
          ih 1 exprSortIdx ∅ a11 a21 [] rfl rfl rfl (by simp [boundDeps, extractBoundPairs])
            (hnsArgs a11 (by simp)),
          ih 2 exprSortIdx {0} a12 a22 [(u₁, u₂)] rfl rfl rfl (by rw [boundDeps_lam]; rfl)
            (hnsArgs a12 (by simp))]
      · by_cases hpi : tid = piTermIdx
        · subst hpi; rw [td_pi] at hsig; cases hsig
          obtain ⟨u₁, u₂, hu1, hu2, _, _⟩ := hb 0 exprSortIdx rfl
          rcases args₁ with _ | ⟨a10, _ | ⟨a11, _ | ⟨a12, _ | _⟩⟩⟩ <;> simp at hl1
          rcases args₂ with _ | ⟨a20, _ | ⟨a21, _ | ⟨a22, _ | _⟩⟩⟩ <;> simp at hl2
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hu1 hu2
          subst hu1; subst hu2
          change binderDepthOf (mkPi (.var u₁) a11 a12) = binderDepthOf (mkPi (.var u₂) a21 a22)
          rw [binderDepthOf_mkPi, binderDepthOf_mkPi,
            ih 1 exprSortIdx ∅ a11 a21 [] rfl rfl rfl (by simp [boundDeps, extractBoundPairs])
              (hnsArgs a11 (by simp)),
            ih 2 exprSortIdx {0} a12 a22 [(u₁, u₂)] rfl rfl rfl (by rw [boundDeps_lam]; rfl)
              (hnsArgs a12 (by simp))]
        · have hall := leanAlpha_bound_terms_only (tid, td) (list_lookup_mem hsig) hlam hpi hneSubst
          have hbdApply : ∀ (xs : List Preterm),
              binderDepthOf (Preterm.applyArgs (.term tid) xs) =
                xs.foldl (fun acc x => max acc (binderDepthOf x)) 0 := by
            intro xs
            induction xs using List.reverseRecOn with
            | nil => rfl
            | append_singleton ys y ihy =>
                rw [Preterm.applyArgs_append, List.foldl_append]
                simp only [Preterm.applyArgs, List.foldl_cons, List.foldl_nil]
                have hstep : binderDepthOf ((Preterm.applyArgs (.term tid) ys).app y) =
                    max (binderDepthOf (Preterm.applyArgs (.term tid) ys)) (binderDepthOf y) := by
                  cases ys with
                  | nil => simp [Preterm.applyArgs, binderDepthOf]
                  | cons y0 ys0 =>
                      cases ys0 with
                      | nil => simp [Preterm.applyArgs, binderDepthOf]
                      | cons y1 ys1 =>
                          cases ys1 with
                          | nil =>
                              cases y0 with
                              | var _ => simp [Preterm.applyArgs, binderDepthOf, hlam, hpi]
                              | term _ | app _ _ => simp [Preterm.applyArgs, binderDepthOf]
                          | cons y2 ys2 =>
                              cases harg : Preterm.applyArgs (.term tid) (y0 :: y1 :: y2 :: ys2) with
                              | var _ | term _ => simp [binderDepthOf]
                              | app f1 a1 =>
                                  cases f1 with
                                  | var _ | term _ => simp [binderDepthOf]
                                  | app f2 a2 =>
                                      cases f2 with
                                      | var _ | app _ _ => simp [binderDepthOf]
                                      | term t =>
                                          cases a2 with
                                          | term _ | app _ _ => simp [binderDepthOf]
                                          | var x =>
                                              have hinj := applyArgs_term_inj (xs₂ := [.var x, a1]) harg
                                              have hlen := congrArg List.length hinj.2
                                              simp at hlen
                rw [hstep, ihy]
          rw [hbdApply, hbdApply]
          have hmapEq : args₁.map binderDepthOf = args₂.map binderDepthOf := by
            apply List.ext_getElem (by simp; omega)
            intro p hp1 hp2
            simp only [List.getElem_map]
            have hp1' : p < args₁.length := by simpa using hp1
            have hp2' : p < args₂.length := by simpa using hp2
            have hpTd : p < td.arguments.length := by omega
            have hbOk := List.all_eq_true.mp hall td.arguments[p] (List.getElem_mem hpTd)
            cases hbp : td.arguments[p] with
            | bound _ => rw [hbp] at hbOk; simp at hbOk
            | regular sa deps =>
                rw [hbp] at hbOk; simp only [decide_eq_true_eq] at hbOk; subst hbOk
                exact ih p sa ∅ args₁[p] args₂[p] [] (by rw [List.getElem?_eq_getElem hpTd, hbp])
                  (List.getElem?_eq_getElem hp1') (List.getElem?_eq_getElem hp2')
                  (by simp [boundDeps, extractBoundPairs])
                  (hnsArgs args₁[p] (List.getElem_mem hp1'))
          have hfold : ∀ (xs : List Preterm) (acc : Nat),
              xs.foldl (fun a x => max a (binderDepthOf x)) acc = (xs.map binderDepthOf).foldl max acc := by
            intro xs; induction xs with
            | nil => intro _; rfl
            | cons x rs ihr => intro acc; simp [ihr]
          rw [hfold, hfold, hmapEq]

theorem substRel_var {ctx : Context}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    {x : Nat} {a : Preterm} (ha : LHasType ctx a exprSortIdx) :
    SubstRel x a (.var x) a := by
  intro d _ _ hva _ _ _
  simp only [canonAt_var, substEnv, replaceVar, beq_self_eq_true, ↓reduceIte]
  exact canonEq_canonAt_self_expr hwf hva ha

theorem substRel_fresh {ctx : Context}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    {x : Nat} {a b : Preterm} (hb : LHasType ctx b exprSortIdx) (hnb : ¬ Preterm.Occurs x b) :
    SubstRel x a b b := by
  intro d dB hxd _ hvb _ hle
  have hnx : ¬ Preterm.Occurs x (canonAt dB [] b) :=
    not_occurs_canonAt_nil (by omega) hnb
  rw [replaceVar_not_occurs hnx]
  exact canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hvb) hb

theorem substRel_app {x : Nat} {a f u f' u' : Preterm}
    (hf : SubstRel x a f f') (hu : SubstRel x a u u') :
    SubstRel x a (mkApp f u) (mkApp f' u') := by
  intro d dB hxd hva hvb hvr hle
  rw [canonAt_mkApp]
  change CanonEq (mkApp (replaceVar x (canonAt d [] a) (canonAt dB [] f))
    (replaceVar x (canonAt d [] a) (canonAt dB [] u))) (mkApp f' u')
  exact canonEq_mkApp
    (hf d dB hxd hva hvb.1.2 hvr.1.2 hle)
    (hu d dB hxd hva hvb.2 hvr.2 hle)

theorem substRel_lam {x y : Nat} {a A A' b b' : Preterm}
    (hne : x ≠ y) (hnya : ¬ Preterm.Occurs y a)
    (hA : SubstRel x a A A') (hb : SubstRel x a b b') :
    SubstRel x a (mkLam (.var y) A b) (mkLam (.var y) A' b') := by
  intro d dB hxd hva hvb hvr hle
  have hyd : y < d := hvb.1.1.2
  have hdx : dB ≠ x := by omega
  have hrB : replaceVar y (.var dB) (canonAt (dB + 1) [] b) = canonAt (dB + 1) [(y, dB)] b := by
    simpa using replaceVar_canonAt (x := y) (y := dB) (d := dB + 1) (env := []) (e := b)
      (by omega) (fun _ h => by simp at h)
  rw [canonAt_mkLam, ← hrB]
  simp only [mkLam, Preterm.applyArgs, replaceVar, beq_iff_eq, hdx, ↓reduceIte]
  change CanonEq (mkLam (.var dB) (replaceVar x (canonAt d [] a) (canonAt (dB + 1) [] A))
    (replaceVar x (canonAt d [] a) (replaceVar y (.var dB) (canonAt (dB + 1) [] b)))) _
  have hnyaC : ¬ Preterm.Occurs y (canonAt d [] a) :=
    not_occurs_canonAt_nil hyd hnya
  rw [replaceVar_comm hne (by omega) hnyaC]
  have hEqA := hA d (dB + 1) hxd hva hvb.1.2 hvr.1.2 (by omega)
  have hEqb := hb d (dB + 1) hxd hva hvb.2 hvr.2 (by omega)
  let eA := replaceVar x (canonAt d [] a) (canonAt (dB + 1) [] A)
  let eb := replaceVar x (canonAt d [] a) (canonAt (dB + 1) [] b)
  have hndB_a : ¬ Preterm.Occurs dB (canonAt d [] a) :=
    not_occurs_of_varsBelow hle (canonAt_varsBelow hva (fun _ h => by simp at h))
  have hndB_b : ¬ Preterm.Occurs dB (canonAt (dB + 1) [] b) :=
    not_occurs_canonAt_nil (by omega) (not_occurs_of_varsBelow (by omega) hvb.2)
  have hndB_eb : ¬ Preterm.Occurs dB eb := not_occurs_replaceVar hndB_a hndB_b
  intro d₂ h1 h2
  have hdB2 : dB < d₂ := h1.1.1.2
  have hy2 : y < d₂ := h2.1.1.2
  change canonAt d₂ [] (mkLam (.var dB) eA (replaceVar y (.var dB) eb)) = canonAt d₂ [] (mkLam (.var y) A' b')
  rw [canonAt_mkLam, canonAt_mkLam]
  have hAeq : canonAt (d₂ + 1) [] eA = canonAt (d₂ + 1) [] A' :=
    hEqA (d₂ + 1) (varsBelow_mono (Nat.le_succ _) h1.1.2) (varsBelow_mono (Nat.le_succ _) h2.1.2)
  have hbeq : canonAt (d₂ + 1) [(dB, d₂)] (replaceVar y (.var dB) eb) = canonAt (d₂ + 1) [(y, d₂)] b' := by
    have hstep1 : canonAt (d₂ + 1) [(dB, d₂)] (replaceVar y (.var dB) eb) = canonAt (d₂ + 1) [(y, d₂)] eb := by
      refine canonAt_replaceVar_var hndB_eb ?_
      intro i hidB
      by_cases hiy : i = y
      · subst hiy; simp [substEnv]
      · simp [substEnv, hiy, hidB]
    have hvb_eb : Preterm.VarsBelow (d₂ + 1) eb := by
      have hvb_sub : ∀ e, Preterm.VarsBelow (d₂ + 1) (replaceVar y (.var dB) e) →
          Preterm.VarsBelow (d₂ + 1) e := by
        intro e he
        induction e with
        | var i =>
            by_cases hiy : i = y
            · subst hiy; exact Nat.lt_succ_of_lt hy2
            · simpa [replaceVar, hiy] using he
        | term _ => trivial
        | app f u ihf ihu => exact ⟨ihf he.1, ihu he.2⟩
      exact hvb_sub eb (varsBelow_mono (Nat.le_succ _) h1.2)
    have hr1 : replaceVar y (.var d₂) (canonAt (d₂ + 1) [] eb) = canonAt (d₂ + 1) [(y, d₂)] eb := by
      simpa using replaceVar_canonAt (x := y) (y := d₂) (d := d₂ + 1) (env := []) (e := eb)
        (by omega) (fun _ h => by simp at h)
    have hr2 : replaceVar y (.var d₂) (canonAt (d₂ + 1) [] b') = canonAt (d₂ + 1) [(y, d₂)] b' := by
      simpa using replaceVar_canonAt (x := y) (y := d₂) (d := d₂ + 1) (env := []) (e := b')
        (by omega) (fun _ h => by simp at h)
    rw [hstep1, ← hr1, ← hr2, hEqb (d₂ + 1) hvb_eb (varsBelow_mono (Nat.le_succ _) h2.2)]
  rw [hAeq, hbeq]

theorem substRel_pi {x y : Nat} {a A A' b b' : Preterm}
    (hne : x ≠ y) (hnya : ¬ Preterm.Occurs y a)
    (hA : SubstRel x a A A') (hb : SubstRel x a b b') :
    SubstRel x a (mkPi (.var y) A b) (mkPi (.var y) A' b') := by
  intro d dB hxd hva hvb hvr hle
  have hyd : y < d := hvb.1.1.2
  have hdx : dB ≠ x := by omega
  have hrB : replaceVar y (.var dB) (canonAt (dB + 1) [] b) = canonAt (dB + 1) [(y, dB)] b := by
    simpa using replaceVar_canonAt (x := y) (y := dB) (d := dB + 1) (env := []) (e := b)
      (by omega) (fun _ h => by simp at h)
  rw [canonAt_mkPi, ← hrB]
  simp only [mkPi, Preterm.applyArgs, replaceVar, beq_iff_eq, hdx, ↓reduceIte]
  change CanonEq (mkPi (.var dB) (replaceVar x (canonAt d [] a) (canonAt (dB + 1) [] A))
    (replaceVar x (canonAt d [] a) (replaceVar y (.var dB) (canonAt (dB + 1) [] b)))) _
  have hnyaC : ¬ Preterm.Occurs y (canonAt d [] a) :=
    not_occurs_canonAt_nil hyd hnya
  rw [replaceVar_comm hne (by omega) hnyaC]
  have hEqA := hA d (dB + 1) hxd hva hvb.1.2 hvr.1.2 (by omega)
  have hEqb := hb d (dB + 1) hxd hva hvb.2 hvr.2 (by omega)
  let eA := replaceVar x (canonAt d [] a) (canonAt (dB + 1) [] A)
  let eb := replaceVar x (canonAt d [] a) (canonAt (dB + 1) [] b)
  have hndB_a : ¬ Preterm.Occurs dB (canonAt d [] a) :=
    not_occurs_of_varsBelow hle (canonAt_varsBelow hva (fun _ h => by simp at h))
  have hndB_b : ¬ Preterm.Occurs dB (canonAt (dB + 1) [] b) :=
    not_occurs_canonAt_nil (by omega) (not_occurs_of_varsBelow (by omega) hvb.2)
  have hndB_eb : ¬ Preterm.Occurs dB eb := not_occurs_replaceVar hndB_a hndB_b
  intro d₂ h1 h2
  have hdB2 : dB < d₂ := h1.1.1.2
  have hy2 : y < d₂ := h2.1.1.2
  change canonAt d₂ [] (mkPi (.var dB) eA (replaceVar y (.var dB) eb)) = canonAt d₂ [] (mkPi (.var y) A' b')
  rw [canonAt_mkPi, canonAt_mkPi]
  have hAeq : canonAt (d₂ + 1) [] eA = canonAt (d₂ + 1) [] A' :=
    hEqA (d₂ + 1) (varsBelow_mono (Nat.le_succ _) h1.1.2) (varsBelow_mono (Nat.le_succ _) h2.1.2)
  have hbeq : canonAt (d₂ + 1) [(dB, d₂)] (replaceVar y (.var dB) eb) = canonAt (d₂ + 1) [(y, d₂)] b' := by
    have hstep1 : canonAt (d₂ + 1) [(dB, d₂)] (replaceVar y (.var dB) eb) = canonAt (d₂ + 1) [(y, d₂)] eb := by
      refine canonAt_replaceVar_var hndB_eb ?_
      intro i hidB
      by_cases hiy : i = y
      · subst hiy; simp [substEnv]
      · simp [substEnv, hiy, hidB]
    have hvb_eb : Preterm.VarsBelow (d₂ + 1) eb := by
      have hvb_sub : ∀ e, Preterm.VarsBelow (d₂ + 1) (replaceVar y (.var dB) e) →
          Preterm.VarsBelow (d₂ + 1) e := by
        intro e he
        induction e with
        | var i =>
            by_cases hiy : i = y
            · subst hiy; exact Nat.lt_succ_of_lt hy2
            · simpa [replaceVar, hiy] using he
        | term _ => trivial
        | app f u ihf ihu => exact ⟨ihf he.1, ihu he.2⟩
      exact hvb_sub eb (varsBelow_mono (Nat.le_succ _) h1.2)
    have hr1 : replaceVar y (.var d₂) (canonAt (d₂ + 1) [] eb) = canonAt (d₂ + 1) [(y, d₂)] eb := by
      simpa using replaceVar_canonAt (x := y) (y := d₂) (d := d₂ + 1) (env := []) (e := eb)
        (by omega) (fun _ h => by simp at h)
    have hr2 : replaceVar y (.var d₂) (canonAt (d₂ + 1) [] b') = canonAt (d₂ + 1) [(y, d₂)] b' := by
      simpa using replaceVar_canonAt (x := y) (y := d₂) (d := d₂ + 1) (env := []) (e := b')
        (by omega) (fun _ h => by simp at h)
    rw [hstep1, ← hr1, ← hr2, hEqb (d₂ + 1) hvb_eb (varsBelow_mono (Nat.le_succ _) h2.2)]
  rw [hAeq, hbeq]

/-- If no key in `env` occurs in `e`, `canonAt d env e = canonAt d [] e`. -/
theorem canonAt_env_unused {d : Nat} {env : List (Nat × Nat)} {e : Preterm}
    (hdisj : ∀ p ∈ env, ¬ Preterm.Occurs p.1 e) :
    canonAt d env e = canonAt d [] e := by
  suffices ∀ (d : Nat) (env₁ env₂ : List (Nat × Nat)) (e : Preterm),
      (∀ i, Preterm.Occurs i e → substEnv env₁ i = substEnv env₂ i) →
      canonAt d env₁ e = canonAt d env₂ e from
    this d env [] e (fun i hi => substEnv_eq_self (fun p hp heq => hdisj p hp (heq ▸ hi)))
  intro d env₁ env₂ e
  induction d, env₁, e using canonAt.induct generalizing env₂ with
  | case1 d env₁ i =>
      intro hm; simp only [canonAt_var, Preterm.var.injEq]; exact hm i .var
  | case2 _ _ _ => intro _; rfl
  | case3 d env₁ tid x A a hlp ihA iha =>
      intro hm
      simp only [canonAt, hlp, ↓reduceIte, Preterm.applyArgs]
      rw [ihA (env₂ := env₂) (fun i hi => hm i (.function (.argument hi))),
          iha (env₂ := (x, d) :: env₂) (fun i hi => by
            by_cases hix : i = x
            · subst hix; simp [substEnv]
            · simp only [substEnv, beq_iff_eq, hix, ↓reduceIte]
              exact hm i (.argument hi))]
  | case4 d env₁ tid x A a hlp ihA iha =>
      intro hm
      simp only [canonAt, hlp, ↓reduceIte]
      rw [hm x (.function (.function (.argument .var))),
          ihA (env₂ := env₂) (fun i hi => hm i (.function (.argument hi))),
          iha (env₂ := env₂) (fun i hi => hm i (.argument hi))]
  | case5 d env₁ f a hnot ihf iha =>
      intro hm
      have hrew : ∀ env', canonAt d env' (.app f a) = .app (canonAt d env' f) (canonAt d env' a) := by
        intro env'
        cases f with
        | var _ | term _ => rfl
        | app f1 a1 =>
            cases f1 with
            | var _ | term _ => rfl
            | app f2 a2 =>
                cases f2 with
                | var _ | app _ _ => rfl
                | term tid =>
                    cases a2 with
                    | term _ | app _ _ => rfl
                    | var x => exact absurd rfl (hnot tid x a1)
      rw [hrew env₁, hrew env₂,
          ihf (env₂ := env₂) (fun i hi => hm i (.function hi)),
          iha (env₂ := env₂) (fun i hi => hm i (.argument hi))]

/-- Rebase invariance of `replaceVar x a (canonAt dB [] b)` for well-typed `expr` `b`. -/
theorem canonEq_replaceVar_canonAt {ctx : Context}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    {x dB₁ dB₂ : Nat} {a₁ a₂ b : Preterm}
    (hcx : ctx[x]? = some (.bound exprSortIdx))
    (hb : LHasType ctx b exprSortIdx)
    (ha : CanonEq a₁ a₂)
    (hx1 : x < dB₁) (hx2 : x < dB₂)
    (hva1 : Preterm.VarsBelow dB₁ a₁) (hva2 : Preterm.VarsBelow dB₂ a₂)
    (hvb1 : Preterm.VarsBelow dB₁ b) (hvb2 : Preterm.VarsBelow dB₂ b) :
    CanonEq (replaceVar x a₁ (canonAt dB₁ [] b)) (replaceVar x a₂ (canonAt dB₂ [] b)) := by
  have hvbRep : ∀ {dB : Nat} {a e : Preterm}, Preterm.VarsBelow dB a →
      Preterm.VarsBelow (dB + binderDepthOf e) e →
      Preterm.VarsBelow (dB + binderDepthOf e) (replaceVar x a e) := by
    intro dB a e hva hve
    induction e with
    | var i =>
        by_cases hix : i = x
        · subst hix; simpa [replaceVar] using varsBelow_mono (Nat.le_add_right _ _) hva
        · simpa [replaceVar, hix] using hve
    | term _ => trivial
    | app f u ihf ihu =>
        have h1 : Preterm.VarsBelow (dB + binderDepthOf (f.app u)) (replaceVar x a f) := by
          have : ∀ t, Preterm.VarsBelow (dB + binderDepthOf (f.app u)) t →
              Preterm.VarsBelow (dB + binderDepthOf (f.app u)) (replaceVar x a t) := by
            intro t ht; induction t with
            | var j =>
                by_cases hjx : j = x
                · subst hjx; simpa [replaceVar] using varsBelow_mono (Nat.le_add_right _ _) hva
                · simpa [replaceVar, hjx] using ht
            | term _ => trivial
            | app g v ihg ihv => exact ⟨ihg ht.1, ihv ht.2⟩
          exact this f hve.1
        have h2 : Preterm.VarsBelow (dB + binderDepthOf (f.app u)) (replaceVar x a u) := by
          have : ∀ t, Preterm.VarsBelow (dB + binderDepthOf (f.app u)) t →
              Preterm.VarsBelow (dB + binderDepthOf (f.app u)) (replaceVar x a t) := by
            intro t ht; induction t with
            | var j =>
                by_cases hjx : j = x
                · subst hjx; simpa [replaceVar] using varsBelow_mono (Nat.le_add_right _ _) hva
                · simpa [replaceVar, hjx] using ht
            | term _ => trivial
            | app g v ihg ihv => exact ⟨ihg ht.1, ihv ht.2⟩
          exact this u hve.2
        exact ⟨h1, h2⟩
  let D := max (dB₁ + binderDepthOf b) (dB₂ + binderDepthOf b)
  have hvbC1 : Preterm.VarsBelow D (replaceVar x a₁ (canonAt dB₁ [] b)) := by
    have hcb : Preterm.VarsBelow D (canonAt dB₁ [] b) :=
      varsBelow_mono (Nat.le_max_left _ _) (canonAt_varsBelow hvb1 (fun _ h => by simp at h))
    have hvaD : Preterm.VarsBelow D a₁ := varsBelow_mono (by omega) hva1
    clear hvbRep; generalize canonAt dB₁ [] b = e at hcb ⊢
    induction e with
    | var i => by_cases hix : i = x <;> simp [replaceVar, hix, hvaD, hcb]
    | term _ => trivial
    | app f u ihf ihu => exact ⟨ihf hcb.1, ihu hcb.2⟩
  have hvbC2 : Preterm.VarsBelow D (replaceVar x a₂ (canonAt dB₂ [] b)) := by
    have hcb : Preterm.VarsBelow D (canonAt dB₂ [] b) :=
      varsBelow_mono (Nat.le_max_right _ _) (canonAt_varsBelow hvb2 (fun _ h => by simp at h))
    have hvaD : Preterm.VarsBelow D a₂ := varsBelow_mono (by omega) hva2
    clear hvbRep; generalize canonAt dB₂ [] b = e at hcb ⊢
    induction e with
    | var i => by_cases hix : i = x <;> simp [replaceVar, hix, hvaD, hcb]
    | term _ => trivial
    | app f u ihf ihu => exact ⟨ihf hcb.1, ihu hcb.2⟩
  refine canonEq_of_at_one hvbC1 hvbC2 ?_
  suffices ∀ n (b : Preterm) (k : Nat) (envB1 envB2 env1 env2 : List (Nat × Nat)),
      sizeOf b ≤ n → LHasType ctx b exprSortIdx →
      Preterm.VarsBelow dB₁ b → Preterm.VarsBelow dB₂ b →
      (∀ p ∈ envB1, ctx[p.1]? = some (.bound exprSortIdx) ∧ dB₁ ≤ p.2 ∧ p.2 < dB₁ + k) →
      (∀ p ∈ envB2, ctx[p.1]? = some (.bound exprSortIdx) ∧ dB₂ ≤ p.2 ∧ p.2 < dB₂ + k) →
      (∀ p ∈ env1, dB₁ ≤ p.1) →
      (∀ p ∈ env2, dB₂ ≤ p.1) →
      (∀ i < min dB₁ dB₂,
        (substEnv envB1 i = i ∧ substEnv envB2 i = i) ∨
        (dB₁ ≤ substEnv envB1 i ∧ dB₂ ≤ substEnv envB2 i ∧
          substEnv env1 (substEnv envB1 i) = substEnv env2 (substEnv envB2 i))) →
      canonAt (D + k) env1 (replaceVar x a₁ (canonAt (dB₁ + k) envB1 b)) =
        canonAt (D + k) env2 (replaceVar x a₂ (canonAt (dB₂ + k) envB2 b)) from
    this (sizeOf b) b 0 [] [] [] [] (Nat.le_refl _) hb hvb1 hvb2
      (fun _ h => by simp at h) (fun _ h => by simp at h)
      (fun _ h => by simp at h) (fun _ h => by simp at h)
      (fun _ _ => Or.inl ⟨rfl, rfl⟩)
  intro n
  induction n with
  | zero => intro b _ _ _ _ _ hsz; cases b <;> simp at hsz
  | succ n ih =>
      intro b k envB1 envB2 env1 env2 hsz hb hvb1' hvb2' hEB1 hEB2 hE1 hE2 hm
      rcases hasType_expr_inv hb with
        ⟨i, _, rfl, _, _⟩ |
        ⟨l, rfl, hl⟩ |
        ⟨c, ls, rfl, hc, hls⟩ |
        ⟨f, u, rfl, hf, hu⟩ |
        ⟨y, A, e, rfl, hy, hA, he⟩ |
        ⟨y, A, e, rfl, hy, hA, he⟩
      · have hi1 : i < dB₁ := hvb1'
        have hi2 : i < dB₂ := hvb2'
        simp only [canonAt_var]
        rcases hm i (by omega) with ⟨h1, h2⟩ | ⟨hge1, hge2, heq⟩
        · rw [h1, h2]
          by_cases hix : i = x
          · subst hix
            simp only [replaceVar, beq_self_eq_true, ↓reduceIte]
            rw [canonAt_env_unused (fun p hp => not_occurs_of_varsBelow (hE1 p hp) hva1),
                canonAt_env_unused (fun p hp => not_occurs_of_varsBelow (hE2 p hp) hva2)]
            exact ha (D + k) (varsBelow_mono (by omega) hva1) (varsBelow_mono (by omega) hva2)
          · simp only [replaceVar, beq_iff_eq, hix, ↓reduceIte, canonAt_var, Preterm.var.injEq]
            rw [substEnv_eq_self (fun p hp heq => by have := hE1 p hp; omega),
                substEnv_eq_self (fun p hp heq => by have := hE2 p hp; omega)]
        · have hne1 : substEnv envB1 i ≠ x := by omega
          have hne2 : substEnv envB2 i ≠ x := by omega
          simp only [replaceVar, beq_iff_eq, hne1, hne2, ↓reduceIte, canonAt_var, Preterm.var.injEq]
          exact heq
      · have hfixAt : ∀ (u : Preterm) (s : Nat) (d₀ : Nat) (env : List (Nat × Nat)),
            isAtomicSort s = true → LHasType ctx u s →
            Preterm.VarsBelow d₀ u → (∀ p ∈ env, d₀ ≤ p.1) →
            canonAt (D + k) env u = u := by
          intro u s d₀ env hs hu hvu hE
          have h0 := canonAt_env_unused (d := D + k) (env := env) (e := u)
            (fun p hp => not_occurs_of_varsBelow (hE p hp) hvu)
          rw [h0]
          exact canonAt_of_atomic hwf (fun _ h => by simp at h) hs hu
        have h1 := canonAt_of_atomic hwf (d := dB₁ + k) (fun p hp => ⟨exprSortIdx, (hEB1 p hp).1⟩) (by decide) hl
        have h2 := canonAt_of_atomic hwf (d := dB₂ + k) (fun p hp => ⟨exprSortIdx, (hEB2 p hp).1⟩) (by decide) hl
        have hnlx : ¬ Preterm.Occurs x l := atomic_not_occurs_bound hwf (by decide) hl hcx
        rw [canonAt_mkUniv, h1, canonAt_mkUniv, h2]
        change canonAt (D + k) env1 (mkUniv (replaceVar x a₁ l)) =
          canonAt (D + k) env2 (mkUniv (replaceVar x a₂ l))
        rw [replaceVar_not_occurs hnlx, replaceVar_not_occurs hnlx,
          canonAt_mkUniv, canonAt_mkUniv,
          hfixAt l levelSortIdx dB₁ env1 (by decide) hl hvb1'.2 hE1,
          hfixAt l levelSortIdx dB₂ env2 (by decide) hl hvb2'.2 hE2]
      · have hfixAt : ∀ (u : Preterm) (s : Nat) (d₀ : Nat) (env : List (Nat × Nat)),
            isAtomicSort s = true → LHasType ctx u s →
            Preterm.VarsBelow d₀ u → (∀ p ∈ env, d₀ ≤ p.1) →
            canonAt (D + k) env u = u := by
          intro u s d₀ env hs hu hvu hE
          have h0 := canonAt_env_unused (d := D + k) (env := env) (e := u)
            (fun p hp => not_occurs_of_varsBelow (hE p hp) hvu)
          rw [h0]
          exact canonAt_of_atomic hwf (fun _ h => by simp at h) hs hu
        have hc1 := canonAt_of_atomic hwf (d := dB₁ + k) (fun p hp => ⟨exprSortIdx, (hEB1 p hp).1⟩) (by decide) hc
        have hc2 := canonAt_of_atomic hwf (d := dB₂ + k) (fun p hp => ⟨exprSortIdx, (hEB2 p hp).1⟩) (by decide) hc
        have hls1 := canonAt_of_atomic hwf (d := dB₁ + k) (fun p hp => ⟨exprSortIdx, (hEB1 p hp).1⟩) (by decide) hls
        have hls2 := canonAt_of_atomic hwf (d := dB₂ + k) (fun p hp => ⟨exprSortIdx, (hEB2 p hp).1⟩) (by decide) hls
        have hncx : ¬ Preterm.Occurs x c := atomic_not_occurs_bound hwf (by decide) hc hcx
        have hnlsx : ¬ Preterm.Occurs x ls := atomic_not_occurs_bound hwf (by decide) hls hcx
        rw [canonAt_mkConst, hc1, hls1, canonAt_mkConst, hc2, hls2]
        change canonAt (D + k) env1 (mkConst (replaceVar x a₁ c) (replaceVar x a₁ ls)) =
          canonAt (D + k) env2 (mkConst (replaceVar x a₂ c) (replaceVar x a₂ ls))
        rw [replaceVar_not_occurs hncx, replaceVar_not_occurs hncx,
          replaceVar_not_occurs hnlsx, replaceVar_not_occurs hnlsx,
          canonAt_mkConst, canonAt_mkConst,
          hfixAt c nameSortIdx dB₁ env1 (by decide) hc hvb1'.1.2 hE1,
          hfixAt c nameSortIdx dB₂ env2 (by decide) hc hvb2'.1.2 hE2,
          hfixAt ls levelsSortIdx dB₁ env1 (by decide) hls hvb1'.2 hE1,
          hfixAt ls levelsSortIdx dB₂ env2 (by decide) hls hvb2'.2 hE2]
      · rw [canonAt_mkApp, canonAt_mkApp]
        change canonAt (D + k) env1 (mkApp (replaceVar x a₁ (canonAt (dB₁ + k) envB1 f))
            (replaceVar x a₁ (canonAt (dB₁ + k) envB1 u))) =
          canonAt (D + k) env2 (mkApp (replaceVar x a₂ (canonAt (dB₂ + k) envB2 f))
            (replaceVar x a₂ (canonAt (dB₂ + k) envB2 u)))
        rw [canonAt_mkApp, canonAt_mkApp,
          ih f k envB1 envB2 env1 env2 (by simp [mkApp, Preterm.applyArgs] at hsz; omega) hf hvb1'.1.2 hvb2'.1.2 hEB1 hEB2 hE1 hE2 hm,
          ih u k envB1 envB2 env1 env2 (by simp [mkApp, Preterm.applyArgs] at hsz; omega) hu hvb1'.2 hvb2'.2 hEB1 hEB2 hE1 hE2 hm]
      · rw [canonAt_mkLam, canonAt_mkLam]
        have hne1 : dB₁ + k ≠ x := by omega
        have hne2 : dB₂ + k ≠ x := by omega
        change canonAt (D + k) env1 (mkLam (if (dB₁ + k) == x then a₁ else .var (dB₁ + k))
            (replaceVar x a₁ (canonAt (dB₁ + k + 1) envB1 A))
            (replaceVar x a₁ (canonAt (dB₁ + k + 1) ((y, dB₁ + k) :: envB1) e))) =
          canonAt (D + k) env2 (mkLam (if (dB₂ + k) == x then a₂ else .var (dB₂ + k))
            (replaceVar x a₂ (canonAt (dB₂ + k + 1) envB2 A))
            (replaceVar x a₂ (canonAt (dB₂ + k + 1) ((y, dB₂ + k) :: envB2) e)))
        simp only [beq_iff_eq, hne1, hne2, ↓reduceIte]
        rw [canonAt_mkLam, canonAt_mkLam]
        have hAeq := ih A (k + 1) envB1 envB2 env1 env2 (by simp [mkLam, Preterm.applyArgs] at hsz; omega) hA hvb1'.1.2 hvb2'.1.2
          (fun p hp => ⟨(hEB1 p hp).1, (hEB1 p hp).2.1, Nat.lt_succ_of_lt (hEB1 p hp).2.2⟩)
          (fun p hp => ⟨(hEB2 p hp).1, (hEB2 p hp).2.1, Nat.lt_succ_of_lt (hEB2 p hp).2.2⟩)
          hE1 hE2 hm
        have heeq := ih e (k + 1) ((y, dB₁ + k) :: envB1) ((y, dB₂ + k) :: envB2)
          ((dB₁ + k, D + k) :: env1) ((dB₂ + k, D + k) :: env2)
          (by simp [mkLam, Preterm.applyArgs] at hsz; omega) he hvb1'.2 hvb2'.2
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact ⟨hy, Nat.le_add_right _ _, Nat.lt_succ_self _⟩; exact ⟨(hEB1 p hp').1, (hEB1 p hp').2.1, Nat.lt_succ_of_lt (hEB1 p hp').2.2⟩)
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact ⟨hy, Nat.le_add_right _ _, Nat.lt_succ_self _⟩; exact ⟨(hEB2 p hp').1, (hEB2 p hp').2.1, Nat.lt_succ_of_lt (hEB2 p hp').2.2⟩)
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact Nat.le_add_right _ _; exact hE1 p hp')
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact Nat.le_add_right _ _; exact hE2 p hp')
          (fun i hi => by
            by_cases hiy : i = y
            · subst hiy; exact Or.inr ⟨by simp [substEnv], by simp [substEnv], by simp [substEnv]⟩
            · simp only [substEnv, beq_iff_eq, hiy, ↓reduceIte]
              rcases hm i hi with ⟨h1, h2⟩ | ⟨hge1, hge2, heq⟩
              · exact Or.inl ⟨h1, h2⟩
              · have hlt1 : substEnv envB1 i < dB₁ + k :=
                  substEnv_lt (by omega) (fun p hp => (hEB1 p hp).2.2)
                have hlt2 : substEnv envB2 i < dB₂ + k :=
                  substEnv_lt (by omega) (fun p hp => (hEB2 p hp).2.2)
                have hneB1 : substEnv envB1 i ≠ dB₁ + k := by omega
                have hneB2 : substEnv envB2 i ≠ dB₂ + k := by omega
                exact Or.inr ⟨hge1, hge2, by simp [hneB1, hneB2, heq]⟩)
        rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc] at hAeq heeq
        rw [hAeq, heeq]
      · rw [canonAt_mkPi, canonAt_mkPi]
        have hne1 : dB₁ + k ≠ x := by omega
        have hne2 : dB₂ + k ≠ x := by omega
        change canonAt (D + k) env1 (mkPi (if (dB₁ + k) == x then a₁ else .var (dB₁ + k))
            (replaceVar x a₁ (canonAt (dB₁ + k + 1) envB1 A))
            (replaceVar x a₁ (canonAt (dB₁ + k + 1) ((y, dB₁ + k) :: envB1) e))) =
          canonAt (D + k) env2 (mkPi (if (dB₂ + k) == x then a₂ else .var (dB₂ + k))
            (replaceVar x a₂ (canonAt (dB₂ + k + 1) envB2 A))
            (replaceVar x a₂ (canonAt (dB₂ + k + 1) ((y, dB₂ + k) :: envB2) e)))
        simp only [beq_iff_eq, hne1, hne2, ↓reduceIte]
        rw [canonAt_mkPi, canonAt_mkPi]
        have hAeq := ih A (k + 1) envB1 envB2 env1 env2 (by simp [mkPi, Preterm.applyArgs] at hsz; omega) hA hvb1'.1.2 hvb2'.1.2
          (fun p hp => ⟨(hEB1 p hp).1, (hEB1 p hp).2.1, Nat.lt_succ_of_lt (hEB1 p hp).2.2⟩)
          (fun p hp => ⟨(hEB2 p hp).1, (hEB2 p hp).2.1, Nat.lt_succ_of_lt (hEB2 p hp).2.2⟩)
          hE1 hE2 hm
        have heeq := ih e (k + 1) ((y, dB₁ + k) :: envB1) ((y, dB₂ + k) :: envB2)
          ((dB₁ + k, D + k) :: env1) ((dB₂ + k, D + k) :: env2)
          (by simp [mkPi, Preterm.applyArgs] at hsz; omega) he hvb1'.2 hvb2'.2
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact ⟨hy, Nat.le_add_right _ _, Nat.lt_succ_self _⟩; exact ⟨(hEB1 p hp').1, (hEB1 p hp').2.1, Nat.lt_succ_of_lt (hEB1 p hp').2.2⟩)
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact ⟨hy, Nat.le_add_right _ _, Nat.lt_succ_self _⟩; exact ⟨(hEB2 p hp').1, (hEB2 p hp').2.1, Nat.lt_succ_of_lt (hEB2 p hp').2.2⟩)
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact Nat.le_add_right _ _; exact hE1 p hp')
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact Nat.le_add_right _ _; exact hE2 p hp')
          (fun i hi => by
            by_cases hiy : i = y
            · subst hiy; exact Or.inr ⟨by simp [substEnv], by simp [substEnv], by simp [substEnv]⟩
            · simp only [substEnv, beq_iff_eq, hiy, ↓reduceIte]
              rcases hm i hi with ⟨h1, h2⟩ | ⟨hge1, hge2, heq⟩
              · exact Or.inl ⟨h1, h2⟩
              · have hlt1 : substEnv envB1 i < dB₁ + k :=
                  substEnv_lt (by omega) (fun p hp => (hEB1 p hp).2.2)
                have hlt2 : substEnv envB2 i < dB₂ + k :=
                  substEnv_lt (by omega) (fun p hp => (hEB2 p hp).2.2)
                have hneB1 : substEnv envB1 i ≠ dB₁ + k := by omega
                have hneB2 : substEnv envB2 i ≠ dB₂ + k := by omega
                exact Or.inr ⟨hge1, hge2, by simp [hneB1, hneB2, heq]⟩)
        rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc] at hAeq heeq
        rw [hAeq, heeq]

theorem substRel_alphaConv {ctx : Context}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    {x₁ x₂ : Nat} {a₁ a₂ b₁ b₂ r₁ r₂ : Preterm}
    (hcx1 : ctx[x₁]? = some (.bound exprSortIdx)) (hcx2 : ctx[x₂]? = some (.bound exprSortIdx))
    (ha2 : LHasType ctx a₂ exprSortIdx) (hb2 : LHasType ctx b₂ exprSortIdx)
    (hns_a : NoSubst a₁) (hns_b : NoSubst b₁) (hns_r : NoSubst r₁)
    (hαa : LAlphaEq ctx a₁ a₂) (hαb : LAlphaEqUnder ctx [(x₁, x₂)] b₁ b₂) (hαr : LAlphaEq ctx r₁ r₂)
    (hsr : SubstRel x₁ a₁ b₁ r₁) :
    SubstRel x₂ a₂ b₂ r₂ := by
  have hbdEq : binderDepthOf a₁ = binderDepthOf a₂ := binderDepthOf_eq_of_alphaEqUnder hns_a hαa
  intro d dB hx2 hva2 hvb2 hvr2 hle
  let d' := max d (max (x₁ + 1) (max (maxVarOf a₁ + 1) (max (maxVarOf b₁ + 1) (maxVarOf r₁ + 1))))
  let dB' := d' + binderDepthOf a₁
  have h1 : x₁ < d' := by omega
  have ha1' : Preterm.VarsBelow d' a₁ := varsBelow_mono (by omega) (varsBelow_of_maxVarOf a₁)
  have hb1' : Preterm.VarsBelow d' b₁ := varsBelow_mono (by omega) (varsBelow_of_maxVarOf b₁)
  have hr1' : Preterm.VarsBelow d' r₁ := varsBelow_mono (by omega) (varsBelow_of_maxVarOf r₁)
  have ha2' : Preterm.VarsBelow d' a₂ := varsBelow_mono (by omega) hva2
  have hEq1 : replaceVar x₁ (canonAt d' [] a₁) (canonAt dB' [] b₁) =
      replaceVar x₂ (canonAt d' [] a₂) (canonAt dB' [] b₂) := by
    rw [canonAt_eq_of_alphaEq hns_a hαa]
    exact replaceVar_canonAt_eq_of_alphaEqUnder_one hns_b hcx1 hcx2 (by omega) (by omega) hαb
  have hSr' : CanonEq (replaceVar x₂ (canonAt d' [] a₂) (canonAt dB' [] b₂)) r₂ := by
    rw [← hEq1]
    exact canonEq_trans (hsr d' dB' h1 ha1' hb1' hr1' (Nat.le_refl _)) (canonEq_of_alphaEq hns_r hαr)
  have hCanA : CanonEq (canonAt d [] a₂) (canonAt d' [] a₂) :=
    canonEq_trans (canonEq_canonAt_self_expr hwf hva2 ha2)
      (canonEq_symm (canonEq_canonAt_self_expr hwf ha2' ha2))
  have hreb : CanonEq (replaceVar x₂ (canonAt d [] a₂) (canonAt dB [] b₂))
      (replaceVar x₂ (canonAt d' [] a₂) (canonAt dB' [] b₂)) :=
    canonEq_replaceVar_canonAt hwf hcx2 hb2 hCanA (by omega) (by omega)
      (varsBelow_mono hle (canonAt_varsBelow hva2 (fun _ h => by simp at h)))
      (varsBelow_mono (by omega) (canonAt_varsBelow ha2' (fun _ h => by simp at h)))
      (varsBelow_mono (by omega) hvb2) (varsBelow_mono (by omega) hvb2)
  exact canonEq_trans hreb hSr'

theorem canonEq_mkLam_of_substRel {ctx : Context}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    {x y : Nat} {A b b' : Preterm}
    (hb : LHasType ctx b exprSortIdx) (hny : ¬ Preterm.Occurs y b)
    (hsr : SubstRel x (.var y) b b') :
    CanonEq (mkLam (.var x) A b) (mkLam (.var y) A b') := by
  let d := max (x + 1) (max (y + 1) (max (maxVarOf b + 1) (maxVarOf b' + 1)))
  have hxd : x < d := by omega
  have hyd : y < d := by omega
  have hvbb : Preterm.VarsBelow d b := varsBelow_mono (by omega) (varsBelow_of_maxVarOf b)
  have hvbb' : Preterm.VarsBelow d b' := varsBelow_mono (by omega) (varsBelow_of_maxVarOf b')
  have hsrD : CanonEq (replaceVar x (.var y) (canonAt d [] b)) b' := by
    simpa [canonAt_var, substEnv, binderDepthOf] using hsr d d hxd hyd hvbb hvbb' (by simp [binderDepthOf])
  have hnyC : ¬ Preterm.Occurs y (canonAt d [] b) := not_occurs_canonAt_nil hyd hny
  let d₂ := max (d + binderDepthOf b + 1) (maxVarOf A + 1)
  have hd2_1 : d + binderDepthOf b + 1 ≤ d₂ := Nat.le_max_left _ _
  have hd2_2 : maxVarOf A + 1 ≤ d₂ := Nat.le_max_right _ _
  have hvb1 : Preterm.VarsBelow d₂ (mkLam (.var x) A b) :=
    ⟨⟨⟨trivial, show x < d₂ by omega⟩, varsBelow_mono hd2_2 (varsBelow_of_maxVarOf A)⟩, varsBelow_mono (by omega) hvbb⟩
  have hvb2 : Preterm.VarsBelow d₂ (mkLam (.var y) A b') :=
    ⟨⟨⟨trivial, show y < d₂ by omega⟩, varsBelow_mono hd2_2 (varsBelow_of_maxVarOf A)⟩, varsBelow_mono (by omega) hvbb'⟩
  refine canonEq_of_at_one hvb1 hvb2 ?_
  rw [canonAt_mkLam, canonAt_mkLam]
  congr 1
  have hvbCan : Preterm.VarsBelow (d₂ + 1) (canonAt d [] b) :=
    varsBelow_mono (by omega) (canonAt_varsBelow hvbb (fun _ h => by simp at h))
  have hvbRep : Preterm.VarsBelow (d₂ + 1) (replaceVar x (.var y) (canonAt d [] b)) := by
    have : ∀ e, Preterm.VarsBelow (d₂ + 1) e → Preterm.VarsBelow (d₂ + 1) (replaceVar x (.var y) e) := by
      intro e he; induction e with
      | var i => by_cases hix : i = x <;> simp [replaceVar, hix, he]; exact show y < d₂ + 1 by omega
      | term _ => trivial
      | app f u ihf ihu => exact ⟨ihf he.1, ihu he.2⟩
    exact this _ hvbCan
  have hr1 : replaceVar y (.var d₂) (canonAt (d₂ + 1) [] b') = canonAt (d₂ + 1) [(y, d₂)] b' := by
    simpa using replaceVar_canonAt (x := y) (y := d₂) (d := d₂ + 1) (env := []) (e := b')
      (by omega) (fun _ h => by simp at h)
  have hr2 : replaceVar y (.var d₂) (canonAt (d₂ + 1) [] (replaceVar x (.var y) (canonAt d [] b))) =
      canonAt (d₂ + 1) [(y, d₂)] (replaceVar x (.var y) (canonAt d [] b)) := by
    simpa using replaceVar_canonAt (x := y) (y := d₂) (d := d₂ + 1) (env := [])
      (e := replaceVar x (.var y) (canonAt d [] b)) (by omega) (fun _ h => by simp at h)
  have hr3 : replaceVar x (.var d₂) (canonAt (d₂ + 1) [] (canonAt d [] b)) =
      canonAt (d₂ + 1) [(x, d₂)] (canonAt d [] b) := by
    simpa using replaceVar_canonAt (x := x) (y := d₂) (d := d₂ + 1) (env := [])
      (e := canonAt d [] b) (by omega) (fun _ h => by simp at h)
  have hr4 : replaceVar x (.var d₂) (canonAt (d₂ + 1) [] b) = canonAt (d₂ + 1) [(x, d₂)] b := by
    simpa using replaceVar_canonAt (x := x) (y := d₂) (d := d₂ + 1) (env := []) (e := b)
      (by omega) (fun _ h => by simp at h)
  have hstep : canonAt (d₂ + 1) [(y, d₂)] (replaceVar x (.var y) (canonAt d [] b)) =
      canonAt (d₂ + 1) [(x, d₂)] (canonAt d [] b) := by
    refine canonAt_replaceVar_var hnyC ?_
    intro i hiy
    by_cases hix : i = x
    · subst hix; simp [substEnv]
    · simp [substEnv, hix, hiy]
  have hself : canonAt (d₂ + 1) [] (canonAt d [] b) = canonAt (d₂ + 1) [] b :=
    canonEq_canonAt_self_expr hwf hvbb hb (d₂ + 1) hvbCan (varsBelow_mono (by omega) hvbb)
  rw [← hr1, ← hsrD (d₂ + 1) hvbRep (varsBelow_mono (by omega) hvbb'), hr2, hstep, ← hr3, hself, hr4]

theorem canonEq_mkPi_of_substRel {ctx : Context}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    {x y : Nat} {A b b' : Preterm}
    (hb : LHasType ctx b exprSortIdx) (hny : ¬ Preterm.Occurs y b)
    (hsr : SubstRel x (.var y) b b') :
    CanonEq (mkPi (.var x) A b) (mkPi (.var y) A b') := by
  let d := max (x + 1) (max (y + 1) (max (maxVarOf b + 1) (maxVarOf b' + 1)))
  have hxd : x < d := by omega
  have hyd : y < d := by omega
  have hvbb : Preterm.VarsBelow d b := varsBelow_mono (by omega) (varsBelow_of_maxVarOf b)
  have hvbb' : Preterm.VarsBelow d b' := varsBelow_mono (by omega) (varsBelow_of_maxVarOf b')
  have hsrD : CanonEq (replaceVar x (.var y) (canonAt d [] b)) b' := by
    simpa [canonAt_var, substEnv, binderDepthOf] using hsr d d hxd hyd hvbb hvbb' (by simp [binderDepthOf])
  have hnyC : ¬ Preterm.Occurs y (canonAt d [] b) := not_occurs_canonAt_nil hyd hny
  let d₂ := max (d + binderDepthOf b + 1) (maxVarOf A + 1)
  have hd2_1 : d + binderDepthOf b + 1 ≤ d₂ := Nat.le_max_left _ _
  have hd2_2 : maxVarOf A + 1 ≤ d₂ := Nat.le_max_right _ _
  have hvb1 : Preterm.VarsBelow d₂ (mkPi (.var x) A b) :=
    ⟨⟨⟨trivial, show x < d₂ by omega⟩, varsBelow_mono hd2_2 (varsBelow_of_maxVarOf A)⟩, varsBelow_mono (by omega) hvbb⟩
  have hvb2 : Preterm.VarsBelow d₂ (mkPi (.var y) A b') :=
    ⟨⟨⟨trivial, show y < d₂ by omega⟩, varsBelow_mono hd2_2 (varsBelow_of_maxVarOf A)⟩, varsBelow_mono (by omega) hvbb'⟩
  refine canonEq_of_at_one hvb1 hvb2 ?_
  rw [canonAt_mkPi, canonAt_mkPi]
  congr 1
  have hvbCan : Preterm.VarsBelow (d₂ + 1) (canonAt d [] b) :=
    varsBelow_mono (by omega) (canonAt_varsBelow hvbb (fun _ h => by simp at h))
  have hvbRep : Preterm.VarsBelow (d₂ + 1) (replaceVar x (.var y) (canonAt d [] b)) := by
    have : ∀ e, Preterm.VarsBelow (d₂ + 1) e → Preterm.VarsBelow (d₂ + 1) (replaceVar x (.var y) e) := by
      intro e he; induction e with
      | var i => by_cases hix : i = x <;> simp [replaceVar, hix, he]; exact show y < d₂ + 1 by omega
      | term _ => trivial
      | app f u ihf ihu => exact ⟨ihf he.1, ihu he.2⟩
    exact this _ hvbCan
  have hr1 : replaceVar y (.var d₂) (canonAt (d₂ + 1) [] b') = canonAt (d₂ + 1) [(y, d₂)] b' := by
    simpa using replaceVar_canonAt (x := y) (y := d₂) (d := d₂ + 1) (env := []) (e := b')
      (by omega) (fun _ h => by simp at h)
  have hr2 : replaceVar y (.var d₂) (canonAt (d₂ + 1) [] (replaceVar x (.var y) (canonAt d [] b))) =
      canonAt (d₂ + 1) [(y, d₂)] (replaceVar x (.var y) (canonAt d [] b)) := by
    simpa using replaceVar_canonAt (x := y) (y := d₂) (d := d₂ + 1) (env := [])
      (e := replaceVar x (.var y) (canonAt d [] b)) (by omega) (fun _ h => by simp at h)
  have hr3 : replaceVar x (.var d₂) (canonAt (d₂ + 1) [] (canonAt d [] b)) =
      canonAt (d₂ + 1) [(x, d₂)] (canonAt d [] b) := by
    simpa using replaceVar_canonAt (x := x) (y := d₂) (d := d₂ + 1) (env := [])
      (e := canonAt d [] b) (by omega) (fun _ h => by simp at h)
  have hr4 : replaceVar x (.var d₂) (canonAt (d₂ + 1) [] b) = canonAt (d₂ + 1) [(x, d₂)] b := by
    simpa using replaceVar_canonAt (x := x) (y := d₂) (d := d₂ + 1) (env := []) (e := b)
      (by omega) (fun _ h => by simp at h)
  have hstep : canonAt (d₂ + 1) [(y, d₂)] (replaceVar x (.var y) (canonAt d [] b)) =
      canonAt (d₂ + 1) [(x, d₂)] (canonAt d [] b) := by
    refine canonAt_replaceVar_var hnyC ?_
    intro i hiy
    by_cases hix : i = x
    · subst hix; simp [substEnv]
    · simp [substEnv, hix, hiy]
  have hself : canonAt (d₂ + 1) [] (canonAt d [] b) = canonAt (d₂ + 1) [] b :=
    canonEq_canonAt_self_expr hwf hvbb hb (d₂ + 1) hvbCan (varsBelow_mono (by omega) hvbb)
  rw [← hr1, ← hsrD (d₂ + 1) hvbRep (varsBelow_mono (by omega) hvbb'), hr2, hstep, ← hr3, hself, hr4]

/-! ### Section 3c: `ElimInv` and main `DerivesAlpha` elimination on `leanAlphaTheory` -/

theorem lookupPair_diag {ρ : List (Nat × Nat)} (h : ∀ p ∈ ρ, p.1 = p.2) (i : Nat) :
    lookupPair ρ i i := by
  induction ρ with
  | nil => rfl
  | cons p rest ih =>
      have hp : p.1 = p.2 := h p List.mem_cons_self
      by_cases hi : i = p.1
      · exact Or.inl ⟨hi, hi.trans hp⟩
      · exact Or.inr ⟨hi, hp ▸ hi, ih (fun q hq => h q (List.mem_cons_of_mem _ hq))⟩

theorem extractBoundPairs_diag {args : List Preterm} {ks : List Nat} {pairs : List (Nat × Nat)}
    (h : extractBoundPairs args args ks = some pairs) :
    ∀ p ∈ pairs, p.1 = p.2 := by
  induction ks generalizing pairs with
  | nil =>
      simp only [extractBoundPairs, Option.some.injEq] at h
      subst h; intro _ hp; cases hp
  | cons k ks ih =>
      simp only [extractBoundPairs] at h
      cases h1 : args[k]? <;> rw [h1] at h <;> try cases h
      rename_i a; cases a <;> simp at h
      cases h2 : extractBoundPairs args args ks <;> rw [h2] at h <;> simp at h
      subst h
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · rfl
      · exact ih h2 p hp'

theorem alphaEqUnder_refl_of_hasType {ctx : Context} (hg : GroundRegular ctx)
    {e : Preterm} {s : Nat} (ht : LHasType ctx e s) :
    ∀ {ρ : List (Nat × Nat)}, (∀ p ∈ ρ, p.1 = p.2) → LAlphaEqUnder ctx ρ e e := by
  suffices ∀ n (e : Preterm) (s : Nat), sizeOf e ≤ n → LHasType ctx e s →
      ∀ {ρ : List (Nat × Nat)}, (∀ p ∈ ρ, p.1 = p.2) → LAlphaEqUnder ctx ρ e e by
    intro ρ hdiag; exact this (sizeOf e) e s (Nat.le_refl _) ht hdiag
  intro n
  induction n with
  | zero => intro e _ hsz; cases e <;> simp at hsz
  | succ n ih =>
      intro e s hsz ht ρ hdiag
      rcases hasType_head_args ht with ⟨i, b, rfl, _, hi, _⟩ | ⟨tid, td, args, rfl, hf, _, _, hsplit, hfa⟩
      · cases b with
        | bound s' => exact .bvar hi hi (lookupPair_diag hdiag i)
        | regular s' deps =>
            have hdeps : deps = ∅ := hg (.regular s' deps) (List.mem_of_getElem? hi) s' deps rfl
            subst hdeps
            exact .rvar hi (fun d hd => by simp [boundDeps] at hd)
      · simp only [List.append_nil] at hsplit; subst hsplit
        refine .term hf (List.Forall₂.length_eq hfa) (List.Forall₂.length_eq hfa) ?_ ?_
        · intro p s' hp
          have hpTd : p < td.arguments.length := (List.getElem?_eq_some_iff.mp hp).1
          have hpA : p < args.length := by have := List.Forall₂.length_eq hfa; omega
          have hfits := forall₂_getElem hfa hpA hpTd
          have hbp : td.arguments[p] = .bound s' := by
            rw [List.getElem?_eq_getElem hpTd] at hp; exact Option.some.inj hp
          rw [hbp] at hfits
          generalize haEq : args[p] = ap at hfits
          cases hfits with
          | bound hx =>
              rename_i x
              exact ⟨x, x, by rw [List.getElem?_eq_getElem hpA, haEq],
                by rw [List.getElem?_eq_getElem hpA, haEq], hx, hx⟩
        · intro p s' deps a₁ a₂ pairs hp ha1 ha2 hext
          rw [ha1] at ha2; cases ha2
          have hpTd : p < td.arguments.length := (List.getElem?_eq_some_iff.mp hp).1
          have hpA : p < args.length := (List.getElem?_eq_some_iff.mp ha1).1
          have hfits := forall₂_getElem hfa hpA hpTd
          have hbp : td.arguments[p] = .regular s' deps := by
            rw [List.getElem?_eq_getElem hpTd] at hp; exact Option.some.inj hp
          rw [hbp] at hfits
          have haT : LHasType ctx a₁ s' := by
            have h := fitsBinder_regular_hasType hfits
            have : args[p] = a₁ := by rw [List.getElem?_eq_getElem hpA] at ha1; exact Option.some.inj ha1
            rwa [this] at h
          have haMem : a₁ ∈ args := List.mem_of_getElem? ha1
          refine ih a₁ s' (by have := sizeOf_mem_applyArgs (f := .term tid) haMem; omega) haT ?_
          intro q hq
          rcases List.mem_append.mp hq with h1 | h2
          · exact extractBoundPairs_diag hext q h1
          · exact hdiag q h2

theorem alphaEq_refl_of_hasType {ctx : Context} (hg : GroundRegular ctx)
    {e : Preterm} {s : Nat} (ht : LHasType ctx e s) : LAlphaEq ctx e e :=
  alphaEqUnder_refl_of_hasType hg ht (fun _ h => by cases h)

theorem extractBoundPairs_comp {args₁ args₂ args₃ : List Preterm} {ks : List Nat}
    {pairs₁₃ : List (Nat × Nat)}
    (hb₂ : ∀ k ∈ ks, ∃ x₂, args₂[k]? = some (.var x₂))
    (h13 : extractBoundPairs args₁ args₃ ks = some pairs₁₃) :
    ∃ pairs₁₂ pairs₂₃,
      extractBoundPairs args₁ args₂ ks = some pairs₁₂ ∧
      extractBoundPairs args₂ args₃ ks = some pairs₂₃ ∧
      ∀ ρ₁ ρ₂ ρ, (∀ i j k, lookupPair ρ₁ i j → lookupPair ρ₂ j k → lookupPair ρ i k) →
        ∀ i j k, lookupPair (pairs₁₂ ++ ρ₁) i j → lookupPair (pairs₂₃ ++ ρ₂) j k →
          lookupPair (pairs₁₃ ++ ρ) i k := by
  induction ks generalizing pairs₁₃ with
  | nil =>
      simp only [extractBoundPairs, Option.some.injEq] at h13
      subst h13
      exact ⟨[], [], rfl, rfl, fun _ _ _ hcomp => hcomp⟩
  | cons k ks ih =>
      simp only [extractBoundPairs] at h13
      cases h1 : args₁[k]? <;> rw [h1] at h13 <;> try cases h13
      rename_i a1; cases a1 <;> simp at h13
      rename_i x1
      cases h3 : args₃[k]? <;> rw [h3] at h13 <;> try cases h13
      rename_i a3; cases a3 <;> simp at h13
      rename_i x3
      cases hr : extractBoundPairs args₁ args₃ ks <;> rw [hr] at h13 <;> simp at h13
      subst h13
      obtain ⟨x₂, hx2⟩ := hb₂ k List.mem_cons_self
      obtain ⟨p12, p23, hp12, hp23, hcomp'⟩ :=
        ih (fun k' hk' => hb₂ k' (List.mem_cons_of_mem _ hk')) hr
      refine ⟨(x1, x₂) :: p12, (x₂, x3) :: p23, ?_, ?_, ?_⟩
      · simp [extractBoundPairs, h1, hx2, hp12]
      · simp [extractBoundPairs, hx2, h3, hp23]
      · intro ρ₁ ρ₂ ρ hcomp
        exact lookupPair_comp_cons (hcomp' ρ₁ ρ₂ ρ hcomp)

theorem alphaEqUnder_comp {ctx : Context}
    {ρ₁ ρ₂ ρ : List (Nat × Nat)} {e₁ e₂ e₃ : Preterm}
    (hcomp : ∀ i j k, lookupPair ρ₁ i j → lookupPair ρ₂ j k → lookupPair ρ i k)
    (h12 : LAlphaEqUnder ctx ρ₁ e₁ e₂) (h23 : LAlphaEqUnder ctx ρ₂ e₂ e₃) :
    LAlphaEqUnder ctx ρ e₁ e₃ := by
  induction h12 generalizing ρ₂ ρ e₃ with
  | bvar hi hj hlp1 =>
      generalize heq : Preterm.var _ = e at h23
      cases h23 with
      | bvar hcj hck hlp2 =>
          cases heq
          rw [hj] at hcj; cases hcj
          exact .bvar hi hck (hcomp _ _ _ hlp1 hlp2)
      | rvar hcj _ => cases heq; rw [hj] at hcj; cases hcj
      | @term _ tid td args1 args2 _ _ _ _ _ =>
          cases args1 using List.reverseRecOn with
          | nil => simp [Preterm.applyArgs] at heq
          | append_singleton xs x => rw [Preterm.applyArgs_append] at heq; simp [Preterm.applyArgs] at heq
  | rvar hi hbd1 =>
      generalize heq : Preterm.var _ = e at h23
      cases h23 with
      | bvar hci _ _ => cases heq; rw [hi] at hci; cases hci
      | rvar hci hbd2 =>
          cases heq
          rw [hi] at hci; cases hci
          exact .rvar hi (fun d hd => hcomp d d d (hbd1 d hd) (hbd2 d hd))
      | @term _ tid td args1 args2 _ _ _ _ _ =>
          cases args1 using List.reverseRecOn with
          | nil => simp [Preterm.applyArgs] at heq
          | append_singleton xs x => rw [Preterm.applyArgs_append] at heq; simp [Preterm.applyArgs] at heq
  | @term ρ₁ tid td args₁ args₂ hsig hl1 hl2 hb1 hreg1 ih =>
      generalize heq : Preterm.applyArgs (.term tid) args₂ = e at h23
      cases h23 with
      | bvar =>
          cases args₂ using List.reverseRecOn with
          | nil => simp [Preterm.applyArgs] at heq
          | append_singleton xs x => rw [Preterm.applyArgs_append] at heq; simp [Preterm.applyArgs] at heq
      | rvar =>
          cases args₂ using List.reverseRecOn with
          | nil => simp [Preterm.applyArgs] at heq
          | append_singleton xs x => rw [Preterm.applyArgs_append] at heq; simp [Preterm.applyArgs] at heq
      | @term _ tid' td' args₂' args₃ hsig' hl2' hl3 hb2 hreg2 =>
          have hinj := applyArgs_term_inj heq
          rcases hinj with ⟨rfl, rfl⟩
          rw [hsig] at hsig'; cases hsig'
          refine .term hsig hl1 hl3 ?_ ?_
          · intro p s hp
            obtain ⟨x₁, x₂, hx1, hx2, hcx1, _⟩ := hb1 p s hp
            obtain ⟨x₂', x₃, hx2', hx3, _, hcx3⟩ := hb2 p s hp
            exact ⟨x₁, x₃, hx1, hx3, hcx1, hcx3⟩
          · intro p s deps a₁ a₃ pairs₁₃ hp ha1 ha3 hext13
            have hpLt : p < args₂.length := by
              have := (List.getElem?_eq_some_iff.mp hp).1; omega
            have ha2 : args₂[p]? = some args₂[p] := List.getElem?_eq_getElem hpLt
            have hbound2 : ∀ k ∈ boundDeps td.arguments deps, ∃ x₂, args₂[k]? = some (.var x₂) := by
              intro k hk
              simp only [boundDeps, boundPositions, List.mem_filter, List.mem_range, Context.isBound] at hk
              cases htk : td.arguments[k]? with
              | none => rw [htk] at hk; simp at hk
              | some bd =>
                  cases bd with
                  | regular _ _ => rw [htk] at hk; simp at hk
                  | bound sb =>
                      obtain ⟨_, x₂, _, hx2, _, _⟩ := hb1 k sb htk
                      exact ⟨x₂, hx2⟩
            obtain ⟨p12, p23, hp12, hp23, hcompP⟩ := extractBoundPairs_comp hbound2 hext13
            exact ih p s deps a₁ args₂[p] p12 hp ha1 ha2 hp12 (hcompP ρ₁ ρ₂ ρ hcomp)
              (hreg2 p s deps args₂[p] a₃ p23 hp ha2 ha3 hp23)

theorem alphaEq_trans {ctx : Context} {e₁ e₂ e₃ : Preterm}
    (h12 : LAlphaEq ctx e₁ e₂) (h23 : LAlphaEq ctx e₂ e₃) : LAlphaEq ctx e₁ e₃ :=
  alphaEqUnder_comp (ρ₁ := []) (ρ₂ := []) (ρ := []) (fun _ _ _ h1 h2 => Eq.trans h1 h2) h12 h23

theorem alphaEqUnder_preserves_hasType {ctx : Context} {ρ : List (Nat × Nat)} {e₁ e₂ : Preterm} {s : Nat}
    (ht : LHasType ctx e₁ s) (hα : LAlphaEqUnder ctx ρ e₁ e₂) :
    LHasType ctx e₂ s := by
  induction hα generalizing s with
  | bvar hi hj _ =>
      cases ht with
      | var hi' =>
          rw [hi] at hi'; cases hi'
          exact .var hj
  | rvar hi _ => exact ht
  | @term ρ tid td args₁ args₂ hsig hl1 hl2 hb hreg ih =>
      rcases hasType_head_args ht with ⟨_, _, heq, _, _, _⟩ | ⟨tid', td', args₁', heq, hf', hrs', pref, hsplit, hfa⟩
      · cases args₁ using List.reverseRecOn with
        | nil => simp [Preterm.applyArgs] at heq
        | append_singleton xs x => rw [Preterm.applyArgs_append] at heq; simp [Preterm.applyArgs] at heq
      · have hinj := applyArgs_term_inj heq
        rcases hinj with ⟨rfl, rfl⟩
        rw [hsig] at hf'; cases hf'
        simp only [List.append_nil] at hsplit; subst hsplit; subst hrs'
        have hfits2 : List.Forall₂ (Preterm.FitsBinder leanAlphaTheory.termSignature ctx) args₂ td.arguments := by
          refine List.forall₂_iff_get.mpr ⟨hl2, fun p hp2 hpTd => ?_⟩
          simp only [List.get_eq_getElem]
          have hp1 : p < args₁.length := by omega
          have hfit1 := forall₂_getElem hfa hp1 hpTd
          cases hbp : td.arguments[p] with
          | bound sb =>
              obtain ⟨x₁, x₂, _, hx2, _, hcx2⟩ := hb p sb (by rw [List.getElem?_eq_getElem hpTd, hbp])
              have hEq2 : args₂[p] = .var x₂ := by
                rw [List.getElem?_eq_getElem hp2] at hx2; exact Option.some.inj hx2
              rw [hEq2]; exact .bound hcx2
          | regular sr deps =>
              rw [hbp] at hfit1
              have ht1 := fitsBinder_regular_hasType hfit1
              have hbound : ∀ k ∈ boundDeps td.arguments deps,
                  ∃ x₁ x₂, args₁[k]? = some (.var x₁) ∧ args₂[k]? = some (.var x₂) := by
                intro k hk
                simp only [boundDeps, boundPositions, List.mem_filter, List.mem_range, Context.isBound] at hk
                cases htk : td.arguments[k]? with
                | none => rw [htk] at hk; simp at hk
                | some bd =>
                    cases bd with
                    | regular _ _ => rw [htk] at hk; simp at hk
                    | bound sb =>
                        obtain ⟨x₁, x₂, hx1, hx2, _, _⟩ := hb k sb htk
                        exact ⟨x₁, x₂, hx1, hx2⟩
              have hexists : ∃ pairs, extractBoundPairs args₁ args₂ (boundDeps td.arguments deps) = some pairs := by
                clear hreg ih
                generalize boundDeps td.arguments deps = ks at hbound
                induction ks with
                | nil => exact ⟨[], rfl⟩
                | cons k ks ihk =>
                    obtain ⟨x₁, x₂, hx1, hx2⟩ := hbound k List.mem_cons_self
                    obtain ⟨ps, hps⟩ := ihk (fun k' hk' => hbound k' (List.mem_cons_of_mem _ hk'))
                    exact ⟨(x₁, x₂) :: ps, by simp [extractBoundPairs, hx1, hx2, hps]⟩
              obtain ⟨pairs, hpairs⟩ := hexists
              exact .regular (ih p sr deps args₁[p] args₂[p] pairs
                (by rw [List.getElem?_eq_getElem hpTd, hbp])
                (List.getElem?_eq_getElem hp1) (List.getElem?_eq_getElem hp2) hpairs ht1)
        exact hasType_applyArgs_of_fits hsig hfits2

theorem InstExprAlpha.mono_rho {ctx : Context} {hyps : List Preterm} {ls : Preterm}
    {ρ₁ ρ₂ : List (Nat × Nat)} {a b : Preterm}
    (hmono : ∀ i j, lookupPair ρ₁ i j → lookupPair ρ₂ i j)
    (hie : InstExprAlpha ctx hyps ls ρ₁ a b) :
    InstExprAlpha ctx hyps ls ρ₂ a b := by
  induction hie generalizing ρ₂ with
  | var hi hj hlp => exact .var hi hj (hmono _ _ hlp)
  | univ hl₁ hl₂ hd => exact .univ hl₁ hl₂ hd
  | const hc hxs hys hd => exact .const hc hxs hys hd
  | app _ _ ihf iha => exact .app (ihf hmono) (iha hmono)
  | lam hx hy _ _ ihA ihb =>
      exact .lam hx hy (ihA hmono) (ihb (fun i j hlp => by
        rcases hlp with ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨h1, h2, hmono i j h3⟩))
  | pi hx hy _ _ ihA ihb =>
      exact .pi hx hy (ihA hmono) (ihb (fun i j hlp => by
        rcases hlp with ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨h1, h2, hmono i j h3⟩))

theorem theoremDecl_inst_hasType_claim {ctx : Context} {index : Nat} {decl : TheoremDecl}
    {args : List Preterm} {inst : TheoremInstance}
    (hsig : leanAlphaTheory.theoremSignature index = some decl)
    (hinst : TheoremDecl.Instantiates leanAlphaTheory.termSignature ctx decl args inst) :
    LHasType ctx inst.conclusion claimSortIdx := by
  have hadm := tableWF_thm leanAlphaTheory_tableWF hsig
  rcases hadm.conclusion with ⟨s, info, hty, hsort, hprov⟩
  have hsEq := leanAlpha_provable_sort_eq_claim hsort hprov
  subst hsEq
  exact Preterm.HasType.substitute hty hinst.admissible.1 hinst.conclusion

/-- Structural invariant preserved by every step of `DerivesAlpha leanAlphaTheory (extCtx ctx₀ m) hyps c`. -/
structure ElimInv (ctx₀ ctx : Context) (hyps : List Preterm) (c : Preterm) : Prop where
  typed : LHasType ctx c claimSortIdx
  atomic : isAtomicClaimHead c = true → ∃ k, LDerives (extCtx ctx k) hyps c
  instExpr : ∀ ls a b, c = mkInstExpr ls a b → InstExprAlpha ctx hyps ls [] a b
  subst : ∀ x a b r, c = mkSubst (.var x) a b r → SubstRel x a b r
  has : ∀ E name k A, c = mkHas E name k A →
    ∃ A₀, InstReady ctx₀ A₀ ∧ LAlphaEq ctx A₀ A ∧ mkHas E name k A₀ ∈ hyps
  equation : ∀ E k a b T, c = mkEquation E k a b T →
    ∃ a₀ b₀ T₀, InstReady ctx₀ a₀ ∧ InstReady ctx₀ b₀ ∧ InstReady ctx₀ T₀ ∧
      LAlphaEq ctx a₀ a ∧ LAlphaEq ctx b₀ b ∧ LAlphaEq ctx T₀ T ∧
      mkEquation E k a₀ b₀ T₀ ∈ hyps
  lookup : ∀ G x A, c = mkLookup G x A →
    ∃ M, ctx.length ≤ M ∧
      ∀ base ≥ M, ∃ k, LDerives (extCtx ctx k) hyps
        (mkLookup (canonAt base [] G) (canonAt base [] x) (canonAt base [] A))
  eq : ∀ E n G a b A, c = mkEq E n G a b A →
    ∃ M, ctx.length ≤ M ∧
      ∀ base ≥ M, ∃ k, LDerives (extCtx ctx k) hyps
        (mkEq E n (canonAt base [] G) (canonAt base [] a) (canonAt base [] b) (canonAt base [] A))
  alpha : ∀ a b, c = mkAlpha a b → CanonEq a b

theorem ElimInv.ofAtomic {ctx₀ ctx : Context} {hyps : List Preterm} {c : Preterm}
    (ht : LHasType ctx c claimSortIdx) (hhead : isAtomicClaimHead c = true)
    (hder : ∃ k, LDerives (extCtx ctx k) hyps c) : ElimInv ctx₀ ctx hyps c := by
  have hne : ∀ (tid : Nat) (args : List Preterm), 38 ≤ tid → c ≠ Preterm.applyArgs (.term tid) args := by
    intro tid args hge heq; subst heq
    rw [isAtomicClaimHead, headTermIdx_applyArgs] at hhead
    simp at hhead; omega
  exact ⟨ht, fun _ => hder,
    fun _ _ _ h => absurd h (hne instExprTermIdx _ (by decide)),
    fun _ _ _ _ h => absurd h (hne substTermIdx _ (by decide)),
    fun _ _ _ _ h => absurd h (hne hasTermIdx _ (by decide)),
    fun _ _ _ _ _ h => absurd h (hne equationTermIdx _ (by decide)),
    fun _ _ _ h => absurd h (hne lookupTermIdx _ (by decide)),
    fun _ _ _ _ _ _ h => absurd h (hne eqTermIdx _ (by decide)),
    fun _ _ h => absurd h (hne alphaTermIdx _ (by decide))⟩

theorem ElimInv.ofInstExpr {ctx₀ ctx : Context} {hyps : List Preterm} {ls a b : Preterm}
    (ht : LHasType ctx (mkInstExpr ls a b) claimSortIdx)
    (h : InstExprAlpha ctx hyps ls [] a b) : ElimInv ctx₀ ctx hyps (mkInstExpr ls a b) :=
  ⟨ht,
    fun hh => by rw [mkInstExpr, isAtomicClaimHead, headTermIdx_applyArgs] at hh; simp [instExprTermIdx] at hh,
    fun _ _ _ heq => by
      obtain ⟨_, hargs⟩ := applyArgs_term_inj heq; simp at hargs
      rcases hargs with ⟨rfl, rfl, rfl⟩; exact h,
    fun _ _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [instExprTermIdx, substTermIdx] at this,
    fun _ _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [instExprTermIdx, hasTermIdx] at this,
    fun _ _ _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [instExprTermIdx, equationTermIdx] at this,
    fun _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [instExprTermIdx, lookupTermIdx] at this,
    fun _ _ _ _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [instExprTermIdx, eqTermIdx] at this,
    fun _ _ heq => by have := (applyArgs_term_inj heq).1; simp [instExprTermIdx, alphaTermIdx] at this⟩

theorem ElimInv.ofSubst {ctx₀ ctx : Context} {hyps : List Preterm} {x : Nat} {a b r : Preterm}
    (ht : LHasType ctx (mkSubst (.var x) a b r) claimSortIdx)
    (h : SubstRel x a b r) : ElimInv ctx₀ ctx hyps (mkSubst (.var x) a b r) :=
  ⟨ht,
    fun hh => by rw [mkSubst, isAtomicClaimHead, headTermIdx_applyArgs] at hh; simp [substTermIdx] at hh,
    fun _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [substTermIdx, instExprTermIdx] at this,
    fun _ _ _ _ heq => by
      obtain ⟨_, hargs⟩ := applyArgs_term_inj heq; simp at hargs
      rcases hargs with ⟨rfl, rfl, rfl, rfl⟩; exact h,
    fun _ _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [substTermIdx, hasTermIdx] at this,
    fun _ _ _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [substTermIdx, equationTermIdx] at this,
    fun _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [substTermIdx, lookupTermIdx] at this,
    fun _ _ _ _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [substTermIdx, eqTermIdx] at this,
    fun _ _ heq => by have := (applyArgs_term_inj heq).1; simp [substTermIdx, alphaTermIdx] at this⟩

theorem ElimInv.ofHas {ctx₀ ctx : Context} {hyps : List Preterm} {E name k A : Preterm}
    (ht : LHasType ctx (mkHas E name k A) claimSortIdx)
    (h : ∃ A₀, InstReady ctx₀ A₀ ∧ LAlphaEq ctx A₀ A ∧ mkHas E name k A₀ ∈ hyps) :
    ElimInv ctx₀ ctx hyps (mkHas E name k A) :=
  ⟨ht,
    fun hh => by rw [mkHas, isAtomicClaimHead, headTermIdx_applyArgs] at hh; simp [hasTermIdx] at hh,
    fun _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [hasTermIdx, instExprTermIdx] at this,
    fun _ _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [hasTermIdx, substTermIdx] at this,
    fun _ _ _ _ heq => by
      obtain ⟨_, hargs⟩ := applyArgs_term_inj heq; simp at hargs
      rcases hargs with ⟨rfl, rfl, rfl, rfl⟩; exact h,
    fun _ _ _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [hasTermIdx, equationTermIdx] at this,
    fun _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [hasTermIdx, lookupTermIdx] at this,
    fun _ _ _ _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [hasTermIdx, eqTermIdx] at this,
    fun _ _ heq => by have := (applyArgs_term_inj heq).1; simp [hasTermIdx, alphaTermIdx] at this⟩

theorem ElimInv.ofEquation {ctx₀ ctx : Context} {hyps : List Preterm} {E k a b T : Preterm}
    (ht : LHasType ctx (mkEquation E k a b T) claimSortIdx)
    (h : ∃ a₀ b₀ T₀, InstReady ctx₀ a₀ ∧ InstReady ctx₀ b₀ ∧ InstReady ctx₀ T₀ ∧
      LAlphaEq ctx a₀ a ∧ LAlphaEq ctx b₀ b ∧ LAlphaEq ctx T₀ T ∧
      mkEquation E k a₀ b₀ T₀ ∈ hyps) :
    ElimInv ctx₀ ctx hyps (mkEquation E k a b T) :=
  ⟨ht,
    fun hh => by rw [mkEquation, isAtomicClaimHead, headTermIdx_applyArgs] at hh; simp [equationTermIdx] at hh,
    fun _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [equationTermIdx, instExprTermIdx] at this,
    fun _ _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [equationTermIdx, substTermIdx] at this,
    fun _ _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [equationTermIdx, hasTermIdx] at this,
    fun _ _ _ _ _ heq => by
      obtain ⟨_, hargs⟩ := applyArgs_term_inj heq; simp at hargs
      rcases hargs with ⟨rfl, rfl, rfl, rfl, rfl⟩; exact h,
    fun _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [equationTermIdx, lookupTermIdx] at this,
    fun _ _ _ _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [equationTermIdx, eqTermIdx] at this,
    fun _ _ heq => by have := (applyArgs_term_inj heq).1; simp [equationTermIdx, alphaTermIdx] at this⟩

theorem ElimInv.ofLookup {ctx₀ ctx : Context} {hyps : List Preterm} {G x A : Preterm}
    (ht : LHasType ctx (mkLookup G x A) claimSortIdx)
    (h : ∃ M, ctx.length ≤ M ∧
      ∀ base ≥ M, ∃ k, LDerives (extCtx ctx k) hyps
        (mkLookup (canonAt base [] G) (canonAt base [] x) (canonAt base [] A))) :
    ElimInv ctx₀ ctx hyps (mkLookup G x A) :=
  ⟨ht,
    fun hh => by rw [mkLookup, isAtomicClaimHead, headTermIdx_applyArgs] at hh; simp [lookupTermIdx] at hh,
    fun _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [lookupTermIdx, instExprTermIdx] at this,
    fun _ _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [lookupTermIdx, substTermIdx] at this,
    fun _ _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [lookupTermIdx, hasTermIdx] at this,
    fun _ _ _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [lookupTermIdx, equationTermIdx] at this,
    fun _ _ _ heq => by
      obtain ⟨_, hargs⟩ := applyArgs_term_inj heq; simp at hargs
      rcases hargs with ⟨rfl, rfl, rfl⟩; exact h,
    fun _ _ _ _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [lookupTermIdx, eqTermIdx] at this,
    fun _ _ heq => by have := (applyArgs_term_inj heq).1; simp [lookupTermIdx, alphaTermIdx] at this⟩

theorem ElimInv.ofEq {ctx₀ ctx : Context} {hyps : List Preterm} {E n G a b A : Preterm}
    (ht : LHasType ctx (mkEq E n G a b A) claimSortIdx)
    (h : ∃ M, ctx.length ≤ M ∧
      ∀ base ≥ M, ∃ k, LDerives (extCtx ctx k) hyps
        (mkEq E n (canonAt base [] G) (canonAt base [] a) (canonAt base [] b) (canonAt base [] A))) :
    ElimInv ctx₀ ctx hyps (mkEq E n G a b A) :=
  ⟨ht,
    fun hh => by rw [mkEq, isAtomicClaimHead, headTermIdx_applyArgs] at hh; simp [eqTermIdx] at hh,
    fun _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [eqTermIdx, instExprTermIdx] at this,
    fun _ _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [eqTermIdx, substTermIdx] at this,
    fun _ _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [eqTermIdx, hasTermIdx] at this,
    fun _ _ _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [eqTermIdx, equationTermIdx] at this,
    fun _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [eqTermIdx, lookupTermIdx] at this,
    fun _ _ _ _ _ _ heq => by
      obtain ⟨_, hargs⟩ := applyArgs_term_inj heq; simp at hargs
      rcases hargs with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; exact h,
    fun _ _ heq => by have := (applyArgs_term_inj heq).1; simp [eqTermIdx, alphaTermIdx] at this⟩

theorem ElimInv.ofAlpha {ctx₀ ctx : Context} {hyps : List Preterm} {a b : Preterm}
    (ht : LHasType ctx (mkAlpha a b) claimSortIdx)
    (h : CanonEq a b) : ElimInv ctx₀ ctx hyps (mkAlpha a b) :=
  ⟨ht,
    fun hh => by rw [mkAlpha, isAtomicClaimHead, headTermIdx_applyArgs] at hh; simp [alphaTermIdx] at hh,
    fun _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [alphaTermIdx, instExprTermIdx] at this,
    fun _ _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [alphaTermIdx, substTermIdx] at this,
    fun _ _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [alphaTermIdx, hasTermIdx] at this,
    fun _ _ _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [alphaTermIdx, equationTermIdx] at this,
    fun _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [alphaTermIdx, lookupTermIdx] at this,
    fun _ _ _ _ _ _ heq => by have := (applyArgs_term_inj heq).1; simp [alphaTermIdx, eqTermIdx] at this,
    fun _ _ heq => by
      obtain ⟨_, hargs⟩ := applyArgs_term_inj heq; simp at hargs
      rcases hargs with ⟨rfl, rfl⟩; exact h⟩

theorem ElimInv.alphaConv {ctx₀ ctx : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    {c₁ c₂ : Preterm} (hα : LAlphaEq ctx c₁ c₂) (hi : ElimInv ctx₀ ctx hyps c₁) :
    ElimInv ctx₀ ctx hyps c₂ := by
  have ht2 : LHasType ctx c₂ claimSortIdx := alphaEqUnder_preserves_hasType hi.typed hα
  refine ⟨ht2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hhead2
    have hhead1 : isAtomicClaimHead c₁ = true := by
      cases hα with
      | bvar => simp [isAtomicClaimHead, headTermIdx] at hhead2
      | rvar => simp [isAtomicClaimHead, headTermIdx] at hhead2
      | term _ _ _ _ _ =>
          rw [isAtomicClaimHead, headTermIdx_applyArgs] at hhead2 ⊢
          exact hhead2
    have hEq := alphaEqUnder_eq_of_atomic_claim hwf hhead1 hi.typed hα
    subst hEq; exact hi.atomic hhead1
  · intro ls₂ a₂ b₂ heq2
    subst heq2
    generalize heq : mkInstExpr ls₂ a₂ b₂ = e₂ at hα
    cases hα with
    | bvar => simp [mkInstExpr, Preterm.applyArgs] at heq
    | rvar => simp [mkInstExpr, Preterm.applyArgs] at heq
    | @term _ tid td args₁ args₂ hsig hl1 hl2 _ hreg =>
        have hinj := applyArgs_term_inj heq
        rcases hinj with ⟨rfl, rfl⟩
        rw [td_instExpr] at hsig; cases hsig
        rcases args₁ with _ | ⟨ls₁, _ | ⟨a₁, _ | ⟨b₁, _ | _⟩⟩⟩ <;> simp at hl1
        have hαls : LAlphaEq ctx ls₁ ls₂ := by
          simpa [LAlphaEq, AlphaEq] using hreg 0 levelsSortIdx ∅ ls₁ ls₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
        have hαa : LAlphaEq ctx a₁ a₂ := by
          simpa [LAlphaEq, AlphaEq] using hreg 1 exprSortIdx ∅ a₁ a₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
        have hαb : LAlphaEq ctx b₁ b₂ := by
          simpa [LAlphaEq, AlphaEq] using hreg 2 exprSortIdx ∅ b₁ b₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
        have htls1 : LHasType ctx ls₁ levelsSortIdx := by
          rcases hasType_head_args hi.typed with ⟨_, _, h, _, _, _⟩ | ⟨_, _, _, h, hf, _, _, hs, hfa⟩
          · simp [Preterm.applyArgs] at h
          · obtain ⟨rfl, rfl⟩ := applyArgs_term_inj h; rw [td_instExpr] at hf; cases hf
            simp at hs; subst hs
            rcases hfa with _ | ⟨ha0, _⟩; exact fitsBinder_regular_hasType ha0
        have hlsEq := alphaEqUnder_eq_of_atomic hwf (by decide) htls1 hαls
        subst hlsEq
        have hie1 := hi.instExpr ls₁ a₁ b₁ rfl
        have hie2 := InstExprAlpha.alpha_left hwf (ρ₁ := []) (ρ₂ := []) (ρ := [])
          (fun _ _ _ h1 h2 => Eq.trans h1 h2) (by simpa using alphaEqUnder_symm hαa) hie1
        exact InstExprAlpha.alpha_right hwf (ρ₁ := []) (ρ₂ := []) (ρ := [])
          (fun _ _ _ h1 h2 => Eq.trans h1 h2) hie2 hαb
  · intro x₂ a₂ b₂ r₂ heq2
    subst heq2
    generalize heq : mkSubst (.var x₂) a₂ b₂ r₂ = e₂ at hα
    cases hα with
    | bvar => simp [mkSubst, Preterm.applyArgs] at heq
    | rvar => simp [mkSubst, Preterm.applyArgs] at heq
    | @term _ tid td args₁ args₂ hsig hl1 hl2 hbd hreg =>
        have hinj := applyArgs_term_inj heq
        rcases hinj with ⟨rfl, rfl⟩
        rw [td_subst] at hsig; cases hsig
        obtain ⟨x₁, x₂', hx1, hx2', hcx1, hcx2⟩ := hbd 0 exprSortIdx rfl
        rcases args₁ with _ | ⟨a10, _ | ⟨a₁, _ | ⟨b₁, _ | ⟨r₁, _ | _⟩⟩⟩⟩ <;> simp at hl1
        simp only [List.getElem?_cons_zero, Option.some.injEq, Preterm.var.injEq] at hx1 hx2'
        subst hx1; subst hx2'
        have hαa : LAlphaEq ctx a₁ a₂ := by
          simpa [LAlphaEq, AlphaEq] using hreg 1 exprSortIdx ∅ a₁ a₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
        have hαb : LAlphaEqUnder ctx [(x₁, x₂)] b₁ b₂ := by
          simpa using hreg 2 exprSortIdx {0} b₁ b₂ [(x₁, x₂)] rfl rfl rfl (by rw [boundDeps_subst]; rfl)
        have hαr : LAlphaEq ctx r₁ r₂ := by
          simpa [LAlphaEq, AlphaEq] using hreg 3 exprSortIdx ∅ r₁ r₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
        have ⟨ha1, hb1, hr1⟩ : LHasType ctx a₁ exprSortIdx ∧ LHasType ctx b₁ exprSortIdx ∧ LHasType ctx r₁ exprSortIdx := by
          rcases hasType_head_args hi.typed with ⟨_, _, h, _, _, _⟩ | ⟨_, _, _, h, hf, _, _, hs, hfa⟩
          · simp [Preterm.applyArgs] at h
          · obtain ⟨rfl, rfl⟩ := applyArgs_term_inj h; rw [td_subst] at hf; cases hf
            simp at hs; subst hs
            rcases hfa with _ | ⟨_, _ | ⟨ha, _ | ⟨hb, _ | ⟨hr, _⟩⟩⟩⟩
            exact ⟨fitsBinder_regular_hasType ha, fitsBinder_regular_hasType hb, fitsBinder_regular_hasType hr⟩
        have ⟨ha2, hb2⟩ : LHasType ctx a₂ exprSortIdx ∧ LHasType ctx b₂ exprSortIdx := by
          rcases hasType_head_args ht2 with ⟨_, _, h, _, _, _⟩ | ⟨_, _, _, h, hf, _, _, hs, hfa⟩
          · simp [mkSubst, Preterm.applyArgs] at h
          · obtain ⟨rfl, rfl⟩ := applyArgs_term_inj h; rw [td_subst] at hf; cases hf
            simp at hs; subst hs
            rcases hfa with _ | ⟨_, _ | ⟨ha, _ | ⟨hb, _⟩⟩⟩
            exact ⟨fitsBinder_regular_hasType ha, fitsBinder_regular_hasType hb⟩
        exact substRel_alphaConv hwf hcx1 hcx2 ha2 hb2
          (noSubst_of_hasType_expr_or_scope (by decide) ha1)
          (noSubst_of_hasType_expr_or_scope (by decide) hb1)
          (noSubst_of_hasType_expr_or_scope (by decide) hr1)
          hαa hαb hαr (hi.subst x₁ a₁ b₁ r₁ rfl)
  · intro E₂ name₂ k₂ A₂ heq2
    subst heq2
    generalize heq : mkHas E₂ name₂ k₂ A₂ = e₂ at hα
    cases hα with
    | bvar => simp [mkHas, Preterm.applyArgs] at heq
    | rvar => simp [mkHas, Preterm.applyArgs] at heq
    | @term _ tid td args₁ args₂ hsig hl1 hl2 _ hreg =>
        have hinj := applyArgs_term_inj heq
        rcases hinj with ⟨rfl, rfl⟩
        rw [td_has] at hsig; cases hsig
        rcases args₁ with _ | ⟨E₁, _ | ⟨name₁, _ | ⟨k₁, _ | ⟨A₁, _ | _⟩⟩⟩⟩ <;> simp at hl1
        have hαE : LAlphaEq ctx E₁ E₂ := by
          simpa [LAlphaEq, AlphaEq] using hreg 0 worldSortIdx ∅ E₁ E₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
        have hαn : LAlphaEq ctx name₁ name₂ := by
          simpa [LAlphaEq, AlphaEq] using hreg 1 nameSortIdx ∅ name₁ name₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
        have hαk : LAlphaEq ctx k₁ k₂ := by
          simpa [LAlphaEq, AlphaEq] using hreg 2 numSortIdx ∅ k₁ k₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
        have hαA : LAlphaEq ctx A₁ A₂ := by
          simpa [LAlphaEq, AlphaEq] using hreg 3 exprSortIdx ∅ A₁ A₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
        have ⟨hE1, hn1, hk1⟩ : LHasType ctx E₁ worldSortIdx ∧ LHasType ctx name₁ nameSortIdx ∧ LHasType ctx k₁ numSortIdx := by
          rcases hasType_head_args hi.typed with ⟨_, _, h, _, _, _⟩ | ⟨_, _, _, h, hf, _, _, hs, hfa⟩
          · simp [Preterm.applyArgs] at h
          · obtain ⟨rfl, rfl⟩ := applyArgs_term_inj h; rw [td_has] at hf; cases hf
            simp at hs; subst hs
            rcases hfa with _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _⟩⟩⟩
            exact ⟨fitsBinder_regular_hasType h0, fitsBinder_regular_hasType h1, fitsBinder_regular_hasType h2⟩
        have hEqE := alphaEqUnder_eq_of_atomic hwf (by decide) hE1 hαE
        have hEqn := alphaEqUnder_eq_of_atomic hwf (by decide) hn1 hαn
        have hEqk := alphaEqUnder_eq_of_atomic hwf (by decide) hk1 hαk
        subst hEqE; subst hEqn; subst hEqk
        obtain ⟨A₀, hrA₀, hαA₀, hmem⟩ := hi.has E₁ name₁ k₁ A₁ rfl
        exact ⟨A₀, hrA₀, alphaEq_trans hαA₀ hαA, hmem⟩
  · intro E₂ k₂ a₂ b₂ T₂ heq2
    subst heq2
    generalize heq : mkEquation E₂ k₂ a₂ b₂ T₂ = e₂ at hα
    cases hα with
    | bvar => simp [mkEquation, Preterm.applyArgs] at heq
    | rvar => simp [mkEquation, Preterm.applyArgs] at heq
    | @term _ tid td args₁ args₂ hsig hl1 hl2 _ hreg =>
        have hinj := applyArgs_term_inj heq
        rcases hinj with ⟨rfl, rfl⟩
        rw [td_equation] at hsig; cases hsig
        rcases args₁ with _ | ⟨E₁, _ | ⟨k₁, _ | ⟨a₁, _ | ⟨b₁, _ | ⟨T₁, _ | _⟩⟩⟩⟩⟩ <;> simp at hl1
        have hαE : LAlphaEq ctx E₁ E₂ := by
          simpa [LAlphaEq, AlphaEq] using hreg 0 worldSortIdx ∅ E₁ E₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
        have hαk : LAlphaEq ctx k₁ k₂ := by
          simpa [LAlphaEq, AlphaEq] using hreg 1 numSortIdx ∅ k₁ k₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
        have hαa : LAlphaEq ctx a₁ a₂ := by
          simpa [LAlphaEq, AlphaEq] using hreg 2 exprSortIdx ∅ a₁ a₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
        have hαb : LAlphaEq ctx b₁ b₂ := by
          simpa [LAlphaEq, AlphaEq] using hreg 3 exprSortIdx ∅ b₁ b₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
        have hαT : LAlphaEq ctx T₁ T₂ := by
          simpa [LAlphaEq, AlphaEq] using hreg 4 exprSortIdx ∅ T₁ T₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
        have ⟨hE1, hk1⟩ : LHasType ctx E₁ worldSortIdx ∧ LHasType ctx k₁ numSortIdx := by
          rcases hasType_head_args hi.typed with ⟨_, _, h, _, _, _⟩ | ⟨_, _, _, h, hf, _, _, hs, hfa⟩
          · simp [Preterm.applyArgs] at h
          · obtain ⟨rfl, rfl⟩ := applyArgs_term_inj h; rw [td_equation] at hf; cases hf
            simp at hs; subst hs
            rcases hfa with _ | ⟨h0, _ | ⟨h1, _⟩⟩
            exact ⟨fitsBinder_regular_hasType h0, fitsBinder_regular_hasType h1⟩
        have hEqE := alphaEqUnder_eq_of_atomic hwf (by decide) hE1 hαE
        have hEqk := alphaEqUnder_eq_of_atomic hwf (by decide) hk1 hαk
        subst hEqE; subst hEqk
        obtain ⟨a₀, b₀, T₀, hra, hrb, hrT, h1, h2, h3, hmem⟩ := hi.equation E₁ k₁ a₁ b₁ T₁ rfl
        exact ⟨a₀, b₀, T₀, hra, hrb, hrT, alphaEq_trans h1 hαa, alphaEq_trans h2 hαb, alphaEq_trans h3 hαT, hmem⟩
  · intro G₂ x₂ A₂ heq2
    subst heq2
    generalize heq : mkLookup G₂ x₂ A₂ = e₂ at hα
    cases hα with
    | bvar => simp [mkLookup, Preterm.applyArgs] at heq
    | rvar => simp [mkLookup, Preterm.applyArgs] at heq
    | @term _ tid td args₁ args₂ hsig hl1 hl2 _ hreg =>
        have hinj := applyArgs_term_inj heq
        rcases hinj with ⟨rfl, rfl⟩
        rw [td_lookup] at hsig; cases hsig
        rcases args₁ with _ | ⟨G₁, _ | ⟨x₁, _ | ⟨A₁, _ | _⟩⟩⟩ <;> simp at hl1
        have hαG : LAlphaEq ctx G₁ G₂ := by
          simpa [LAlphaEq, AlphaEq] using hreg 0 scopeSortIdx ∅ G₁ G₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
        have hαx : LAlphaEq ctx x₁ x₂ := by
          simpa [LAlphaEq, AlphaEq] using hreg 1 exprSortIdx ∅ x₁ x₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
        have hαA : LAlphaEq ctx A₁ A₂ := by
          simpa [LAlphaEq, AlphaEq] using hreg 2 exprSortIdx ∅ A₁ A₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
        have ⟨hG1, hx1, hA1⟩ : LHasType ctx G₁ scopeSortIdx ∧ LHasType ctx x₁ exprSortIdx ∧ LHasType ctx A₁ exprSortIdx := by
          rcases hasType_head_args hi.typed with ⟨_, _, h, _, _, _⟩ | ⟨_, _, _, h, hf, _, _, hs, hfa⟩
          · simp [Preterm.applyArgs] at h
          · obtain ⟨rfl, rfl⟩ := applyArgs_term_inj h; rw [td_lookup] at hf; cases hf
            simp at hs; subst hs
            rcases hfa with _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _⟩⟩⟩
            exact ⟨fitsBinder_regular_hasType h0, fitsBinder_regular_hasType h1, fitsBinder_regular_hasType h2⟩
        obtain ⟨M, hM, hrun⟩ := hi.lookup G₁ x₁ A₁ rfl
        refine ⟨M, hM, fun base hbase => ?_⟩
        rw [← canonAt_eq_of_alphaEq (noSubst_of_hasType_expr_or_scope (by decide) hG1) hαG,
            ← canonAt_eq_of_alphaEq (noSubst_of_hasType_expr_or_scope (by decide) hx1) hαx,
            ← canonAt_eq_of_alphaEq (noSubst_of_hasType_expr_or_scope (by decide) hA1) hαA]
        exact hrun base hbase
  · intro E₂ n₂ G₂ a₂ b₂ A₂ heq2
    subst heq2
    generalize heq : mkEq E₂ n₂ G₂ a₂ b₂ A₂ = e₂ at hα
    cases hα with
    | bvar => simp [mkEq, Preterm.applyArgs] at heq
    | rvar => simp [mkEq, Preterm.applyArgs] at heq
    | @term _ tid td args₁ args₂ hsig hl1 hl2 _ hreg =>
        have hinj := applyArgs_term_inj heq
        rcases hinj with ⟨rfl, rfl⟩
        rw [td_eq] at hsig; cases hsig
        rcases args₁ with _ | ⟨E₁, _ | ⟨n₁, _ | ⟨G₁, _ | ⟨a₁, _ | ⟨b₁, _ | ⟨A₁, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hl1
        have hαE : LAlphaEq ctx E₁ E₂ := by
          simpa [LAlphaEq, AlphaEq] using hreg 0 worldSortIdx ∅ E₁ E₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
        have hαn : LAlphaEq ctx n₁ n₂ := by
          simpa [LAlphaEq, AlphaEq] using hreg 1 numSortIdx ∅ n₁ n₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
        have hαG : LAlphaEq ctx G₁ G₂ := by
          simpa [LAlphaEq, AlphaEq] using hreg 2 scopeSortIdx ∅ G₁ G₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
        have hαa : LAlphaEq ctx a₁ a₂ := by
          simpa [LAlphaEq, AlphaEq] using hreg 3 exprSortIdx ∅ a₁ a₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
        have hαb : LAlphaEq ctx b₁ b₂ := by
          simpa [LAlphaEq, AlphaEq] using hreg 4 exprSortIdx ∅ b₁ b₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
        have hαA : LAlphaEq ctx A₁ A₂ := by
          simpa [LAlphaEq, AlphaEq] using hreg 5 exprSortIdx ∅ A₁ A₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
        have ⟨hE1, hn1, hG1, ha1, hb1, hA1⟩ :
            LHasType ctx E₁ worldSortIdx ∧ LHasType ctx n₁ numSortIdx ∧ LHasType ctx G₁ scopeSortIdx ∧
            LHasType ctx a₁ exprSortIdx ∧ LHasType ctx b₁ exprSortIdx ∧ LHasType ctx A₁ exprSortIdx := by
          rcases hasType_head_args hi.typed with ⟨_, _, h, _, _, _⟩ | ⟨_, _, _, h, hf, _, _, hs, hfa⟩
          · simp [Preterm.applyArgs] at h
          · obtain ⟨rfl, rfl⟩ := applyArgs_term_inj h; rw [td_eq] at hf; cases hf
            simp at hs; subst hs
            rcases hfa with _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _⟩⟩⟩⟩⟩⟩
            exact ⟨fitsBinder_regular_hasType h0, fitsBinder_regular_hasType h1, fitsBinder_regular_hasType h2,
              fitsBinder_regular_hasType h3, fitsBinder_regular_hasType h4, fitsBinder_regular_hasType h5⟩
        have hEqE := alphaEqUnder_eq_of_atomic hwf (by decide) hE1 hαE
        have hEqn := alphaEqUnder_eq_of_atomic hwf (by decide) hn1 hαn
        subst hEqE; subst hEqn
        obtain ⟨M, hM, hrun⟩ := hi.eq E₁ n₁ G₁ a₁ b₁ A₁ rfl
        refine ⟨M, hM, fun base hbase => ?_⟩
        rw [← canonAt_eq_of_alphaEq (noSubst_of_hasType_expr_or_scope (by decide) hG1) hαG,
            ← canonAt_eq_of_alphaEq (noSubst_of_hasType_expr_or_scope (by decide) ha1) hαa,
            ← canonAt_eq_of_alphaEq (noSubst_of_hasType_expr_or_scope (by decide) hb1) hαb,
            ← canonAt_eq_of_alphaEq (noSubst_of_hasType_expr_or_scope (by decide) hA1) hαA]
        exact hrun base hbase
  · intro a₂ b₂ heq2
    subst heq2
    generalize heq : mkAlpha a₂ b₂ = e₂ at hα
    cases hα with
    | bvar => simp [mkAlpha, Preterm.applyArgs] at heq
    | rvar => simp [mkAlpha, Preterm.applyArgs] at heq
    | @term _ tid td args₁ args₂ hsig hl1 hl2 _ hreg =>
        have hinj := applyArgs_term_inj heq
        rcases hinj with ⟨rfl, rfl⟩
        rw [td_alpha] at hsig; cases hsig
        rcases args₁ with _ | ⟨a₁, _ | ⟨b₁, _ | _⟩⟩ <;> simp at hl1
        have hαa : LAlphaEq ctx a₁ a₂ := by
          simpa [LAlphaEq, AlphaEq] using hreg 0 exprSortIdx ∅ a₁ a₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
        have hαb : LAlphaEq ctx b₁ b₂ := by
          simpa [LAlphaEq, AlphaEq] using hreg 1 exprSortIdx ∅ b₁ b₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
        have ⟨ha1, hb1⟩ : LHasType ctx a₁ exprSortIdx ∧ LHasType ctx b₁ exprSortIdx := by
          rcases hasType_head_args hi.typed with ⟨_, _, h, _, _, _⟩ | ⟨_, _, _, h, hf, _, _, hs, hfa⟩
          · simp [Preterm.applyArgs] at h
          · obtain ⟨rfl, rfl⟩ := applyArgs_term_inj h; rw [td_alpha] at hf; cases hf
            simp at hs; subst hs
            rcases hfa with _ | ⟨h0, _ | ⟨h1, _⟩⟩
            exact ⟨fitsBinder_regular_hasType h0, fitsBinder_regular_hasType h1⟩
        exact canonEq_trans (canonEq_symm (canonEq_of_alphaEq (noSubst_of_hasType_expr_or_scope (by decide) ha1) hαa))
          (canonEq_trans (hi.alpha a₁ b₁ rfl) (canonEq_of_alphaEq (noSubst_of_hasType_expr_or_scope (by decide) hb1) hαb))

theorem ElimInv.peelDummy {ctx₀ : Context} {m : Nat} {hyps : List Preterm} {c : Preterm}
    (hg₀ : GroundRegular ctx₀)
    (hvb : Preterm.VarsBelow (extCtx ctx₀ m).length c)
    (hi : ElimInv ctx₀ (extCtx ctx₀ (m + 1)) hyps c) :
    ElimInv ctx₀ (extCtx ctx₀ m) hyps c := by
  have heq1 : extCtx ctx₀ (m + 1) = extCtx (extCtx ctx₀ m) 1 := (extCtx_add ctx₀ m 1).symm
  rw [heq1] at hi
  refine ⟨hasType_dropExt hi.typed hvb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hh
    obtain ⟨k, dk⟩ := hi.atomic hh
    rw [extCtx_add] at dk
    exact ⟨1 + k, dk⟩
  · intro ls a b heq; subst heq
    exact (hi.instExpr ls a b rfl).peelDummy hvb.1.2 hvb.2
  · intro x a b r heq; subst heq
    exact hi.subst x a b r rfl
  · intro E name k A heq; subst heq
    obtain ⟨A₀, hrA₀, hαA₀, hmem⟩ := hi.has E name k A rfl
    have hvb0 : Preterm.VarsBelow (extCtx ctx₀ m).length A₀ :=
      varsBelow_mono (by simp [extCtx]) hrA₀.hasType.varsBelow
    exact ⟨A₀, hrA₀, alphaEqUnder_dropExt (extCtx_groundRegular (extCtx_groundRegular hg₀ m) 1) hαA₀ hvb0 hvb.2, hmem⟩
  · intro E k a b T heq; subst heq
    obtain ⟨a₀, b₀, T₀, hra, hrb, hrT, h1, h2, h3, hmem⟩ := hi.equation E k a b T rfl
    have hg1 := extCtx_groundRegular (extCtx_groundRegular hg₀ m) 1
    exact ⟨a₀, b₀, T₀, hra, hrb, hrT,
      alphaEqUnder_dropExt hg1 h1 (varsBelow_mono (by simp [extCtx]) hra.hasType.varsBelow) hvb.1.1.2,
      alphaEqUnder_dropExt hg1 h2 (varsBelow_mono (by simp [extCtx]) hrb.hasType.varsBelow) hvb.1.2,
      alphaEqUnder_dropExt hg1 h3 (varsBelow_mono (by simp [extCtx]) hrT.hasType.varsBelow) hvb.2,
      hmem⟩
  · intro G x A heq; subst heq
    obtain ⟨M, hM, hrun⟩ := hi.lookup G x A rfl
    refine ⟨M, by simp [extCtx] at hM ⊢; omega, fun base hbase => ?_⟩
    obtain ⟨k, dk⟩ := hrun base hbase
    rw [extCtx_add] at dk
    exact ⟨1 + k, dk⟩
  · intro E n G a b A heq; subst heq
    obtain ⟨M, hM, hrun⟩ := hi.eq E n G a b A rfl
    refine ⟨M, by simp [extCtx] at hM ⊢; omega, fun base hbase => ?_⟩
    obtain ⟨k, dk⟩ := hrun base hbase
    rw [extCtx_add] at dk
    exact ⟨1 + k, dk⟩
  · intro a b heq; subst heq
    exact hi.alpha a b rfl

/-- Combine a list of dummy-extended derivations into a single `Kernel.DerivesList`. -/
theorem derivesList_combine {ctx : Context} {hyps es : List Preterm}
    (h : ∀ e ∈ es, ∃ k, LDerives (extCtx ctx k) hyps e) :
    ∃ K, Kernel.DerivesList leanAlphaTheory.termSignature leanAlphaTheory.definitionSignature
      leanAlphaTheory.theoremSignature (extCtx ctx K) hyps es := by
  induction es with
  | nil => exact ⟨0, .nil⟩
  | cons e es ih =>
      obtain ⟨k₁, d₁⟩ := h e List.mem_cons_self
      obtain ⟨k₂, d₂⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have hweakenList : ∀ {a b : Nat} {xs : List Preterm}, a ≤ b →
          Kernel.DerivesList leanAlphaTheory.termSignature leanAlphaTheory.definitionSignature
            leanAlphaTheory.theoremSignature (extCtx ctx a) hyps xs →
          Kernel.DerivesList leanAlphaTheory.termSignature leanAlphaTheory.definitionSignature
            leanAlphaTheory.theoremSignature (extCtx ctx b) hyps xs := by
        intro a b xs hle dl
        induction xs with
        | nil => exact .nil
        | cons x xs ihx =>
            cases dl with
            | cons hd tl => exact .cons (extCtx_derives_mono hle hd) (ihx tl)
      exact ⟨max k₁ k₂, .cons (extCtx_derives_mono (Nat.le_max_left _ _) d₁)
        (hweakenList (Nat.le_max_right _ _) d₂)⟩

/-- Align an `eq` derivation's `(a', b', A')` to `(canonAt base [] a, canonAt base [] b, canonAt base [] A)`. -/
theorem eq_align_to_canon {ctx : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {base k : Nat} {E n G a' b' A' a b A : Preterm}
    (hbase : ctx.length ≤ base)
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hG : LHasType (extCtx ctx k) G scopeSortIdx)
    (ha' : LHasType (extCtx ctx k) a' exprSortIdx)
    (hb' : LHasType (extCtx ctx k) b' exprSortIdx)
    (hA' : LHasType (extCtx ctx k) A' exprSortIdx)
    (ha : LHasType ctx a exprSortIdx) (hb : LHasType ctx b exprSortIdx)
    (hA : LHasType ctx A exprSortIdx)
    (hca : CanonEq a' a) (hcb : CanonEq b' b) (hcA : CanonEq A' A)
    (deq : LDerives (extCtx ctx k) hyps (mkEq E n G a' b' A')) :
    ∃ K, LDerives (extCtx ctx K) hyps
      (mkEq E n G (canonAt base [] a) (canonAt base [] b) (canonAt base [] A)) := by
  let k1 := max k (base - ctx.length + max (binderDepthOf a) (max (binderDepthOf b) (binderDepthOf A)))
  have hca' : CanonEq a' (canonAt base [] a) :=
    canonEq_trans hca (canonEq_symm (canonEq_canonAt_self_expr hwf (varsBelow_mono hbase ha.varsBelow) ha))
  have hcb' : CanonEq b' (canonAt base [] b) :=
    canonEq_trans hcb (canonEq_symm (canonEq_canonAt_self_expr hwf (varsBelow_mono hbase hb.varsBelow) hb))
  have hcA' : CanonEq A' (canonAt base [] A) :=
    canonEq_trans hcA (canonEq_symm (canonEq_canonAt_self_expr hwf (varsBelow_mono hbase hA.varsBelow) hA))
  have hca_t := canonAt_hasType_expr (d := base) (k := k1) (env := []) hwf hbase
    (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) ha
  have hcb_t := canonAt_hasType_expr (d := base) (k := k1) (env := []) hwf hbase
    (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hb
  have hcA_t := canonAt_hasType_expr (d := base) (k := k1) (env := []) hwf hbase
    (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hA
  obtain ⟨k2, d2⟩ := eq_align (extCtx_wellFormed hwf k1) (extCtx_groundRegular hg k1)
    (hE.weakenContext _) (hn.weakenContext _) (extCtx_hasType_mono (Nat.le_max_left _ _) hG)
    (extCtx_hasType_mono (Nat.le_max_left _ _) ha')
    (extCtx_hasType_mono (Nat.le_max_left _ _) hb')
    (extCtx_hasType_mono (Nat.le_max_left _ _) hA')
    hca_t hcb_t hcA_t hca' hcb' hcA'
    (extCtx_derives_mono (Nat.le_max_left _ _) deq)
  rw [extCtx_add] at d2
  exact ⟨k1 + k2, d2⟩

/-- Helper to unpack a concrete `Preterm.Substitutes (Substitution.ofList args) template res`. -/
theorem substitutes_of_eval {args : List Preterm} {e r res : Preterm}
    (hs : Preterm.Substitutes (Substitution.ofList args) e res)
    (heval : Preterm.substitute (Substitution.ofList args) e = some r) : res = r := by
  have h := (Preterm.substitute_eq_some_iff (Substitution.ofList args) e res).mpr hs
  rw [heval] at h
  exact Option.some.inj h.symm

/-- Helper to unpack a concrete `List.Forall₂ (Preterm.Substitutes ...) es res`. -/
theorem substituteList_of_eval {args : List Preterm} {es rs res : List Preterm}
    (hs : List.Forall₂ (Preterm.Substitutes (Substitution.ofList args)) es res)
    (heval : Substitution.substituteList (Substitution.ofList args) es = some rs) : res = rs := by
  have h := (Substitution.substituteList_eq_some_iff (Substitution.ofList args) es res).mpr hs
  rw [heval] at h
  exact Option.some.inj h.symm

theorem derives_hasType_claim_of_worldHyp {ctx : Context} {h : Preterm}
    (hr : WorldHypReady ctx h) : LHasType ctx h claimSortIdx := by
  cases hr with
  | has hE hc hk hA =>
      exact hasType_applyArgs_of_fits td_has
        (.cons (.regular hE) (.cons (.regular hc) (.cons (.regular hk) (.cons (.regular hA.hasType) .nil))))
  | equation hE hk ha hb hT =>
      exact hasType_applyArgs_of_fits td_equation
        (.cons (.regular hE) (.cons (.regular hk) (.cons (.regular ha.hasType)
          (.cons (.regular hb.hasType) (.cons (.regular hT.hasType) .nil)))))

private theorem elimStep_constEq {ctx₀ cur : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature cur) (hg : GroundRegular cur)
    {m : Nat} (hcur : cur = extCtx ctx₀ m)
    {E n G c kNum A B ls1 ls2 : Preterm}
    (hE : LHasType cur E worldSortIdx) (hn : LHasType cur n numSortIdx)
    (hG : LHasType cur G scopeSortIdx) (hc : LHasType cur c nameSortIdx)
    (hkN : LHasType cur kNum numSortIdx) (hB : LHasType cur B exprSortIdx)
    (hls1 : LHasType cur ls1 levelsSortIdx) (hls2 : LHasType cur ls2 levelsSortIdx)
    {A₀ : Preterm} (hrA₀ : InstReady ctx₀ A₀) (hαA₀ : LAlphaEq cur A₀ A)
    (hmemHas : mkHas E c kNum A₀ ∈ hyps)
    (hS : ∃ k, LDerives (extCtx cur k) hyps (mkSameLevels n kNum ls1 ls2))
    (hie : InstExprAlpha cur hyps ls1 [] A B) :
    ∃ M, cur.length ≤ M ∧
      ∀ base ≥ M, ∃ k, LDerives (extCtx cur k) hyps
        (mkEq E n (canonAt base [] G) (canonAt base [] (mkConst c ls1))
          (canonAt base [] (mkConst c ls2)) (canonAt base [] B)) := by
  obtain ⟨kS, dS⟩ := hS
  have hie₀ := InstExprAlpha.alpha_left hwf (ρ₁ := []) (ρ₂ := []) (ρ := [])
    (fun _ _ _ h1 h2 => Eq.trans h1 h2) hαA₀ hie
  have hrA₀' : InstReady cur A₀ := by
    rw [hcur]; exact hrA₀.weakenContext _
  obtain ⟨B', htB', hαB', _, kI, dI⟩ := hie₀.realize hwf hg hls1 hrA₀'
  refine ⟨cur.length, Nat.le_refl _, fun base hbase => ?_⟩
  let k1 := max (max kS kI) (base - cur.length + binderDepthOf G)
  have dCE : LDerives (extCtx cur k1) hyps (mkEq E n (canonAt base [] G) (mkConst c ls1) (mkConst c ls2) B') :=
    derives_constEq (hE.weakenContext _) (hn.weakenContext _)
      (canonAt_hasType_scope hwf hbase (by omega) hG)
      (hc.weakenContext _) (hkN.weakenContext _)
      (hrA₀'.hasType.weakenContext _)
      (htB'.weakenContext _) (hls1.weakenContext _) (hls2.weakenContext _)
      (.hypothesis hmemHas)
      (extCtx_derives_mono (by omega) dS)
      (extCtx_derives_mono (by omega) dI)
  exact eq_align_to_canon hwf hg hbase hE hn
    (canonAt_hasType_scope hwf hbase (by omega) hG)
    (hasType_mkConst (hc.weakenContext _) (hls1.weakenContext _))
    (hasType_mkConst (hc.weakenContext _) (hls2.weakenContext _))
    (htB'.weakenContext _)
    (hasType_mkConst hc hls1) (hasType_mkConst hc hls2) hB
    (canonEq_refl _) (canonEq_refl _)
    (canonEq_of_alphaEq (noSubst_of_hasType_expr_or_scope (by decide) htB') hαB')
    dCE

private theorem elimStep_appEq {cur : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature cur) (hg : GroundRegular cur)
    {x : Nat} {E n G f g a b A B R : Preterm}
    (hx : cur[x]? = some (.bound exprSortIdx))
    (hE : LHasType cur E worldSortIdx) (hn : LHasType cur n numSortIdx)
    (hG : LHasType cur G scopeSortIdx) (hf : LHasType cur f exprSortIdx)
    (hg' : LHasType cur g exprSortIdx) (ha : LHasType cur a exprSortIdx)
    (hb : LHasType cur b exprSortIdx) (hA : LHasType cur A exprSortIdx)
    (hB : LHasType cur B exprSortIdx) (hR : LHasType cur R exprSortIdx)
    (hnG : ¬ Preterm.Occurs x G) (hna : ¬ Preterm.Occurs x a)
    (hnb : ¬ Preterm.Occurs x b) (hnA : ¬ Preterm.Occurs x A)
    {M1 M2 : Nat} (hM1 : cur.length ≤ M1) (hM2 : cur.length ≤ M2)
    (hrun1 : ∀ base ≥ M1, ∃ k, LDerives (extCtx cur k) hyps
      (mkEq E n (canonAt base [] G) (canonAt base [] f) (canonAt base [] g) (canonAt base [] (mkPi (.var x) A B))))
    (hrun2 : ∀ base ≥ M2, ∃ k, LDerives (extCtx cur k) hyps
      (mkEq E n (canonAt base [] G) (canonAt base [] a) (canonAt base [] b) (canonAt base [] A)))
    (hsr : SubstRel x a B R) :
    ∃ M, cur.length ≤ M ∧
      ∀ base ≥ M, ∃ k, LDerives (extCtx cur k) hyps
        (mkEq E n (canonAt base [] G) (canonAt base [] (mkApp f a))
          (canonAt base [] (mkApp g b)) (canonAt base [] R)) := by
  refine ⟨max M1 M2, by omega, fun base hbase => ?_⟩
  obtain ⟨k1, d1⟩ := hrun1 base (by omega)
  obtain ⟨k2, d2⟩ := hrun2 base (by omega)
  have hxlt : x < cur.length := (List.getElem?_eq_some_iff.mp hx).1
  let dB := base + binderDepthOf a
  let kPre0 := max (max k1 k2) (base - cur.length + max (binderDepthOf G) (max (binderDepthOf f) (max (binderDepthOf g) (max (binderDepthOf a) (max (binderDepthOf b) (max (binderDepthOf A) (max (binderDepthOf (mkPi (.var x) A B)) (binderDepthOf a + binderDepthOf B))))))))
  have ⟨kPre, hkPre1, hkPre2, hkG, hkf, hkg, hka, hkb, hkA, hkPi, hkB⟩ :
      ∃ kPre, k1 ≤ kPre ∧ k2 ≤ kPre ∧
        base + binderDepthOf G ≤ cur.length + kPre ∧
        base + binderDepthOf f ≤ cur.length + kPre ∧
        base + binderDepthOf g ≤ cur.length + kPre ∧
        base + binderDepthOf a ≤ cur.length + kPre ∧
        base + binderDepthOf b ≤ cur.length + kPre ∧
        base + binderDepthOf A ≤ cur.length + kPre ∧
        base + binderDepthOf (mkPi (.var x) A B) ≤ cur.length + kPre ∧
        dB + binderDepthOf B ≤ cur.length + kPre :=
    ⟨kPre0,
      le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _),
      le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _),
      by have : base - cur.length + binderDepthOf G ≤ kPre0 := le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) _) (Nat.le_max_right _ _); omega,
      by have : base - cur.length + binderDepthOf f ≤ kPre0 := le_trans (Nat.add_le_add_left (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) _) (Nat.le_max_right _ _); omega,
      by have : base - cur.length + binderDepthOf g ≤ kPre0 := le_trans (Nat.add_le_add_left (le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) _) (Nat.le_max_right _ _); omega,
      by have : base - cur.length + binderDepthOf a ≤ kPre0 := le_trans (Nat.add_le_add_left (le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))) _) (Nat.le_max_right _ _); omega,
      by have : base - cur.length + binderDepthOf b ≤ kPre0 := le_trans (Nat.add_le_add_left (le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))) _) (Nat.le_max_right _ _); omega,
      by have : base - cur.length + binderDepthOf A ≤ kPre0 := le_trans (Nat.add_le_add_left (le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))) _) (Nat.le_max_right _ _); omega,
      by have : base - cur.length + binderDepthOf (mkPi (.var x) A B) ≤ kPre0 := le_trans (Nat.add_le_add_left (le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))))) _) (Nat.le_max_right _ _); omega,
      by have : base - cur.length + (binderDepthOf a + binderDepthOf B) ≤ kPre0 := le_trans (Nat.add_le_add_left (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))))) _) (Nat.le_max_right _ _); omega⟩
  clear kPre0
  have hGc := canonAt_hasType_scope (d := base) (k := kPre) hwf (by omega) hkG hG
  have hfc := canonAt_hasType_expr (d := base) (k := kPre) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) hkf hf
  have hgc := canonAt_hasType_expr (d := base) (k := kPre) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) hkg hg'
  have hac := canonAt_hasType_expr (d := base) (k := kPre) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) hka ha
  have hbc := canonAt_hasType_expr (d := base) (k := kPre) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) hkb hb
  have hAc := canonAt_hasType_expr (d := base) (k := kPre) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) hkA hA
  have hBc := canonAt_hasType_expr (d := dB) (k := kPre) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) hkB hB
  have hPic := canonAt_hasType_expr (d := base) (k := kPre) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) hkPi (hasType_mkPi hx hA hB)
  have hxk : (extCtx cur kPre)[x]? = some (.bound exprSortIdx) := by rw [extCtx_getElem?_lt hxlt]; exact hx
  have hPiCanonEq : CanonEq (canonAt base [] (mkPi (.var x) A B)) (mkPi (.var x) (canonAt base [] A) (canonAt dB [] B)) :=
    canonEq_trans (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) (hasType_mkPi hx hA hB).varsBelow) (hasType_mkPi hx hA hB))
      (canonEq_mkPi (canonEq_symm (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hA.varsBelow) hA))
        (canonEq_symm (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hB.varsBelow) hB)))
  obtain ⟨kAl, d1'⟩ := eq_align (extCtx_wellFormed hwf kPre) (extCtx_groundRegular hg kPre)
    (hE.weakenContext _) (hn.weakenContext _) hGc hfc hgc hPic
    hfc hgc (hasType_mkPi hxk hAc hBc) (canonEq_refl _) (canonEq_refl _) hPiCanonEq
    (extCtx_derives_mono (by omega) d1)
  rw [extCtx_add] at d1'
  let kMid := kPre + kAl
  have hxkM : (extCtx cur kMid)[x]? = some (.bound exprSortIdx) := by rw [extCtx_getElem?_lt hxlt]; exact hx
  have hordB : CanonOrdered dB (canonAt dB [] B) :=
    canonAt_canonOrdered_expr (d := dB) (env := []) hwf (fun _ h => by simp at h)
      (fun _ h => by simp at h) (varsBelow_mono (by omega) hB.varsBelow) hB
  have hvbaC : Preterm.VarsBelow dB (canonAt base [] a) :=
    canonAt_varsBelow (varsBelow_mono (by omega) ha.varsBelow) (fun _ h => by simp at h)
  have hnaC : ¬ Preterm.Occurs x (canonAt base [] a) := not_occurs_canonAt_nil (by omega) hna
  have dSub := derives_subst_canon (hyps := hyps) (extCtx_wellFormed hwf kMid) (extCtx_groundRegular hg kMid)
    hxkM (by omega) (extCtx_hasType_mono (Nat.le_add_right _ _) hac) hvbaC hnaC
    (extCtx_hasType_mono (Nat.le_add_right _ _) hBc) hordB
  let R' := replaceVar x (canonAt base [] a) (canonAt dB [] B)
  have hR't : LHasType (extCtx cur kMid) R' exprSortIdx :=
    replaceVar_hasType_of_canonOrdered (extCtx_wellFormed hwf kMid) hxkM (by omega)
      (extCtx_hasType_mono (Nat.le_add_right _ _) hac)
      (extCtx_hasType_mono (Nat.le_add_right _ _) hBc) hordB
  have dApp := derives_appEq (extCtx_wellFormed hwf kMid) (extCtx_groundRegular hg kMid) hxkM
    (hE.weakenContext _) (hn.weakenContext _)
    (extCtx_hasType_mono (Nat.le_add_right _ _) hGc)
    (extCtx_hasType_mono (Nat.le_add_right _ _) hfc)
    (extCtx_hasType_mono (Nat.le_add_right _ _) hgc)
    (extCtx_hasType_mono (Nat.le_add_right _ _) hac)
    (extCtx_hasType_mono (Nat.le_add_right _ _) hbc)
    (extCtx_hasType_mono (Nat.le_add_right _ _) hAc)
    (extCtx_hasType_mono (Nat.le_add_right _ _) hBc) hR't
    (not_occurs_canonAt_nil (by omega) hnG) hnaC
    (not_occurs_canonAt_nil (by omega) hnb)
    (not_occurs_canonAt_nil (by omega) hnA)
    (not_occurs_replaceVar_self hnaC)
    d1' (extCtx_derives_mono (by omega) d2) dSub
  have hR'eq : CanonEq R' R := hsr base dB (by omega)
    (varsBelow_mono (by omega) ha.varsBelow)
    (varsBelow_mono (by omega) hB.varsBelow)
    (varsBelow_mono (by omega) hR.varsBelow) (Nat.le_refl _)
  exact eq_align_to_canon hwf hg (by omega) hE hn
    (extCtx_hasType_mono (Nat.le_add_right _ _) hGc)
    (hasType_mkApp (extCtx_hasType_mono (Nat.le_add_right _ _) hfc) (extCtx_hasType_mono (Nat.le_add_right _ _) hac))
    (hasType_mkApp (extCtx_hasType_mono (Nat.le_add_right _ _) hgc) (extCtx_hasType_mono (Nat.le_add_right _ _) hbc))
    hR't (hasType_mkApp hf ha) (hasType_mkApp hg' hb) hR
    (canonEq_mkApp (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hf.varsBelow) hf)
      (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) ha.varsBelow) ha))
    (canonEq_mkApp (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hg'.varsBelow) hg')
      (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hb.varsBelow) hb))
    hR'eq dApp

private theorem elimStep_lamEq {cur : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature cur) (hg : GroundRegular cur)
    {x : Nat} {E n G A C b d B u : Preterm}
    (hx : cur[x]? = some (.bound exprSortIdx))
    (hE : LHasType cur E worldSortIdx) (hn : LHasType cur n numSortIdx)
    (hG : LHasType cur G scopeSortIdx) (hA : LHasType cur A exprSortIdx)
    (hC : LHasType cur C exprSortIdx) (hb : LHasType cur b exprSortIdx)
    (hd' : LHasType cur d exprSortIdx) (hB : LHasType cur B exprSortIdx)
    (hu : LHasType cur u levelSortIdx)
    (hnG : ¬ Preterm.Occurs x G) (hnA : ¬ Preterm.Occurs x A) (hnC : ¬ Preterm.Occurs x C)
    {M1 M2 : Nat} (hM1 : cur.length ≤ M1) (hM2 : cur.length ≤ M2)
    (hrun1 : ∀ base ≥ M1, ∃ k, LDerives (extCtx cur k) hyps
      (mkEq E n (canonAt base [] G) (canonAt base [] A) (canonAt base [] C) (canonAt base [] (mkUniv u))))
    (hrun2 : ∀ base ≥ M2, ∃ k, LDerives (extCtx cur k) hyps
      (mkEq E n (canonAt base [] (mkPush G (.var x) A)) (canonAt base [] b) (canonAt base [] d) (canonAt base [] B))) :
    ∃ M, cur.length ≤ M ∧
      ∀ base ≥ M, ∃ k, LDerives (extCtx cur k) hyps
        (mkEq E n (canonAt base [] G) (canonAt base [] (mkLam (.var x) A b))
          (canonAt base [] (mkLam (.var x) C d)) (canonAt base [] (mkPi (.var x) A B))) := by
  refine ⟨max M1 M2, by omega, fun base hbase => ?_⟩
  obtain ⟨k1, d1⟩ := hrun1 base (by omega)
  obtain ⟨k2, d2⟩ := hrun2 base (by omega)
  rw [canonAt_mkUniv, canonAt_of_atomic hwf (fun _ h => by simp at h) (by decide) hu] at d1
  rw [canonAt_mkPush, canonAt_var] at d2; simp only [substEnv] at d2
  have hxlt : x < cur.length := (List.getElem?_eq_some_iff.mp hx).1
  let k := max (max k1 k2) (base - cur.length + max (binderDepthOf G) (max (binderDepthOf A) (max (binderDepthOf C) (max (binderDepthOf b) (max (binderDepthOf d) (binderDepthOf B))))))
  have hxk : (extCtx cur k)[x]? = some (.bound exprSortIdx) := by rw [extCtx_getElem?_lt hxlt]; exact hx
  have hGc := canonAt_hasType_scope (d := base) (k := k) hwf (by omega) (by omega) hG
  have hAc := canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hA
  have hCc := canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hC
  have hbc := canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hb
  have hdc := canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hd'
  have hBc := canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hB
  have dLam := derives_lamEq (extCtx_wellFormed hwf k) (extCtx_groundRegular hg k) hxk
    (hE.weakenContext _) (hn.weakenContext _) hGc hAc hCc hbc hdc hBc (hu.weakenContext _)
    (not_occurs_canonAt_nil (by omega) hnG)
    (not_occurs_canonAt_nil (by omega) hnA)
    (not_occurs_canonAt_nil (by omega) hnC)
    (extCtx_derives_mono (by omega) d1) (extCtx_derives_mono (by omega) d2)
  exact eq_align_to_canon hwf hg (by omega) hE hn hGc
    (hasType_mkLam hxk hAc hbc) (hasType_mkLam hxk hCc hdc) (hasType_mkPi hxk hAc hBc)
    (hasType_mkLam hx hA hb) (hasType_mkLam hx hC hd') (hasType_mkPi hx hA hB)
    (canonEq_mkLam (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hA.varsBelow) hA)
      (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hb.varsBelow) hb))
    (canonEq_mkLam (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hC.varsBelow) hC)
      (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hd'.varsBelow) hd'))
    (canonEq_mkPi (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hA.varsBelow) hA)
      (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hB.varsBelow) hB))
    dLam

private theorem elimStep_piEq {cur : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature cur) (hg : GroundRegular cur)
    {x : Nat} {E n G A C b d u v : Preterm}
    (hx : cur[x]? = some (.bound exprSortIdx))
    (hE : LHasType cur E worldSortIdx) (hn : LHasType cur n numSortIdx)
    (hG : LHasType cur G scopeSortIdx) (hA : LHasType cur A exprSortIdx)
    (hC : LHasType cur C exprSortIdx) (hb : LHasType cur b exprSortIdx)
    (hd' : LHasType cur d exprSortIdx) (hu : LHasType cur u levelSortIdx)
    (hv : LHasType cur v levelSortIdx)
    (hnG : ¬ Preterm.Occurs x G) (hnA : ¬ Preterm.Occurs x A) (hnC : ¬ Preterm.Occurs x C)
    {M1 M2 : Nat} (hM1 : cur.length ≤ M1) (hM2 : cur.length ≤ M2)
    (hrun1 : ∀ base ≥ M1, ∃ k, LDerives (extCtx cur k) hyps
      (mkEq E n (canonAt base [] G) (canonAt base [] A) (canonAt base [] C) (canonAt base [] (mkUniv u))))
    (hrun2 : ∀ base ≥ M2, ∃ k, LDerives (extCtx cur k) hyps
      (mkEq E n (canonAt base [] (mkPush G (.var x) A)) (canonAt base [] b) (canonAt base [] d) (canonAt base [] (mkUniv v)))) :
    ∃ M, cur.length ≤ M ∧
      ∀ base ≥ M, ∃ k, LDerives (extCtx cur k) hyps
        (mkEq E n (canonAt base [] G) (canonAt base [] (mkPi (.var x) A b))
          (canonAt base [] (mkPi (.var x) C d)) (canonAt base [] (mkUniv (mkImax u v)))) := by
  have himax : LHasType cur (mkImax u v) levelSortIdx :=
    hasType_applyArgs_of_fits (rfl : leanAlphaTheory.termSignature imaxTermIdx = some ⟨[.regular levelSortIdx ∅, .regular levelSortIdx ∅], levelSortIdx, ∅⟩)
      (.cons (.regular hu) (.cons (.regular hv) .nil))
  refine ⟨max M1 M2, by omega, fun base hbase => ?_⟩
  obtain ⟨k1, d1⟩ := hrun1 base (by omega)
  obtain ⟨k2, d2⟩ := hrun2 base (by omega)
  rw [canonAt_mkUniv, canonAt_of_atomic hwf (fun _ h => by simp at h) (by decide) hu] at d1
  rw [canonAt_mkPush, canonAt_var, canonAt_mkUniv, canonAt_of_atomic hwf (fun _ h => by simp at h) (by decide) hv] at d2
  simp only [substEnv] at d2
  have hxlt : x < cur.length := (List.getElem?_eq_some_iff.mp hx).1
  let k := max (max k1 k2) (base - cur.length + max (binderDepthOf G) (max (binderDepthOf A) (max (binderDepthOf C) (max (binderDepthOf b) (binderDepthOf d)))))
  have hxk : (extCtx cur k)[x]? = some (.bound exprSortIdx) := by rw [extCtx_getElem?_lt hxlt]; exact hx
  have hGc := canonAt_hasType_scope (d := base) (k := k) hwf (by omega) (by omega) hG
  have hAc := canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hA
  have hCc := canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hC
  have hbc := canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hb
  have hdc := canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hd'
  have dPi := derives_piEq (extCtx_wellFormed hwf k) (extCtx_groundRegular hg k) hxk
    (hE.weakenContext _) (hn.weakenContext _) hGc hAc hCc hbc hdc
    (hu.weakenContext _) (hv.weakenContext _)
    (not_occurs_canonAt_nil (by omega) hnG)
    (not_occurs_canonAt_nil (by omega) hnA)
    (not_occurs_canonAt_nil (by omega) hnC)
    (extCtx_derives_mono (by omega) d1) (extCtx_derives_mono (by omega) d2)
  exact eq_align_to_canon hwf hg (by omega) hE hn hGc
    (hasType_mkPi hxk hAc hbc) (hasType_mkPi hxk hCc hdc) (hasType_mkUniv (himax.weakenContext _))
    (hasType_mkPi hx hA hb) (hasType_mkPi hx hC hd') (hasType_mkUniv himax)
    (canonEq_mkPi (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hA.varsBelow) hA)
      (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hb.varsBelow) hb))
    (canonEq_mkPi (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hC.varsBelow) hC)
      (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hd'.varsBelow) hd'))
    (canonEq_refl _) dPi

private theorem elimStep_beta {cur : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature cur) (hg : GroundRegular cur)
    {x : Nat} {E n G A a b B r T : Preterm}
    (hx : cur[x]? = some (.bound exprSortIdx))
    (hE : LHasType cur E worldSortIdx) (hn : LHasType cur n numSortIdx)
    (hG : LHasType cur G scopeSortIdx) (hA : LHasType cur A exprSortIdx)
    (ha : LHasType cur a exprSortIdx) (hb : LHasType cur b exprSortIdx)
    (hB : LHasType cur B exprSortIdx) (hr : LHasType cur r exprSortIdx)
    (hT : LHasType cur T exprSortIdx)
    (hnG : ¬ Preterm.Occurs x G) (hnA : ¬ Preterm.Occurs x A) (hna : ¬ Preterm.Occurs x a)
    {M1 M2 : Nat} (hM1 : cur.length ≤ M1) (hM2 : cur.length ≤ M2)
    (hrun1 : ∀ base ≥ M1, ∃ k, LDerives (extCtx cur k) hyps
      (mkEq E n (canonAt base [] (mkPush G (.var x) A)) (canonAt base [] b) (canonAt base [] b) (canonAt base [] B)))
    (hrun2 : ∀ base ≥ M2, ∃ k, LDerives (extCtx cur k) hyps
      (mkEq E n (canonAt base [] G) (canonAt base [] a) (canonAt base [] a) (canonAt base [] A)))
    (hsr1 : SubstRel x a b r) (hsr2 : SubstRel x a B T) :
    ∃ M, cur.length ≤ M ∧
      ∀ base ≥ M, ∃ k, LDerives (extCtx cur k) hyps
        (mkEq E n (canonAt base [] G) (canonAt base [] (mkApp (mkLam (.var x) A b) a))
          (canonAt base [] r) (canonAt base [] T)) := by
  refine ⟨max M1 M2, by omega, fun base hbase => ?_⟩
  obtain ⟨k1, d1⟩ := hrun1 base (by omega)
  obtain ⟨k2, d2⟩ := hrun2 base (by omega)
  rw [canonAt_mkPush, canonAt_var] at d1; simp only [substEnv] at d1
  have hxlt : x < cur.length := (List.getElem?_eq_some_iff.mp hx).1
  let dB := base + binderDepthOf a
  let kPre0 := max (max k1 k2) (base - cur.length + max (binderDepthOf G) (max (binderDepthOf A) (max (binderDepthOf a) (max (binderDepthOf b) (max (binderDepthOf B) (max (binderDepthOf a + binderDepthOf b) (binderDepthOf a + binderDepthOf B)))))))
  have ⟨kPre, hkPre1, hkPre2, hkG, hkA, hka, hkb0, hkB0, hkb, hkB⟩ :
      ∃ kPre, k1 ≤ kPre ∧ k2 ≤ kPre ∧
        base + binderDepthOf G ≤ cur.length + kPre ∧
        base + binderDepthOf A ≤ cur.length + kPre ∧
        base + binderDepthOf a ≤ cur.length + kPre ∧
        base + binderDepthOf b ≤ cur.length + kPre ∧
        base + binderDepthOf B ≤ cur.length + kPre ∧
        dB + binderDepthOf b ≤ cur.length + kPre ∧
        dB + binderDepthOf B ≤ cur.length + kPre :=
    ⟨kPre0,
      le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _),
      le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _),
      by have : base - cur.length + binderDepthOf G ≤ kPre0 := le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) _) (Nat.le_max_right _ _); omega,
      by have : base - cur.length + binderDepthOf A ≤ kPre0 := le_trans (Nat.add_le_add_left (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) _) (Nat.le_max_right _ _); omega,
      by have : base - cur.length + binderDepthOf a ≤ kPre0 := le_trans (Nat.add_le_add_left (le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) _) (Nat.le_max_right _ _); omega,
      by have : base - cur.length + binderDepthOf b ≤ kPre0 := le_trans (Nat.add_le_add_left (le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))) _) (Nat.le_max_right _ _); omega,
      by have : base - cur.length + binderDepthOf B ≤ kPre0 := le_trans (Nat.add_le_add_left (le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))) _) (Nat.le_max_right _ _); omega,
      by have : base - cur.length + (binderDepthOf a + binderDepthOf b) ≤ kPre0 := le_trans (Nat.add_le_add_left (le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))) _) (Nat.le_max_right _ _); omega,
      by have : base - cur.length + (binderDepthOf a + binderDepthOf B) ≤ kPre0 := le_trans (Nat.add_le_add_left (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))) _) (Nat.le_max_right _ _); omega⟩
  clear kPre0
  have hxk : (extCtx cur kPre)[x]? = some (.bound exprSortIdx) := by rw [extCtx_getElem?_lt hxlt]; exact hx
  have hGc := canonAt_hasType_scope (d := base) (k := kPre) hwf (by omega) hkG hG
  have hAc := canonAt_hasType_expr (d := base) (k := kPre) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) hkA hA
  have hac := canonAt_hasType_expr (d := base) (k := kPre) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) hka ha
  have hbc0 := canonAt_hasType_expr (d := base) (k := kPre) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) hkb0 hb
  have hBc0 := canonAt_hasType_expr (d := base) (k := kPre) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) hkB0 hB
  have hbc := canonAt_hasType_expr (d := dB) (k := kPre) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) hkb hb
  have hBc := canonAt_hasType_expr (d := dB) (k := kPre) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) hkB hB
  have hcbEq : CanonEq (canonAt base [] b) (canonAt dB [] b) :=
    canonEq_trans (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hb.varsBelow) hb)
      (canonEq_symm (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hb.varsBelow) hb))
  have hcBEq : CanonEq (canonAt base [] B) (canonAt dB [] B) :=
    canonEq_trans (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hB.varsBelow) hB)
      (canonEq_symm (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hB.varsBelow) hB))
  obtain ⟨kAl, d1'⟩ := eq_align (extCtx_wellFormed hwf kPre) (extCtx_groundRegular hg kPre)
    (hE.weakenContext _) (hn.weakenContext _) (hasType_mkPush hGc (.var hxk) hAc)
    hbc0 hbc0 hBc0 hbc hbc hBc hcbEq hcbEq hcBEq
    (extCtx_derives_mono (by omega) d1)
  rw [extCtx_add] at d1'
  let kMid := kPre + kAl
  have hxkM : (extCtx cur kMid)[x]? = some (.bound exprSortIdx) := by rw [extCtx_getElem?_lt hxlt]; exact hx
  have hordb : CanonOrdered dB (canonAt dB [] b) :=
    canonAt_canonOrdered_expr (d := dB) (env := []) hwf (fun _ h => by simp at h)
      (fun _ h => by simp at h) (varsBelow_mono (by omega) hb.varsBelow) hb
  have hordB : CanonOrdered dB (canonAt dB [] B) :=
    canonAt_canonOrdered_expr (d := dB) (env := []) hwf (fun _ h => by simp at h)
      (fun _ h => by simp at h) (varsBelow_mono (by omega) hB.varsBelow) hB
  have hvbaC : Preterm.VarsBelow dB (canonAt base [] a) :=
    canonAt_varsBelow (varsBelow_mono (by omega) ha.varsBelow) (fun _ h => by simp at h)
  have hnaC : ¬ Preterm.Occurs x (canonAt base [] a) := not_occurs_canonAt_nil (by omega) hna
  have dSub1 := derives_subst_canon (hyps := hyps) (extCtx_wellFormed hwf kMid) (extCtx_groundRegular hg kMid)
    hxkM (by omega) (extCtx_hasType_mono (Nat.le_add_right _ _) hac) hvbaC hnaC
    (extCtx_hasType_mono (Nat.le_add_right _ _) hbc) hordb
  have dSub2 := derives_subst_canon (hyps := hyps) (extCtx_wellFormed hwf kMid) (extCtx_groundRegular hg kMid)
    hxkM (by omega) (extCtx_hasType_mono (Nat.le_add_right _ _) hac) hvbaC hnaC
    (extCtx_hasType_mono (Nat.le_add_right _ _) hBc) hordB
  let r' := replaceVar x (canonAt base [] a) (canonAt dB [] b)
  let T' := replaceVar x (canonAt base [] a) (canonAt dB [] B)
  have hr't : LHasType (extCtx cur kMid) r' exprSortIdx :=
    replaceVar_hasType_of_canonOrdered (extCtx_wellFormed hwf kMid) hxkM (by omega)
      (extCtx_hasType_mono (Nat.le_add_right _ _) hac)
      (extCtx_hasType_mono (Nat.le_add_right _ _) hbc) hordb
  have hT't : LHasType (extCtx cur kMid) T' exprSortIdx :=
    replaceVar_hasType_of_canonOrdered (extCtx_wellFormed hwf kMid) hxkM (by omega)
      (extCtx_hasType_mono (Nat.le_add_right _ _) hac)
      (extCtx_hasType_mono (Nat.le_add_right _ _) hBc) hordB
  have dBeta := derives_beta (extCtx_wellFormed hwf kMid) (extCtx_groundRegular hg kMid) hxkM
    (hE.weakenContext _) (hn.weakenContext _)
    (extCtx_hasType_mono (Nat.le_add_right _ _) hGc)
    (extCtx_hasType_mono (Nat.le_add_right _ _) hAc)
    (extCtx_hasType_mono (Nat.le_add_right _ _) hac)
    (extCtx_hasType_mono (Nat.le_add_right _ _) hbc)
    (extCtx_hasType_mono (Nat.le_add_right _ _) hBc) hr't hT't
    (not_occurs_canonAt_nil (by omega) hnG)
    (not_occurs_canonAt_nil (by omega) hnA) hnaC
    (not_occurs_replaceVar_self hnaC) (not_occurs_replaceVar_self hnaC)
    d1' (extCtx_derives_mono (by omega) d2) dSub1 dSub2
  have hr'eq : CanonEq r' r := hsr1 base dB (by omega)
    (varsBelow_mono (by omega) ha.varsBelow) (varsBelow_mono (by omega) hb.varsBelow)
    (varsBelow_mono (by omega) hr.varsBelow) (Nat.le_refl _)
  have hT'eq : CanonEq T' T := hsr2 base dB (by omega)
    (varsBelow_mono (by omega) ha.varsBelow) (varsBelow_mono (by omega) hB.varsBelow)
    (varsBelow_mono (by omega) hT.varsBelow) (Nat.le_refl _)
  exact eq_align_to_canon hwf hg (by omega) hE hn
    (extCtx_hasType_mono (Nat.le_add_right _ _) hGc)
    (hasType_mkApp (hasType_mkLam hxkM (extCtx_hasType_mono (Nat.le_add_right _ _) hAc) (extCtx_hasType_mono (Nat.le_add_right _ _) hbc))
      (extCtx_hasType_mono (Nat.le_add_right _ _) hac))
    hr't hT't (hasType_mkApp (hasType_mkLam hx hA hb) ha) hr hT
    (canonEq_mkApp (canonEq_mkLam (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hA.varsBelow) hA)
      (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hb.varsBelow) hb))
      (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) ha.varsBelow) ha))
    hr'eq hT'eq dBeta

private theorem elimStep_eta {cur : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature cur) (hg : GroundRegular cur)
    {x : Nat} {E n G A f B : Preterm}
    (hx : cur[x]? = some (.bound exprSortIdx))
    (hE : LHasType cur E worldSortIdx) (hn : LHasType cur n numSortIdx)
    (hG : LHasType cur G scopeSortIdx) (hA : LHasType cur A exprSortIdx)
    (hf : LHasType cur f exprSortIdx) (hB : LHasType cur B exprSortIdx)
    (hnA : ¬ Preterm.Occurs x A) (hnf : ¬ Preterm.Occurs x f)
    {M : Nat} (hM : cur.length ≤ M)
    (hrun : ∀ base ≥ M, ∃ k, LDerives (extCtx cur k) hyps
      (mkEq E n (canonAt base [] G) (canonAt base [] f) (canonAt base [] f) (canonAt base [] (mkPi (.var x) A B)))) :
    ∃ M', cur.length ≤ M' ∧
      ∀ base ≥ M', ∃ k, LDerives (extCtx cur k) hyps
        (mkEq E n (canonAt base [] G) (canonAt base [] (mkLam (.var x) A (mkApp f (.var x))))
          (canonAt base [] f) (canonAt base [] (mkPi (.var x) A B))) := by
  refine ⟨M, hM, fun base hbase => ?_⟩
  obtain ⟨k0, d0⟩ := hrun base hbase
  have hxlt : x < cur.length := (List.getElem?_eq_some_iff.mp hx).1
  let kPre := max k0 (base - cur.length + max (binderDepthOf G) (max (binderDepthOf A) (max (binderDepthOf f) (max (binderDepthOf B) (binderDepthOf (mkPi (.var x) A B))))))
  have hxk : (extCtx cur kPre)[x]? = some (.bound exprSortIdx) := by rw [extCtx_getElem?_lt hxlt]; exact hx
  have hGc := canonAt_hasType_scope (d := base) (k := kPre) hwf (by omega) (by omega) hG
  have hAc := canonAt_hasType_expr (d := base) (k := kPre) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hA
  have hfc := canonAt_hasType_expr (d := base) (k := kPre) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hf
  have hBc := canonAt_hasType_expr (d := base) (k := kPre) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hB
  have hPic := canonAt_hasType_expr (d := base) (k := kPre) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) (hasType_mkPi hx hA hB)
  have hPiEq : CanonEq (canonAt base [] (mkPi (.var x) A B)) (mkPi (.var x) (canonAt base [] A) (canonAt base [] B)) :=
    canonEq_trans (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) (hasType_mkPi hx hA hB).varsBelow) (hasType_mkPi hx hA hB))
      (canonEq_mkPi (canonEq_symm (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hA.varsBelow) hA))
        (canonEq_symm (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hB.varsBelow) hB)))
  obtain ⟨kAl, d0'⟩ := eq_align (extCtx_wellFormed hwf kPre) (extCtx_groundRegular hg kPre)
    (hE.weakenContext _) (hn.weakenContext _) hGc hfc hfc hPic
    hfc hfc (hasType_mkPi hxk hAc hBc) (canonEq_refl _) (canonEq_refl _) hPiEq
    (extCtx_derives_mono (by omega) d0)
  rw [extCtx_add] at d0'
  let kMid := kPre + kAl
  have hxkM : (extCtx cur kMid)[x]? = some (.bound exprSortIdx) := by rw [extCtx_getElem?_lt hxlt]; exact hx
  have dEta := derives_eta (extCtx_wellFormed hwf kMid) (extCtx_groundRegular hg kMid) hxkM
    (hE.weakenContext _) (hn.weakenContext _)
    (extCtx_hasType_mono (Nat.le_add_right _ _) hGc)
    (extCtx_hasType_mono (Nat.le_add_right _ _) hAc)
    (extCtx_hasType_mono (Nat.le_add_right _ _) hfc)
    (extCtx_hasType_mono (Nat.le_add_right _ _) hBc)
    (not_occurs_canonAt_nil (by omega) hnA) (not_occurs_canonAt_nil (by omega) hnf) d0'
  exact eq_align_to_canon hwf hg (by omega) hE hn
    (extCtx_hasType_mono (Nat.le_add_right _ _) hGc)
    (hasType_mkLam hxkM (extCtx_hasType_mono (Nat.le_add_right _ _) hAc)
      (hasType_mkApp (extCtx_hasType_mono (Nat.le_add_right _ _) hfc) (.var hxkM)))
    (extCtx_hasType_mono (Nat.le_add_right _ _) hfc)
    (hasType_mkPi hxkM (extCtx_hasType_mono (Nat.le_add_right _ _) hAc) (extCtx_hasType_mono (Nat.le_add_right _ _) hBc))
    (hasType_mkLam hx hA (hasType_mkApp hf (.var hx))) hf (hasType_mkPi hx hA hB)
    (canonEq_mkLam (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hA.varsBelow) hA)
      (canonEq_mkApp (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hf.varsBelow) hf) (canonEq_refl _)))
    (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hf.varsBelow) hf)
    (canonEq_mkPi (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hA.varsBelow) hA)
      (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hB.varsBelow) hB))
    dEta

private theorem elimStep_extra {ctx₀ cur : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature cur) (hg : GroundRegular cur)
    {m : Nat} (hcur : cur = extCtx ctx₀ m)
    {E n G kNum a b T l r A ls : Preterm}
    (hE : LHasType cur E worldSortIdx) (hn : LHasType cur n numSortIdx)
    (hG : LHasType cur G scopeSortIdx) (hkN : LHasType cur kNum numSortIdx)
    (hl : LHasType cur l exprSortIdx) (hr : LHasType cur r exprSortIdx)
    (hA : LHasType cur A exprSortIdx) (hls : LHasType cur ls levelsSortIdx)
    {a₀ b₀ T₀ : Preterm} (hra₀ : InstReady ctx₀ a₀) (hrb₀ : InstReady ctx₀ b₀) (hrT₀ : InstReady ctx₀ T₀)
    (hαa : LAlphaEq cur a₀ a) (hαb : LAlphaEq cur b₀ b) (hαT : LAlphaEq cur T₀ T)
    (hmemEq : mkEquation E kNum a₀ b₀ T₀ ∈ hyps)
    (hS : ∃ k, LDerives (extCtx cur k) hyps (mkSameLevels n kNum ls ls))
    (hieL : InstExprAlpha cur hyps ls [] a l)
    (hieR : InstExprAlpha cur hyps ls [] b r)
    (hieT : InstExprAlpha cur hyps ls [] T A) :
    ∃ M, cur.length ≤ M ∧
      ∀ base ≥ M, ∃ k, LDerives (extCtx cur k) hyps
        (mkEq E n (canonAt base [] G) (canonAt base [] l) (canonAt base [] r) (canonAt base [] A)) := by
  obtain ⟨kS, dS⟩ := hS
  have hra₀' : InstReady cur a₀ := by rw [hcur]; exact hra₀.weakenContext _
  have hrb₀' : InstReady cur b₀ := by rw [hcur]; exact hrb₀.weakenContext _
  have hrT₀' : InstReady cur T₀ := by rw [hcur]; exact hrT₀.weakenContext _
  have hieL₀ := InstExprAlpha.alpha_left hwf (ρ₁ := []) (ρ₂ := []) (ρ := [])
    (fun _ _ _ h1 h2 => Eq.trans h1 h2) hαa hieL
  have hieR₀ := InstExprAlpha.alpha_left hwf (ρ₁ := []) (ρ₂ := []) (ρ := [])
    (fun _ _ _ h1 h2 => Eq.trans h1 h2) hαb hieR
  have hieT₀ := InstExprAlpha.alpha_left hwf (ρ₁ := []) (ρ₂ := []) (ρ := [])
    (fun _ _ _ h1 h2 => Eq.trans h1 h2) hαT hieT
  obtain ⟨l', htl', hαl', _, kL, dL⟩ := hieL₀.realize hwf hg hls hra₀'
  obtain ⟨r', htr', hαr', _, kR, dR⟩ := hieR₀.realize hwf hg hls hrb₀'
  obtain ⟨A', htA', hαA', _, kA, dA⟩ := hieT₀.realize hwf hg hls hrT₀'
  refine ⟨cur.length, Nat.le_refl _, fun base hbase => ?_⟩
  let k1 := max (max kS (max kL (max kR kA))) (base - cur.length + binderDepthOf G)
  have dEx : LDerives (extCtx cur k1) hyps (mkEq E n (canonAt base [] G) l' r' A') :=
    derives_extra (hE.weakenContext _) (hn.weakenContext _)
      (canonAt_hasType_scope hwf hbase (by omega) hG) (hkN.weakenContext _)
      (hra₀'.hasType.weakenContext _) (hrb₀'.hasType.weakenContext _) (hrT₀'.hasType.weakenContext _)
      (htl'.weakenContext _) (htr'.weakenContext _) (htA'.weakenContext _) (hls.weakenContext _)
      (.hypothesis hmemEq)
      (extCtx_derives_mono (by omega) dS)
      (extCtx_derives_mono (by omega) dL)
      (extCtx_derives_mono (by omega) dR)
      (extCtx_derives_mono (by omega) dA)
  exact eq_align_to_canon hwf hg hbase hE hn
    (canonAt_hasType_scope hwf hbase (by omega) hG)
    (htl'.weakenContext _) (htr'.weakenContext _) (htA'.weakenContext _) hl hr hA
    (canonEq_of_alphaEq (noSubst_of_hasType_expr_or_scope (by decide) htl') hαl')
    (canonEq_of_alphaEq (noSubst_of_hasType_expr_or_scope (by decide) htr') hαr')
    (canonEq_of_alphaEq (noSubst_of_hasType_expr_or_scope (by decide) htA') hαA')
    dEx

private theorem elim_instAxioms {ctx₀ cur : Context} {hyps : List Preterm}
    {index : Nat} {decl : TheoremDecl} {args : List Preterm} {inst : TheoremInstance}
    (hlo : 48 ≤ index) (hhi : index < 54)
    (hsig : leanAlphaTheory.theoremSignature index = some decl)
    (hinst : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur decl args inst)
    (htyConcl : LHasType cur inst.conclusion claimSortIdx)
    (hprems : ∀ e ∈ inst.hypotheses, ElimInv ctx₀ cur hyps e) :
    ElimInv ctx₀ cur hyps inst.conclusion := by
  have hlen := List.Forall₂.length_eq hinst.admissible.1
  rcases (show index = 48 ∨ index = 49 ∨ index = 50 ∨ index = 51 ∨ index = 52 ∨ index = 53 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl
  · cases hsig.symm.trans leanAlpha_core_axioms_bundle.1
    rcases args with _ | ⟨a0, _ | ⟨ls, _ | _⟩⟩ <;> simp at hlen
    cases admissible_fits_at hinst.admissible (p := 0) rfl rfl with
    | bound hx =>
        have hconcl := substitutes_of_eval hinst.conclusion (r := mkInstExpr ls (.var _) (.var _)) rfl
        rw [hconcl] at htyConcl ⊢
        exact ElimInv.ofInstExpr htyConcl (.var hx hx rfl)
  · cases hsig.symm.trans leanAlpha_core_axioms_bundle.2.1
    rcases args with _ | ⟨ls, _ | ⟨l1, _ | ⟨l2, _ | _⟩⟩⟩ <;> simp at hlen
    have hl1 := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 1) rfl rfl)
    have hl2 := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 2) rfl rfl)
    have hconcl := substitutes_of_eval hinst.conclusion (r := mkInstExpr ls (mkUniv l1) (mkUniv l2)) rfl
    have hhypsEq := substituteList_of_eval hinst.hypotheses (rs := [mkInst ls l1 l2]) rfl
    have h0 := (hprems (mkInst ls l1 l2) (by rw [hhypsEq]; exact List.mem_cons_self)).atomic
      (by rw [mkInst, isAtomicClaimHead, headTermIdx_applyArgs]; decide)
    rw [hconcl] at htyConcl ⊢
    exact ElimInv.ofInstExpr htyConcl (.univ hl1 hl2 h0)
  · cases hsig.symm.trans leanAlpha_core_axioms_bundle.2.2.1
    rcases args with _ | ⟨ls, _ | ⟨c, _ | ⟨xs, _ | ⟨ys, _ | _⟩⟩⟩⟩ <;> simp at hlen
    have hc := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 1) rfl rfl)
    have hxs := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 2) rfl rfl)
    have hys := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 3) rfl rfl)
    have hconcl := substitutes_of_eval hinst.conclusion (r := mkInstExpr ls (mkConst c xs) (mkConst c ys)) rfl
    have hhypsEq := substituteList_of_eval hinst.hypotheses (rs := [mkInstList ls xs ys]) rfl
    have h0 := (hprems (mkInstList ls xs ys) (by rw [hhypsEq]; exact List.mem_cons_self)).atomic
      (by rw [mkInstList, isAtomicClaimHead, headTermIdx_applyArgs]; decide)
    rw [hconcl] at htyConcl ⊢
    exact ElimInv.ofInstExpr htyConcl (.const hc hxs hys h0)
  · cases hsig.symm.trans leanAlpha_core_axioms_bundle.2.2.2.1
    rcases args with _ | ⟨ls, _ | ⟨f1, _ | ⟨f2, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
    have hconcl := substitutes_of_eval hinst.conclusion (r := mkInstExpr ls (mkApp f1 a1) (mkApp f2 a2)) rfl
    have hhypsEq := substituteList_of_eval hinst.hypotheses (rs := [mkInstExpr ls f1 f2, mkInstExpr ls a1 a2]) rfl
    have hf := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_self)).instExpr ls f1 f2 rfl
    have ha := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_of_mem _ List.mem_cons_self)).instExpr ls a1 a2 rfl
    rw [hconcl] at htyConcl ⊢
    exact ElimInv.ofInstExpr htyConcl (.app hf ha)
  · cases hsig.symm.trans leanAlpha_core_axioms_bundle.2.2.2.2.1
    rcases args with _ | ⟨a0, _ | ⟨ls, _ | ⟨A1, _ | ⟨A2, _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    cases admissible_fits_at hinst.admissible (p := 0) rfl rfl with
    | bound hx =>
        rename_i x
        have hconcl := substitutes_of_eval hinst.conclusion (r := mkInstExpr ls (mkLam (.var x) A1 b1) (mkLam (.var x) A2 b2)) rfl
        have hhypsEq := substituteList_of_eval hinst.hypotheses (rs := [mkInstExpr ls A1 A2, mkInstExpr ls b1 b2]) rfl
        have hA := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_self)).instExpr ls A1 A2 rfl
        have hb := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_of_mem _ List.mem_cons_self)).instExpr ls b1 b2 rfl
        have hb' := hb.mono_rho (ρ₂ := [(x, x)]) (fun i j hij => by
          cases hij; by_cases hix : i = x
          · exact Or.inl ⟨hix, hix⟩
          · exact Or.inr ⟨hix, hix, rfl⟩)
        rw [hconcl] at htyConcl ⊢
        exact ElimInv.ofInstExpr htyConcl (.lam hx hx hA hb')
  · cases hsig.symm.trans leanAlpha_core_axioms_bundle.2.2.2.2.2.1
    rcases args with _ | ⟨a0, _ | ⟨ls, _ | ⟨A1, _ | ⟨A2, _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    cases admissible_fits_at hinst.admissible (p := 0) rfl rfl with
    | bound hx =>
        rename_i x
        have hconcl := substitutes_of_eval hinst.conclusion (r := mkInstExpr ls (mkPi (.var x) A1 b1) (mkPi (.var x) A2 b2)) rfl
        have hhypsEq := substituteList_of_eval hinst.hypotheses (rs := [mkInstExpr ls A1 A2, mkInstExpr ls b1 b2]) rfl
        have hA := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_self)).instExpr ls A1 A2 rfl
        have hb := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_of_mem _ List.mem_cons_self)).instExpr ls b1 b2 rfl
        have hb' := hb.mono_rho (ρ₂ := [(x, x)]) (fun i j hij => by
          cases hij; by_cases hix : i = x
          · exact Or.inl ⟨hix, hix⟩
          · exact Or.inr ⟨hix, hix, rfl⟩)
        rw [hconcl] at htyConcl ⊢
        exact ElimInv.ofInstExpr htyConcl (.pi hx hx hA hb')

private theorem elim_substAxioms {ctx₀ cur : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature cur) (hg : GroundRegular cur)
    {index : Nat} {decl : TheoremDecl} {args : List Preterm} {inst : TheoremInstance}
    (hlo : 54 ≤ index) (hhi : index < 59)
    (hsig : leanAlphaTheory.theoremSignature index = some decl)
    (hinst : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur decl args inst)
    (htyConcl : LHasType cur inst.conclusion claimSortIdx)
    (hprems : ∀ e ∈ inst.hypotheses, ElimInv ctx₀ cur hyps e) :
    ElimInv ctx₀ cur hyps inst.conclusion := by
  have hlen := List.Forall₂.length_eq hinst.admissible.1
  rcases (show index = 54 ∨ index = 55 ∨ index = 56 ∨ index = 57 ∨ index = 58 by omega)
    with rfl | rfl | rfl | rfl | rfl
  · cases hsig.symm.trans leanAlpha_substAlpha_axioms_bundle.1
    rcases args with _ | ⟨a0, _ | ⟨a, _ | _⟩⟩ <;> simp at hlen
    cases admissible_fits_at hinst.admissible (p := 0) rfl rfl with
    | bound _hx =>
        rename_i x
        have ha := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 1) rfl rfl)
        have hconcl := substitutes_of_eval hinst.conclusion (r := mkSubst (.var x) a (.var x) a) rfl
        rw [hconcl] at htyConcl ⊢
        exact ElimInv.ofSubst htyConcl (substRel_var hwf ha)
  · cases hsig.symm.trans leanAlpha_substAlpha_axioms_bundle.2.1
    rcases args with _ | ⟨a0, _ | ⟨a, _ | ⟨b, _ | _⟩⟩⟩ <;> simp at hlen
    cases admissible_fits_at hinst.admissible (p := 0) rfl rfl with
    | bound _hx =>
        rename_i x
        have hb := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 2) rfl rfl)
        have hnb := admissible_dv_bound_regular hg hinst.admissible (i := 0) (j := 2) rfl rfl rfl rfl (by simp)
        have hconcl := substitutes_of_eval hinst.conclusion (r := mkSubst (.var x) a b b) rfl
        rw [hconcl] at htyConcl ⊢
        exact ElimInv.ofSubst htyConcl (substRel_fresh hwf hb hnb)
  · cases hsig.symm.trans leanAlpha_substAlpha_axioms_bundle.2.2.1
    rcases args with _ | ⟨a0, _ | ⟨a, _ | ⟨f, _ | ⟨u, _ | ⟨f', _ | ⟨u', _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    cases admissible_fits_at hinst.admissible (p := 0) rfl rfl with
    | bound _hx =>
        rename_i x
        have hconcl := substitutes_of_eval hinst.conclusion (r := mkSubst (.var x) a (mkApp f u) (mkApp f' u')) rfl
        have hhypsEq := substituteList_of_eval hinst.hypotheses (rs := [mkSubst (.var x) a f f', mkSubst (.var x) a u u']) rfl
        have hf := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_self)).subst x a f f' rfl
        have hu := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_of_mem _ List.mem_cons_self)).subst x a u u' rfl
        rw [hconcl] at htyConcl ⊢
        exact ElimInv.ofSubst htyConcl (substRel_app hf hu)
  · cases hsig.symm.trans leanAlpha_substAlpha_axioms_bundle.2.2.2.1
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a, _ | ⟨A, _ | ⟨A', _ | ⟨b, _ | ⟨b', _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    cases admissible_fits_at hinst.admissible (p := 0) rfl rfl with
    | bound _hx =>
        rename_i x
        cases admissible_fits_at hinst.admissible (p := 1) rfl rfl with
        | bound _hy =>
            rename_i y
            have hne := admissible_dv_bound_bound hg hinst.admissible (i := 0) (j := 1) (by decide) rfl rfl rfl rfl
            have hnya := admissible_dv_bound_regular hg hinst.admissible (i := 1) (j := 2) rfl rfl rfl rfl (by simp)
            have hconcl := substitutes_of_eval hinst.conclusion (r := mkSubst (.var x) a (mkLam (.var y) A b) (mkLam (.var y) A' b')) rfl
            have hhypsEq := substituteList_of_eval hinst.hypotheses (rs := [mkSubst (.var x) a A A', mkSubst (.var x) a b b']) rfl
            have hA := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_self)).subst x a A A' rfl
            have hb := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_of_mem _ List.mem_cons_self)).subst x a b b' rfl
            rw [hconcl] at htyConcl ⊢
            exact ElimInv.ofSubst htyConcl (substRel_lam hne hnya hA hb)
  · cases hsig.symm.trans leanAlpha_substAlpha_axioms_bundle.2.2.2.2.1
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a, _ | ⟨A, _ | ⟨A', _ | ⟨b, _ | ⟨b', _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    cases admissible_fits_at hinst.admissible (p := 0) rfl rfl with
    | bound _hx =>
        rename_i x
        cases admissible_fits_at hinst.admissible (p := 1) rfl rfl with
        | bound _hy =>
            rename_i y
            have hne := admissible_dv_bound_bound hg hinst.admissible (i := 0) (j := 1) (by decide) rfl rfl rfl rfl
            have hnya := admissible_dv_bound_regular hg hinst.admissible (i := 1) (j := 2) rfl rfl rfl rfl (by simp)
            have hconcl := substitutes_of_eval hinst.conclusion (r := mkSubst (.var x) a (mkPi (.var y) A b) (mkPi (.var y) A' b')) rfl
            have hhypsEq := substituteList_of_eval hinst.hypotheses (rs := [mkSubst (.var x) a A A', mkSubst (.var x) a b b']) rfl
            have hA := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_self)).subst x a A A' rfl
            have hb := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_of_mem _ List.mem_cons_self)).subst x a b b' rfl
            rw [hconcl] at htyConcl ⊢
            exact ElimInv.ofSubst htyConcl (substRel_pi hne hnya hA hb)

private theorem elim_eqAxioms {ctx₀ cur : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature cur) (hg : GroundRegular cur)
    {m : Nat} (hcur : cur = extCtx ctx₀ m)
    {index : Nat} {decl : TheoremDecl} {args : List Preterm} {inst : TheoremInstance}
    (hlo : 59 ≤ index) (hhi : index < 74)
    (hsig : leanAlphaTheory.theoremSignature index = some decl)
    (hinst : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur decl args inst)
    (htyConcl : LHasType cur inst.conclusion claimSortIdx)
    (hprems : ∀ e ∈ inst.hypotheses, ElimInv ctx₀ cur hyps e) :
    ElimInv ctx₀ cur hyps inst.conclusion := by
  have hlen := List.Forall₂.length_eq hinst.admissible.1
  rcases (show index = 59 ∨ index = 60 ∨ index = 61 ∨ index = 62 ∨ index = 63 ∨ index = 64 ∨ index = 65 ∨ index = 66 ∨ index = 67 ∨ index = 68 ∨ index = 69 ∨ index = 70 ∨ index = 71 ∨ index = 72 ∨ index = 73 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 59 `here`
    cases hsig.symm.trans leanAlpha_core_axioms_bundle.2.2.2.2.2.2.1
    rcases args with _ | ⟨a0, _ | ⟨G, _ | ⟨A, _ | _⟩⟩⟩ <;> simp at hlen
    cases admissible_fits_at hinst.admissible (p := 0) rfl rfl with
    | bound hx =>
        rename_i x
        have hG := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 1) rfl rfl)
        have hA := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 2) rfl rfl)
        have hnG := admissible_dv_bound_regular hg hinst.admissible (i := 0) (j := 1) rfl rfl rfl rfl (by simp)
        have hnA := admissible_dv_bound_regular hg hinst.admissible (i := 0) (j := 2) rfl rfl rfl rfl (by simp)
        have hconcl := substitutes_of_eval hinst.conclusion (r := mkLookup (mkPush G (.var x) A) (.var x) A) rfl
        rw [hconcl] at htyConcl ⊢
        refine ElimInv.ofLookup htyConcl ⟨cur.length, Nat.le_refl _, fun base hbase => ?_⟩
        have hxlt : x < cur.length := (List.getElem?_eq_some_iff.mp hx).1
        let k := base - cur.length + max (binderDepthOf G) (binderDepthOf A)
        have hxk : (extCtx cur k)[x]? = some (.bound exprSortIdx) := by rw [extCtx_getElem?_lt hxlt]; exact hx
        refine ⟨k, ?_⟩
        rw [canonAt_mkPush, canonAt_var]; simp only [substEnv]
        exact derives_here (extCtx_groundRegular hg k) hxk
          (canonAt_hasType_scope hwf hbase (by omega) hG)
          (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf hbase (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hA)
          (not_occurs_canonAt_nil (by omega) hnG)
          (not_occurs_canonAt_nil (by omega) hnA)
  · -- 60 `there`
    cases hsig.symm.trans leanAlpha_core_axioms_bundle.2.2.2.2.2.2.2.1
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨G, _ | ⟨A, _ | ⟨B, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
    cases admissible_fits_at hinst.admissible (p := 0) rfl rfl with
    | bound hx =>
        cases admissible_fits_at hinst.admissible (p := 1) rfl rfl with
        | bound hy =>
            rename_i x y
            have hG := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 2) rfl rfl)
            have hA := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 3) rfl rfl)
            have hB := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 4) rfl rfl)
            have hne := admissible_dv_bound_bound hg hinst.admissible (i := 0) (j := 1) (by decide) rfl rfl rfl rfl
            have hnG := admissible_dv_bound_regular hg hinst.admissible (i := 1) (j := 2) rfl rfl rfl rfl (by simp)
            have hnA := admissible_dv_bound_regular hg hinst.admissible (i := 1) (j := 3) rfl rfl rfl rfl (by simp)
            have hnB := admissible_dv_bound_regular hg hinst.admissible (i := 1) (j := 4) rfl rfl rfl rfl (by simp)
            have hconcl := substitutes_of_eval hinst.conclusion (r := mkLookup (mkPush G (.var y) B) (.var x) A) rfl
            have hhypsEq := substituteList_of_eval hinst.hypotheses (rs := [mkLookup G (.var x) A]) rfl
            obtain ⟨M, hM, hrun⟩ := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_self)).lookup G (.var x) A rfl
            rw [hconcl] at htyConcl ⊢
            refine ElimInv.ofLookup htyConcl ⟨M, hM, fun base hbase => ?_⟩
            obtain ⟨k0, d0⟩ := hrun base hbase
            have hxlt : x < cur.length := (List.getElem?_eq_some_iff.mp hx).1
            have hylt : y < cur.length := (List.getElem?_eq_some_iff.mp hy).1
            let k := max k0 (base - cur.length + max (binderDepthOf G) (max (binderDepthOf A) (binderDepthOf B)))
            have hxk : (extCtx cur k)[x]? = some (.bound exprSortIdx) := by rw [extCtx_getElem?_lt hxlt]; exact hx
            have hyk : (extCtx cur k)[y]? = some (.bound exprSortIdx) := by rw [extCtx_getElem?_lt hylt]; exact hy
            refine ⟨k, ?_⟩
            rw [canonAt_mkPush, canonAt_var, canonAt_var]; simp only [substEnv]
            rw [canonAt_var] at d0; simp only [substEnv] at d0
            exact derives_there (extCtx_groundRegular hg k) hxk hyk hne
              (canonAt_hasType_scope hwf (by omega) (by omega) hG)
              (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hA)
              (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hB)
              (not_occurs_canonAt_nil (by omega) hnG)
              (not_occurs_canonAt_nil (by omega) hnA)
              (not_occurs_canonAt_nil (by omega) hnB)
              (extCtx_derives_mono (Nat.le_max_left _ _) d0)
  · -- 61 `var`
    cases hsig.symm.trans leanAlpha_core_axioms_bundle.2.2.2.2.2.2.2.2.1
    rcases args with _ | ⟨a0, _ | ⟨E, _ | ⟨n, _ | ⟨G, _ | ⟨A, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
    cases admissible_fits_at hinst.admissible (p := 0) rfl rfl with
    | bound hx =>
        rename_i x
        have hE := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 1) rfl rfl)
        have hn := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 2) rfl rfl)
        have hG := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 3) rfl rfl)
        have hA := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 4) rfl rfl)
        have hconcl := substitutes_of_eval hinst.conclusion (r := mkEq E n G (.var x) (.var x) A) rfl
        have hhypsEq := substituteList_of_eval hinst.hypotheses (rs := [mkLookup G (.var x) A]) rfl
        obtain ⟨M, hM, hrun⟩ := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_self)).lookup G (.var x) A rfl
        rw [hconcl] at htyConcl ⊢
        refine ElimInv.ofEq htyConcl ⟨M, hM, fun base hbase => ?_⟩
        obtain ⟨k0, d0⟩ := hrun base hbase
        have hxlt : x < cur.length := (List.getElem?_eq_some_iff.mp hx).1
        let k := max k0 (base - cur.length + max (binderDepthOf G) (binderDepthOf A))
        have hxk : (extCtx cur k)[x]? = some (.bound exprSortIdx) := by rw [extCtx_getElem?_lt hxlt]; exact hx
        refine ⟨k, ?_⟩
        rw [canonAt_var]; simp only [substEnv]
        rw [canonAt_var] at d0; simp only [substEnv] at d0
        exact derives_var (extCtx_wellFormed hwf k) (extCtx_groundRegular hg k) hxk
          (hE.weakenContext _) (hn.weakenContext _)
          (canonAt_hasType_scope hwf (by omega) (by omega) hG)
          (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hA)
          (extCtx_derives_mono (Nat.le_max_left _ _) d0)
  · -- 62 `symm`
    cases hsig.symm.trans leanAlpha_core_axioms_bundle.2.2.2.2.2.2.2.2.2.1
    rcases args with _ | ⟨E, _ | ⟨n, _ | ⟨G, _ | ⟨a, _ | ⟨b, _ | ⟨A, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    have hE := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 0) rfl rfl)
    have hn := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 1) rfl rfl)
    have hG := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 2) rfl rfl)
    have ha := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 3) rfl rfl)
    have hb := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 4) rfl rfl)
    have hA := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 5) rfl rfl)
    have hconcl := substitutes_of_eval hinst.conclusion (r := mkEq E n G b a A) rfl
    have hhypsEq := substituteList_of_eval hinst.hypotheses (rs := [mkEq E n G a b A]) rfl
    obtain ⟨M, hM, hrun⟩ := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_self)).eq E n G a b A rfl
    rw [hconcl] at htyConcl ⊢
    refine ElimInv.ofEq htyConcl ⟨M, hM, fun base hbase => ?_⟩
    obtain ⟨k0, d0⟩ := hrun base hbase
    let k := max k0 (base - cur.length + max (binderDepthOf G) (max (binderDepthOf a) (max (binderDepthOf b) (binderDepthOf A))))
    exact ⟨k, derives_symm (hE.weakenContext _) (hn.weakenContext _)
      (canonAt_hasType_scope hwf (by omega) (by omega) hG)
      (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) ha)
      (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hb)
      (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hA)
      (extCtx_derives_mono (Nat.le_max_left _ _) d0)⟩
  · -- 63 `trans`
    cases hsig.symm.trans leanAlpha_core_axioms_bundle.2.2.2.2.2.2.2.2.2.2.1
    rcases args with _ | ⟨E, _ | ⟨n, _ | ⟨G, _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨A, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    have hE := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 0) rfl rfl)
    have hn := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 1) rfl rfl)
    have hG := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 2) rfl rfl)
    have ha := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 3) rfl rfl)
    have hb := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 4) rfl rfl)
    have hc := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 5) rfl rfl)
    have hA := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 6) rfl rfl)
    have hconcl := substitutes_of_eval hinst.conclusion (r := mkEq E n G a c A) rfl
    have hhypsEq := substituteList_of_eval hinst.hypotheses (rs := [mkEq E n G a b A, mkEq E n G b c A]) rfl
    obtain ⟨M1, hM1, hrun1⟩ := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_self)).eq E n G a b A rfl
    obtain ⟨M2, hM2, hrun2⟩ := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_of_mem _ List.mem_cons_self)).eq E n G b c A rfl
    rw [hconcl] at htyConcl ⊢
    refine ElimInv.ofEq htyConcl ⟨max M1 M2, by omega, fun base hbase => ?_⟩
    obtain ⟨k1, d1⟩ := hrun1 base (by omega)
    obtain ⟨k2, d2⟩ := hrun2 base (by omega)
    let k := max (max k1 k2) (base - cur.length + max (binderDepthOf G) (max (binderDepthOf a) (max (binderDepthOf b) (max (binderDepthOf c) (binderDepthOf A)))))
    exact ⟨k, derives_trans (hE.weakenContext _) (hn.weakenContext _)
      (canonAt_hasType_scope hwf (by omega) (by omega) hG)
      (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) ha)
      (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hb)
      (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hc)
      (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hA)
      (extCtx_derives_mono (by omega) d1) (extCtx_derives_mono (by omega) d2)⟩
  · -- 64 `sortEq`
    cases hsig.symm.trans leanAlpha_core_axioms_bundle.2.2.2.2.2.2.2.2.2.2.2.1
    rcases args with _ | ⟨E, _ | ⟨n, _ | ⟨G, _ | ⟨u, _ | ⟨v, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
    have hE := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 0) rfl rfl)
    have hn := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 1) rfl rfl)
    have hG := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 2) rfl rfl)
    have hu := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 3) rfl rfl)
    have hv := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 4) rfl rfl)
    have hconcl := substitutes_of_eval hinst.conclusion (r := mkEq E n G (mkUniv u) (mkUniv v) (mkUniv (mkSucc u))) rfl
    have hhypsEq := substituteList_of_eval hinst.hypotheses (rs := [mkEquiv n u v]) rfl
    obtain ⟨k0, d0⟩ := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_self)).atomic
      (by rw [mkEquiv, isAtomicClaimHead, headTermIdx_applyArgs]; decide)
    have hsu : LHasType cur (mkSucc u) levelSortIdx :=
      hasType_applyArgs_of_fits (rfl : leanAlphaTheory.termSignature succTermIdx = some ⟨[.regular levelSortIdx ∅], levelSortIdx, ∅⟩)
        (.cons (.regular hu) .nil)
    rw [hconcl] at htyConcl ⊢
    refine ElimInv.ofEq htyConcl ⟨cur.length, Nat.le_refl _, fun base hbase => ?_⟩
    let k := max k0 (base - cur.length + binderDepthOf G)
    refine ⟨k, ?_⟩
    rw [canonAt_mkUniv, canonAt_mkUniv, canonAt_mkUniv,
      canonAt_of_atomic hwf (fun _ h => by simp at h) (by decide) hu,
      canonAt_of_atomic hwf (fun _ h => by simp at h) (by decide) hv,
      canonAt_of_atomic hwf (fun _ h => by simp at h) (by decide) hsu]
    exact derives_sortEq (hE.weakenContext _) (hn.weakenContext _)
      (canonAt_hasType_scope hwf hbase (by omega) hG)
      (hu.weakenContext _) (hv.weakenContext _) (extCtx_derives_mono (Nat.le_max_left _ _) d0)
  · -- 65 `constEq`
    cases hsig.symm.trans leanAlpha_core_axioms_bundle.2.2.2.2.2.2.2.2.2.2.2.2.1
    rcases args with _ | ⟨E, _ | ⟨n, _ | ⟨G, _ | ⟨c, _ | ⟨kNum, _ | ⟨A, _ | ⟨B, _ | ⟨ls1, _ | ⟨ls2, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    have hE := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 0) rfl rfl)
    have hn := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 1) rfl rfl)
    have hG := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 2) rfl rfl)
    have hc := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 3) rfl rfl)
    have hkN := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 4) rfl rfl)
    have hB := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 6) rfl rfl)
    have hls1 := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 7) rfl rfl)
    have hls2 := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 8) rfl rfl)
    have hconcl := substitutes_of_eval hinst.conclusion (r := mkEq E n G (mkConst c ls1) (mkConst c ls2) B) rfl
    have hhypsEq := substituteList_of_eval hinst.hypotheses (rs := [mkHas E c kNum A, mkSameLevels n kNum ls1 ls2, mkInstExpr ls1 A B]) rfl
    obtain ⟨A₀, hrA₀, hαA₀, hmemHas⟩ := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_self)).has E c kNum A rfl
    have hS := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_of_mem _ List.mem_cons_self)).atomic
      (by rw [mkSameLevels, isAtomicClaimHead, headTermIdx_applyArgs]; decide)
    have hie := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).instExpr ls1 A B rfl
    rw [hconcl] at htyConcl ⊢
    exact ElimInv.ofEq htyConcl (elimStep_constEq hwf hg hcur hE hn hG hc hkN hB hls1 hls2 hrA₀ hαA₀ hmemHas hS hie)
  · -- 66 `appEq`
    cases hsig.symm.trans leanAlpha_core_axioms_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rcases args with _ | ⟨a0, _ | ⟨E, _ | ⟨n, _ | ⟨G, _ | ⟨f, _ | ⟨g, _ | ⟨a, _ | ⟨b, _ | ⟨A, _ | ⟨B, _ | ⟨R, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    cases admissible_fits_at hinst.admissible (p := 0) rfl rfl with
    | bound hx =>
        rename_i x
        have hE := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 1) rfl rfl)
        have hn := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 2) rfl rfl)
        have hG := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 3) rfl rfl)
        have hf := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 4) rfl rfl)
        have hg' := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 5) rfl rfl)
        have ha := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 6) rfl rfl)
        have hb := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 7) rfl rfl)
        have hA := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 8) rfl rfl)
        have hB := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 9) rfl rfl)
        have hR := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 10) rfl rfl)
        have hnG := admissible_dv_bound_regular hg hinst.admissible (i := 0) (j := 3) rfl rfl rfl rfl (by simp)
        have hna := admissible_dv_bound_regular hg hinst.admissible (i := 0) (j := 6) rfl rfl rfl rfl (by simp)
        have hnb := admissible_dv_bound_regular hg hinst.admissible (i := 0) (j := 7) rfl rfl rfl rfl (by simp)
        have hnA := admissible_dv_bound_regular hg hinst.admissible (i := 0) (j := 8) rfl rfl rfl rfl (by simp)
        have hconcl := substitutes_of_eval hinst.conclusion (r := mkEq E n G (mkApp f a) (mkApp g b) R) rfl
        have hhypsEq := substituteList_of_eval hinst.hypotheses (rs := [mkEq E n G f g (mkPi (.var x) A B), mkEq E n G a b A, mkSubst (.var x) a B R]) rfl
        obtain ⟨M1, hM1, hrun1⟩ := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_self)).eq E n G f g (mkPi (.var x) A B) rfl
        obtain ⟨M2, hM2, hrun2⟩ := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_of_mem _ List.mem_cons_self)).eq E n G a b A rfl
        have hsr := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).subst x a B R rfl
        rw [hconcl] at htyConcl ⊢
        exact ElimInv.ofEq htyConcl (elimStep_appEq hwf hg hx hE hn hG hf hg' ha hb hA hB hR hnG hna hnb hnA hM1 hM2 hrun1 hrun2 hsr)
  · -- 67 `lamEq`
    cases hsig.symm.trans leanAlpha_core_axioms_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rcases args with _ | ⟨a0, _ | ⟨E, _ | ⟨n, _ | ⟨G, _ | ⟨A, _ | ⟨C, _ | ⟨b, _ | ⟨d, _ | ⟨B, _ | ⟨u, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    cases admissible_fits_at hinst.admissible (p := 0) rfl rfl with
    | bound hx =>
        rename_i x
        have hE := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 1) rfl rfl)
        have hn := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 2) rfl rfl)
        have hG := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 3) rfl rfl)
        have hA := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 4) rfl rfl)
        have hC := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 5) rfl rfl)
        have hb := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 6) rfl rfl)
        have hd' := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 7) rfl rfl)
        have hB := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 8) rfl rfl)
        have hu := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 9) rfl rfl)
        have hnG := admissible_dv_bound_regular hg hinst.admissible (i := 0) (j := 3) rfl rfl rfl rfl (by simp)
        have hnA := admissible_dv_bound_regular hg hinst.admissible (i := 0) (j := 4) rfl rfl rfl rfl (by simp)
        have hnC := admissible_dv_bound_regular hg hinst.admissible (i := 0) (j := 5) rfl rfl rfl rfl (by simp)
        have hconcl := substitutes_of_eval hinst.conclusion (r := mkEq E n G (mkLam (.var x) A b) (mkLam (.var x) C d) (mkPi (.var x) A B)) rfl
        have hhypsEq := substituteList_of_eval hinst.hypotheses (rs := [mkEq E n G A C (mkUniv u), mkEq E n (mkPush G (.var x) A) b d B]) rfl
        obtain ⟨M1, hM1, hrun1⟩ := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_self)).eq E n G A C (mkUniv u) rfl
        obtain ⟨M2, hM2, hrun2⟩ := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_of_mem _ List.mem_cons_self)).eq E n (mkPush G (.var x) A) b d B rfl
        rw [hconcl] at htyConcl ⊢
        exact ElimInv.ofEq htyConcl (elimStep_lamEq hwf hg hx hE hn hG hA hC hb hd' hB hu hnG hnA hnC hM1 hM2 hrun1 hrun2)
  · -- 68 `piEq`
    cases hsig.symm.trans leanAlpha_core_axioms_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rcases args with _ | ⟨a0, _ | ⟨E, _ | ⟨n, _ | ⟨G, _ | ⟨A, _ | ⟨C, _ | ⟨b, _ | ⟨d, _ | ⟨u, _ | ⟨v, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    cases admissible_fits_at hinst.admissible (p := 0) rfl rfl with
    | bound hx =>
        rename_i x
        have hE := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 1) rfl rfl)
        have hn := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 2) rfl rfl)
        have hG := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 3) rfl rfl)
        have hA := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 4) rfl rfl)
        have hC := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 5) rfl rfl)
        have hb := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 6) rfl rfl)
        have hd' := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 7) rfl rfl)
        have hu := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 8) rfl rfl)
        have hv := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 9) rfl rfl)
        have hnG := admissible_dv_bound_regular hg hinst.admissible (i := 0) (j := 3) rfl rfl rfl rfl (by simp)
        have hnA := admissible_dv_bound_regular hg hinst.admissible (i := 0) (j := 4) rfl rfl rfl rfl (by simp)
        have hnC := admissible_dv_bound_regular hg hinst.admissible (i := 0) (j := 5) rfl rfl rfl rfl (by simp)
        have hconcl := substitutes_of_eval hinst.conclusion (r := mkEq E n G (mkPi (.var x) A b) (mkPi (.var x) C d) (mkUniv (mkImax u v))) rfl
        have hhypsEq := substituteList_of_eval hinst.hypotheses (rs := [mkEq E n G A C (mkUniv u), mkEq E n (mkPush G (.var x) A) b d (mkUniv v)]) rfl
        obtain ⟨M1, hM1, hrun1⟩ := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_self)).eq E n G A C (mkUniv u) rfl
        obtain ⟨M2, hM2, hrun2⟩ := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_of_mem _ List.mem_cons_self)).eq E n (mkPush G (.var x) A) b d (mkUniv v) rfl
        rw [hconcl] at htyConcl ⊢
        exact ElimInv.ofEq htyConcl (elimStep_piEq hwf hg hx hE hn hG hA hC hb hd' hu hv hnG hnA hnC hM1 hM2 hrun1 hrun2)
  · -- 69 `conv`
    cases hsig.symm.trans leanAlpha_core_axioms_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rcases args with _ | ⟨E, _ | ⟨n, _ | ⟨G, _ | ⟨A, _ | ⟨B, _ | ⟨a, _ | ⟨b, _ | ⟨u, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    have hE := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 0) rfl rfl)
    have hn := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 1) rfl rfl)
    have hG := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 2) rfl rfl)
    have hA := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 3) rfl rfl)
    have hB := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 4) rfl rfl)
    have ha := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 5) rfl rfl)
    have hb := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 6) rfl rfl)
    have hu := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 7) rfl rfl)
    have hconcl := substitutes_of_eval hinst.conclusion (r := mkEq E n G a b B) rfl
    have hhypsEq := substituteList_of_eval hinst.hypotheses (rs := [mkEq E n G A B (mkUniv u), mkEq E n G a b A]) rfl
    obtain ⟨M1, hM1, hrun1⟩ := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_self)).eq E n G A B (mkUniv u) rfl
    obtain ⟨M2, hM2, hrun2⟩ := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_of_mem _ List.mem_cons_self)).eq E n G a b A rfl
    rw [hconcl] at htyConcl ⊢
    refine ElimInv.ofEq htyConcl ⟨max M1 M2, by omega, fun base hbase => ?_⟩
    obtain ⟨k1, d1⟩ := hrun1 base (by omega)
    obtain ⟨k2, d2⟩ := hrun2 base (by omega)
    rw [canonAt_mkUniv, canonAt_of_atomic hwf (fun _ h => by simp at h) (by decide) hu] at d1
    let k := max (max k1 k2) (base - cur.length + max (binderDepthOf G) (max (binderDepthOf A) (max (binderDepthOf B) (max (binderDepthOf a) (binderDepthOf b)))))
    exact ⟨k, derives_conv (hE.weakenContext _) (hn.weakenContext _)
      (canonAt_hasType_scope hwf (by omega) (by omega) hG)
      (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hA)
      (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hB)
      (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) ha)
      (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hb)
      (hu.weakenContext _)
      (extCtx_derives_mono (by omega) d1) (extCtx_derives_mono (by omega) d2)⟩
  · -- 70 `beta`
    cases hsig.symm.trans leanAlpha_core_axioms_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rcases args with _ | ⟨a0, _ | ⟨E, _ | ⟨n, _ | ⟨G, _ | ⟨A, _ | ⟨a, _ | ⟨b, _ | ⟨B, _ | ⟨r, _ | ⟨T, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    cases admissible_fits_at hinst.admissible (p := 0) rfl rfl with
    | bound hx =>
        rename_i x
        have hE := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 1) rfl rfl)
        have hn := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 2) rfl rfl)
        have hG := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 3) rfl rfl)
        have hA := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 4) rfl rfl)
        have ha := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 5) rfl rfl)
        have hb := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 6) rfl rfl)
        have hB := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 7) rfl rfl)
        have hr := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 8) rfl rfl)
        have hT := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 9) rfl rfl)
        have hnG := admissible_dv_bound_regular hg hinst.admissible (i := 0) (j := 3) rfl rfl rfl rfl (by simp)
        have hnA := admissible_dv_bound_regular hg hinst.admissible (i := 0) (j := 4) rfl rfl rfl rfl (by simp)
        have hna := admissible_dv_bound_regular hg hinst.admissible (i := 0) (j := 5) rfl rfl rfl rfl (by simp)
        have hconcl := substitutes_of_eval hinst.conclusion (r := mkEq E n G (mkApp (mkLam (.var x) A b) a) r T) rfl
        have hhypsEq := substituteList_of_eval hinst.hypotheses (rs := [mkEq E n (mkPush G (.var x) A) b b B, mkEq E n G a a A, mkSubst (.var x) a b r, mkSubst (.var x) a B T]) rfl
        obtain ⟨M1, hM1, hrun1⟩ := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_self)).eq E n (mkPush G (.var x) A) b b B rfl
        obtain ⟨M2, hM2, hrun2⟩ := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_of_mem _ List.mem_cons_self)).eq E n G a a A rfl
        have hsr1 := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).subst x a b r rfl
        have hsr2 := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).subst x a B T rfl
        rw [hconcl] at htyConcl ⊢
        exact ElimInv.ofEq htyConcl (elimStep_beta hwf hg hx hE hn hG hA ha hb hB hr hT hnG hnA hna hM1 hM2 hrun1 hrun2 hsr1 hsr2)
  · -- 71 `eta`
    cases hsig.symm.trans leanAlpha_core_axioms_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rcases args with _ | ⟨a0, _ | ⟨E, _ | ⟨n, _ | ⟨G, _ | ⟨A, _ | ⟨f, _ | ⟨B, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    cases admissible_fits_at hinst.admissible (p := 0) rfl rfl with
    | bound hx =>
        rename_i x
        have hE := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 1) rfl rfl)
        have hn := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 2) rfl rfl)
        have hG := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 3) rfl rfl)
        have hA := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 4) rfl rfl)
        have hf := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 5) rfl rfl)
        have hB := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 6) rfl rfl)
        have hnA := admissible_dv_bound_regular hg hinst.admissible (i := 0) (j := 4) rfl rfl rfl rfl (by simp)
        have hnf := admissible_dv_bound_regular hg hinst.admissible (i := 0) (j := 5) rfl rfl rfl rfl (by simp)
        have hconcl := substitutes_of_eval hinst.conclusion (r := mkEq E n G (mkLam (.var x) A (mkApp f (.var x))) f (mkPi (.var x) A B)) rfl
        have hhypsEq := substituteList_of_eval hinst.hypotheses (rs := [mkEq E n G f f (mkPi (.var x) A B)]) rfl
        obtain ⟨M, hM, hrun⟩ := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_self)).eq E n G f f (mkPi (.var x) A B) rfl
        rw [hconcl] at htyConcl ⊢
        exact ElimInv.ofEq htyConcl (elimStep_eta hwf hg hx hE hn hG hA hf hB hnA hnf hM hrun)
  · -- 72 `proofIrrel`
    cases hsig.symm.trans leanAlpha_core_axioms_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rcases args with _ | ⟨E, _ | ⟨n, _ | ⟨G, _ | ⟨p, _ | ⟨h, _ | ⟨kE, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    have hE := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 0) rfl rfl)
    have hn := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 1) rfl rfl)
    have hG := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 2) rfl rfl)
    have hp := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 3) rfl rfl)
    have hh := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 4) rfl rfl)
    have hkE := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 5) rfl rfl)
    have hconcl := substitutes_of_eval hinst.conclusion (r := mkEq E n G h kE p) rfl
    have hhypsEq := substituteList_of_eval hinst.hypotheses (rs := [mkEq E n G p p (mkUniv (.term baseTermIdx)), mkEq E n G h h p, mkEq E n G kE kE p]) rfl
    obtain ⟨M1, hM1, hrun1⟩ := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_self)).eq E n G p p (mkUniv (.term baseTermIdx)) rfl
    obtain ⟨M2, hM2, hrun2⟩ := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_of_mem _ List.mem_cons_self)).eq E n G h h p rfl
    obtain ⟨M3, hM3, hrun3⟩ := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).eq E n G kE kE p rfl
    rw [hconcl] at htyConcl ⊢
    refine ElimInv.ofEq htyConcl ⟨max M1 (max M2 M3), by omega, fun base hbase => ?_⟩
    obtain ⟨k1, d1⟩ := hrun1 base (by omega)
    obtain ⟨k2, d2⟩ := hrun2 base (by omega)
    obtain ⟨k3, d3⟩ := hrun3 base (by omega)
    rw [canonAt_mkUniv] at d1; simp only [canonAt] at d1
    let k := max (max k1 (max k2 k3)) (base - cur.length + max (binderDepthOf G) (max (binderDepthOf p) (max (binderDepthOf h) (binderDepthOf kE))))
    exact ⟨k, derives_proofIrrel (hE.weakenContext _) (hn.weakenContext _)
      (canonAt_hasType_scope hwf (by omega) (by omega) hG)
      (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hp)
      (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hh)
      (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hkE)
      (extCtx_derives_mono (by omega) d1) (extCtx_derives_mono (by omega) d2) (extCtx_derives_mono (by omega) d3)⟩
  · -- 73 `extra`
    cases hsig.symm.trans leanAlpha_core_axioms_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rcases args with _ | ⟨E, _ | ⟨n, _ | ⟨G, _ | ⟨kNum, _ | ⟨a, _ | ⟨b, _ | ⟨T, _ | ⟨l, _ | ⟨r, _ | ⟨A, _ | ⟨ls, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    have hE := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 0) rfl rfl)
    have hn := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 1) rfl rfl)
    have hG := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 2) rfl rfl)
    have hkN := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 3) rfl rfl)
    have hl := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 7) rfl rfl)
    have hr := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 8) rfl rfl)
    have hA := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 9) rfl rfl)
    have hls := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 10) rfl rfl)
    have hconcl := substitutes_of_eval hinst.conclusion (r := mkEq E n G l r A) rfl
    have hhypsEq := substituteList_of_eval hinst.hypotheses (rs := [mkEquation E kNum a b T, mkSameLevels n kNum ls ls, mkInstExpr ls a l, mkInstExpr ls b r, mkInstExpr ls T A]) rfl
    obtain ⟨a₀, b₀, T₀, hra₀, hrb₀, hrT₀, hαa, hαb, hαT, hmemEq⟩ :=
      (hprems _ (by rw [hhypsEq]; exact List.mem_cons_self)).equation E kNum a b T rfl
    have hS := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_of_mem _ List.mem_cons_self)).atomic
      (by rw [mkSameLevels, isAtomicClaimHead, headTermIdx_applyArgs]; decide)
    have hieL := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).instExpr ls a l rfl
    have hieR := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).instExpr ls b r rfl
    have hieT := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))).instExpr ls T A rfl
    rw [hconcl] at htyConcl ⊢
    exact ElimInv.ofEq htyConcl (elimStep_extra hwf hg hcur hE hn hG hkN hl hr hA hls hra₀ hrb₀ hrT₀ hαa hαb hαT hmemEq hS hieL hieR hieT)

private theorem elim_alphaAxioms {ctx₀ cur : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature cur) (hg : GroundRegular cur)
    {index : Nat} {decl : TheoremDecl} {args : List Preterm} {inst : TheoremInstance}
    (hlo : 74 ≤ index) (hhi : index < 82)
    (hsig : leanAlphaTheory.theoremSignature index = some decl)
    (hinst : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur decl args inst)
    (htyConcl : LHasType cur inst.conclusion claimSortIdx)
    (hprems : ∀ e ∈ inst.hypotheses, ElimInv ctx₀ cur hyps e) :
    ElimInv ctx₀ cur hyps inst.conclusion := by
  have hlen := List.Forall₂.length_eq hinst.admissible.1
  rcases (show index = 74 ∨ index = 75 ∨ index = 76 ∨ index = 77 ∨ index = 78 ∨ index = 79 ∨ index = 80 ∨ index = 81 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases hsig.symm.trans leanAlpha_substAlpha_axioms_bundle.2.2.2.2.2.1
    rcases args with _ | ⟨a, _ | _⟩ <;> simp at hlen
    have hconcl := substitutes_of_eval hinst.conclusion (r := mkAlpha a a) rfl
    rw [hconcl] at htyConcl ⊢
    exact ElimInv.ofAlpha htyConcl (canonEq_refl a)
  · cases hsig.symm.trans leanAlpha_substAlpha_axioms_bundle.2.2.2.2.2.2.1
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hlen
    have hconcl := substitutes_of_eval hinst.conclusion (r := mkAlpha a c) rfl
    have hhypsEq := substituteList_of_eval hinst.hypotheses (rs := [mkAlpha a b, mkAlpha b c]) rfl
    have h1 := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_self)).alpha a b rfl
    have h2 := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_of_mem _ List.mem_cons_self)).alpha b c rfl
    rw [hconcl] at htyConcl ⊢
    exact ElimInv.ofAlpha htyConcl (canonEq_trans h1 h2)
  · cases hsig.symm.trans leanAlpha_substAlpha_axioms_bundle.2.2.2.2.2.2.2.1
    rcases args with _ | ⟨f, _ | ⟨g, _ | ⟨a, _ | ⟨b, _ | _⟩⟩⟩⟩ <;> simp at hlen
    have hconcl := substitutes_of_eval hinst.conclusion (r := mkAlpha (mkApp f a) (mkApp g b)) rfl
    have hhypsEq := substituteList_of_eval hinst.hypotheses (rs := [mkAlpha f g, mkAlpha a b]) rfl
    have h1 := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_self)).alpha f g rfl
    have h2 := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_of_mem _ List.mem_cons_self)).alpha a b rfl
    rw [hconcl] at htyConcl ⊢
    exact ElimInv.ofAlpha htyConcl (canonEq_mkApp h1 h2)
  · cases hsig.symm.trans leanAlpha_substAlpha_axioms_bundle.2.2.2.2.2.2.2.2.1
    rcases args with _ | ⟨a0, _ | ⟨A, _ | ⟨B, _ | ⟨b, _ | ⟨d, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
    cases admissible_fits_at hinst.admissible (p := 0) rfl rfl with
    | bound _hx =>
        rename_i x
        have hconcl := substitutes_of_eval hinst.conclusion (r := mkAlpha (mkLam (.var x) A b) (mkLam (.var x) B d)) rfl
        have hhypsEq := substituteList_of_eval hinst.hypotheses (rs := [mkAlpha A B, mkAlpha b d]) rfl
        have h1 := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_self)).alpha A B rfl
        have h2 := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_of_mem _ List.mem_cons_self)).alpha b d rfl
        rw [hconcl] at htyConcl ⊢
        exact ElimInv.ofAlpha htyConcl (canonEq_mkLam h1 h2)
  · cases hsig.symm.trans leanAlpha_substAlpha_axioms_bundle.2.2.2.2.2.2.2.2.2.1
    rcases args with _ | ⟨a0, _ | ⟨A, _ | ⟨B, _ | ⟨b, _ | ⟨d, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
    cases admissible_fits_at hinst.admissible (p := 0) rfl rfl with
    | bound _hx =>
        rename_i x
        have hconcl := substitutes_of_eval hinst.conclusion (r := mkAlpha (mkPi (.var x) A b) (mkPi (.var x) B d)) rfl
        have hhypsEq := substituteList_of_eval hinst.hypotheses (rs := [mkAlpha A B, mkAlpha b d]) rfl
        have h1 := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_self)).alpha A B rfl
        have h2 := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_of_mem _ List.mem_cons_self)).alpha b d rfl
        rw [hconcl] at htyConcl ⊢
        exact ElimInv.ofAlpha htyConcl (canonEq_mkPi h1 h2)
  · cases hsig.symm.trans leanAlpha_substAlpha_axioms_bundle.2.2.2.2.2.2.2.2.2.2.1
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨A, _ | ⟨b, _ | ⟨b', _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
    cases admissible_fits_at hinst.admissible (p := 0) rfl rfl with
    | bound _hx =>
        rename_i x
        cases admissible_fits_at hinst.admissible (p := 1) rfl rfl with
        | bound _hy =>
            rename_i y
            have hb := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 3) rfl rfl)
            have hnyb := admissible_dv_bound_regular hg hinst.admissible (i := 1) (j := 3) rfl rfl rfl rfl (by simp)
            have hconcl := substitutes_of_eval hinst.conclusion (r := mkAlpha (mkLam (.var x) A b) (mkLam (.var y) A b')) rfl
            have hhypsEq := substituteList_of_eval hinst.hypotheses (rs := [mkSubst (.var x) (.var y) b b']) rfl
            have hsr := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_self)).subst x (.var y) b b' rfl
            rw [hconcl] at htyConcl ⊢
            exact ElimInv.ofAlpha htyConcl (canonEq_mkLam_of_substRel hwf hb hnyb hsr)
  · cases hsig.symm.trans leanAlpha_substAlpha_axioms_bundle.2.2.2.2.2.2.2.2.2.2.2.1
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨A, _ | ⟨b, _ | ⟨b', _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
    cases admissible_fits_at hinst.admissible (p := 0) rfl rfl with
    | bound _hx =>
        rename_i x
        cases admissible_fits_at hinst.admissible (p := 1) rfl rfl with
        | bound _hy =>
            rename_i y
            have hb := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 3) rfl rfl)
            have hnyb := admissible_dv_bound_regular hg hinst.admissible (i := 1) (j := 3) rfl rfl rfl rfl (by simp)
            have hconcl := substitutes_of_eval hinst.conclusion (r := mkAlpha (mkPi (.var x) A b) (mkPi (.var y) A b')) rfl
            have hhypsEq := substituteList_of_eval hinst.hypotheses (rs := [mkSubst (.var x) (.var y) b b']) rfl
            have hsr := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_self)).subst x (.var y) b b' rfl
            rw [hconcl] at htyConcl ⊢
            exact ElimInv.ofAlpha htyConcl (canonEq_mkPi_of_substRel hwf hb hnyb hsr)
  · cases hsig.symm.trans leanAlpha_substAlpha_axioms_bundle.2.2.2.2.2.2.2.2.2.2.2.2
    rcases args with _ | ⟨E, _ | ⟨n, _ | ⟨G, _ | ⟨a, _ | ⟨b, _ | ⟨a', _ | ⟨b', _ | ⟨A, _ | ⟨A', _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    have ha := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 3) rfl rfl)
    have hb := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 4) rfl rfl)
    have ha' := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 5) rfl rfl)
    have hb' := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 6) rfl rfl)
    have hA := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 7) rfl rfl)
    have hA' := fitsBinder_regular_hasType (admissible_fits_at hinst.admissible (p := 8) rfl rfl)
    have hconcl := substitutes_of_eval hinst.conclusion (r := mkEq E n G a' b' A') rfl
    have hhypsEq := substituteList_of_eval hinst.hypotheses (rs := [mkEq E n G a b A, mkAlpha a a', mkAlpha b b', mkAlpha A A']) rfl
    obtain ⟨M, hM, hrun⟩ := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_self)).eq E n G a b A rfl
    have hca := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_of_mem _ List.mem_cons_self)).alpha a a' rfl
    have hcb := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).alpha b b' rfl
    have hcA := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).alpha A A' rfl
    rw [hconcl] at htyConcl ⊢
    refine ElimInv.ofEq htyConcl ⟨M, hM, fun base hbase => ?_⟩
    rw [← hca base (varsBelow_mono (by omega) ha.varsBelow) (varsBelow_mono (by omega) ha'.varsBelow),
        ← hcb base (varsBelow_mono (by omega) hb.varsBelow) (varsBelow_mono (by omega) hb'.varsBelow),
        ← hcA base (varsBelow_mono (by omega) hA.varsBelow) (varsBelow_mono (by omega) hA'.varsBelow)]
    exact hrun base hbase

/-- **Main `DerivesAlpha` Elimination on `leanAlphaTheory`**: every `DerivesAlpha` derivation
under `WorldHypReady` hypotheses maintains `ElimInv`. -/
theorem leanAlpha_derivesAlpha_elim {ctx₀ : Context} {hyps : List Preterm}
    (hwf₀ : Context.WellFormed leanAlphaTheory.sortSignature ctx₀)
    (hg₀ : GroundRegular ctx₀)
    (hhyps : ∀ h ∈ hyps, WorldHypReady ctx₀ h) :
    ∀ {m : Nat} {c : Preterm},
      DerivesAlpha leanAlphaTheory (extCtx ctx₀ m) hyps c →
      ElimInv ctx₀ (extCtx ctx₀ m) hyps c := by
  intro m c hd
  refine @DerivesAlpha.rec leanAlphaTheory
    (motive_1 := fun ctx hs c _ => hyps = hs → ∀ m, ctx = extCtx ctx₀ m → ElimInv ctx₀ (extCtx ctx₀ m) hyps c)
    (motive_2 := fun ctx hs es _ => hyps = hs → ∀ m, ctx = extCtx ctx₀ m → ∀ e ∈ es, ElimInv ctx₀ (extCtx ctx₀ m) hyps e)
    ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ hd rfl m rfl
  · -- `hypothesis`
    intro ctx hs e hmem hEq m hctx; rcases hEq with rfl; subst hctx
    have hg := extCtx_groundRegular hg₀ m
    have hhr := hhyps e hmem
    cases hhr with
    | has hE hc hk hA =>
        have hty := (derives_hasType_claim_of_worldHyp (WorldHypReady.has hE hc hk hA)).weakenContext (List.replicate m (.bound exprSortIdx))
        exact ElimInv.ofHas hty ⟨_, hA, alphaEq_refl_of_hasType hg (hA.hasType.weakenContext _), hmem⟩
    | equation hE hk ha hb hT =>
        have hty := (derives_hasType_claim_of_worldHyp (WorldHypReady.equation hE hk ha hb hT)).weakenContext (List.replicate m (.bound exprSortIdx))
        exact ElimInv.ofEquation hty ⟨_, _, _, ha, hb, hT,
          alphaEq_refl_of_hasType hg (ha.hasType.weakenContext _),
          alphaEq_refl_of_hasType hg (hb.hasType.weakenContext _),
          alphaEq_refl_of_hasType hg (hT.hasType.weakenContext _), hmem⟩
  · -- `theoremApp`
    intro ctx hs index decl args inst hsig hinst _ ih hEq m hctx
    rcases hEq with rfl; subst hctx
    set cur := extCtx ctx₀ m with hcur
    have hwf : Context.WellFormed leanAlphaTheory.sortSignature cur := extCtx_wellFormed hwf₀ m
    have hg : GroundRegular cur := extCtx_groundRegular hg₀ m
    have htyConcl : LHasType cur inst.conclusion claimSortIdx := theoremDecl_inst_hasType_claim hsig hinst
    have hprems : ∀ e ∈ inst.hypotheses, ElimInv ctx₀ cur hyps e := ih rfl m rfl
    by_cases h48 : index < 48
    · have hmemT : (index, decl) ∈ leanAlphaTheory.theorems := list_lookup_mem hsig
      have hallArgs := leanAlpha_level_axioms_atomic (index, decl) hmemT h48
      obtain ⟨hheadC, hheadHs⟩ := leanAlpha_level_axioms_heads (index, decl) hmemT h48
      have hheadInstC : isAtomicClaimHead inst.conclusion = true :=
        isAtomicClaimHead_subst hinst.conclusion hheadC
      have hpremDer : ∀ e ∈ inst.hypotheses, ∃ k, LDerives (extCtx cur k) hyps e := by
        intro e he
        have hheadE : isAtomicClaimHead e = true := by
          have hfa := hinst.hypotheses
          generalize decl.hypotheses = hs0 at hfa hheadHs
          generalize inst.hypotheses = hs1 at hfa he
          clear hprems ih hsig hinst
          induction hfa with
          | nil => cases he
          | cons hsub _ ihr =>
              simp only [List.all_cons, Bool.and_eq_true] at hheadHs
              rcases List.mem_cons.mp he with rfl | he'
              · exact isAtomicClaimHead_subst hsub hheadHs.1
              · exact ihr hheadHs.2 he'
        exact (hprems e he).atomic hheadE
      obtain ⟨K, dList⟩ := derivesList_combine hpremDer
      have hadmK := admissible_weakenContext_atomic hallArgs hinst.admissible K
      exact ElimInv.ofAtomic htyConcl hheadInstC
        ⟨K, .theoremApp hsig ⟨hadmK, hinst.hypotheses, hinst.conclusion⟩ dList⟩
    · have h82 : index < 82 := leanAlpha_theorems_lt_82 (index, decl) (list_lookup_mem hsig)
      by_cases h54 : index < 54
      · exact elim_instAxioms (by omega) h54 hsig hinst htyConcl hprems
      · by_cases h59 : index < 59
        · exact elim_substAxioms hwf hg (by omega) h59 hsig hinst htyConcl hprems
        · by_cases h74 : index < 74
          · exact elim_eqAxioms hwf hg hcur (by omega) h74 hsig hinst htyConcl hprems
          · exact elim_alphaAxioms hwf hg (by omega) h82 hsig hinst htyConcl hprems
  · -- `alphaConv`
    intro ctx hs e₁ e₂ hα _ ih hEq m hctx; rcases hEq with rfl; subst hctx
    exact (ih rfl m rfl).alphaConv (extCtx_wellFormed hwf₀ m) hα
  · -- `dummy`
    intro ctx hs s e hall hvb _ ih hEq m hctx; rcases hEq with rfl; subst hctx
    have hsEq : s = exprSortIdx := (leanAlpha_dummyAllowed_iff s).mp hall
    subst hsEq
    have hsucc : extCtx ctx₀ m ++ [Binder.bound exprSortIdx] = extCtx ctx₀ (m + 1) := by
      simp [extCtx, List.replicate_succ', List.append_assoc]
    exact (ih rfl (m + 1) hsucc).peelDummy hg₀ hvb
  · -- `DerivesAlphaList.nil`
    intro _ _ _ _ _ _ he; cases he
  · -- `DerivesAlphaList.cons`
    intro _ _ e es _ _ ih1 ih2 hEq m hctx x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ih1 hEq m hctx
    · exact ih2 hEq m hctx x hx'

/-! ## Section 4: Theorem (iii) — Concrete Literal IFF on `core.mm0 + alpha.mm0` -/

/-- **Purely syntactic MM0 collapse on `core.mm0 + alpha.mm0`**: for any closed `eq E n empty l r A`
claim under a ground-regular well-formed context and `WorldHypReady` hypotheses (including `[]`
and `013_thmProof`'s `has` world hypotheses), `DerivesAlpha` collapses to literal `Kernel.Derives`
with allowed `expr` dummies. -/
theorem leanAlpha_derivesAlpha_eq_iff_literal
    {ctx : Context} {hyps : List Preterm} {E n l r A : Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    (hg : GroundRegular ctx)
    (hhyps : ∀ h ∈ hyps, WorldHypReady ctx h)
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hl : LHasType ctx l exprSortIdx) (hr : LHasType ctx r exprSortIdx)
    (hA : LHasType ctx A exprSortIdx) :
    DerivesAlpha leanAlphaTheory ctx hyps (mkEq E n mkEmpty l r A) ↔
      ∃ dummies : List Nat,
        (∀ d ∈ dummies, DummyAllowedVal leanAlphaTheory d) ∧
        LDerives (ctx ++ dummies.map Binder.bound) hyps (mkEq E n mkEmpty l r A) := by
  constructor
  · intro hda
    have hda0 : DerivesAlpha leanAlphaTheory (extCtx ctx 0) hyps (mkEq E n mkEmpty l r A) := by
      simpa [extCtx_zero] using hda
    have helim := leanAlpha_derivesAlpha_elim hwf hg hhyps hda0
    obtain ⟨M, hM, hrun⟩ := helim.eq E n mkEmpty l r A rfl
    obtain ⟨k0, d0⟩ := hrun M (Nat.le_refl M)
    rw [extCtx_zero] at hM d0
    have hEmptyC : canonAt M [] mkEmpty = mkEmpty := rfl
    rw [hEmptyC] at d0
    let k1 := max k0 (M - ctx.length + max (binderDepthOf l) (max (binderDepthOf r) (binderDepthOf A)))
    have hlc := canonAt_hasType_expr (d := M) (k := k1) (env := []) hwf hM (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hl
    have hrc := canonAt_hasType_expr (d := M) (k := k1) (env := []) hwf hM (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hr
    have hAc := canonAt_hasType_expr (d := M) (k := k1) (env := []) hwf hM (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hA
    obtain ⟨k2, d2⟩ := eq_align (extCtx_wellFormed hwf k1) (extCtx_groundRegular hg k1)
      (hE.weakenContext _) (hn.weakenContext _) hasType_mkEmpty
      hlc hrc hAc (hl.weakenContext _) (hr.weakenContext _) (hA.weakenContext _)
      (canonEq_canonAt_self_expr hwf (varsBelow_mono hM hl.varsBelow) hl)
      (canonEq_canonAt_self_expr hwf (varsBelow_mono hM hr.varsBelow) hr)
      (canonEq_canonAt_self_expr hwf (varsBelow_mono hM hA.varsBelow) hA)
      (extCtx_derives_mono (Nat.le_max_left _ _) d0)
    rw [extCtx_add] at d2
    refine ⟨List.replicate (k1 + k2) exprSortIdx, ?_, ?_⟩
    · intro d hd
      rw [List.mem_replicate.mp hd |>.2]
      exact (leanAlpha_dummyAllowed_iff exprSortIdx).mpr rfl
    · simpa [extCtx, List.map_replicate] using d2
  · rintro ⟨dummies, hall, hd⟩
    have hconclBelow : Preterm.VarsBelow ctx.length (mkEq E n mkEmpty l r A) :=
      (hasType_applyArgs_of_fits td_eq
        (.cons (.regular hE) (.cons (.regular hn) (.cons (.regular hasType_mkEmpty)
          (.cons (.regular hl) (.cons (.regular hr) (.cons (.regular hA) .nil))))))).varsBelow
    exact DerivesAlpha.of_derives_with_dummies leanAlphaTheory_tableWF hall hconclBelow hd

/-- **Theorem (iii) — Concrete Literal Equivalence on `core.mm0 + alpha.mm0`**:
for any closed `eq E n empty l r A` statement under a well-formed ground-regular context and
`WorldHypReady` hypotheses, native-binder GSLT derivability in `mm0Presentation leanAlphaTheory`
is equivalent to literal MM0 `Kernel.Derives` with allowed `expr` dummies. -/
theorem leanAlpha_eq_literal_iff
    {ctx : Context} (hctxWf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    (hground : GroundRegular ctx)
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {B : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory B}
    (hcr : CtxReading leanAlphaTheory ctx Γ env B regMap)
    (hbij : RegBijective leanAlphaTheory B regMap)
    {hyps : List Preterm} {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B)}
    (hhypsReady : ∀ h ∈ hyps, WorldHypReady ctx h)
    (hhypsFA : List.Forall₂
      (fun (h : Preterm) (j : Judgment (mm0JudgeArity leanAlphaTheory) B) =>
        ∃ t, j = ⟨j.head, Γ, .cons t .nil⟩ ∧ ReadsTerm regMap env h j.head.val t)
      hyps hypsJ)
    {E n l r A : Preterm}
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hl : LHasType ctx l exprSortIdx) (hr : LHasType ctx r exprSortIdx)
    (hA : LHasType ctx A exprSortIdx)
    {hd : MM0Head leanAlphaTheory}
    {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ hd.val}
    (hhdVal : hd.val.val = claimSortIdx)
    (hreadConcl : ReadsTerm regMap env (mkEq E n mkEmpty l r A) hd.val t) :
    (withHypotheses (mm0Presentation leanAlphaTheory) B hypsJ).Holds
      (B := emptyFrame (signature (mm0Sig leanAlphaTheory) B.arity))
      (freezeJudgment ⟨hd, Γ, .cons t .nil⟩) ↔
    ∃ dummies : List Nat,
      (∀ d ∈ dummies, DummyAllowedVal leanAlphaTheory d) ∧
      LDerives (ctx ++ dummies.map Binder.bound) hyps (mkEq E n mkEmpty l r A) := by
  have hhypsTyped : ∀ h ∈ hyps, ∃ s, Preterm.HasType leanAlphaTheory.termSignature ctx h [] s :=
    fun h hm => ⟨claimSortIdx, derives_hasType_claim_of_worldHyp (hhypsReady h hm)⟩
  have hhypsBelow : ∀ h ∈ hyps, Preterm.VarsBelow ctx.length h :=
    fun h hm => (derives_hasType_claim_of_worldHyp (hhypsReady h hm)).varsBelow
  have hconclTyped : Preterm.HasType leanAlphaTheory.termSignature ctx (mkEq E n mkEmpty l r A) [] hd.val.val := by
    rw [hhdVal]
    exact hasType_applyArgs_of_fits td_eq
      (.cons (.regular hE) (.cons (.regular hn) (.cons (.regular hasType_mkEmpty)
        (.cons (.regular hl) (.cons (.regular hr) (.cons (.regular hA) .nil))))))
  exact (derivesAlpha_iff_holds leanAlphaTheory_tableWF leanAlphaTheory_binderSortsNonFree
    hctxWf hground hcr hbij hhypsBelow hhypsTyped hhypsFA hconclTyped hreadConcl).symm.trans
    (leanAlpha_derivesAlpha_eq_iff_literal hctxWf hground hhypsReady hE hn hl hr hA)

/-- Hypothesis-free specialization of Theorem (iii) (e.g., `013_thmProof`'s `pImpliesP`). -/
theorem leanAlpha_eq_nil_literal_iff
    {ctx : Context} (hctxWf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    (hground : GroundRegular ctx)
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {B : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory B}
    (hcr : CtxReading leanAlphaTheory ctx Γ env B regMap)
    (hbij : RegBijective leanAlphaTheory B regMap)
    {E n l r A : Preterm}
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hl : LHasType ctx l exprSortIdx) (hr : LHasType ctx r exprSortIdx)
    (hA : LHasType ctx A exprSortIdx)
    {hd : MM0Head leanAlphaTheory}
    {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ hd.val}
    (hhdVal : hd.val.val = claimSortIdx)
    (hreadConcl : ReadsTerm regMap env (mkEq E n mkEmpty l r A) hd.val t) :
    (mm0Presentation leanAlphaTheory).Holds (B := B) ⟨hd, Γ, .cons t .nil⟩ ↔
    ∃ dummies : List Nat,
      (∀ d ∈ dummies, DummyAllowedVal leanAlphaTheory d) ∧
      LDerives (ctx ++ dummies.map Binder.bound) [] (mkEq E n mkEmpty l r A) :=
  (withHypotheses_nil_iff (mm0Presentation leanAlphaTheory) B ⟨hd, Γ, .cons t .nil⟩).symm.trans
    (leanAlpha_eq_literal_iff hctxWf hground hcr hbij (fun _ h => by cases h) .nil
      hE hn hl hr hA hhdVal hreadConcl)

/-- Concrete `WorldHypReady` witness for `013_thmProof`'s `has E pImpliesP 0 (∀ p : Prop, p → p)`
world hypothesis (`pi x1 (univ base) (pi x2 x1 x1)` with distinct bound `expr` vars `x1 ≠ x2`). -/
theorem worldHypReady_013_pImpliesP
    {ctx : Context} {E c k : Preterm} {x1 x2 : Nat}
    (hE : LHasType ctx E worldSortIdx) (hc : LHasType ctx c nameSortIdx)
    (hk : LHasType ctx k numSortIdx)
    (hx1 : ctx[x1]? = some (.bound exprSortIdx))
    (hx2 : ctx[x2]? = some (.bound exprSortIdx))
    (hne : x1 ≠ x2) :
    WorldHypReady ctx (mkHas E c k
      (mkPi (.var x1) (mkUniv (.term baseTermIdx)) (mkPi (.var x2) (.var x1) (.var x1)))) := by
  have hbase : LHasType ctx (.term baseTermIdx) levelSortIdx :=
    .term (rfl : leanAlphaTheory.termSignature baseTermIdx = some ⟨[], levelSortIdx, ∅⟩)
  refine .has hE hc hk (.pi hx1 ?_ (.univ hbase) (.pi hx2 ?_ (.var hx1) (.var hx1)))
  · intro hoc; cases hoc with
    | function hf => cases hf
    | argument ha => cases ha
  · intro hoc; cases hoc; exact hne rfl

end
end Mettapedia.Languages.MM0.LeanLogic.GSLTEquivalence

