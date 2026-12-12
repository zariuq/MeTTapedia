module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelRuleCheck
public import Mettapedia.Logic.TierZero.Adequacy.Dedukti
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiScopedObligations

/-!
# End-to-End Declarative Soundness for `DeduktiKernel.tcalc`

Connects the canonical `DeduktiKernel.tcalc` specification (`266` authored rules:
`247` `infer`, `16` `admit`, `3` static `rewrite` laws)
to the declarative lambda-Pi calculus modulo rewriting (`Mettapedia.GSLT.Dedukti`) and its
Tier-0 proof-checker adequacy theory (`Mettapedia.Logic.TierZero.Adequacy.Dedukti` and
`Mettapedia.Logic.TierZero.Adequacy.DeduktiScopedObligations`) through one translation.

## Guarantee Structure (Zero Unconditional Confluence / Subject-Reduction Hypotheses)

Neither confluence nor preservation of typing by rewriting appears as an unconditional hypothesis
of any end theorem. Instead, four tiered theorems state the exact properties of the exact rules
used:

1. `deduktiKernel_unconditional_obligations` — **zero** confluence, subject-reduction,
   cancellability, or left-linearity assumptions. Extracts `StoreOk`, `EnvKindsCanonical`,
   `TheoryNoKind`, the exact per-rule obligation ledger (`cancelledStaticHeads`,
   `cancelledInjHeads`, `usedPiInj`, `hasFunEqHyp`, `hasCrossSortAssign`, `emptySub`,
   `shadowsDef`, `isAlgebraic`, `rhsVarsBound`, `isLeftLinear`, `hasULam`), per-rule staged
   preservation witnesses, and `ErasedConv` for every `#ASSERT t == u`.
2. `deduktiKernel_rule_free_soundness` — for rule-free documents (`allRules = []`, arbitrary
   transparent `def`s and opaque `thm`s, no `ULam`): **zero** confluence, subject-reduction,
   cancellability, `BetaNormalizing`, or `SortDisjoint` assumptions. Discharges all prefixes via
   `Theory.orthogonal_of_no_rule` and `confluent_of_no_rule`, proving `HasType`, `Conv`,
   `¬ Conv` (for `dk/assert-neq`), and lifting to Tier-0 `Mettapedia.Logic.TierZero.Scoped.Derives` and verified
   `checkGraph = true` DAG certificates.
3. `deduktiKernel_orthogonal_soundness` — for definition-free documents whose final rule list
   passes the executable checker `orthogonalCheck env.toRules = true` (no `ULam`): **zero**
   confluence, subject-reduction, prefix-inclusion, or profile-order hypotheses (every prefix is
   proved orthogonal, confluent, and left-linear via `orthogonal_of_check` +
   `confluent_of_orthogonal`, and `InitBeforeRules` follows directly from reachability via
   `deduktiKernel_init_once_first`).
   Static-head cancellations are discharged automatically (`static_not_defines`). Obligations are
   scoped strictly to what `cr/one` actually used: `CancellableN` only on `rr.cancelledInjHeads`,
   `SortDisjoint` only when `rr.hasCrossSortAssign = true`, and `BetaNormalizing` only when
   `rr.hasFunEqHyp = true`. Covers `HasType`, `Conv`, `¬ Conv` (at each `#ASSERTNOT` snapshot),
   and Tier-0 `Mettapedia.Logic.TierZero.Scoped.Derives` / `checkGraph = true` DAG certificates.
4. `deduktiKernel_general_soundness` — for general documents (including `def`s, overlapping
   rules, `k-inj`, `coc`, `ULam`, and non-left-linear rules): states per-prefix confluence,
   per-symbol `CancellableN` strictly on `rr.cancelledInjHeads`, `SortDisjoint` strictly when
   `rr.hasCrossSortAssign = true`, `BetaNormalizing` strictly when `rr.hasFunEqHyp = true`, and
   explicit per-rule preservation strictly for rules that are non-left-linear, contain `ULam`,
   or were checked over a non-left-linear prefix.
5. `deduktiKernel_group_sealed` — proves unconditional transactional sealing of `checked-group`:
   mid-group, **no** other command (not even `dk/init`) can fire — only `dk/step-rule` (draining
   the next pre-checked rule) and `dk/end-rules` (once `nil`).
6. `deduktiKernel_init_once_first` — proves `dk/init` fires at most once, as the very first
   command of any reachable document trace (`InitBeforeRules` follows from reachability).

## Explicit Boundaries

* The `3` static `rewrite` laws in `DeduktiKernel.tcalc` are verified as part of the whole-file
  `#guard` and `deduktiKernel_rule_counts` in `DeduktiKernelRules.lean`; all `247` `infer` rules
  are proved inside unmodified `RuleFileReader.PaperTheory`.
* Ground command arguments for symbol module/name tokens satisfy `closedAtom = true`, and rule
  LHS patterns satisfy `patClosedAtoms = true` (matching the token encoding produced by any
  ground document loader).
* The `16` `admit` rules are modeled by `DeduktiStep`, verified by `dkAdmitRule_names_eq` to
  match `dkRulesPart4` 1-to-1 including linear `take` on `sym-rules` and `checked-group` and
  key-overwrite (`store-map`) on `last-out`.
* `dk/assert-neq` soundness (`¬ Conv`) holds at the exact step snapshot `envᵢ.toTheory` where
  the assertion executes (later rewrite rules may equate previously distinct terms).
* Non-left-linear rules with domain-ignoring `conv-b` (`cw/lam-ll`) and overlapping rules with
  weak-head matching (`mp/app-ok`) are genuinely unsound in Church-style `Dedukti` without the
  stated obligations, as proved by the machine-checked negative controls in Section 5.

All proofs are sorry-free and axiom-free (standard Lean axioms only).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelSoundness

open TCalcSpec TCalcSpec.HigherOrder TCalcSpec.Theory
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelRules
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelHelpers
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelStruct
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelConversion
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelTyping
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelRuleCheck
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LF
open Mettapedia.GSLT.LanguageDef.LFTyping
  (Sig Decl sigT lookupType lookupBody lift subst subst0 Ctx ctxLookup)
open Mettapedia.GSLT.LanguageDef.LFProfile (Profile ProductRule Subsumed)
open Mettapedia.GSLT.Dedukti
open Mettapedia.GSLT.LanguageDef.LFContextualBetaEta (Context)
open Mettapedia.Logic.Relation (Confluent)
open Mettapedia.Logic.TierZero.Scoped (checkGraph)

/-! ## Section 1: Exact `16`-rule `admit` operational semantics (`dkRulesPart4`) -/

/-- All `16` `admit` rule names in `dkRulesPart4`, verified by kernel reduction. -/
theorem dkAdmitRule_names_eq :
    dkRulesPart4.map (·.name) =
      ["dk/init", "dk/reg-mod", "dk/require",
       "dk/decl", "dk/def", "dk/thm", "dk/def-infer", "dk/thm-infer",
       "dk/rule", "dk/begin-rules", "dk/step-rule", "dk/end-rules",
       "dk/assert-ty", "dk/assert-eq", "dk/assert-neq", "dk/infer"] := by
  decide +kernel

/-- Bridge between our `n`-ary `CancellableN` at arity `1` and Tier-0 `DeduktiScopedObligations.Cancellable`. -/
theorem cancellableN_one_iff_tierZero {θ : Theory} {f : String} :
    CancellableN θ f 1 ↔ Mettapedia.Logic.TierZero.Adequacy.DeduktiScopedObligations.Cancellable θ f := by
  constructor
  · intro h x y hcv
    have hfa := h [x] [y] rfl rfl
      (by simpa [mkAppSpine, Mettapedia.Logic.TierZero.Adequacy.DeduktiScopedObligations.family] using hcv)
    cases hfa with | cons hxy _ => exact hxy
  · intro h xs ys hxs hys hcv
    cases xs with
    | nil => cases hxs
    | cons x xr =>
        cases xr with
        | cons _ _ => cases hxs
        | nil =>
            cases ys with
            | nil => cases hys
            | cons y yr =>
                cases yr with
                | cons _ _ => cases hys
                | nil =>
                    exact .cons (h x y (by
                      simpa [mkAppSpine, Mettapedia.Logic.TierZero.Adequacy.DeduktiScopedObligations.family] using hcv)) .nil

/-- Store predicate transformer: insert one fact. -/
def insertFact (s : TTerm → Prop) (a : TTerm) : TTerm → Prop :=
  fun x => x = a ∨ s x

/-- Store predicate transformer: insert a list of facts. -/
def insertFacts (s : TTerm → Prop) : List TTerm → (TTerm → Prop)
  | [] => s
  | a :: rest => insertFact (insertFacts s rest) a

/-- Store predicate transformer: linear `take` (remove one exact fact). -/
def removeFact (s : TTerm → Prop) (a : TTerm) : TTerm → Prop :=
  fun x => s x ∧ x ≠ a

/-- Store predicate transformer: `store-map last-out 1 1` (overwrite `res` entry). -/
def setLastOut (s : TTerm → Prop) (v : TTerm) : TTerm → Prop :=
  fun x => x = .app "last-out" [.app "res" [], v] ∨
    (s x ∧ ∀ v', x ≠ .app "last-out" [.app "res" [], v'])

/-- The `16` document commands corresponding 1-to-1 to `dkRulesPart4`. -/
inductive DeduktiCmd where
  | init (prof : TTerm)
  | regMod (m : TTerm)
  | require (m : TTerm)
  | decl (m c T kind vis : TTerm)
  | defn (m c T t vis : TTerm)
  | thm (m c T t vis : TTerm)
  | defInfer (m c t T vis : TTerm)
  | thmInfer (m c t T vis : TTerm)
  | rule (m pc h ps rhs : TTerm)
  | beginRules (m grp : TTerm)
  | stepRule (pc h ps rhs rest : TTerm)
  | endRules
  | assertTy (m T t : TTerm)
  | assertEq (m t T1 u T2 : TTerm)
  | assertNeq (m t T1 u T2 : TTerm)
  | infer (m t T : TTerm)
  deriving Repr

/-- Shorthand for the single-module assumption context `[("M", cur-mod unit m)]`. -/
abbrev modCtx (m : TTerm) : List (String × TTerm) :=
  [("M", .app "cur-mod" [.app "unit" [], m])]

/-- Ground closed-atom pattern condition for a single raw `rdef` term. -/
def RawRulePatClosed (raw : TTerm) : Prop :=
  ∀ pc m' c' ps rhs,
    raw = .app "rdef" [pc, .app "sp" [.app "Const" [m', c'], ps], rhs] →
    ∀ lps, toTList? ps = some lps → ∀ p ∈ lps, patClosedAtoms p = true

/-- Exact single-step transition relation for all `16` `admit` rules in `DeduktiKernel.tcalc`. -/
inductive DeduktiStep : (TTerm → Prop) → DeduktiCmd → (TTerm → Prop) → Prop where
  | init {s prof} :
      (∀ p0, ¬ s (.app "profile" [.app "cur" [], p0])) →
      (∀ cg, ¬ s (.app "checked-group" [.app "ok" [], cg])) →
      DeduktiStep s (.init prof) (insertFact s (.app "profile" [.app "cur" [], prof]))
  | regMod {s m} :
      (∃ pcur, s (.app "profile" [.app "cur" [], pcur])) →
      (∀ cg, ¬ s (.app "checked-group" [.app "ok" [], cg])) →
      (∀ old, ¬ s (.app "loaded-mod" [m, old])) →
      DeduktiStep s (.regMod m) (insertFact s (.app "loaded-mod" [m, .app "ok" []]))
  | require {s m} :
      (∃ pcur, s (.app "profile" [.app "cur" [], pcur])) →
      (∀ cg, ¬ s (.app "checked-group" [.app "ok" [], cg])) →
      s (.app "loaded-mod" [m, .app "ok" []]) →
      DeduktiStep s (.require m) (setLastOut s (.app "ok" []))
  | decl {s m c T s0 kind vis} :
      (∃ pcur, s (.app "profile" [.app "cur" [], pcur])) →
      closedAtom m = true → closedAtom c = true →
      (∀ cg, ¬ s (.app "checked-group" [.app "ok" [], cg])) →
      (∀ old, ¬ s (.app "sym-ty" [.app "Const" [m, c], old])) →
      SDerivable (DeduktiTheory s) (modCtx m) (.app "infer-sort" [T, s0]) →
      DeduktiStep s (.decl m c T kind vis)
        (insertFacts s [
          .app "sym-ty" [.app "Const" [m, c], T],
          .app "sym-kind" [.app "Const" [m, c], kind],
          .app "sym-vis" [.app "Const" [m, c], vis],
          .app "sym-def" [.app "Const" [m, c], .app "none" []],
          .app "sym-rules" [.app "Const" [m, c], .app "nil" []]])
  | defn {s m c T s0 t vis} :
      (∃ pcur, s (.app "profile" [.app "cur" [], pcur])) →
      closedAtom m = true → closedAtom c = true →
      (∀ cg, ¬ s (.app "checked-group" [.app "ok" [], cg])) →
      (∀ old, ¬ s (.app "sym-ty" [.app "Const" [m, c], old])) →
      SDerivable (DeduktiTheory s) (modCtx m) (.app "infer-sort" [T, s0]) →
      SDerivable (DeduktiTheory s) (modCtx m) (.app "check-ty" [t, T]) →
      DeduktiStep s (.defn m c T t vis)
        (insertFacts s [
          .app "sym-ty" [.app "Const" [m, c], T],
          .app "sym-kind" [.app "Const" [m, c], .app "k-def" []],
          .app "sym-vis" [.app "Const" [m, c], vis],
          .app "sym-def" [.app "Const" [m, c], .app "some" [t]],
          .app "sym-rules" [.app "Const" [m, c], .app "nil" []]])
  | thm {s m c T s0 t vis} :
      (∃ pcur, s (.app "profile" [.app "cur" [], pcur])) →
      closedAtom m = true → closedAtom c = true →
      (∀ cg, ¬ s (.app "checked-group" [.app "ok" [], cg])) →
      (∀ old, ¬ s (.app "sym-ty" [.app "Const" [m, c], old])) →
      SDerivable (DeduktiTheory s) (modCtx m) (.app "infer-sort" [T, s0]) →
      SDerivable (DeduktiTheory s) (modCtx m) (.app "check-ty" [t, T]) →
      DeduktiStep s (.thm m c T t vis)
        (insertFacts s [
          .app "sym-ty" [.app "Const" [m, c], T],
          .app "sym-kind" [.app "Const" [m, c], .app "k-thm" []],
          .app "sym-vis" [.app "Const" [m, c], vis],
          .app "sym-def" [.app "Const" [m, c], .app "none" []],
          .app "sym-rules" [.app "Const" [m, c], .app "nil" []]])
  | defInfer {s m c t T vis} :
      (∃ pcur, s (.app "profile" [.app "cur" [], pcur])) →
      closedAtom m = true → closedAtom c = true →
      (∀ cg, ¬ s (.app "checked-group" [.app "ok" [], cg])) →
      (∀ old, ¬ s (.app "sym-ty" [.app "Const" [m, c], old])) →
      SDerivable (DeduktiTheory s) (modCtx m) (.app "infer-ty" [t, T]) →
      T ≠ .app "Srt" [.app "kind" []] →
      DeduktiStep s (.defInfer m c t T vis)
        (setLastOut (insertFacts s [
          .app "sym-ty" [.app "Const" [m, c], T],
          .app "sym-kind" [.app "Const" [m, c], .app "k-def" []],
          .app "sym-vis" [.app "Const" [m, c], vis],
          .app "sym-def" [.app "Const" [m, c], .app "some" [t]],
          .app "sym-rules" [.app "Const" [m, c], .app "nil" []]]) T)
  | thmInfer {s m c t T vis} :
      (∃ pcur, s (.app "profile" [.app "cur" [], pcur])) →
      closedAtom m = true → closedAtom c = true →
      (∀ cg, ¬ s (.app "checked-group" [.app "ok" [], cg])) →
      (∀ old, ¬ s (.app "sym-ty" [.app "Const" [m, c], old])) →
      SDerivable (DeduktiTheory s) (modCtx m) (.app "infer-ty" [t, T]) →
      T ≠ .app "Srt" [.app "kind" []] →
      DeduktiStep s (.thmInfer m c t T vis)
        (setLastOut (insertFacts s [
          .app "sym-ty" [.app "Const" [m, c], T],
          .app "sym-kind" [.app "Const" [m, c], .app "k-thm" []],
          .app "sym-vis" [.app "Const" [m, c], vis],
          .app "sym-def" [.app "Const" [m, c], .app "none" []],
          .app "sym-rules" [.app "Const" [m, c], .app "nil" []]]) T)
  | rule {s m pc h ps rhs old new} :
      (∃ pcur, s (.app "profile" [.app "cur" [], pcur])) →
      RawRulePatClosed (.app "rdef" [pc, .app "sp" [h, ps], rhs]) →
      (∀ cg, ¬ s (.app "checked-group" [.app "ok" [], cg])) →
      SDerivable (DeduktiTheory s) (modCtx m)
        (.app "check-rule" [.app "rdef" [pc, .app "sp" [h, ps], rhs]]) →
      s (.app "sym-rules" [h, old]) →
      SDerivable (DeduktiTheory s) []
        (.app "append-list" [old, .app "cons" [.app "rdef" [pc, .app "sp" [h, ps], rhs], .app "nil" []], new]) →
      DeduktiStep s (.rule m pc h ps rhs)
        (insertFact (removeFact s (.app "sym-rules" [h, old])) (.app "sym-rules" [h, new]))
  | beginRules {s m grp} :
      (∃ pcur, s (.app "profile" [.app "cur" [], pcur])) →
      (∀ lgrp, toTList? grp = some lgrp → ∀ raw ∈ lgrp, RawRulePatClosed raw) →
      (∀ cg, ¬ s (.app "checked-group" [.app "ok" [], cg])) →
      SDerivable (DeduktiTheory s) (modCtx m) (.app "check-rule-group" [grp]) →
      DeduktiStep s (.beginRules m grp)
        (insertFact s (.app "checked-group" [.app "ok" [], grp]))
  | stepRule {s pc h ps rhs rest old new} :
      (∃ pcur, s (.app "profile" [.app "cur" [], pcur])) →
      s (.app "checked-group" [.app "ok" [],
        .app "cons" [.app "rdef" [pc, .app "sp" [h, ps], rhs], rest]]) →
      s (.app "sym-rules" [h, old]) →
      SDerivable (DeduktiTheory s) []
        (.app "append-list" [old, .app "cons" [.app "rdef" [pc, .app "sp" [h, ps], rhs], .app "nil" []], new]) →
      DeduktiStep s (.stepRule pc h ps rhs rest)
        (insertFact
          (insertFact
            (removeFact
              (removeFact s (.app "checked-group" [.app "ok" [],
                .app "cons" [.app "rdef" [pc, .app "sp" [h, ps], rhs], rest]]))
              (.app "sym-rules" [h, old]))
            (.app "sym-rules" [h, new]))
          (.app "checked-group" [.app "ok" [], rest]))
  | endRules {s} :
      (∃ pcur, s (.app "profile" [.app "cur" [], pcur])) →
      s (.app "checked-group" [.app "ok" [], .app "nil" []]) →
      DeduktiStep s .endRules
        (setLastOut (removeFact s (.app "checked-group" [.app "ok" [], .app "nil" []])) (.app "ok" []))
  | assertTy {s m T s0 t} :
      (∃ pcur, s (.app "profile" [.app "cur" [], pcur])) →
      (∀ cg, ¬ s (.app "checked-group" [.app "ok" [], cg])) →
      SDerivable (DeduktiTheory s) (modCtx m) (.app "infer-sort" [T, s0]) →
      SDerivable (DeduktiTheory s) (modCtx m) (.app "check-ty" [t, T]) →
      DeduktiStep s (.assertTy m T t) (setLastOut s (.app "ok" []))
  | assertEq {s m t T1 u T2} :
      (∃ pcur, s (.app "profile" [.app "cur" [], pcur])) →
      (∀ cg, ¬ s (.app "checked-group" [.app "ok" [], cg])) →
      SDerivable (DeduktiTheory s) (modCtx m) (.app "infer-ty" [t, T1]) →
      SDerivable (DeduktiTheory s) (modCtx m) (.app "infer-ty" [u, T2]) →
      SDerivable (DeduktiTheory s) [] (.app "typed-conv-b" [T1, T2, t, u, .app "tt" []]) →
      DeduktiStep s (.assertEq m t T1 u T2) (setLastOut s (.app "ok" []))
  | assertNeq {s m t T1 u T2} :
      (∃ pcur, s (.app "profile" [.app "cur" [], pcur])) →
      (∀ cg, ¬ s (.app "checked-group" [.app "ok" [], cg])) →
      SDerivable (DeduktiTheory s) (modCtx m) (.app "infer-ty" [t, T1]) →
      SDerivable (DeduktiTheory s) (modCtx m) (.app "infer-ty" [u, T2]) →
      SDerivable (DeduktiTheory s) [] (.app "typed-conv-b" [T1, T2, t, u, .app "ff" []]) →
      DeduktiStep s (.assertNeq m t T1 u T2) (setLastOut s (.app "ok" []))
  | infer {s m t T} :
      (∃ pcur, s (.app "profile" [.app "cur" [], pcur])) →
      (∀ cg, ¬ s (.app "checked-group" [.app "ok" [], cg])) →
      SDerivable (DeduktiTheory s) (modCtx m) (.app "infer-ty" [t, T]) →
      DeduktiStep s (.infer m t T) (setLastOut s T)

/-- Empty initial store (`∅`). -/
def emptyStore : TTerm → Prop := fun _ => False

/-- Multi-step document execution trace starting from `emptyStore` (snoc order). -/
inductive DeduktiTrace : List DeduktiCmd → (TTerm → Prop) → Prop where
  | nil : DeduktiTrace [] emptyStore
  | snoc {cmds s cmd s'} :
      DeduktiTrace cmds s → DeduktiStep s cmd s' → DeduktiTrace (cmds ++ [cmd]) s'

/-! ## Section 1b: Environment builders & `StoreOk` preservation lemmas -/

private theorem empty_ctxElabOk (m : TTerm) : CtxElabOk [] (modCtx m) := by
  refine ⟨fun _ _ hm => ?_, fun _ _ hm => ?_⟩
  · rcases List.mem_cons.mp hm with h | h
    · exact absurd (Prod.mk.inj h).1 (by decide)
    · cases h
  · rcases List.mem_cons.mp hm with h | h
    · exact absurd (Prod.mk.inj h).1 (by decide)
    · cases h

private theorem empty_ctxNoPVar (m : TTerm) : CtxNoPVar (modCtx m) := by
  refine ⟨fun _ _ hm => ?_, fun _ _ hm => ?_⟩
  · rcases List.mem_cons.mp hm with h | h
    · exact absurd (Prod.mk.inj h).1 (by decide)
    · cases h
  · rcases List.mem_cons.mp hm with h | h
    · exact absurd (Prod.mk.inj h).1 (by decide)
    · cases h

private theorem modCtx_fam (m : TTerm) : CtxOnlyFamHeads (modCtx m) :=
  ctxOnlyFamHeads_cons_M ctxOnlyFamHeads_nil

private theorem storeOk_empty : StoreOk DeduktiEnv.empty emptyStore where
  profile_iff := by simp [emptyStore, DeduktiEnv.empty]
  loadedMod_iff := by simp [emptyStore, DeduktiEnv.empty]
  symTy_iff := by simp [emptyStore, DeduktiEnv.empty]
  symKind_iff := by simp [emptyStore, DeduktiEnv.empty]
  symVis_iff := by simp [emptyStore, DeduktiEnv.empty]
  symDef_iff := by simp [emptyStore, DeduktiEnv.empty]
  symRules_iff := by simp [emptyStore, DeduktiEnv.empty]
  checkedGroup_iff := by simp [emptyStore, DeduktiEnv.empty]
  lastOut_only h := h.elim
  only_tables h := h.elim

private theorem storeOk_setLastOut {env s v} (hS : StoreOk env s) :
    StoreOk env (setLastOut s v) where
  profile_iff := ⟨fun h => by
      rcases h with h1 | ⟨h1, _⟩
      · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
      · exact hS.profile_iff.mp h1,
    fun h => Or.inr ⟨hS.profile_iff.mpr h, fun _ heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩⟩
  loadedMod_iff := ⟨fun h => by
      rcases h with h1 | ⟨h1, _⟩
      · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
      · exact hS.loadedMod_iff.mp h1,
    fun h => Or.inr ⟨hS.loadedMod_iff.mpr h, fun _ heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩⟩
  symTy_iff := ⟨fun h => by
      rcases h with h1 | ⟨h1, _⟩
      · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
      · exact hS.symTy_iff.mp h1,
    fun h => Or.inr ⟨hS.symTy_iff.mpr h, fun _ heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩⟩
  symKind_iff := ⟨fun h => by
      rcases h with h1 | ⟨h1, _⟩
      · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
      · exact hS.symKind_iff.mp h1,
    fun h => Or.inr ⟨hS.symKind_iff.mpr h, fun _ heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩⟩
  symVis_iff := ⟨fun h => by
      rcases h with h1 | ⟨h1, _⟩
      · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
      · exact hS.symVis_iff.mp h1,
    fun h => Or.inr ⟨hS.symVis_iff.mpr h, fun _ heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩⟩
  symDef_iff := ⟨fun h => by
      rcases h with h1 | ⟨h1, _⟩
      · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
      · exact hS.symDef_iff.mp h1,
    fun h => Or.inr ⟨hS.symDef_iff.mpr h, fun _ heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩⟩
  symRules_iff := ⟨fun h => by
      rcases h with h1 | ⟨h1, _⟩
      · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
      · exact hS.symRules_iff.mp h1,
    fun h => Or.inr ⟨hS.symRules_iff.mpr h, fun _ heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩⟩
  checkedGroup_iff := ⟨fun h => by
      rcases h with h1 | ⟨h1, _⟩
      · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
      · exact hS.checkedGroup_iff.mp h1,
    fun h => Or.inr ⟨hS.checkedGroup_iff.mpr h, fun _ heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩⟩
  lastOut_only h := by
    rcases h with h1 | ⟨h1, _⟩
    · exact (List.cons.inj (TCalcSpec.Term.app.inj h1).2).1
    · exact hS.lastOut_only h1
  only_tables h := by
    rcases h with rfl | ⟨h1, _⟩
    · exact ⟨"last-out", _, _, rfl, by decide⟩
    · exact hS.only_tables h1

private def envSetProfile (env : DeduktiEnv) (prof : TTerm) : DeduktiEnv :=
  { env with profile := some prof }

private def envAddMod (env : DeduktiEnv) (m : TTerm) : DeduktiEnv :=
  { env with loadedMods := m :: env.loadedMods }

private def envAddSym (env : DeduktiEnv) (e : SymEntry)
    (hf : ∀ x ∈ env.syms, x.key ≠ e.key) (hr : e.rules = []) : DeduktiEnv where
  profile := env.profile
  loadedMods := env.loadedMods
  syms := e :: env.syms
  allRules := env.allRules
  pendingGroup := env.pendingGroup
  nextStage := env.nextStage
  symsNodup := by
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    exact ⟨fun ⟨x, hx, hxk⟩ => hf x hx hxk, env.symsNodup⟩
  rulesSynced := fun x hx r hrm => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [hr] at hrm; cases hrm
    · exact env.rulesSynced x hx' r hrm
  allRulesHead := fun r hrm => by
    obtain ⟨x, hx, h1, h2, h3⟩ := env.allRulesHead r hrm
    exact ⟨x, List.mem_cons_of_mem _ hx, h1, h2, h3⟩

private theorem envAddSym_extends (env : DeduktiEnv) (e : SymEntry)
    (hf : ∀ x ∈ env.syms, x.key ≠ e.key) (hr : e.rules = []) :
    env.toTheory.Extends (envAddSym env e hf hr).toTheory where
  constType name T h := by
    obtain ⟨x, hx, hxn, rfl⟩ := env.mem_of_lookupType h
    have hne : x.constName ≠ e.constName := fun heq =>
      hf x hx (DeduktiEnv.constName_eq_iff.mp heq)
    subst hxn
    change lookupType (e.toDecl :: env.toSig) x.constName = some x.tyLF
    have h1 := (envAddSym env e hf hr).lookupType_of_mem (List.mem_cons_of_mem _ hx)
    exact h1
  body name b h := by
    obtain ⟨x, hx, hxn, hxb⟩ := env.mem_of_lookupBody h
    subst hxn
    have h1 := (envAddSym env e hf hr).lookupBody_of_mem (List.mem_cons_of_mem _ hx)
    exact h1.trans hxb
  rule r h := h

/-- Append `rr` to the unique matching definable (`k-def`/`k-inj`) symbol entry in `env.syms`. -/
private def symAppendRule (rr : RuleRecord) (e : SymEntry) : SymEntry :=
  if h : e.modTok = rr.modTok ∧ e.nameTok = rr.nameTok ∧ (e.kind = .defKind ∨ e.kind = .injKind) then
    { e with
      rules := e.rules ++ [rr]
      rulesHead := fun r hr => by
        rcases List.mem_append.mp hr with h1 | h2
        · exact e.rulesHead r h1
        · simp only [List.mem_singleton] at h2; subst h2; exact ⟨h.1.symm, h.2.1.symm⟩
      staticClean := fun hs => by rcases h.2.2 with hk | hk <;> rw [hs] at hk <;> cases hk
      thmClean := fun hs => by rcases h.2.2 with hk | hk <;> rw [hs] at hk <;> cases hk
      otherClean := fun ⟨_, hs⟩ => by rcases h.2.2 with hk | hk <;> rw [hs] at hk <;> cases hk }
  else e

private theorem symAppendRule_key (rr : RuleRecord) (e : SymEntry) :
    (symAppendRule rr e).key = e.key := by
  unfold symAppendRule; split <;> rfl

private theorem symAppendRule_toDecl (rr : RuleRecord) (e : SymEntry) :
    (symAppendRule rr e).toDecl = e.toDecl := by
  unfold symAppendRule; split <;> rfl

private theorem symAppendRule_kind (rr : RuleRecord) (e : SymEntry) :
    (symAppendRule rr e).kind = e.kind := by
  unfold symAppendRule; split <;> rfl

private theorem symAppendRule_tyRaw (rr : RuleRecord) (e : SymEntry) :
    (symAppendRule rr e).tyRaw = e.tyRaw := by
  unfold symAppendRule; split <;> rfl

private theorem symAppendRule_tyLF (rr : RuleRecord) (e : SymEntry) :
    (symAppendRule rr e).tyLF = e.tyLF := by
  unfold symAppendRule; split <;> rfl

private theorem symAppendRule_visRaw (rr : RuleRecord) (e : SymEntry) :
    (symAppendRule rr e).visRaw = e.visRaw := by
  unfold symAppendRule; split <;> rfl

private theorem symAppendRule_defRaw (rr : RuleRecord) (e : SymEntry) :
    (symAppendRule rr e).defRaw = e.defRaw := by
  unfold symAppendRule; split <;> rfl

private theorem symAppendRule_defLF (rr : RuleRecord) (e : SymEntry) :
    (symAppendRule rr e).defLF = e.defLF := by
  unfold symAppendRule; split <;> rfl

private theorem symAppendRule_mod_name (rr : RuleRecord) (e : SymEntry) :
    (symAppendRule rr e).modTok = e.modTok ∧ (symAppendRule rr e).nameTok = e.nameTok := by
  unfold symAppendRule; split <;> exact ⟨rfl, rfl⟩

private def envAppendRule (env : DeduktiEnv) (sym : SymEntry) (rr : RuleRecord)
    (hsym : sym ∈ env.syms) (hm : sym.modTok = rr.modTok) (hc : sym.nameTok = rr.nameTok)
    (hk : sym.kind = .defKind ∨ sym.kind = .injKind)
    (pg' : Option (List RuleRecord)) (ns' : Nat) : DeduktiEnv where
  profile := env.profile
  loadedMods := env.loadedMods
  syms := env.syms.map (symAppendRule rr)
  allRules := env.allRules ++ [rr]
  pendingGroup := pg'
  nextStage := ns'
  symsNodup := by
    rw [List.map_map]
    have : (SymEntry.key ∘ symAppendRule rr) = SymEntry.key := funext (symAppendRule_key rr)
    rw [this]; exact env.symsNodup
  rulesSynced := fun x hx r hrm => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    unfold symAppendRule at hrm; split at hrm
    · rcases List.mem_append.mp hrm with h1 | h2
      · exact List.mem_append_left _ (env.rulesSynced e he r h1)
      · exact List.mem_append_right _ h2
    · exact List.mem_append_left _ (env.rulesSynced e he r hrm)
  allRulesHead := fun r hrm => by
    rcases List.mem_append.mp hrm with h1 | h2
    · obtain ⟨e, he, he1, he2, he3⟩ := env.allRulesHead r h1
      refine ⟨symAppendRule rr e, List.mem_map_of_mem he,
        (symAppendRule_mod_name rr e).1.trans he1,
        (symAppendRule_mod_name rr e).2.trans he2, ?_⟩
      unfold symAppendRule; split
      · exact List.mem_append_left _ he3
      · exact he3
    · have hrEq : r = rr := List.mem_singleton.mp h2
      rw [hrEq]
      refine ⟨symAppendRule rr sym, List.mem_map_of_mem hsym,
        (symAppendRule_mod_name rr sym).1.trans hm,
        (symAppendRule_mod_name rr sym).2.trans hc, ?_⟩
      have hcond : sym.modTok = rr.modTok ∧ sym.nameTok = rr.nameTok ∧
          (sym.kind = .defKind ∨ sym.kind = .injKind) := ⟨hm, hc, hk⟩
      simp [symAppendRule, hcond]

private theorem envAppendRule_toSig (env : DeduktiEnv) (sym : SymEntry) (rr : RuleRecord)
    (hsym hm hc hk pg' ns') :
    (envAppendRule env sym rr hsym hm hc hk pg' ns').toSig = env.toSig := by
  dsimp only [DeduktiEnv.toSig, envAppendRule]
  rw [List.map_map]
  have : (SymEntry.toDecl ∘ symAppendRule rr) = SymEntry.toDecl := funext (symAppendRule_toDecl rr)
  rw [this]

private theorem envAppendRule_extends (env : DeduktiEnv) (sym : SymEntry) (rr : RuleRecord)
    (hsym hm hc hk pg' ns') :
    env.toTheory.Extends (envAppendRule env sym rr hsym hm hc hk pg' ns').toTheory where
  constType name T h := by
    change lookupType (envAppendRule env sym rr hsym hm hc hk pg' ns').toSig name = some T
    rwa [envAppendRule_toSig]
  body name b h := by
    change lookupBody (envAppendRule env sym rr hsym hm hc hk pg' ns').toSig name = some b
    rwa [envAppendRule_toSig]
  rule r h := by
    change r ∈ (env.allRules ++ [rr]).map RuleRecord.lfRule
    rw [List.map_append]; exact List.mem_append_left _ h

private theorem sym_preserved_append (env : DeduktiEnv) (sym : SymEntry) (rr : RuleRecord)
    (hsym hm hc hk pg' ns') {e} (he : e ∈ env.syms) :
    ∃ e' ∈ (envAppendRule env sym rr hsym hm hc hk pg' ns').syms,
      e'.constName = e.constName ∧ e'.kind = e.kind ∧ e'.tyRaw = e.tyRaw :=
  ⟨symAppendRule rr e, List.mem_map_of_mem he,
    by simp [SymEntry.constName, (symAppendRule_mod_name rr e).1, (symAppendRule_mod_name rr e).2],
    symAppendRule_kind rr e, symAppendRule_tyRaw rr e⟩

private theorem storeOk_addSym {env s} (hS : StoreOk env s) (e : SymEntry)
    (hf : ∀ x ∈ env.syms, x.key ≠ e.key) (hr : e.rules = []) :
    StoreOk (envAddSym env e hf hr)
      (insertFacts s [
        .app "sym-ty" [.app "Const" [e.modTok, e.nameTok], e.tyRaw],
        .app "sym-kind" [.app "Const" [e.modTok, e.nameTok], e.kind.toTerm],
        .app "sym-vis" [.app "Const" [e.modTok, e.nameTok], e.visRaw],
        .app "sym-def" [.app "Const" [e.modTok, e.nameTok], optToTerm e.defRaw],
        .app "sym-rules" [.app "Const" [e.modTok, e.nameTok], .app "nil" []]]) where
  profile_iff := by
    intro k p; simp only [insertFacts, insertFact, envAddSym]
    constructor
    · rintro (h | h | h | h | h | h)
      · exact absurd (TCalcSpec.Term.app.inj h).1 (by decide)
      · exact absurd (TCalcSpec.Term.app.inj h).1 (by decide)
      · exact absurd (TCalcSpec.Term.app.inj h).1 (by decide)
      · exact absurd (TCalcSpec.Term.app.inj h).1 (by decide)
      · exact absurd (TCalcSpec.Term.app.inj h).1 (by decide)
      · exact hS.profile_iff.mp h
    · intro h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hS.profile_iff.mpr h)))))
  loadedMod_iff := by
    intro m v; simp only [insertFacts, insertFact, envAddSym]
    constructor
    · rintro (h | h | h | h | h | h)
      · exact absurd (TCalcSpec.Term.app.inj h).1 (by decide)
      · exact absurd (TCalcSpec.Term.app.inj h).1 (by decide)
      · exact absurd (TCalcSpec.Term.app.inj h).1 (by decide)
      · exact absurd (TCalcSpec.Term.app.inj h).1 (by decide)
      · exact absurd (TCalcSpec.Term.app.inj h).1 (by decide)
      · exact hS.loadedMod_iff.mp h
    · intro h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hS.loadedMod_iff.mpr h)))))
  symTy_iff := by
    intro h T; simp only [insertFacts, insertFact, envAddSym, List.mem_cons]
    constructor
    · rintro (h1 | h1 | h1 | h1 | h1 | h1)
      · injection h1 with _ ha; injection ha with hh htl; injection htl with hT _
        exact ⟨e, Or.inl rfl, hh, hT⟩
      · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
      · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
      · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
      · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
      · obtain ⟨x, hx, hh, hT⟩ := hS.symTy_iff.mp h1; exact ⟨x, Or.inr hx, hh, hT⟩
    · rintro ⟨x, rfl | hx, rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hS.symTy_iff.mpr ⟨x, hx, rfl, rfl⟩)))))
  symKind_iff := by
    intro h k; simp only [insertFacts, insertFact, envAddSym, List.mem_cons]
    constructor
    · rintro (h1 | h1 | h1 | h1 | h1 | h1)
      · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
      · injection h1 with _ ha; injection ha with hh htl; injection htl with hk _
        exact ⟨e, Or.inl rfl, hh, hk⟩
      · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
      · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
      · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
      · obtain ⟨x, hx, hh, hk⟩ := hS.symKind_iff.mp h1; exact ⟨x, Or.inr hx, hh, hk⟩
    · rintro ⟨x, rfl | hx, rfl, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hS.symKind_iff.mpr ⟨x, hx, rfl, rfl⟩)))))
  symVis_iff := by
    intro h v; simp only [insertFacts, insertFact, envAddSym, List.mem_cons]
    constructor
    · rintro (h1 | h1 | h1 | h1 | h1 | h1)
      · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
      · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
      · injection h1 with _ ha; injection ha with hh htl; injection htl with hv _
        exact ⟨e, Or.inl rfl, hh, hv⟩
      · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
      · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
      · obtain ⟨x, hx, hh, hv⟩ := hS.symVis_iff.mp h1; exact ⟨x, Or.inr hx, hh, hv⟩
    · rintro ⟨x, rfl | hx, rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hS.symVis_iff.mpr ⟨x, hx, rfl, rfl⟩)))))
  symDef_iff := by
    intro h d; simp only [insertFacts, insertFact, envAddSym, List.mem_cons]
    constructor
    · rintro (h1 | h1 | h1 | h1 | h1 | h1)
      · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
      · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
      · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
      · injection h1 with _ ha; injection ha with hh htl; injection htl with hd _
        exact ⟨e, Or.inl rfl, hh, hd⟩
      · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
      · obtain ⟨x, hx, hh, hd⟩ := hS.symDef_iff.mp h1; exact ⟨x, Or.inr hx, hh, hd⟩
    · rintro ⟨x, rfl | hx, rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hS.symDef_iff.mpr ⟨x, hx, rfl, rfl⟩)))))
  symRules_iff := by
    intro h rs; simp only [insertFacts, insertFact, envAddSym, List.mem_cons]
    constructor
    · rintro (h1 | h1 | h1 | h1 | h1 | h1)
      · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
      · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
      · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
      · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
      · injection h1 with _ ha; injection ha with hh htl; injection htl with hrs _
        exact ⟨e, Or.inl rfl, hh, by rw [hrs, hr]; rfl⟩
      · obtain ⟨x, hx, hh, hrs⟩ := hS.symRules_iff.mp h1; exact ⟨x, Or.inr hx, hh, hrs⟩
    · rintro ⟨x, rfl | hx, rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hr]; rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hS.symRules_iff.mpr ⟨x, hx, rfl, rfl⟩)))))
  checkedGroup_iff := by
    intro k g; simp only [insertFacts, insertFact, envAddSym]
    constructor
    · rintro (h | h | h | h | h | h)
      · exact absurd (TCalcSpec.Term.app.inj h).1 (by decide)
      · exact absurd (TCalcSpec.Term.app.inj h).1 (by decide)
      · exact absurd (TCalcSpec.Term.app.inj h).1 (by decide)
      · exact absurd (TCalcSpec.Term.app.inj h).1 (by decide)
      · exact absurd (TCalcSpec.Term.app.inj h).1 (by decide)
      · exact hS.checkedGroup_iff.mp h
    · intro h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hS.checkedGroup_iff.mpr h)))))
  lastOut_only := by
    intro k v h; simp only [insertFacts, insertFact] at h
    rcases h with h1 | h1 | h1 | h1 | h1 | h1
    · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
    · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
    · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
    · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
    · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
    · exact hS.lastOut_only h1
  only_tables := by
    intro a h; simp only [insertFacts, insertFact] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | h1
    · exact ⟨"sym-ty", _, _, rfl, by decide⟩
    · exact ⟨"sym-kind", _, _, rfl, by decide⟩
    · exact ⟨"sym-vis", _, _, rfl, by decide⟩
    · exact ⟨"sym-def", _, _, rfl, by decide⟩
    · exact ⟨"sym-rules", _, _, rfl, by decide⟩
    · exact hS.only_tables h1

private theorem storeOk_appendRule {env s} (hS : StoreOk env s)
    (sym : SymEntry) (rr : RuleRecord)
    (hsym : sym ∈ env.syms) (hm : sym.modTok = rr.modTok) (hc : sym.nameTok = rr.nameTok)
    (hk : sym.kind = .defKind ∨ sym.kind = .injKind)
    {ns' : Nat} :
    StoreOk (envAppendRule env sym rr hsym hm hc hk env.pendingGroup ns')
      (insertFact
        (removeFact s (.app "sym-rules" [.app "Const" [sym.modTok, sym.nameTok],
          mkTList (sym.rules.map RuleRecord.raw)]))
        (.app "sym-rules" [.app "Const" [sym.modTok, sym.nameTok],
          mkTList ((sym.rules ++ [rr]).map RuleRecord.raw)])) where
  profile_iff := by
    intro k p; simp only [insertFact, removeFact, envAppendRule]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact absurd (TCalcSpec.Term.app.inj h).1 (by decide)
      · exact hS.profile_iff.mp h
    · intro h; exact Or.inr ⟨hS.profile_iff.mpr h, fun heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩
  loadedMod_iff := by
    intro m v; simp only [insertFact, removeFact, envAppendRule]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact absurd (TCalcSpec.Term.app.inj h).1 (by decide)
      · exact hS.loadedMod_iff.mp h
    · intro h; exact Or.inr ⟨hS.loadedMod_iff.mpr h, fun heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩
  symTy_iff := by
    intro h T; simp only [insertFact, removeFact, envAppendRule, List.mem_map]
    constructor
    · rintro (h1 | ⟨h1, _⟩)
      · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
      · obtain ⟨e, he, hh, hT⟩ := hS.symTy_iff.mp h1
        exact ⟨symAppendRule rr e, ⟨e, he, rfl⟩,
          by simp [hh, (symAppendRule_mod_name rr e).1, (symAppendRule_mod_name rr e).2],
          by rw [symAppendRule_tyRaw, hT]⟩
    · rintro ⟨_, ⟨e, he, rfl⟩, hh, hT⟩
      refine Or.inr ⟨hS.symTy_iff.mpr ⟨e, he,
        by simpa [(symAppendRule_mod_name rr e).1, (symAppendRule_mod_name rr e).2] using hh,
        by simpa [symAppendRule_tyRaw] using hT⟩,
        fun heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩
  symKind_iff := by
    intro h k; simp only [insertFact, removeFact, envAppendRule, List.mem_map]
    constructor
    · rintro (h1 | ⟨h1, _⟩)
      · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
      · obtain ⟨e, he, hh, hk'⟩ := hS.symKind_iff.mp h1
        exact ⟨symAppendRule rr e, ⟨e, he, rfl⟩,
          by simp [hh, (symAppendRule_mod_name rr e).1, (symAppendRule_mod_name rr e).2],
          by rw [symAppendRule_kind, hk']⟩
    · rintro ⟨_, ⟨e, he, rfl⟩, hh, hk'⟩
      refine Or.inr ⟨hS.symKind_iff.mpr ⟨e, he,
        by simpa [(symAppendRule_mod_name rr e).1, (symAppendRule_mod_name rr e).2] using hh,
        by simpa [symAppendRule_kind] using hk'⟩,
        fun heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩
  symVis_iff := by
    intro h v; simp only [insertFact, removeFact, envAppendRule, List.mem_map]
    constructor
    · rintro (h1 | ⟨h1, _⟩)
      · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
      · obtain ⟨e, he, hh, hv⟩ := hS.symVis_iff.mp h1
        exact ⟨symAppendRule rr e, ⟨e, he, rfl⟩,
          by simp [hh, (symAppendRule_mod_name rr e).1, (symAppendRule_mod_name rr e).2],
          by rw [symAppendRule_visRaw, hv]⟩
    · rintro ⟨_, ⟨e, he, rfl⟩, hh, hv⟩
      refine Or.inr ⟨hS.symVis_iff.mpr ⟨e, he,
        by simpa [(symAppendRule_mod_name rr e).1, (symAppendRule_mod_name rr e).2] using hh,
        by simpa [symAppendRule_visRaw] using hv⟩,
        fun heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩
  symDef_iff := by
    intro h d; simp only [insertFact, removeFact, envAppendRule, List.mem_map]
    constructor
    · rintro (h1 | ⟨h1, _⟩)
      · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
      · obtain ⟨e, he, hh, hd⟩ := hS.symDef_iff.mp h1
        exact ⟨symAppendRule rr e, ⟨e, he, rfl⟩,
          by simp [hh, (symAppendRule_mod_name rr e).1, (symAppendRule_mod_name rr e).2],
          by rw [symAppendRule_defRaw, hd]⟩
    · rintro ⟨_, ⟨e, he, rfl⟩, hh, hd⟩
      refine Or.inr ⟨hS.symDef_iff.mpr ⟨e, he,
        by simpa [(symAppendRule_mod_name rr e).1, (symAppendRule_mod_name rr e).2] using hh,
        by simpa [symAppendRule_defRaw] using hd⟩,
        fun heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩
  symRules_iff := by
    intro h rs; simp only [insertFact, removeFact, envAppendRule, List.mem_map]
    have hcond : sym.modTok = rr.modTok ∧ sym.nameTok = rr.nameTok ∧
        (sym.kind = .defKind ∨ sym.kind = .injKind) := ⟨hm, hc, hk⟩
    constructor
    · rintro (h1 | ⟨h1, hne⟩)
      · injection h1 with _ ha; injection ha with hh htl; injection htl with hrs _
        exact ⟨symAppendRule rr sym, ⟨sym, hsym, rfl⟩,
          by simp [hh, symAppendRule, hcond], by simp [hrs, symAppendRule, hcond]⟩
      · obtain ⟨e, he, hh, hrs⟩ := hS.symRules_iff.mp h1
        have hdiff : ¬ (e.modTok = rr.modTok ∧ e.nameTok = rr.nameTok ∧
            (e.kind = .defKind ∨ e.kind = .injKind)) := by
          rintro ⟨he1, he2, _⟩
          have : e = sym := env.sym_unique he hsym (he1.trans hm.symm) (he2.trans hc.symm)
          subst this; exact hne (by rw [hh, hrs])
        exact ⟨symAppendRule rr e, ⟨e, he, rfl⟩,
          by simp [hh, symAppendRule, hdiff], by simp [hrs, symAppendRule, hdiff]⟩
    · rintro ⟨_, ⟨e, he, rfl⟩, hh, hrs⟩
      by_cases heq : e = sym
      · subst heq; exact Or.inl (by simp [hh, hrs, symAppendRule, hcond])
      · have hdiff : ¬ (e.modTok = rr.modTok ∧ e.nameTok = rr.nameTok ∧
            (e.kind = .defKind ∨ e.kind = .injKind)) := fun ⟨h1, h2, _⟩ =>
          heq (env.sym_unique he hsym (h1.trans hm.symm) (h2.trans hc.symm))
        refine Or.inr ⟨hS.symRules_iff.mpr ⟨e, he, by simpa [symAppendRule, hdiff] using hh,
            by simpa [symAppendRule, hdiff] using hrs⟩, fun hbad => ?_⟩
        simp only [symAppendRule, hdiff, ↓reduceDIte] at hh
        rw [hh] at hbad
        injection hbad with _ ha; injection ha with hcEq _; injection hcEq with _ hca
        injection hca with hm' htl; injection htl with hc' _
        exact heq (env.sym_unique he hsym hm' hc')
  checkedGroup_iff := by
    intro k g; simp only [insertFact, removeFact, envAppendRule]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact absurd (TCalcSpec.Term.app.inj h).1 (by decide)
      · exact hS.checkedGroup_iff.mp h
    · intro h; exact Or.inr ⟨hS.checkedGroup_iff.mpr h, fun heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩
  lastOut_only := by
    intro k v h; simp only [insertFact, removeFact] at h
    rcases h with h1 | ⟨h1, _⟩
    · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
    · exact hS.lastOut_only h1
  only_tables := by
    intro a h; simp only [insertFact, removeFact] at h
    rcases h with rfl | ⟨h1, _⟩
    · exact ⟨"sym-rules", _, _, rfl, by decide⟩
    · exact hS.only_tables h1

/-! ## Section 2: Unconditional trace extraction & transactional `checked-group` sealing -/

/-- Exact provenance entry for a single checked rewrite rule (admitted via `dk/rule` or staged
    inside `dk/begin-rules` → `dk/step-rule`). -/
structure RuleProvenance where
  preEnv   : DeduktiEnv
  rr       : RuleRecord
  wit      : RuleSemWitness preEnv rr
  preLt    : ∀ r ∈ preEnv.allRules, r.stage < rr.stage
  noKindRhs : noKind rr.erhs = true
  defHead  : ∃ sym ∈ preEnv.syms, sym.constName = rr.headName ∧
               (sym.kind = .defKind ∨ sym.kind = .injKind) ∧
               rr.shadowsDef = sym.defRaw.isSome
  staticOk : ∀ cn ∈ rr.cancelledStaticHeads, ∃ e ∈ preEnv.syms, e.constName = cn.1 ∧ e.kind = .static
  injOk    : ∀ cn ∈ rr.cancelledInjHeads, ∃ e ∈ preEnv.syms, e.constName = cn.1 ∧ e.kind = .injKind

/-- Recorded erased-conversion result of an executed `dk/assert-eq` command (holds unconditionally!). -/
structure ErasedEqRecord where
  snap : DeduktiEnv
  m    : TTerm
  t    : TTerm
  T1   : TTerm
  u    : TTerm
  T2   : TTerm
  et   : LF.Term
  eT1  : LF.Term
  eu   : LF.Term
  eT2  : LF.Term
  ht   : Elab 0 [] t et
  hT1  : Elab 0 [] T1 eT1
  hu   : Elab 0 [] u eu
  hT2  : Elab 0 [] T2 eT2
  ecTy : ErasedConv snap.toTheory (erase eT1) (erase eT2)
  ecTm : ErasedConv snap.toTheory (erase et) (erase eu)

/-- Unconditional invariant bundle extracted from every `DeduktiTrace cmds store` with
    **ZERO** confluence, subject-reduction, cancellability, or left-linearity assumptions. -/
structure UncondState (store : TTerm → Prop) where
  env          : DeduktiEnv
  storeOk      : StoreOk env store
  canonical    : EnvKindsCanonical env
  noKindEnv    : TheoryNoKind env.toTheory
  symNoKind    : ∀ e ∈ env.syms, ∀ b, e.defLF = some b → noKind b = true
  stageBound   : ∀ r ∈ env.allRules,
                   match env.pendingGroup with
                   | none => r.stage < env.nextStage
                   | some _ => r.stage ≤ env.nextStage
  admittedProv : List RuleProvenance
  pendingProv  : List RuleProvenance
  provMatch    : admittedProv.map RuleProvenance.rr = env.allRules
  pendMatch    : match env.pendingGroup with
                 | none => pendingProv = []
                 | some pg => pendingProv.map RuleProvenance.rr = pg ∧
                              ∀ pv ∈ pendingProv, pv.rr.stage = env.nextStage
  provExt      : ∀ pv ∈ admittedProv ++ pendingProv,
                   pv.preEnv.toTheory.Extends env.toTheory ∧
                   (∀ r ∈ pv.preEnv.allRules, r ∈ env.allRules) ∧
                   (∀ e ∈ pv.preEnv.syms,
                     ∃ e' ∈ env.syms, e'.constName = e.constName ∧
                       e'.kind = e.kind ∧ e'.tyRaw = e.tyRaw)
  erasedEqs    : List ErasedEqRecord
  erasedExt    : ∀ eqr ∈ erasedEqs, eqr.snap.toTheory.Extends env.toTheory

/-- Every checked rule (admitted or pending) was checked under the current profile. -/
def UncondState.profilesMatch {s} (u : UncondState s) : Prop :=
  ∀ pv ∈ u.admittedProv ++ u.pendingProv, pv.preEnv.profile = u.env.profile

private theorem elab_closed_fill {t : TTerm} {e : LF.Term} (he : Elab 0 [] t e)
    (hnp : noPVar t = true) :
    ∃ e', Elab 0 [] t e' ∧ Closed e' ∧ (ttNoKind t = true → noKind e' = true) := by
  have go : ∀ {d gs u eu}, Elab d gs u eu → gs = [] → noPVar u = true →
      ∃ eu', Elab d gs u eu' ∧ WellScoped d eu' ∧ (ttNoKind u = true → noKind eu' = true) := by
    intro d gs u eu hu
    induction hu with
    | srtType => intro _ _; exact ⟨.srt .type, .srtType, .srt, fun _ => rfl⟩
    | srtKind => intro _ _; exact ⟨.srt .kind, .srtKind, .srt, fun h => by cases h⟩
    | const h1 h2 => intro _ _; exact ⟨_, .const h1 h2, .con, fun _ => rfl⟩
    | pvar _ => intro _ h; simp [noPVar] at h
    | fv h => intro hgs _; subst hgs; cases h
    | bvar hlt => intro _ _; exact ⟨_, .bvar hlt, .var hlt, fun _ => rfl⟩
    | app _ _ ihf ihu =>
        intro hgs h; simp only [noPVar, Bool.and_eq_true] at h
        obtain ⟨f', hf', hwf, hkf⟩ := ihf hgs h.1
        obtain ⟨u', hu', hwu, hku⟩ := ihu hgs h.2
        exact ⟨.app f' u', .app hf' hu', .app hwf hwu,
          fun hk => by simp only [ttNoKind, Bool.and_eq_true] at hk; simp [noKind, hkf hk.1, hku hk.2]⟩
    | pi _ _ iha ihb =>
        intro hgs h; simp only [noPVar, Bool.and_eq_true] at h
        obtain ⟨a', ha', hwa, hka⟩ := iha hgs h.1
        obtain ⟨b', hb', hwb, hkb⟩ := ihb hgs h.2
        exact ⟨.pi a' b', .pi ha' hb', .pi hwa hwb,
          fun hk => by simp only [ttNoKind, Bool.and_eq_true] at hk; simp [noKind, hka hk.1, hkb hk.2]⟩
    | lam _ _ iha ihb =>
        intro hgs h; simp only [noPVar, Bool.and_eq_true] at h
        obtain ⟨a', ha', hwa, hka⟩ := iha hgs h.1
        obtain ⟨b', hb', hwb, hkb⟩ := ihb hgs h.2
        exact ⟨.lam a' b', .lam ha' hb', .lam hwa hwb,
          fun hk => by simp only [ttNoKind, Bool.and_eq_true] at hk; simp [noKind, hka hk.1, hkb hk.2]⟩
    | ulam _ ihb =>
        intro hgs h; simp only [noPVar] at h
        obtain ⟨b', hb', hwb, hkb⟩ := ihb hgs h
        exact ⟨.lam (.srt .type) b', .ulam hb', .lam .srt hwb,
          fun hk => by simp only [ttNoKind] at hk; simp [noKind, hkb hk]⟩
  exact go he rfl hnp

private theorem noKind_of_elab_noKind {env : DeduktiEnv}
    (hsym : ∀ e ∈ env.syms, ∀ b, e.defLF = some b → noKind b = true)
    (hrul : ∀ r ∈ env.allRules, noKind r.erhs = true) :
    TheoryNoKind env.toTheory := by
  refine ⟨fun c b hb => ?_, fun r hr => ?_⟩
  · obtain ⟨e, he, _, hbe⟩ := env.mem_of_lookupBody hb
    exact hsym e he b hbe
  · obtain ⟨rr, hrr, rfl⟩ := List.mem_map.mp hr
    exact ⟨hrul rr hrr, rr.rhsVarsBound⟩

private theorem ttNoKind_infer_sort {env s m T s0} (hS : StoreOk env s)
    (hd : SDerivable (DeduktiTheory s) (modCtx m) (.app "infer-sort" [T, s0])) :
    ∃ eT, Elab 0 [] T eT ∧ noPVar T = true ∧ Closed eT ∧ noKind eT = true := by
  obtain ⟨⟨eT0, _, heT0, _⟩, hnkT, hnpFn⟩ :=
    typing_elab_sound hS (modCtx_fam m) hd [] (empty_ctxElabOk m)
  have hnpT : noPVar T = true := hnpFn (empty_ctxNoPVar m)
  obtain ⟨eT, heT, hcl, hnk⟩ := elab_closed_fill heT0 hnpT
  exact ⟨eT, heT, hnpT, hcl, hnk hnkT⟩

private theorem ttNoKind_check_ty {env s m t T eT} (hS : StoreOk env s)
    (heT : Elab 0 [] T eT) (hnpT : noPVar T = true)
    (hd : SDerivable (DeduktiTheory s) (modCtx m) (.app "check-ty" [t, T])) :
    ∃ et, Elab 0 [] t et ∧ noPVar t = true ∧ Closed et ∧ noKind et = true := by
  obtain ⟨⟨et0, het0⟩, hnkt, hnpFn⟩ :=
    typing_elab_sound hS (modCtx_fam m) hd [] eT (empty_ctxElabOk m) heT
  have hnpt : noPVar t = true := hnpFn (empty_ctxNoPVar m) hnpT
  obtain ⟨et, het, hcl, hnk⟩ := elab_closed_fill het0 hnpt
  exact ⟨et, het, hnpt, hcl, hnk hnkt⟩

private theorem ttNoKind_infer_ty {env s m t T} (hS : StoreOk env s)
    (hd : SDerivable (DeduktiTheory s) (modCtx m) (.app "infer-ty" [t, T])) :
    ∃ et eT, Elab 0 [] t et ∧ Elab 0 [] T eT ∧ noPVar t = true ∧ noPVar T = true ∧
      Closed et ∧ Closed eT ∧ noKind et = true := by
  obtain ⟨⟨et0, eT0, het0, heT0⟩, hnkt, hnpFn, _⟩ :=
    typing_elab_sound hS (modCtx_fam m) hd [] (empty_ctxElabOk m)
  obtain ⟨hnpt, hnpT⟩ := hnpFn (empty_ctxNoPVar m)
  obtain ⟨et, het, hcle, hnke⟩ := elab_closed_fill het0 hnpt
  obtain ⟨eT, heT, hclT, _⟩ := elab_closed_fill heT0 hnpT
  exact ⟨et, eT, het, heT, hnpt, hnpT, hcle, hclT, hnke hnkt⟩

private theorem sym_fresh_of_absent {env s m c} (hS : StoreOk env s)
    (habs : ∀ old, ¬ s (.app "sym-ty" [.app "Const" [m, c], old])) :
    ∀ x ∈ env.syms, x.key ≠ (m, c) := by
  intro x hx hkey
  have hm : x.modTok = m := congrArg Prod.fst hkey
  have hc : x.nameTok = c := congrArg Prod.snd hkey
  exact habs x.tyRaw (hS.symTy_iff.mpr ⟨x, hx, by rw [hm, hc], rfl⟩)

private theorem pending_none_of_absent {env s} (hS : StoreOk env s)
    (habs : ∀ cg, ¬ s (.app "checked-group" [.app "ok" [], cg])) :
    env.pendingGroup = none := by
  cases hp : env.pendingGroup with
  | none => rfl
  | some pg =>
      exact (habs (mkTList (pg.map RuleRecord.raw))
        (hS.checkedGroup_iff.mpr ⟨rfl, pg, hp, rfl⟩)).elim

private theorem uncond_step {s cmd s'} (u : UncondState s) (hst : DeduktiStep s cmd s') :
    ∃ u' : UncondState s',
      u.env.toTheory.Extends u'.env.toTheory ∧
      (∀ r ∈ u.env.allRules, r ∈ u'.env.allRules) ∧
      (u.profilesMatch →
        (∀ p0, cmd = .init p0 → u.admittedProv = [] ∧ u.pendingProv = []) →
        u'.profilesMatch) := by
  cases hst with
  | @init prof habs _ =>
      have hp0 : u.env.profile = none := by
        cases hp : u.env.profile with
        | none => rfl
        | some p => exact (habs p (u.storeOk.profile_iff.mpr ⟨rfl, hp⟩)).elim
      let env' := envSetProfile u.env prof
      have hS' : StoreOk env' (insertFact s (.app "profile" [.app "cur" [], prof])) := {
        profile_iff := by
          intro k p; simp only [insertFact, env', envSetProfile]
          constructor
          · rintro (h | h)
            · injection h with _ ha; injection ha with hk htl; injection htl with hp _
              exact ⟨hk, congrArg some hp.symm⟩
            · exact (habs p (by rcases u.storeOk.profile_iff.mp h with ⟨rfl, _⟩; exact h)).elim
          · rintro ⟨rfl, h⟩; cases Option.some.inj h; exact Or.inl rfl
        loadedMod_iff := fun {m v} => ⟨fun h => h.elim (fun h1 => absurd (TCalcSpec.Term.app.inj h1).1 (by decide)) u.storeOk.loadedMod_iff.mp,
          fun h => Or.inr (u.storeOk.loadedMod_iff.mpr h)⟩
        symTy_iff := fun {h T} => ⟨fun h1 => h1.elim (fun h2 => absurd (TCalcSpec.Term.app.inj h2).1 (by decide)) u.storeOk.symTy_iff.mp,
          fun h1 => Or.inr (u.storeOk.symTy_iff.mpr h1)⟩
        symKind_iff := fun {h k} => ⟨fun h1 => h1.elim (fun h2 => absurd (TCalcSpec.Term.app.inj h2).1 (by decide)) u.storeOk.symKind_iff.mp,
          fun h1 => Or.inr (u.storeOk.symKind_iff.mpr h1)⟩
        symVis_iff := fun {h v} => ⟨fun h1 => h1.elim (fun h2 => absurd (TCalcSpec.Term.app.inj h2).1 (by decide)) u.storeOk.symVis_iff.mp,
          fun h1 => Or.inr (u.storeOk.symVis_iff.mpr h1)⟩
        symDef_iff := fun {h d} => ⟨fun h1 => h1.elim (fun h2 => absurd (TCalcSpec.Term.app.inj h2).1 (by decide)) u.storeOk.symDef_iff.mp,
          fun h1 => Or.inr (u.storeOk.symDef_iff.mpr h1)⟩
        symRules_iff := fun {h rs} => ⟨fun h1 => h1.elim (fun h2 => absurd (TCalcSpec.Term.app.inj h2).1 (by decide)) u.storeOk.symRules_iff.mp,
          fun h1 => Or.inr (u.storeOk.symRules_iff.mpr h1)⟩
        checkedGroup_iff := fun {k g} => ⟨fun h1 => h1.elim (fun h2 => absurd (TCalcSpec.Term.app.inj h2).1 (by decide)) u.storeOk.checkedGroup_iff.mp,
          fun h1 => Or.inr (u.storeOk.checkedGroup_iff.mpr h1)⟩
        lastOut_only := fun h1 => h1.elim (fun h2 => absurd (TCalcSpec.Term.app.inj h2).1 (by decide)) u.storeOk.lastOut_only
        only_tables := fun h1 => h1.elim (fun h2 => by rw [h2]; exact ⟨"profile", _, _, rfl, by decide⟩) u.storeOk.only_tables }
      exact ⟨{ u with env := env', storeOk := hS' }, Dedukti.Theory.Extends.refl _, fun _ h => h,
        fun _ hinit pv hpv => by
          obtain ⟨ha, hp⟩ := hinit prof rfl
          dsimp only at hpv; rw [ha, hp] at hpv; cases hpv⟩
  | @regMod m _ _ _ =>
      let env' := envAddMod u.env m
      have hS' : StoreOk env' (insertFact s (.app "loaded-mod" [m, .app "ok" []])) := {
        profile_iff := fun {k p} => ⟨fun h => h.elim (fun h1 => absurd (TCalcSpec.Term.app.inj h1).1 (by decide)) u.storeOk.profile_iff.mp,
          fun h => Or.inr (u.storeOk.profile_iff.mpr h)⟩
        loadedMod_iff := by
          intro m' v; simp only [insertFact, env', envAddMod, List.mem_cons]
          constructor
          · rintro (h | h)
            · injection h with _ ha; injection ha with hm htl; injection htl with hv _
              exact ⟨Or.inl hm, hv⟩
            · obtain ⟨hm, hv⟩ := u.storeOk.loadedMod_iff.mp h; exact ⟨Or.inr hm, hv⟩
          · rintro ⟨rfl | hm, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr (u.storeOk.loadedMod_iff.mpr ⟨hm, rfl⟩)
        symTy_iff := fun {h T} => ⟨fun h1 => h1.elim (fun h2 => absurd (TCalcSpec.Term.app.inj h2).1 (by decide)) u.storeOk.symTy_iff.mp,
          fun h1 => Or.inr (u.storeOk.symTy_iff.mpr h1)⟩
        symKind_iff := fun {h k} => ⟨fun h1 => h1.elim (fun h2 => absurd (TCalcSpec.Term.app.inj h2).1 (by decide)) u.storeOk.symKind_iff.mp,
          fun h1 => Or.inr (u.storeOk.symKind_iff.mpr h1)⟩
        symVis_iff := fun {h v} => ⟨fun h1 => h1.elim (fun h2 => absurd (TCalcSpec.Term.app.inj h2).1 (by decide)) u.storeOk.symVis_iff.mp,
          fun h1 => Or.inr (u.storeOk.symVis_iff.mpr h1)⟩
        symDef_iff := fun {h d} => ⟨fun h1 => h1.elim (fun h2 => absurd (TCalcSpec.Term.app.inj h2).1 (by decide)) u.storeOk.symDef_iff.mp,
          fun h1 => Or.inr (u.storeOk.symDef_iff.mpr h1)⟩
        symRules_iff := fun {h rs} => ⟨fun h1 => h1.elim (fun h2 => absurd (TCalcSpec.Term.app.inj h2).1 (by decide)) u.storeOk.symRules_iff.mp,
          fun h1 => Or.inr (u.storeOk.symRules_iff.mpr h1)⟩
        checkedGroup_iff := fun {k g} => ⟨fun h1 => h1.elim (fun h2 => absurd (TCalcSpec.Term.app.inj h2).1 (by decide)) u.storeOk.checkedGroup_iff.mp,
          fun h1 => Or.inr (u.storeOk.checkedGroup_iff.mpr h1)⟩
        lastOut_only := fun h1 => h1.elim (fun h2 => absurd (TCalcSpec.Term.app.inj h2).1 (by decide)) u.storeOk.lastOut_only
        only_tables := fun h1 => h1.elim (fun h2 => by rw [h2]; exact ⟨"loaded-mod", _, _, rfl, by decide⟩) u.storeOk.only_tables }
      exact ⟨{ u with env := env', storeOk := hS' }, Dedukti.Theory.Extends.refl _, fun _ h => h, fun hpm _ => hpm⟩
  | require _ _ _ =>
      exact ⟨{ u with storeOk := storeOk_setLastOut u.storeOk }, Dedukti.Theory.Extends.refl _, fun _ h => h, fun hpm _ => hpm⟩
  | @decl m c T _ kind vis _ hcm hcc _ habs hsort =>
      obtain ⟨eT, heT, hnpT, hclT, hnkT⟩ := ttNoKind_infer_sort u.storeOk hsort
      let e : SymEntry := {
        modTok := m, nameTok := c, mClosed := hcm, cClosed := hcc,
        tyRaw := T, tyLF := eT, tyElab := heT, tyNoPVar := hnpT, tyClosed := hclT,
        kind := SymKind.ofTerm kind, visRaw := vis, defRaw := none, defLF := none,
        defMatch := trivial, rules := [], rulesHead := (fun _ h => nomatch h),
        staticClean := fun _ => ⟨rfl, rfl⟩, thmClean := fun _ => ⟨rfl, rfl⟩,
        otherClean := fun _ => ⟨rfl, rfl⟩ }
      have hf := sym_fresh_of_absent u.storeOk habs
      let env' := envAddSym u.env e hf rfl
      have hext := envAddSym_extends u.env e hf rfl
      have hS' := storeOk_addSym u.storeOk e hf rfl
      simp only [e, SymKind.toTerm_ofTerm, optToTerm] at hS'
      have hsymNK : ∀ x ∈ env'.syms, ∀ b, x.defLF = some b → noKind b = true := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact fun _ h => by cases h
        · exact u.symNoKind x hx'
      refine ⟨{
        env := env', storeOk := hS',
        canonical := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · simp [e, SymKind.toTerm_ofTerm]
          · exact u.canonical x hx',
        noKindEnv := noKind_of_elab_noKind hsymNK (fun r hr =>
          (u.noKindEnv.2 r.lfRule (List.mem_map_of_mem hr)).1),
        symNoKind := hsymNK,
        stageBound := u.stageBound,
        admittedProv := u.admittedProv, pendingProv := u.pendingProv,
        provMatch := u.provMatch, pendMatch := u.pendMatch,
        provExt := fun pv hpv =>
          let ⟨h1, h2, h3⟩ := u.provExt pv hpv
          ⟨h1.trans hext, h2,
           fun x hx => let ⟨y, hy, hy1, hy2, hy3⟩ := h3 x hx
             ⟨y, List.mem_cons_of_mem _ hy, hy1, hy2, hy3⟩⟩,
        erasedEqs := u.erasedEqs,
        erasedExt := fun eqr heqr => (u.erasedExt eqr heqr).trans hext },
        hext, fun _ h => h, fun hpm _ => hpm⟩
  | @defn m c T _ t vis _ hcm hcc _ habs hsort hchk =>
      obtain ⟨eT, heT, hnpT, hclT, hnkT⟩ := ttNoKind_infer_sort u.storeOk hsort
      obtain ⟨et, het, hnpt, hclt, hnkt⟩ := ttNoKind_check_ty u.storeOk heT hnpT hchk
      let e : SymEntry := {
        modTok := m, nameTok := c, mClosed := hcm, cClosed := hcc,
        tyRaw := T, tyLF := eT, tyElab := heT, tyNoPVar := hnpT, tyClosed := hclT,
        kind := .defKind, visRaw := vis, defRaw := some t, defLF := some et,
        defMatch := ⟨het, hnpt, hclt⟩, rules := [], rulesHead := (fun _ h => nomatch h),
        staticClean := (fun h => by cases h), thmClean := (fun h => by cases h),
        otherClean := (fun ⟨_, h⟩ => by cases h) }
      have hf := sym_fresh_of_absent u.storeOk habs
      let env' := envAddSym u.env e hf rfl
      have hext := envAddSym_extends u.env e hf rfl
      have hS' := storeOk_addSym u.storeOk e hf rfl
      simp only [e, SymKind.toTerm, optToTerm] at hS'
      have hsymNK : ∀ x ∈ env'.syms, ∀ b, x.defLF = some b → noKind b = true := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact fun _ h => by cases h; exact hnkt
        · exact u.symNoKind x hx'
      refine ⟨{
        env := env', storeOk := hS',
        canonical := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · rfl
          · exact u.canonical x hx',
        noKindEnv := noKind_of_elab_noKind hsymNK (fun r hr =>
          (u.noKindEnv.2 r.lfRule (List.mem_map_of_mem hr)).1),
        symNoKind := hsymNK,
        stageBound := u.stageBound,
        admittedProv := u.admittedProv, pendingProv := u.pendingProv,
        provMatch := u.provMatch, pendMatch := u.pendMatch,
        provExt := fun pv hpv =>
          let ⟨h1, h2, h3⟩ := u.provExt pv hpv
          ⟨h1.trans hext, h2,
           fun x hx => let ⟨y, hy, hy1, hy2, hy3⟩ := h3 x hx
             ⟨y, List.mem_cons_of_mem _ hy, hy1, hy2, hy3⟩⟩,
        erasedEqs := u.erasedEqs,
        erasedExt := fun eqr heqr => (u.erasedExt eqr heqr).trans hext },
        hext, fun _ h => h, fun hpm _ => hpm⟩
  | @thm m c T _ _ vis _ hcm hcc _ habs hsort _ =>
      obtain ⟨eT, heT, hnpT, hclT, hnkT⟩ := ttNoKind_infer_sort u.storeOk hsort
      let e : SymEntry := {
        modTok := m, nameTok := c, mClosed := hcm, cClosed := hcc,
        tyRaw := T, tyLF := eT, tyElab := heT, tyNoPVar := hnpT, tyClosed := hclT,
        kind := .thmKind, visRaw := vis, defRaw := none, defLF := none,
        defMatch := trivial, rules := [], rulesHead := (fun _ h => nomatch h),
        staticClean := (fun h => by cases h), thmClean := fun _ => ⟨rfl, rfl⟩,
        otherClean := (fun ⟨_, h⟩ => by cases h) }
      have hf := sym_fresh_of_absent u.storeOk habs
      let env' := envAddSym u.env e hf rfl
      have hext := envAddSym_extends u.env e hf rfl
      have hS' := storeOk_addSym u.storeOk e hf rfl
      simp only [e, SymKind.toTerm, optToTerm] at hS'
      have hsymNK : ∀ x ∈ env'.syms, ∀ b, x.defLF = some b → noKind b = true := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact fun _ h => by cases h
        · exact u.symNoKind x hx'
      refine ⟨{
        env := env', storeOk := hS',
        canonical := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · rfl
          · exact u.canonical x hx',
        noKindEnv := noKind_of_elab_noKind hsymNK (fun r hr =>
          (u.noKindEnv.2 r.lfRule (List.mem_map_of_mem hr)).1),
        symNoKind := hsymNK,
        stageBound := u.stageBound,
        admittedProv := u.admittedProv, pendingProv := u.pendingProv,
        provMatch := u.provMatch, pendMatch := u.pendMatch,
        provExt := fun pv hpv =>
          let ⟨h1, h2, h3⟩ := u.provExt pv hpv
          ⟨h1.trans hext, h2,
           fun x hx => let ⟨y, hy, hy1, hy2, hy3⟩ := h3 x hx
             ⟨y, List.mem_cons_of_mem _ hy, hy1, hy2, hy3⟩⟩,
        erasedEqs := u.erasedEqs,
        erasedExt := fun eqr heqr => (u.erasedExt eqr heqr).trans hext },
        hext, fun _ h => h, fun hpm _ => hpm⟩
  | @defInfer m c t T vis _ hcm hcc _ habs hinf hne =>
      obtain ⟨et, eT, het, heT, hnpt, hnpT, hclt, hclT, hnkt⟩ :=
        ttNoKind_infer_ty u.storeOk hinf
      let e : SymEntry := {
        modTok := m, nameTok := c, mClosed := hcm, cClosed := hcc,
        tyRaw := T, tyLF := eT, tyElab := heT, tyNoPVar := hnpT, tyClosed := hclT,
        kind := .defKind, visRaw := vis, defRaw := some t, defLF := some et,
        defMatch := ⟨het, hnpt, hclt⟩, rules := [], rulesHead := (fun _ h => nomatch h),
        staticClean := (fun h => by cases h), thmClean := (fun h => by cases h),
        otherClean := (fun ⟨_, h⟩ => by cases h) }
      have hf := sym_fresh_of_absent u.storeOk habs
      let env' := envAddSym u.env e hf rfl
      have hext := envAddSym_extends u.env e hf rfl
      have hS0 := storeOk_addSym u.storeOk e hf rfl
      simp only [e, SymKind.toTerm, optToTerm] at hS0
      have hsymNK : ∀ x ∈ env'.syms, ∀ b, x.defLF = some b → noKind b = true := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact fun _ h => by cases h; exact hnkt
        · exact u.symNoKind x hx'
      refine ⟨{
        env := env', storeOk := storeOk_setLastOut hS0,
        canonical := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · rfl
          · exact u.canonical x hx',
        noKindEnv := noKind_of_elab_noKind hsymNK (fun r hr =>
          (u.noKindEnv.2 r.lfRule (List.mem_map_of_mem hr)).1),
        symNoKind := hsymNK,
        stageBound := u.stageBound,
        admittedProv := u.admittedProv, pendingProv := u.pendingProv,
        provMatch := u.provMatch, pendMatch := u.pendMatch,
        provExt := fun pv hpv =>
          let ⟨h1, h2, h3⟩ := u.provExt pv hpv
          ⟨h1.trans hext, h2,
           fun x hx => let ⟨y, hy, hy1, hy2, hy3⟩ := h3 x hx
             ⟨y, List.mem_cons_of_mem _ hy, hy1, hy2, hy3⟩⟩,
        erasedEqs := u.erasedEqs,
        erasedExt := fun eqr heqr => (u.erasedExt eqr heqr).trans hext },
        hext, fun _ h => h, fun hpm _ => hpm⟩
  | @thmInfer m c t T vis _ hcm hcc _ habs hinf hne =>
      obtain ⟨_, eT, _, heT, _, hnpT, _, hclT, _⟩ :=
        ttNoKind_infer_ty u.storeOk hinf
      let e : SymEntry := {
        modTok := m, nameTok := c, mClosed := hcm, cClosed := hcc,
        tyRaw := T, tyLF := eT, tyElab := heT, tyNoPVar := hnpT, tyClosed := hclT,
        kind := .thmKind, visRaw := vis, defRaw := none, defLF := none,
        defMatch := trivial, rules := [], rulesHead := (fun _ h => nomatch h),
        staticClean := (fun h => by cases h), thmClean := fun _ => ⟨rfl, rfl⟩,
        otherClean := (fun ⟨_, h⟩ => by cases h) }
      have hf := sym_fresh_of_absent u.storeOk habs
      let env' := envAddSym u.env e hf rfl
      have hext := envAddSym_extends u.env e hf rfl
      have hS0 := storeOk_addSym u.storeOk e hf rfl
      simp only [e, SymKind.toTerm, optToTerm] at hS0
      have hsymNK : ∀ x ∈ env'.syms, ∀ b, x.defLF = some b → noKind b = true := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact fun _ h => by cases h
        · exact u.symNoKind x hx'
      refine ⟨{
        env := env', storeOk := storeOk_setLastOut hS0,
        canonical := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · rfl
          · exact u.canonical x hx',
        noKindEnv := noKind_of_elab_noKind hsymNK (fun r hr =>
          (u.noKindEnv.2 r.lfRule (List.mem_map_of_mem hr)).1),
        symNoKind := hsymNK,
        stageBound := u.stageBound,
        admittedProv := u.admittedProv, pendingProv := u.pendingProv,
        provMatch := u.provMatch, pendMatch := u.pendMatch,
        provExt := fun pv hpv =>
          let ⟨h1, h2, h3⟩ := u.provExt pv hpv
          ⟨h1.trans hext, h2,
           fun x hx => let ⟨y, hy, hy1, hy2, hy3⟩ := h3 x hx
             ⟨y, List.mem_cons_of_mem _ hy, hy1, hy2, hy3⟩⟩,
        erasedEqs := u.erasedEqs,
        erasedExt := fun eqr heqr => (u.erasedExt eqr heqr).trans hext },
        hext, fun _ h => h, fun hpm _ => hpm⟩
  | @rule m pc h ps rhs old new _ hpat hnocg hcr hsr happ =>
      have hpgNone : u.env.pendingGroup = none := pending_none_of_absent u.storeOk hnocg
      obtain ⟨rr, sym, hrawEq, hstg, hsym, hcn, hsk, hsh, hnkR, hstOk, hinjOk, hwit⟩ :=
        check_rule_sound u.storeOk u.canonical hpat hcr
      obtain ⟨hmEq, hcEq⟩ := encConst_inj hcn
      have hhEq : h = .app "Const" [sym.modTok, sym.nameTok] := by
        have := rr.rawEq; rw [hrawEq] at this
        injection this with _ ha; injection ha with _ htl; injection htl with hsp _
        injection hsp with _ hsa; rw [hmEq, hcEq]; exact (List.cons.inj hsa).1
      obtain ⟨sym2, hsym2, h2eq, holdEq⟩ := u.storeOk.symRules_iff.mp hsr
      have hsymEq : sym2 = sym := by
        rw [hhEq] at h2eq
        injection h2eq with _ ha; injection ha with hm' htl; injection htl with hc' _
        exact u.env.sym_unique hsym2 hsym hm'.symm hc'.symm
      subst sym2
      have hstr := struct_sound u.storeOk ctxOnlyFamHeads_nil happ
      dsimp only [StructCore] at hstr
      have hnewEq : new = mkTList ((sym.rules ++ [rr]).map RuleRecord.raw) := by
        have h1 := hstr (sym.rules.map RuleRecord.raw) [rr.raw]
          (by rw [holdEq, toTList?_mkTList]) (by rw [← hrawEq]; rfl)
        rw [List.map_append, List.map_singleton]; exact h1
      let env' := envAppendRule u.env sym rr hsym hmEq hcEq hsk u.env.pendingGroup (u.env.nextStage + 1)
      have hext := envAppendRule_extends u.env sym rr hsym hmEq hcEq hsk u.env.pendingGroup (u.env.nextStage + 1)
      have hS' := storeOk_appendRule u.storeOk sym rr hsym hmEq hcEq hsk (ns' := u.env.nextStage + 1)
      rw [← hhEq, ← holdEq, ← hnewEq] at hS'
      let pvNew : RuleProvenance := {
        preEnv := u.env, rr := rr, wit := hwit,
        preLt := fun r hr => by
          have hb := u.stageBound r hr; rw [hpgNone] at hb; omega,
        noKindRhs := hnkR,
        defHead := ⟨sym, hsym, hcn, hsk, hsh⟩,
        staticOk := hstOk, injOk := hinjOk }
      have hsymNK : ∀ x ∈ env'.syms, ∀ b, x.defLF = some b → noKind b = true := by
        intro x hx; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        simpa [symAppendRule_defLF] using u.symNoKind e he
      refine ⟨{
        env := env', storeOk := hS',
        canonical := fun x hx => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
          rw [symAppendRule_kind]; exact u.canonical e he,
        noKindEnv := noKind_of_elab_noKind hsymNK (fun r hr => by
          rcases List.mem_append.mp hr with h1 | h2
          · exact (u.noKindEnv.2 r.lfRule (List.mem_map_of_mem h1)).1
          · simp only [List.mem_singleton] at h2; subst h2; exact hnkR),
        symNoKind := hsymNK,
        stageBound := fun r hr => by
          change match u.env.pendingGroup with | none => r.stage < u.env.nextStage + 1 | some _ => _
          rw [hpgNone]
          rcases List.mem_append.mp hr with h1 | h2
          · have hb := u.stageBound r h1; rw [hpgNone] at hb; omega
          · simp only [List.mem_singleton] at h2; subst h2; omega,
        admittedProv := u.admittedProv ++ [pvNew],
        pendingProv := u.pendingProv,
        provMatch := by simp [env', envAppendRule, u.provMatch, pvNew],
        pendMatch := by
          change match u.env.pendingGroup with | none => u.pendingProv = [] | some _ => _
          rw [hpgNone]; have := u.pendMatch; rwa [hpgNone] at this,
        provExt := (fun pv hpv => by
          rw [List.append_assoc] at hpv
          rcases List.mem_append.mp hpv with h1 | h2
          · obtain ⟨ha, hb, hc'⟩ := u.provExt pv (List.mem_append_left _ h1)
            refine ⟨ha.trans hext, fun r hr => List.mem_append_left _ (hb r hr),
              fun x hx => let ⟨y, hy, hyn, hyk, hyt⟩ := hc' x hx
                let ⟨z, hz, hzn, hzk, hzt⟩ := sym_preserved_append u.env sym rr hsym hmEq hcEq hsk _ _ hy
                ⟨z, hz, hzn.trans hyn, hzk.trans hyk, hzt.trans hyt⟩⟩
          · rcases List.mem_cons.mp h2 with rfl | h3
            · refine ⟨hext, fun r hr => List.mem_append_left _ hr,
                fun x hx => sym_preserved_append u.env sym rr hsym hmEq hcEq hsk _ _ hx⟩
            · have := u.pendMatch; rw [hpgNone] at this; rw [this] at h3; cases h3),
        erasedEqs := u.erasedEqs,
        erasedExt := fun eqr heqr => (u.erasedExt eqr heqr).trans hext },
        hext, fun r hr => List.mem_append_left _ hr,
        fun hpm _ pv hpv => by
          rw [List.append_assoc] at hpv
          rcases List.mem_append.mp hpv with h1 | h2
          · exact hpm pv (List.mem_append_left _ h1)
          · rcases List.mem_cons.mp h2 with rfl | h3
            · rfl
            · exact hpm pv (List.mem_append_right _ h3)⟩
  | @beginRules m grp _ hpat hnocg hcrg =>
      have hpgNone : u.env.pendingGroup = none := pending_none_of_absent u.storeOk hnocg
      obtain ⟨rrs, hgrpEq, hrrsOk⟩ := check_rule_group_sound u.storeOk u.canonical hpat hcrg
      classical
      let pvs : List RuleProvenance := rrs.attach.map (fun ⟨rr, hrr⟩ =>
        have h := hrrsOk rr hrr
        { preEnv := u.env, rr := rr,
          wit := h.choose_spec.2.2.2.2.2.2.2.2,
          preLt := fun r hr => by
            have hb := u.stageBound r hr; rw [hpgNone] at hb
            rw [h.choose_spec.2.1]; exact hb,
          noKindRhs := h.choose_spec.2.2.2.2.2.1,
          defHead := ⟨h.choose, h.choose_spec.1, h.choose_spec.2.2.1,
            h.choose_spec.2.2.2.1, h.choose_spec.2.2.2.2.1⟩,
          staticOk := h.choose_spec.2.2.2.2.2.2.1,
          injOk := h.choose_spec.2.2.2.2.2.2.2.1 })
      have hpvsMap : pvs.map RuleProvenance.rr = rrs := by
        simp [pvs]
      let env' : DeduktiEnv := { u.env with pendingGroup := some rrs }
      have hS' : StoreOk env' (insertFact s (.app "checked-group" [.app "ok" [], grp])) := {
        profile_iff := fun {k p} => ⟨fun h => h.elim (fun h1 => absurd (TCalcSpec.Term.app.inj h1).1 (by decide)) u.storeOk.profile_iff.mp,
          fun h => Or.inr (u.storeOk.profile_iff.mpr h)⟩
        loadedMod_iff := fun {m' v} => ⟨fun h => h.elim (fun h1 => absurd (TCalcSpec.Term.app.inj h1).1 (by decide)) u.storeOk.loadedMod_iff.mp,
          fun h => Or.inr (u.storeOk.loadedMod_iff.mpr h)⟩
        symTy_iff := fun {h T} => ⟨fun h1 => h1.elim (fun h2 => absurd (TCalcSpec.Term.app.inj h2).1 (by decide)) u.storeOk.symTy_iff.mp,
          fun h1 => Or.inr (u.storeOk.symTy_iff.mpr h1)⟩
        symKind_iff := fun {h k} => ⟨fun h1 => h1.elim (fun h2 => absurd (TCalcSpec.Term.app.inj h2).1 (by decide)) u.storeOk.symKind_iff.mp,
          fun h1 => Or.inr (u.storeOk.symKind_iff.mpr h1)⟩
        symVis_iff := fun {h v} => ⟨fun h1 => h1.elim (fun h2 => absurd (TCalcSpec.Term.app.inj h2).1 (by decide)) u.storeOk.symVis_iff.mp,
          fun h1 => Or.inr (u.storeOk.symVis_iff.mpr h1)⟩
        symDef_iff := fun {h d} => ⟨fun h1 => h1.elim (fun h2 => absurd (TCalcSpec.Term.app.inj h2).1 (by decide)) u.storeOk.symDef_iff.mp,
          fun h1 => Or.inr (u.storeOk.symDef_iff.mpr h1)⟩
        symRules_iff := fun {h rs} => ⟨fun h1 => h1.elim (fun h2 => absurd (TCalcSpec.Term.app.inj h2).1 (by decide)) u.storeOk.symRules_iff.mp,
          fun h1 => Or.inr (u.storeOk.symRules_iff.mpr h1)⟩
        checkedGroup_iff := by
          intro k g; simp only [insertFact, env']
          constructor
          · rintro (h | h)
            · injection h with _ ha; injection ha with hk htl; injection htl with hg _
              exact ⟨hk, rrs, rfl, hg.trans hgrpEq⟩
            · obtain ⟨rfl, _, hbad, _⟩ := u.storeOk.checkedGroup_iff.mp h
              rw [hpgNone] at hbad; cases hbad
          · rintro ⟨rfl, pg, hpg, rfl⟩; cases Option.some.inj hpg; exact Or.inl (by rw [hgrpEq])
        lastOut_only := fun h1 => h1.elim (fun h2 => absurd (TCalcSpec.Term.app.inj h2).1 (by decide)) u.storeOk.lastOut_only
        only_tables := fun h1 => h1.elim (fun h2 => by rw [h2]; exact ⟨"checked-group", _, _, rfl, by decide⟩) u.storeOk.only_tables }
      refine ⟨{
        env := env', storeOk := hS', canonical := u.canonical, noKindEnv := u.noKindEnv,
        symNoKind := u.symNoKind,
        stageBound := fun r hr => by
          have hb := u.stageBound r hr; rw [hpgNone] at hb; exact Nat.le_of_lt hb,
        admittedProv := u.admittedProv, pendingProv := pvs,
        provMatch := u.provMatch,
        pendMatch := ⟨hpvsMap, fun pv hpv => by
          obtain ⟨⟨rr, hrr⟩, _, rfl⟩ := List.mem_map.mp hpv
          exact (hrrsOk rr hrr).choose_spec.2.1⟩,
        provExt := fun pv hpv => by
          rcases List.mem_append.mp hpv with h1 | h2
          · exact u.provExt pv (List.mem_append_left _ h1)
          · obtain ⟨⟨rr, hrr⟩, _, rfl⟩ := List.mem_map.mp h2
            exact ⟨Dedukti.Theory.Extends.refl _, fun _ h => h, fun e he => ⟨e, he, rfl, rfl, rfl⟩⟩,
        erasedEqs := u.erasedEqs, erasedExt := u.erasedExt },
        Dedukti.Theory.Extends.refl _, fun _ h => h,
        fun hpm _ pv hpv => by
          rcases List.mem_append.mp hpv with h1 | h2
          · exact hpm pv (List.mem_append_left _ h1)
          · obtain ⟨⟨rr, hrr⟩, _, rfl⟩ := List.mem_map.mp h2; rfl⟩
  | @stepRule pc h ps rhs rest old new _ hcg hsr happ =>
      obtain ⟨_, pg, hpgEq, hconsEq⟩ := u.storeOk.checkedGroup_iff.mp hcg
      have hpm := u.pendMatch; rw [hpgEq] at hpm
      cases hpv : u.pendingProv with
      | nil =>
          rw [hpv] at hpm; cases hpm.1; exact absurd (TCalcSpec.Term.app.inj hconsEq).1 (by decide)
      | cons pv pvRest =>
          rw [hpv] at hpm
          have hpgCons : pg = pv.rr :: pvRest.map RuleProvenance.rr := hpm.1.symm
          rw [hpgCons] at hconsEq
          simp only [List.map_cons, mkTList] at hconsEq
          injection hconsEq with _ hca
          have hrawEq : .app "rdef" [pc, .app "sp" [h, ps], rhs] = pv.rr.raw := (List.cons.inj hca).1
          have hrestEq : rest = mkTList ((pvRest.map RuleProvenance.rr).map RuleRecord.raw) :=
            (List.cons.inj (List.cons.inj hca).2).1
          have hpvStg : pv.rr.stage = u.env.nextStage := hpm.2 pv List.mem_cons_self
          obtain ⟨sym0, hsym0, hcn0, hsk0, _⟩ := pv.defHead
          obtain ⟨hpeExt, _, hpeSym⟩ := u.provExt pv (List.mem_append_right _ (hpv ▸ List.mem_cons_self))
          obtain ⟨sym, hsym, hcnSym, hkindSym, _⟩ := hpeSym sym0 hsym0
          obtain ⟨hmEq, hcEq⟩ := encConst_inj (hcnSym.trans hcn0)
          have hhEq : h = .app "Const" [sym.modTok, sym.nameTok] := by
            have := pv.rr.rawEq; rw [← hrawEq] at this
            injection this with _ ha; injection ha with _ htl; injection htl with hsp _
            injection hsp with _ hsa; rw [hmEq, hcEq]; exact (List.cons.inj hsa).1
          have hsk : sym.kind = .defKind ∨ sym.kind = .injKind := hkindSym ▸ hsk0
          obtain ⟨sym2, hsym2, h2eq, holdEq⟩ := u.storeOk.symRules_iff.mp hsr
          have hsymEq : sym2 = sym := by
            rw [hhEq] at h2eq
            injection h2eq with _ ha; injection ha with hm' htl; injection htl with hc' _
            exact u.env.sym_unique hsym2 hsym hm'.symm hc'.symm
          subst sym2
          have hstr := struct_sound u.storeOk ctxOnlyFamHeads_nil happ
          dsimp only [StructCore] at hstr
          have hnewEq : new = mkTList ((sym.rules ++ [pv.rr]).map RuleRecord.raw) := by
            have h1 := hstr (sym.rules.map RuleRecord.raw) [pv.rr.raw]
              (by rw [holdEq, toTList?_mkTList]) (by simp [toTList?, hrawEq])
            rw [List.map_append, List.map_singleton]; exact h1
          let pg' := pvRest.map RuleProvenance.rr
          let env' := envAppendRule u.env sym pv.rr hsym hmEq hcEq hsk (some pg') u.env.nextStage
          have hext := envAppendRule_extends u.env sym pv.rr hsym hmEq hcEq hsk (some pg') u.env.nextStage
          have hS0 := storeOk_appendRule u.storeOk sym pv.rr hsym hmEq hcEq hsk (ns' := u.env.nextStage)
          have hS' : StoreOk env'
              (insertFact
                (insertFact
                  (removeFact
                    (removeFact s (.app "checked-group" [.app "ok" [],
                      .app "cons" [.app "rdef" [pc, .app "sp" [h, ps], rhs], rest]]))
                    (.app "sym-rules" [h, old]))
                  (.app "sym-rules" [h, new]))
                (.app "checked-group" [.app "ok" [], rest])) := {
            profile_iff := by
              intro k p; simp only [insertFact, removeFact, env', envAppendRule]
              constructor
              · rintro (h1 | h1 | ⟨⟨h1, _⟩, _⟩)
                · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
                · exact u.storeOk.profile_iff.mp h1
              · intro h1; exact Or.inr (Or.inr ⟨⟨u.storeOk.profile_iff.mpr h1,
                  fun heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩,
                  fun heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩)
            loadedMod_iff := by
              intro m' v; simp only [insertFact, removeFact, env', envAppendRule]
              constructor
              · rintro (h1 | h1 | ⟨⟨h1, _⟩, _⟩)
                · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
                · exact u.storeOk.loadedMod_iff.mp h1
              · intro h1; exact Or.inr (Or.inr ⟨⟨u.storeOk.loadedMod_iff.mpr h1,
                  fun heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩,
                  fun heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩)
            symTy_iff := by
              intro hx T; simp only [insertFact, removeFact]
              constructor
              · rintro (h1 | h1 | ⟨⟨h1, _⟩, hne⟩)
                · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
                · exact hS0.symTy_iff.mp (Or.inr ⟨h1, by rw [← hhEq, ← holdEq]; exact hne⟩)
              · intro h1
                rcases hS0.symTy_iff.mpr h1 with h2 | ⟨h2, _⟩
                · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
                · exact Or.inr (Or.inr ⟨⟨h2, fun heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩,
                    fun heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩)
            symKind_iff := by
              intro hx k; simp only [insertFact, removeFact]
              constructor
              · rintro (h1 | h1 | ⟨⟨h1, _⟩, hne⟩)
                · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
                · exact hS0.symKind_iff.mp (Or.inr ⟨h1, by rw [← hhEq, ← holdEq]; exact hne⟩)
              · intro h1
                rcases hS0.symKind_iff.mpr h1 with h2 | ⟨h2, _⟩
                · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
                · exact Or.inr (Or.inr ⟨⟨h2, fun heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩,
                    fun heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩)
            symVis_iff := by
              intro hx v; simp only [insertFact, removeFact]
              constructor
              · rintro (h1 | h1 | ⟨⟨h1, _⟩, hne⟩)
                · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
                · exact hS0.symVis_iff.mp (Or.inr ⟨h1, by rw [← hhEq, ← holdEq]; exact hne⟩)
              · intro h1
                rcases hS0.symVis_iff.mpr h1 with h2 | ⟨h2, _⟩
                · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
                · exact Or.inr (Or.inr ⟨⟨h2, fun heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩,
                    fun heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩)
            symDef_iff := by
              intro hx d; simp only [insertFact, removeFact]
              constructor
              · rintro (h1 | h1 | ⟨⟨h1, _⟩, hne⟩)
                · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
                · exact hS0.symDef_iff.mp (Or.inr ⟨h1, by rw [← hhEq, ← holdEq]; exact hne⟩)
              · intro h1
                rcases hS0.symDef_iff.mpr h1 with h2 | ⟨h2, _⟩
                · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
                · exact Or.inr (Or.inr ⟨⟨h2, fun heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩,
                    fun heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩)
            symRules_iff := by
              intro hx rs; simp only [insertFact, removeFact]
              constructor
              · rintro (h1 | h1 | ⟨⟨h1, _⟩, hne⟩)
                · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
                · exact hS0.symRules_iff.mp (Or.inl (by rw [← hhEq, ← hnewEq]; exact h1))
                · exact hS0.symRules_iff.mp (Or.inr ⟨h1, by rw [← hhEq, ← holdEq]; exact hne⟩)
              · intro h1
                rcases hS0.symRules_iff.mpr h1 with h2 | ⟨h2, hne⟩
                · exact Or.inr (Or.inl (by rw [hhEq, hnewEq]; exact h2))
                · exact Or.inr (Or.inr ⟨⟨h2, fun heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩,
                    by rw [hhEq, holdEq]; exact hne⟩)
            checkedGroup_iff := by
              intro k g; simp only [insertFact, removeFact, env', envAppendRule]
              constructor
              · rintro (h1 | h1 | ⟨⟨h1, hne⟩, _⟩)
                · injection h1 with _ ha; injection ha with hk' htl; injection htl with hg _
                  exact ⟨hk', pg', rfl, hg.trans hrestEq⟩
                · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
                · obtain ⟨rfl, pg0, hpg0, hg0⟩ := u.storeOk.checkedGroup_iff.mp h1
                  rw [hpgEq] at hpg0; cases Option.some.inj hpg0
                  rw [hpgCons] at hg0; simp only [List.map_cons, mkTList] at hg0
                  exact (hne (by rw [hg0, hrawEq, hrestEq])).elim
              · rintro ⟨rfl, pg0, hpg0, rfl⟩; cases Option.some.inj hpg0
                exact Or.inl (by rw [hrestEq])
            lastOut_only := by
              intro k v h1; simp only [insertFact, removeFact] at h1
              rcases h1 with h2 | h2 | ⟨⟨h2, _⟩, _⟩
              · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
              · exact u.storeOk.lastOut_only h2
            only_tables := by
              intro a h1; simp only [insertFact, removeFact] at h1
              rcases h1 with rfl | rfl | ⟨⟨h2, _⟩, _⟩
              · exact ⟨"checked-group", _, _, rfl, by decide⟩
              · exact ⟨"sym-rules", _, _, rfl, by decide⟩
              · exact u.storeOk.only_tables h2 }
          have hsymNK : ∀ x ∈ env'.syms, ∀ b, x.defLF = some b → noKind b = true := by
            intro x hx; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
            simpa [symAppendRule_defLF] using u.symNoKind e he
          refine ⟨{
            env := env', storeOk := hS',
            canonical := fun x hx => by
              obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
              rw [symAppendRule_kind]; exact u.canonical e he,
            noKindEnv := noKind_of_elab_noKind hsymNK (fun r hr => by
              rcases List.mem_append.mp hr with h1 | h2
              · exact (u.noKindEnv.2 r.lfRule (List.mem_map_of_mem h1)).1
              · simp only [List.mem_singleton] at h2; subst h2; exact pv.noKindRhs),
            symNoKind := hsymNK,
            stageBound := fun r hr => by
              rcases List.mem_append.mp hr with h1 | h2
              · have hb := u.stageBound r h1; rwa [hpgEq] at hb
              · simp only [List.mem_singleton] at h2; subst h2; exact Nat.le_of_eq hpvStg,
            admittedProv := u.admittedProv ++ [pv],
            pendingProv := pvRest,
            provMatch := by simp [env', envAppendRule, u.provMatch],
            pendMatch := ⟨rfl, fun q hq => hpm.2 q (List.mem_cons_of_mem _ hq)⟩,
            provExt := fun q hq => by
              have hq0 : q ∈ u.admittedProv ++ u.pendingProv := by
                rw [hpv]; rw [List.append_assoc] at hq
                simpa [List.singleton_append] using hq
              obtain ⟨ha, hb, hc'⟩ := u.provExt q hq0
              refine ⟨ha.trans hext, fun r hr => List.mem_append_left _ (hb r hr),
                fun x hx => let ⟨y, hy, hyn, hyk, hyt⟩ := hc' x hx
                  let ⟨z, hz, hzn, hzk, hzt⟩ := sym_preserved_append u.env sym pv.rr hsym hmEq hcEq hsk _ _ hy
                  ⟨z, hz, hzn.trans hyn, hzk.trans hyk, hzt.trans hyt⟩⟩,
            erasedEqs := u.erasedEqs,
            erasedExt := fun eqr heqr => (u.erasedExt eqr heqr).trans hext },
            hext, fun r hr => List.mem_append_left _ hr,
            fun hpm _ q hq => hpm q (by
              rw [hpv]; rw [List.append_assoc] at hq; simpa [List.singleton_append] using hq)⟩
  | @endRules _ hcg =>
      obtain ⟨_, pg, hpgEq, hnilEq⟩ := u.storeOk.checkedGroup_iff.mp hcg
      have hpgNil : pg = [] := by
        cases pg with
        | nil => rfl
        | cons _ _ => simp [mkTList] at hnilEq
      subst hpgNil
      have hpm := u.pendMatch; rw [hpgEq] at hpm
      have hpvNil : u.pendingProv = [] := List.map_eq_nil_iff.mp hpm.1
      let env' : DeduktiEnv := { u.env with pendingGroup := none, nextStage := u.env.nextStage + 1 }
      have hS0 : StoreOk env' (removeFact s (.app "checked-group" [.app "ok" [], .app "nil" []])) := {
        profile_iff := fun {k p} => ⟨fun h => u.storeOk.profile_iff.mp h.1,
          fun h => ⟨u.storeOk.profile_iff.mpr h, fun heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩⟩
        loadedMod_iff := fun {m' v} => ⟨fun h => u.storeOk.loadedMod_iff.mp h.1,
          fun h => ⟨u.storeOk.loadedMod_iff.mpr h, fun heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩⟩
        symTy_iff := fun {h T} => ⟨fun h1 => u.storeOk.symTy_iff.mp h1.1,
          fun h1 => ⟨u.storeOk.symTy_iff.mpr h1, fun heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩⟩
        symKind_iff := fun {h k} => ⟨fun h1 => u.storeOk.symKind_iff.mp h1.1,
          fun h1 => ⟨u.storeOk.symKind_iff.mpr h1, fun heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩⟩
        symVis_iff := fun {h v} => ⟨fun h1 => u.storeOk.symVis_iff.mp h1.1,
          fun h1 => ⟨u.storeOk.symVis_iff.mpr h1, fun heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩⟩
        symDef_iff := fun {h d} => ⟨fun h1 => u.storeOk.symDef_iff.mp h1.1,
          fun h1 => ⟨u.storeOk.symDef_iff.mpr h1, fun heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩⟩
        symRules_iff := fun {h rs} => ⟨fun h1 => u.storeOk.symRules_iff.mp h1.1,
          fun h1 => ⟨u.storeOk.symRules_iff.mpr h1, fun heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩⟩
        checkedGroup_iff := by
          intro k g; simp only [removeFact, env']
          constructor
          · rintro ⟨h1, hne⟩
            obtain ⟨rfl, pg0, hpg0, rfl⟩ := u.storeOk.checkedGroup_iff.mp h1
            rw [hpgEq] at hpg0; cases Option.some.inj hpg0; exact (hne rfl).elim
          · rintro ⟨_, _, h, _⟩; cases h
        lastOut_only := fun h => u.storeOk.lastOut_only h.1
        only_tables := fun h => u.storeOk.only_tables h.1 }
      exact ⟨{
        env := env', storeOk := storeOk_setLastOut hS0, canonical := u.canonical,
        noKindEnv := u.noKindEnv, symNoKind := u.symNoKind,
        stageBound := fun r hr => by
          have hb := u.stageBound r hr; rw [hpgEq] at hb; exact Nat.lt_succ_of_le hb,
        admittedProv := u.admittedProv, pendingProv := [],
        provMatch := u.provMatch, pendMatch := rfl,
        provExt := fun pv hpv => u.provExt pv (by rw [hpvNil]; exact hpv),
        erasedEqs := u.erasedEqs, erasedExt := u.erasedExt },
        Dedukti.Theory.Extends.refl _, fun _ h => h,
        fun hpm _ pv hpv => hpm pv (by rw [hpvNil]; exact hpv)⟩
  | assertTy _ _ _ _ =>
      exact ⟨{ u with storeOk := storeOk_setLastOut u.storeOk }, Dedukti.Theory.Extends.refl _, fun _ h => h, fun hpm _ => hpm⟩
  | @assertEq m t T1 u0 T2 _ _ ht hu htc =>
      obtain ⟨⟨et, eT1, het, heT1⟩, _, _⟩ :=
        typing_elab_sound u.storeOk (modCtx_fam m) ht [] (empty_ctxElabOk m)
      obtain ⟨⟨eu, eT2, heu, heT2⟩, _, _⟩ :=
        typing_elab_sound u.storeOk (modCtx_fam m) hu [] (empty_ctxElabOk m)
      obtain ⟨ecTy, ecTm⟩ := typed_conv_b_erased_sound u.storeOk ctxOnlyFamHeads_nil htc heT1 heT2 het heu
      let rec0 : ErasedEqRecord := ⟨u.env, m, t, T1, u0, T2, et, eT1, eu, eT2, het, heT1, heu, heT2, ecTy, ecTm⟩
      exact ⟨{ u with
        storeOk := storeOk_setLastOut u.storeOk,
        erasedEqs := u.erasedEqs ++ [rec0],
        erasedExt := fun eqr heqr => by
          rcases List.mem_append.mp heqr with h1 | h2
          · exact u.erasedExt eqr h1
          · simp only [List.mem_singleton] at h2; subst h2; exact Dedukti.Theory.Extends.refl _ },
        Dedukti.Theory.Extends.refl _, fun _ h => h, fun hpm _ => hpm⟩
  | assertNeq _ _ _ _ _ =>
      exact ⟨{ u with storeOk := storeOk_setLastOut u.storeOk }, Dedukti.Theory.Extends.refl _, fun _ h => h, fun hpm _ => hpm⟩
  | infer _ _ _ =>
      exact ⟨{ u with storeOk := storeOk_setLastOut u.storeOk }, Dedukti.Theory.Extends.refl _, fun _ h => h, fun hpm _ => hpm⟩

/-- **Headline Theorem 1 (Unconditional Obligation & Erased-Conversion Extraction)**:
    For *every* reachable document trace — with **zero** confluence, subject-reduction,
    cancellability, or left-linearity assumptions — extracts the exact semantic environment,
    store bijection, `TheoryNoKind`, every rule's algebraic/RHS-bound/obligation ledger and
    staged preservation witness, and `ErasedConv` for every `#ASSERT t == u`. -/
theorem deduktiKernel_unconditional_obligations {cmds store}
    (htr : DeduktiTrace cmds store) : Nonempty (UncondState store) := by
  induction htr with
  | nil =>
      exact ⟨{
        env := DeduktiEnv.empty, storeOk := storeOk_empty,
        canonical := (fun _ h => nomatch h),
        noKindEnv := ⟨(fun _ _ h => by cases h), (fun _ h => nomatch h)⟩,
        symNoKind := (fun _ h => nomatch h),
        stageBound := (fun _ h => nomatch h),
        admittedProv := [], pendingProv := [],
        provMatch := rfl, pendMatch := rfl,
        provExt := (fun _ h => nomatch h),
        erasedEqs := [], erasedExt := (fun _ h => nomatch h) }⟩
  | snoc _ hst ih =>
      obtain ⟨u⟩ := ih
      obtain ⟨u', _, _, _⟩ := uncond_step u hst
      exact ⟨u'⟩

/-- **Headline Theorem 5 (Transactional Sealing of `checked-group`)**:
    Whenever a rule group is open (`env.pendingGroup = some pg`), NO non-group command
    (`init`, `regMod`, `require`, `decl`, `defn`, `thm`, `defInfer`, `thmInfer`, `rule`,
    `beginRules`, `assertTy`, `assertEq`, `assertNeq`, `infer`) can step; `dk/step-rule` can only
    pop the exact head pre-checked rule of `pg`; and `dk/end-rules` can only fire once `pg = []`. -/
theorem deduktiKernel_group_sealed {env s pg cmd s'}
    (hS : StoreOk env s) (hpg : env.pendingGroup = some pg)
    (hst : DeduktiStep s cmd s') :
    (∃ pc h ps rhs rest rr rrRest,
      cmd = .stepRule pc h ps rhs rest ∧ pg = rr :: rrRest ∧
      rr.raw = .app "rdef" [pc, .app "sp" [h, ps], rhs] ∧
      rest = mkTList (rrRest.map RuleRecord.raw)) ∨
    (cmd = .endRules ∧ pg = []) := by
  have hmem : s (.app "checked-group" [.app "ok" [], mkTList (pg.map RuleRecord.raw)]) :=
    hS.checkedGroup_iff.mpr ⟨rfl, pg, hpg, rfl⟩
  cases hst with
  | init _ hno | regMod _ hno _ | require _ hno _ | decl _ _ _ hno _ _ | defn _ _ _ hno _ _ _
  | thm _ _ _ hno _ _ _ | defInfer _ _ _ hno _ _ _ | thmInfer _ _ _ hno _ _ _
  | rule _ _ hno _ _ _ | beginRules _ _ hno _
  | assertTy _ hno _ _ | assertEq _ hno _ _ _ | assertNeq _ hno _ _ _ | infer _ hno _ =>
      exact (hno _ hmem).elim
  | stepRule _ hcg _ _ =>
      obtain ⟨_, pg', hpg', heq⟩ := hS.checkedGroup_iff.mp hcg
      rw [hpg] at hpg'; cases Option.some.inj hpg'
      cases pg with
      | nil => exact absurd (TCalcSpec.Term.app.inj heq).1 (by decide)
      | cons rr rrRest =>
          simp only [List.map_cons, mkTList] at heq
          injection heq with _ ha
          exact Or.inl ⟨_, _, _, _, _, rr, rrRest, rfl, rfl,
            (List.cons.inj ha).1.symm, (List.cons.inj (List.cons.inj ha).2).1⟩
  | endRules _ hcg =>
      obtain ⟨_, pg', hpg', heq⟩ := hS.checkedGroup_iff.mp hcg
      rw [hpg] at hpg'; cases Option.some.inj hpg'
      cases pg with
      | nil => exact Or.inr ⟨rfl, rfl⟩
      | cons _ _ => exact absurd (TCalcSpec.Term.app.inj heq).1 (by decide)

/-- Every non-`dk/init` `DeduktiStep` leaves `profile cur p` facts unchanged. -/
private theorem step_profile_iff_of_ne_init {s cmd s'}
    (hst : DeduktiStep s cmd s') (hne : ∀ prof, cmd ≠ .init prof) (p : TTerm) :
    s' (.app "profile" [.app "cur" [], p]) ↔ s (.app "profile" [.app "cur" [], p]) := by
  cases hst with
  | init _ _ => exact (hne _ rfl).elim
  | regMod _ _ _ | beginRules _ _ _ _ =>
      exact ⟨fun h => h.elim (fun h1 => absurd (TCalcSpec.Term.app.inj h1).1 (by decide)) id, Or.inr⟩
  | require _ _ _ | assertTy _ _ _ _ | assertEq _ _ _ _ _ | assertNeq _ _ _ _ _ | infer _ _ _ =>
      exact ⟨fun h => h.elim (fun h1 => absurd (TCalcSpec.Term.app.inj h1).1 (by decide)) And.left,
        fun h => Or.inr ⟨h, fun _ heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩⟩
  | rule _ _ _ _ _ _ =>
      exact ⟨fun h => h.elim (fun h1 => absurd (TCalcSpec.Term.app.inj h1).1 (by decide)) And.left,
        fun h => Or.inr ⟨h, fun heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩⟩
  | stepRule _ _ _ _ =>
      exact ⟨fun h => by
          rcases h with h1 | h1 | ⟨⟨h1, _⟩, _⟩
          · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
          · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
          · exact h1,
        fun h => Or.inr (Or.inr ⟨⟨h, fun heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩,
          fun heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩)⟩
  | endRules _ _ =>
      exact ⟨fun h => h.elim (fun h1 => absurd (TCalcSpec.Term.app.inj h1).1 (by decide)) (fun x => x.1.1),
        fun h => Or.inr ⟨⟨h, fun heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩,
          fun _ heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩⟩
  | decl _ _ _ _ _ _ | defn _ _ _ _ _ _ _ | thm _ _ _ _ _ _ _ =>
      exact ⟨fun h => by
          rcases h with h1 | h1 | h1 | h1 | h1 | h1
          · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
          · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
          · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
          · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
          · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
          · exact h1,
        fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))⟩
  | defInfer _ _ _ _ _ _ _ | thmInfer _ _ _ _ _ _ _ =>
      exact ⟨fun h => by
          rcases h with h1 | ⟨h1, _⟩
          · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
          · rcases h1 with h2 | h2 | h2 | h2 | h2 | h2
            · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
            · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
            · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
            · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
            · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
            · exact h2,
        fun h => Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))),
          fun _ heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩⟩

/-- **Headline Theorem 6 (`dk/init` Fires At Most Once, First)**:
    Every reachable trace from `emptyStore` is either empty (uninitialized, with no `profile`
    fact) or starts with a unique `.init prof` at index `0`, preserves `profile cur prof`
    throughout, and contains no subsequent `.init` command. -/
theorem deduktiKernel_init_once_first {cmds store} (htr : DeduktiTrace cmds store) :
    (cmds = [] ∧ ∀ p, ¬ store (.app "profile" [.app "cur" [], p])) ∨
    (∃ prof rest, cmds = .init prof :: rest ∧
      store (.app "profile" [.app "cur" [], prof]) ∧
      ∀ c ∈ rest, ∀ p, c ≠ .init p) := by
  have hreq : ∀ {s cmd s'}, DeduktiStep s cmd s' → (∀ prof, cmd ≠ .init prof) →
      ∃ pcur, s (.app "profile" [.app "cur" [], pcur]) := by
    intro s cmd s' hst hne
    cases hst with
    | init _ _ => exact (hne _ rfl).elim
    | regMod hp _ _ | require hp _ _ | decl hp _ _ _ _ _ | defn hp _ _ _ _ _ _
    | thm hp _ _ _ _ _ _ | defInfer hp _ _ _ _ _ _ | thmInfer hp _ _ _ _ _ _
    | rule hp _ _ _ _ _ | beginRules hp _ _ _ | stepRule hp _ _ _ | endRules hp _
    | assertTy hp _ _ _ | assertEq hp _ _ _ _ | assertNeq hp _ _ _ _ | infer hp _ _ =>
        exact hp
  induction htr with
  | nil => exact Or.inl ⟨rfl, fun _ h => h⟩
  | @snoc pre s0 cmd s1 _ hst ih =>
      rcases ih with ⟨rfl, hno⟩ | ⟨prof, rest, rfl, hprof, hnore⟩
      · cases cmd with
        | init prof =>
            cases hst with
            | init _ _ => exact Or.inr ⟨prof, [], rfl, Or.inl rfl, fun _ hm => nomatch hm⟩
        | _ =>
            obtain ⟨pcur, hpcur⟩ := hreq hst (fun _ h => by cases h)
            exact (hno pcur hpcur).elim
      · have hne : ∀ p, cmd ≠ .init p := by
          intro p heq; subst heq
          cases hst with
          | init habs _ => exact habs prof hprof
        refine Or.inr ⟨prof, rest ++ [cmd], rfl,
          (step_profile_iff_of_ne_init hst hne prof).mpr hprof, fun c hc p => ?_⟩
        rcases List.mem_append.mp hc with h | h
        · exact hnore c h p
        · cases List.mem_singleton.mp h; exact hne p

/-! ## Section 3: Uncircular Staged Subject Reduction & General Trace Soundness -/

/-- Verified positive judgment recorded across a trace (monotone into the final theory!). -/
inductive VerifiedPositive where
  | thm (m c : TTerm) (et eT : LF.Term)
  | assertTy (m : TTerm) (et eT : LF.Term)
  | assertEq (m : TTerm) (et eT1 eu eT2 : LF.Term)
  | inferred (m : TTerm) (et eT : LF.Term)

def VerifiedPositive.Holds (p : Profile) (θ : Theory) : VerifiedPositive → Prop
  | .thm _ _ et eT => HasType p θ [] et eT
  | .assertTy _ et eT => HasType p θ [] et eT
  | .assertEq _ et eT1 eu eT2 => HasType p θ [] et eT1 ∧ HasType p θ [] eu eT2 ∧ Conv θ et eu
  | .inferred _ et eT => HasType p θ [] et eT

theorem VerifiedPositive.mono {p₁ p₂ : Profile} {θ₁ θ₂ : Theory} {q : VerifiedPositive}
    (hp : p₁ ⊑ p₂) (hθ : θ₁.Extends θ₂) (h : q.Holds p₁ θ₁) : q.Holds p₂ θ₂ := by
  cases q with
  | thm | assertTy | inferred => exact h.mono hp hθ
  | assertEq => exact ⟨h.1.mono hp hθ, h.2.1.mono hp hθ, Dedukti.Conv.mono hθ h.2.2⟩

/-- Lift any `VerifiedPositive.Holds` directly to Tier-0 `Adequacy.Dedukti` (`Mettapedia.Logic.TierZero.Scoped.Derives`
    AND verified `checkGraph = true` DAG certificate!). -/
theorem VerifiedPositive.toTierZero {p : Profile} {sig : Sig} {rs : List RewriteRule}
    {q : VerifiedPositive} (h : q.Holds p (Theory.ofSig sig rs)) :
    match q with
    | .thm _ _ et eT | .assertTy _ et eT | .inferred _ et eT =>
        Mettapedia.Logic.TierZero.Scoped.Derives (Mettapedia.Logic.TierZero.Adequacy.Dedukti.theory p sig rs) [] ([], .typing et eT) ∧
        ∃ g root, checkGraph (T := Mettapedia.Logic.TierZero.Adequacy.Dedukti.theory p sig rs) [] g root ([], .typing et eT) = true
    | .assertEq _ et eT1 eu eT2 =>
        Mettapedia.Logic.TierZero.Scoped.Derives (Mettapedia.Logic.TierZero.Adequacy.Dedukti.theory p sig rs) [] ([], .typing et eT1) ∧
        Mettapedia.Logic.TierZero.Scoped.Derives (Mettapedia.Logic.TierZero.Adequacy.Dedukti.theory p sig rs) [] ([], .typing eu eT2) ∧
        Mettapedia.Logic.TierZero.Scoped.Derives (Mettapedia.Logic.TierZero.Adequacy.Dedukti.theory p sig rs) [] ([], .convert et eu) ∧
        ∃ g root, checkGraph (T := Mettapedia.Logic.TierZero.Adequacy.Dedukti.theory p sig rs) [] g root ([], .convert et eu) = true := by
  cases q with
  | thm _ _ et eT | assertTy _ et eT | inferred _ et eT =>
      exact ⟨(Mettapedia.Logic.TierZero.Adequacy.Dedukti.derives_iff (goal := .typing et eT)).mpr h,
             (Mettapedia.Logic.TierZero.Adequacy.Dedukti.dag_iff p sig rs [] (.typing et eT)).mpr h⟩
  | assertEq _ et eT1 eu eT2 =>
      exact ⟨(Mettapedia.Logic.TierZero.Adequacy.Dedukti.derives_iff (goal := .typing et eT1)).mpr h.1,
             (Mettapedia.Logic.TierZero.Adequacy.Dedukti.derives_iff (goal := .typing eu eT2)).mpr h.2.1,
             (Mettapedia.Logic.TierZero.Adequacy.Dedukti.derives_iff (goal := .convert et eu)).mpr h.2.2,
             (Mettapedia.Logic.TierZero.Adequacy.Dedukti.dag_iff p sig rs [] (.convert et eu)).mpr h.2.2⟩

/-- Verified `#ASSERTNOT` snapshot judgment (`¬ Conv` holds in the snapshot theory `snap.toTheory`
    active when the assertion ran). -/
structure VerifiedNeg where
  snap : DeduktiEnv
  m    : TTerm
  et   : LF.Term
  eT1  : LF.Term
  eu   : LF.Term
  eT2  : LF.Term
  ht   : HasType snap.toProfile snap.toTheory [] et eT1
  hu   : HasType snap.toProfile snap.toTheory [] eu eT2
  hneq : snap.toTheory.Orthogonal → ¬ Conv snap.toTheory et eu

/-- Exact **per-rule** obligation in an ambient theory `θ` (never asks for static cancellation,
    never asks for `CancellableN` on unused `k-inj` symbols, never asks for `BetaNormalizing`
    when `hasFunEqHyp = false`, never asks for `SortDisjoint` when `hasCrossSortAssign = false`,
    and only asks for direct preservation if the rule itself is non-left-linear, uses `ULam`,
    or was checked before a `coc` profile switch). -/
def PrefixRuleOblig (env : DeduktiEnv) (pv : RuleProvenance) : Prop :=
  (∀ cn ∈ pv.rr.cancelledInjHeads, CancellableN env.toTheory cn.1 cn.2) ∧
  (pv.rr.hasCrossSortAssign = true → SortDisjoint env.toProfile env.toTheory) ∧
  (pv.rr.hasFunEqHyp = true →
    (∀ r, env.toTheory.rule r → (patternVars r.lhs).Nodup) ∧
    SubjectReductionSub env.toProfile env.toTheory (fun _ => True) ∧
    BetaNormalizing env.toProfile env.toTheory) ∧
  ((¬ (pv.preEnv.allLeftLinear ∧ pv.preEnv.allTransparentNoULam ∧
       noULam pv.rr.rhs = true ∧ env.toProfile = pv.preEnv.toProfile)) →
    ∀ σ Γ T, WellFormedCtx env.toProfile env.toTheory Γ →
      HasType env.toProfile env.toTheory Γ (inst σ pv.rr.lhsLF) T →
      HasType env.toProfile env.toTheory Γ (inst σ pv.rr.erhs) T)

/-- **Core Uncircular Staged Subject Reduction**: given `FormedSignature` and `TypedBodies` on
    `env`, strong induction on `stage = 0 .. env.nextStage + 1` via `typePreservation_sub` proves
    full `SubjectReductionSub env.toProfile env.toTheory (fun _ => True)` using ONLY each rule's
    strictly-earlier-stage `RuleSemWitness` and exact `PrefixRuleOblig` (discharging all
    `cancelledStaticHeads` automatically via `DeduktiEnv.static_not_defines`!). -/
theorem sr_of_staged_witnesses {store} (u : UncondState store)
    (hcr : Confluent (Step u.env.toTheory))
    (hcrPre : ∀ pv ∈ u.admittedProv, Confluent (Step pv.preEnv.toTheory))
    (hform : u.env.toTheory.FormedSignature u.env.toProfile)
    (hbod : u.env.toTheory.TypedBodies u.env.toProfile)
    (hob : ∀ pv ∈ u.admittedProv, PrefixRuleOblig u.env pv) :
    SubjectReductionSub u.env.toProfile u.env.toTheory (fun _ => True) := by
  have hstage : ∀ k : Nat,
      SubjectReductionSub u.env.toProfile u.env.toTheory
        (fun r => ∃ pv ∈ u.admittedProv, pv.rr.lfRule = r ∧ pv.rr.stage < k) := by
    intro k
    induction k with
    | zero =>
        exact typePreservation_sub hcr u.env.headed u.env.closedBodies u.env.closedTypes
          hform hbod (fun _ _ _ _ _ ⟨_, _, _, hlt⟩ => (Nat.not_lt_zero _ hlt).elim)
    | succ k ih =>
        refine typePreservation_sub hcr u.env.headed u.env.closedBodies u.env.closedTypes
          hform hbod (fun r σ Γ T _ hP hwf ht => ?_)
        obtain ⟨pv, hpv, rfl, hlt⟩ := hP
        obtain ⟨hinj, hcs, hfunEq, hfallback⟩ := hob pv hpv
        by_cases hgood : pv.preEnv.allLeftLinear ∧ pv.preEnv.allTransparentNoULam ∧
            noULam pv.rr.rhs = true ∧ u.env.toProfile = pv.preEnv.toProfile
        · obtain ⟨hll, hnu, hnuRhs, hpeq⟩ := hgood
          obtain ⟨hpreExt, hpreSub, hpreSym⟩ := u.provExt pv (List.mem_append_left _ hpv)
          have hPpre : ∀ r', pv.preEnv.toTheory.rule r' →
              ∃ pv' ∈ u.admittedProv, pv'.rr.lfRule = r' ∧ pv'.rr.stage < k := by
            intro r' hr'
            obtain ⟨rr', hrr', rfl⟩ := List.mem_map.mp hr'
            have hmemAll : rr' ∈ u.env.allRules := hpreSub rr' hrr'
            rw [← u.provMatch] at hmemAll
            obtain ⟨pv', hpv', hrrEq⟩ := List.mem_map.mp hmemAll
            have hlt' : pv'.rr.stage < pv.rr.stage := hrrEq ▸ pv.preLt rr' hrr'
            exact ⟨pv', hpv', hrrEq ▸ rfl, by omega⟩
          have hstatNotDef : ∀ cn ∈ pv.rr.cancelledStaticHeads, ¬ u.env.toTheory.Defines cn.1 := by
            intro cn hcn
            obtain ⟨e, he, hen, hst⟩ := pv.staticOk cn hcn
            obtain ⟨e', he', hen', hst', _⟩ := hpreSym e he
            rw [← hen, ← hen']; exact u.env.static_not_defines he' (hst'.trans hst)
          exact pv.wit hll hnu (hcrPre pv hpv) hpeq hpreExt hPpre hcr u.env.leftAlgebraic
            u.env.closedBodies u.env.closedTypes hform u.noKindEnv ih hwf hnuRhs
            ⟨hstatNotDef, hinj, hcs, hfunEq⟩ ht
        · exact hfallback hgood σ Γ T hwf ht
  intro Γ s t T hwf ht hst
  refine hstage (u.env.nextStage + 1) hwf ht ?_
  cases hst with
  | inContext ctx rs =>
      refine .inContext ctx ?_
      cases rs with
      | beta => exact .beta _ _ _
      | delta hd => exact .delta hd
      | @rule r σ hr _ =>
          obtain ⟨rr, hrr, rfl⟩ := List.mem_map.mp hr
          have hmem := hrr; rw [← u.provMatch] at hmem
          obtain ⟨pv, hpv, hrrEq⟩ := List.mem_map.mp hmem
          have hsb := u.stageBound rr hrr
          have hlt : pv.rr.stage < u.env.nextStage + 1 := by
            rw [hrrEq]; cases hpg : u.env.pendingGroup <;> simp only [hpg] at hsb <;> omega
          exact .rule σ hr ⟨pv, hpv, hrrEq ▸ rfl, hlt⟩

/-- Lift `SubjectReductionSub p θ (fun _ => True)` to `WellFormedCtx`-guarded `Step`. -/
theorem srSub_step {p θ Γ s t T}
    (hsr : SubjectReductionSub p θ (fun _ => True))
    (hwf : WellFormedCtx p θ Γ) (ht : HasType p θ Γ s T) (hst : Step θ s t) :
    HasType p θ Γ t T :=
  hsr hwf ht (StepSub.of_step hst)

private theorem eq_srt_kind_of_toLFTerm? {T : TTerm} (h : toLFTerm? 0 [] T = some (.srt .kind)) :
    T = .app "Srt" [.app "kind" []] := by
  have he := elab_of_toLFTerm? h
  have hgo : ∀ {u e}, Elab 0 [] u e → e = .srt .kind → u = .app "Srt" [.app "kind" []] := by
    intro u e hu heq
    cases hu <;> first | rfl | cases heq
  exact hgo he rfl

private theorem subProfile_init (op : Option TTerm) (prof : TTerm) (h : op = none) :
    toProfile op ⊑ toProfile (some prof) := by
  subst h; dsimp only [toProfile]; split
  · exact ⟨fun _ _ ax => ax,
           fun r hr => by
             simp only [LFProfile.standardLF, cocProfile, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
             rcases hr with rfl | rfl
             · exact Or.inl rfl
             · exact Or.inr (Or.inl rfl)⟩
  · exact Subsumed.refl _

/-- Syntactic condition: no `dk/init` appears after any `dk/rule`, `dk/begin-rules`, or `dk/step-rule`. -/
def InitBeforeRules (cmds : List DeduktiCmd) : Prop :=
  ∀ pre p0 suf, cmds = pre ++ .init p0 :: suf →
    ∀ c ∈ pre, match c with
      | .rule _ _ _ _ _ | .beginRules _ _ | .stepRule _ _ _ _ _ => False
      | _ => True

/-- `InitBeforeRules` follows unconditionally from reachability via `deduktiKernel_init_once_first`. -/
theorem initBeforeRules_of_trace {cmds store} (htr : DeduktiTrace cmds store) :
    InitBeforeRules cmds := by
  intro pre p0 suf heq c hc
  rcases deduktiKernel_init_once_first htr with ⟨rfl, _⟩ | ⟨prof, rest, hcs, _, hnore⟩
  · exact absurd heq (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)).symm
  · rw [hcs] at heq
    cases pre with
    | nil => cases hc
    | cons x xs =>
        injection heq with _ htl
        have hmem : .init p0 ∈ rest := by
          rw [htl]; exact List.mem_append_right _ List.mem_cons_self
        exact (hnore _ hmem p0 rfl).elim

private theorem no_rules_or_group_of_cmds {cmds s} (htr : DeduktiTrace cmds s)
    (h : ∀ c ∈ cmds, match c with
      | .rule _ _ _ _ _ | .beginRules _ _ | .stepRule _ _ _ _ _ => False
      | _ => True) :
    (∀ h' rs, s (.app "sym-rules" [h', rs]) → rs = .app "nil" []) ∧
    (∀ k g, ¬ s (.app "checked-group" [k, g])) := by
  induction htr with
  | nil => exact ⟨fun _ _ hx => hx.elim, fun _ _ hx => hx.elim⟩
  | @snoc pre s0 cmd s1 _ hst ih =>
      obtain ⟨hr, hg⟩ := ih (fun c hc => h c (List.mem_append_left _ hc))
      have hc1 := h cmd (List.mem_append_right _ List.mem_cons_self)
      cases hst with
      | rule _ _ _ _ _ _ | beginRules _ _ _ _ | stepRule _ _ _ _ => exact hc1.elim
      | init _ _ | regMod _ _ _ | require _ _ _ | endRules _ _ | assertTy _ _ _ _ | assertEq _ _ _ _ _
      | assertNeq _ _ _ _ _ | infer _ _ _ =>
          refine ⟨fun h' rs hm => hr h' rs ?_, fun k g hm => hg k g ?_⟩ <;>
            (simp only [insertFact, removeFact, setLastOut] at hm; rcases hm with h1 | h1 <;>
              first | exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide) | exact h1 | exact h1.1 | exact h1.1.1)
      | decl _ _ _ _ _ _ | defn _ _ _ _ _ _ _ | thm _ _ _ _ _ _ _ =>
          refine ⟨fun h' rs hm => ?_, fun k g hm => ?_⟩
          · rcases hm with h1 | h1 | h1 | h1 | h1 | h1
            · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
            · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
            · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
            · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
            · injection h1 with _ ha; injection ha with _ htl; exact (List.cons.inj htl).1
            · exact hr _ _ h1
          · rcases hm with h1 | h1 | h1 | h1 | h1 | h1
            · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
            · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
            · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
            · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
            · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
            · exact hg _ _ h1
      | defInfer _ _ _ _ _ _ _ | thmInfer _ _ _ _ _ _ _ =>
          refine ⟨fun h' rs hm => ?_, fun k g hm => ?_⟩
          · rcases hm with h1 | ⟨h1, _⟩
            · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
            · rcases h1 with h2 | h2 | h2 | h2 | h2 | h2
              · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
              · injection h2 with _ ha; injection ha with _ htl; exact (List.cons.inj htl).1
              · exact hr _ _ h2
          · rcases hm with h1 | ⟨h1, _⟩
            · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
            · rcases h1 with h2 | h2 | h2 | h2 | h2 | h2
              · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
              · exact hg _ _ h2

private theorem typed_conv_b_tt_inv_body {env : DeduktiEnv} {store : TTerm → Prop}
    (hS : StoreOk env store) {T1 T2 t u : TTerm}
    (hd : SDerivable (DeduktiTheory store) [] (.app "typed-conv-b" [T1, T2, t, u, .app "tt" []])) :
    SDerivable (DeduktiTheory store) [] (.app "conv-b" [t, u, .app "tt" []]) := by
  have honly : (dkRulesPart2 ++ dkRulesPart3 ++ dkRulesPart4 ++ dkRulesPart5 ++ dkRulesPart6a ++
      dkRulesPart6b.drop 3).all (fun r => r.kind != .infer ||
        match r.concls with
        | [.app h _] => h != "typed-conv-b" && h != "tcb-after" && h != "@apply"
        | _ => false) = true := by decide +kernel
  let M : List (String × TTerm) → TTerm → Prop := fun Γ j =>
    match j with
    | .app h args =>
        if h = "typed-conv-b" then
          match args with
          | [_, _, a, b, r] =>
              r = .app "tt" [] → SDerivable (DeduktiTheory store) Γ (.app "conv-b" [a, b, .app "tt" []])
          | _ => True
        else if h = "tcb-after" then
          match args with
          | [_, a, b, r] =>
              r = .app "tt" [] → SDerivable (DeduktiTheory store) Γ (.app "conv-b" [a, b, .app "tt" []])
          | _ => True
        else True
    | _ => True
  suffices h : M [] (.app "typed-conv-b" [T1, T2, t, u, .app "tt" []]) from h rfl
  refine dk_strong_ind M
    (fun _ _ _ hc hm => by
      rcases hc _ hm with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
        simp [M])
    (fun _ _ _ hsa => by
      obtain ⟨_, _, _, rfl, hmem⟩ := hS.only_tables hsa
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [M])
    (fun Γ r inst _ hrm hi hprems => ?_) ctxOnlyFamHeads_nil hd
  cases inst with
  | mk prems concl =>
    by_cases hm3 : r ∈ dkRulesPart6b.take 3
    · obtain ⟨c, τ, _, _, hconcls, _, hpi, hceq⟩ := hi
      simp only [dkRulesPart6b, List.take_succ_cons, List.take_zero, List.mem_cons,
        List.not_mem_nil, or_false] at hm3
      rcases hm3 with rfl | rfl | rfl
      · cases hconcls; dsimp only at hceq; rw [hceq]
        simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map, M, ↓reduceIte]
        intro hreq
        obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
        obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
        have h2 := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
        simp only [String.reduceEq, List.map, M, ↓reduceIte] at h2
        exact h2 hreq
      · cases hconcls; dsimp only at hceq; rw [hceq]
        simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map, M, ↓reduceIte]
        intro hreq; exact absurd (TCalcSpec.Term.app.inj hreq).1 (by decide)
      · cases hconcls; dsimp only at hceq; rw [hceq]
        simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map, M, ↓reduceIte]
        intro hreq
        obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
        have h1 := (hprems _ List.mem_cons_self).1
        dsimp only [List.map] at h1
        rwa [hreq] at h1
    · obtain ⟨c, τ, _, hkind, hconcls, _, _, hceq⟩ := hi
      have hmemO : r ∈ dkRulesPart2 ++ dkRulesPart3 ++ dkRulesPart4 ++ dkRulesPart5 ++
          dkRulesPart6a ++ dkRulesPart6b.drop 3 := by
        simp only [dkRules, List.mem_append] at hrm ⊢
        rcases hrm with ((((h2 | h3) | h4) | h5) | h6a) | h6b
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h2))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h4)))
        · exact Or.inl (Or.inl (Or.inr h5))
        · exact Or.inl (Or.inr h6a)
        · exact Or.inr ((List.mem_append.mp ((List.take_append_drop 3 dkRulesPart6b).symm ▸ h6b)).resolve_left hm3)
      have hok := List.all_eq_true.mp honly r hmemO
      rw [hkind, hconcls] at hok; cases c with
      | app h _ =>
          simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
          rw [hceq, hoSW_app_of_ne hok.2]
          simp [M, hok.1.1, hok.1.2]
      | _ => simp at hok

private theorem step_profile_sub {env env' s cmd s'}
    (hS : StoreOk env s) (hS' : StoreOk env' s') (hst : DeduktiStep s cmd s') :
    env.toProfile ⊑ env'.toProfile := by
  have eqProf : (∀ p, s' (.app "profile" [.app "cur" [], p]) ↔ s (.app "profile" [.app "cur" [], p])) →
      env.toProfile ⊑ env'.toProfile := by
    intro hiff
    have hpe : env'.profile = env.profile := by
      cases hp : env.profile with
      | none =>
          cases hp' : env'.profile with
          | none => rfl
          | some p =>
              have := (hS.profile_iff.mp ((hiff p).mp (hS'.profile_iff.mpr ⟨rfl, hp'⟩))).2
              rw [hp] at this; cases this
      | some p =>
          exact (hS'.profile_iff.mp ((hiff p).mpr (hS.profile_iff.mpr ⟨rfl, hp⟩))).2
    rw [DeduktiEnv.toProfile, DeduktiEnv.toProfile, hpe]; exact Subsumed.refl _
  cases cmd with
  | init prof =>
      cases hst with
      | init habs _ =>
          have hp0 : env.profile = none := by
            cases hp : env.profile with
            | none => rfl
            | some p => exact (habs p (hS.profile_iff.mpr ⟨rfl, hp⟩)).elim
          have hp1 : env'.profile = some prof := (hS'.profile_iff.mp (Or.inl rfl)).2
          show toProfile env.profile ⊑ toProfile env'.profile
          rw [hp1]; exact subProfile_init _ _ hp0
  | _ => exact eqProf (step_profile_iff_of_ne_init hst (fun _ h => by cases h))

private theorem general_soundness_core {cmds store}
    (htr : DeduktiTrace cmds store)
    (hhyp : ∀ {pre s}, DeduktiTrace pre s → (∃ suf, cmds = pre ++ suf) →
      ∀ u : UncondState s, (InitBeforeRules pre → u.profilesMatch) →
        u.env.allLeftLinear ∧
        u.env.allTransparentNoULam ∧
        Confluent (Step u.env.toTheory) ∧
        (∀ pv ∈ u.admittedProv, Confluent (Step pv.preEnv.toTheory)) ∧
        (∀ pv ∈ u.admittedProv, PrefixRuleOblig u.env pv))
    (hnuQ : ∀ c ∈ cmds, match c with
      | .thm _ _ T t _ => noULam T = true ∧ noULam t = true
      | .thmInfer _ _ t _ _ => noULam t = true
      | .assertTy _ T t => noULam T = true ∧ noULam t = true
      | .assertEq _ t _ u _ => noULam t = true ∧ noULam u = true
      | .assertNeq _ t _ u _ => noULam t = true ∧ noULam u = true
      | .infer _ t _ => noULam t = true
      | _ => True) :
    ∃ (u : UncondState store) (pos : List VerifiedPositive) (negs : List VerifiedNeg),
      (InitBeforeRules cmds → u.profilesMatch) ∧
      u.env.toTheory.FormedSignature u.env.toProfile ∧
      u.env.toTheory.TypedBodies u.env.toProfile ∧
      SubjectReductionSub u.env.toProfile u.env.toTheory (fun _ => True) ∧
      (∀ q ∈ pos, q.Holds u.env.toProfile u.env.toTheory) ∧
      (∀ q ∈ pos, match q with
        | .thm _ _ et eT | .assertTy _ et eT | .inferred _ et eT =>
            Mettapedia.Logic.TierZero.Scoped.Derives (Mettapedia.Logic.TierZero.Adequacy.Dedukti.theory u.env.toProfile u.env.toSig u.env.toRules) [] ([], .typing et eT) ∧
            ∃ g root, checkGraph (T := Mettapedia.Logic.TierZero.Adequacy.Dedukti.theory u.env.toProfile u.env.toSig u.env.toRules)
              [] g root ([], .typing et eT) = true
        | .assertEq _ et _ eu _ =>
            Mettapedia.Logic.TierZero.Scoped.Derives (Mettapedia.Logic.TierZero.Adequacy.Dedukti.theory u.env.toProfile u.env.toSig u.env.toRules) [] ([], .convert et eu) ∧
            ∃ g root, checkGraph (T := Mettapedia.Logic.TierZero.Adequacy.Dedukti.theory u.env.toProfile u.env.toSig u.env.toRules)
              [] g root ([], .convert et eu) = true) ∧
      (∀ ng ∈ negs, ng.snap.toTheory.Extends u.env.toTheory ∧
        (ng.snap.toTheory.Orthogonal → ¬ Conv ng.snap.toTheory ng.et ng.eu)) := by
  induction htr with
  | nil =>
      let u0 : UncondState emptyStore := {
        env := DeduktiEnv.empty, storeOk := storeOk_empty,
        canonical := (fun _ h => nomatch h),
        noKindEnv := ⟨(fun _ _ h => by cases h), (fun _ h => nomatch h)⟩,
        symNoKind := (fun _ h => nomatch h),
        stageBound := (fun _ h => nomatch h),
        admittedProv := [], pendingProv := [],
        provMatch := rfl, pendMatch := rfl,
        provExt := (fun _ h => nomatch h),
        erasedEqs := [], erasedExt := (fun _ h => nomatch h) }
      have hcr0 : Confluent (Step u0.env.toTheory) :=
        confluent_of_no_rule u0.env.closedBodies (fun _ h => nomatch h)
      refine ⟨u0, [], [], (fun _ _ h => nomatch h),
        (fun _ _ h => by cases h), (fun _ _ _ h => by cases h),
        typePreservation_sub hcr0 u0.env.headed u0.env.closedBodies u0.env.closedTypes
          (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ _ _ h => nomatch h),
        (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | @snoc pre s cmd s' htrPre hst ih =>
      have hhypPre : ∀ {p0 s0}, DeduktiTrace p0 s0 → (∃ suf, pre = p0 ++ suf) →
          ∀ u : UncondState s0, (InitBeforeRules p0 → u.profilesMatch) →
            u.env.allLeftLinear ∧ u.env.allTransparentNoULam ∧ Confluent (Step u.env.toTheory) ∧
            (∀ pv ∈ u.admittedProv, Confluent (Step pv.preEnv.toTheory)) ∧
            (∀ pv ∈ u.admittedProv, PrefixRuleOblig u.env pv) := by
        intro p0 s0 htp ⟨suf, hpe⟩ u0 hpm0
        exact hhyp htp ⟨suf ++ [cmd], by rw [hpe, List.append_assoc]⟩ u0 hpm0
      have hnuQPre : ∀ c ∈ pre, _ := fun c hc => hnuQ c (List.mem_append_left _ hc)
      obtain ⟨u, pos, negs, hpmU, hform, hbod, hsr, hpos, _, hnegs⟩ := ih hhypPre hnuQPre
      obtain ⟨hll, hnu, hcr, _, _⟩ := hhyp htrPre ⟨[cmd], rfl⟩ u hpmU
      obtain ⟨u', hext, _, hpmStep⟩ := uncond_step u hst
      have hpmU' : InitBeforeRules (pre ++ [cmd]) → u'.profilesMatch := fun hibr => by
        have hibrPre : InitBeforeRules pre := fun p1 p0 sf heq =>
          hibr p1 p0 (sf ++ [cmd]) (by rw [heq, List.append_assoc]; rfl)
        refine hpmStep (hpmU hibrPre) (fun p0 hcmd => ?_)
        have hno := hibr pre p0 [] (by simp [hcmd])
        obtain ⟨hr0, hg0⟩ := no_rules_or_group_of_cmds htrPre hno
        have hall : u.env.allRules = [] := by
          cases h : u.env.allRules with
          | nil => rfl
          | cons r _ =>
              obtain ⟨e, he, _, _, hre⟩ := u.env.allRulesHead r (h ▸ List.mem_cons_self)
              have hnil := hr0 _ _ (u.storeOk.symRules_iff.mpr ⟨e, he, rfl, rfl⟩)
              cases er : e.rules with
              | nil => rw [er] at hre; cases hre
              | cons _ _ => rw [er] at hnil; exact absurd (TCalcSpec.Term.app.inj hnil).1 (by decide)
        have hpg : u.env.pendingGroup = none := by
          cases hp : u.env.pendingGroup with
          | none => rfl
          | some pg => exact (hg0 _ _ (u.storeOk.checkedGroup_iff.mpr ⟨rfl, pg, hp, rfl⟩)).elim
        exact ⟨List.map_eq_nil_iff.mp (u.provMatch.trans hall), by have := u.pendMatch; rwa [hpg] at this⟩
      obtain ⟨hll', hnu', hcr', hcrPre', hob'⟩ := hhyp (htrPre.snoc hst) ⟨[], by simp⟩ u' hpmU'
      have hpDisj : u.env.toProfile = LFProfile.standardLF ∨ u.env.toProfile = cocProfile :=
        toProfile_eq_std_or_coc u.env.profile
      have hfun : Functional u.env.toProfile := toProfile_functional u.env.profile
      have hkind : u.env.toProfile.sortAxiom .kind = none := by
        unfold DeduktiEnv.toProfile; rw [toProfile_sortAxiom]; rfl
      have hsortTop : ∀ top, u.env.toProfile.sortAxiom top = none → top = .kind := by
        unfold DeduktiEnv.toProfile; exact toProfile_sortAxiom_top u.env.profile
      have hsubP : u.env.toProfile ⊑ u'.env.toProfile :=
        step_profile_sub u.storeOk u'.storeOk hst
      -- Lift existing `FormedSignature` & `TypedBodies`, plus check any newly added symbol!
      have hform' : u'.env.toTheory.FormedSignature u'.env.toProfile := by
        intro name T hT
        by_cases hold : u.env.toTheory.constType name = some T
        · obtain ⟨sr, hsrT⟩ := hform name T hold
          exact ⟨sr, hsrT.mono hsubP hext⟩
        · obtain ⟨e', he', rfl, rfl⟩ := u'.env.mem_of_lookupType hT
          have hsty' : s' (.app "sym-ty" [.app "Const" [e'.modTok, e'.nameTok], e'.tyRaw]) :=
            u'.storeOk.symTy_iff.mpr ⟨e', he', rfl, rfl⟩
          have hnuTy : noULam e'.tyRaw = true := (hnu'.1 e' he').1
          have hlfTy : toLFTerm? 0 [] e'.tyRaw = some e'.tyLF :=
            toLFTerm?_of_elab_noULam e'.tyElab hnuTy
          cases hst with
          | @decl m c T0 _ _ _ _ _ _ _ _ hsort =>
              rcases hsty' with h1 | h1 | h1 | h1 | h1 | h1
              · injection h1 with _ ha; injection ha with _ htl; injection htl with hTeq _
                subst hTeq
                obtain ⟨eT, rs, hlf', _, _, htT⟩ :=
                  infer_sort_sound_noE u.storeOk hll hnu hcr (Subsumed.refl _) hpDisj hfun hkind
                    hsortTop (Dedukti.Theory.Extends.refl _) (fun _ _ => trivial) hcr u.env.leftAlgebraic
                    u.env.closedBodies u.env.closedTypes hform u.noKindEnv hsr hnuTy hsort
                rw [hlfTy] at hlf'; cases Option.some.inj hlf'
                exact ⟨rs, htT.mono hsubP hext⟩
              · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
              · obtain ⟨e0, he0, hce0, hte0⟩ := u.storeOk.symTy_iff.mp h1
                injection hce0 with _ ha; injection ha with hm0 htl; injection htl with hc0 _
                have hcn0 : e0.constName = e'.constName := by simp [SymEntry.constName, hm0, hc0]
                have hlf0 := toLFTerm?_of_elab_noULam e0.tyElab (hnu.1 e0 he0).1
                rw [← hte0, hlfTy] at hlf0
                have hteqLF : e'.tyLF = e0.tyLF := Option.some.inj hlf0
                exact (hold (by rw [← hcn0, hteqLF]; exact u.env.lookupType_of_mem he0)).elim
          | @defn m c T0 _ _ _ _ _ _ _ _ hsort _ | @thm m c T0 _ _ _ _ _ _ _ _ hsort _ =>
              rcases hsty' with h1 | h1 | h1 | h1 | h1 | h1
              · injection h1 with _ ha; injection ha with _ htl; injection htl with hTeq _
                subst hTeq
                obtain ⟨eT, rs, hlf', _, _, htT⟩ :=
                  infer_sort_sound_noE u.storeOk hll hnu hcr (Subsumed.refl _) hpDisj hfun hkind
                    hsortTop (Dedukti.Theory.Extends.refl _) (fun _ _ => trivial) hcr u.env.leftAlgebraic
                    u.env.closedBodies u.env.closedTypes hform u.noKindEnv hsr hnuTy hsort
                rw [hlfTy] at hlf'; cases Option.some.inj hlf'
                exact ⟨rs, htT.mono hsubP hext⟩
              · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
              · obtain ⟨e0, he0, hce0, hte0⟩ := u.storeOk.symTy_iff.mp h1
                injection hce0 with _ ha; injection ha with hm0 htl; injection htl with hc0 _
                have hcn0 : e0.constName = e'.constName := by simp [SymEntry.constName, hm0, hc0]
                have hlf0 := toLFTerm?_of_elab_noULam e0.tyElab (hnu.1 e0 he0).1
                rw [← hte0, hlfTy] at hlf0
                have hteqLF : e'.tyLF = e0.tyLF := Option.some.inj hlf0
                exact (hold (by rw [← hcn0, hteqLF]; exact u.env.lookupType_of_mem he0)).elim
          | @defInfer m c t0 T0 vis0 _ _ _ _ _ hinf hne =>
              rcases hsty' with h1 | ⟨h1, _⟩
              · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
              · rcases h1 with h2 | h2 | h2 | h2 | h2 | h2
                · injection h2 with _ ha; injection ha with hce htl; injection htl with hTeq _
                  injection hce with _ hca; injection hca with hm0 hctl; injection hctl with hc0 _
                  have hdef' : setLastOut (insertFacts s [
                      .app "sym-ty" [.app "Const" [m, c], T0],
                      .app "sym-kind" [.app "Const" [m, c], .app "k-def" []],
                      .app "sym-vis" [.app "Const" [m, c], vis0],
                      .app "sym-def" [.app "Const" [m, c], .app "some" [t0]],
                      .app "sym-rules" [.app "Const" [m, c], .app "nil" []]]) T0
                      (.app "sym-def" [.app "Const" [e'.modTok, e'.nameTok], .app "some" [t0]]) :=
                    Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inl (by rw [hm0, hc0])))),
                      fun _ heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩
                  obtain ⟨e'', he'', hce'', hde''⟩ := u'.storeOk.symDef_iff.mp hdef'
                  injection hce'' with _ hca''; injection hca'' with hm'' hctl''; injection hctl'' with hc'' _
                  have : e'' = e' := u'.env.sym_unique he'' he' hm''.symm hc''.symm
                  subst e''
                  have hnut : noULam t0 = true := by
                    cases hdr : e'.defRaw with
                    | none => rw [hdr] at hde''; exact absurd (TCalcSpec.Term.app.inj hde'').1 (by decide)
                    | some bt =>
                        rw [hdr] at hde''; simp only [optToTerm] at hde''
                        injection hde'' with _ hda
                        exact (List.cons.inj hda).1 ▸ (hnu'.1 e' he').2 bt hdr
                  obtain ⟨_, eT, _, hlf', _, _, htt⟩ :=
                    infer_ty_sound_noE u.storeOk hll hnu hcr (Subsumed.refl _) hpDisj hfun hkind
                      hsortTop (Dedukti.Theory.Extends.refl _) (fun _ _ => trivial) hcr u.env.leftAlgebraic
                      u.env.closedBodies u.env.closedTypes hform u.noKindEnv hsr hnut hinf
                  rw [hTeq] at hlfTy; rw [hlfTy] at hlf'; cases Option.some.inj hlf'
                  rcases htt.correct u.env.closedBodies u.env.closedTypes hform .nil with
                    ⟨top, htopEq, htop⟩ | ⟨rs, hrs⟩
                  · have := hsortTop top htop; subst this; rw [htopEq] at hlfTy
                    exact (hne (eq_srt_kind_of_toLFTerm? hlfTy)).elim
                  · exact ⟨rs, hrs.mono hsubP hext⟩
                · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
                · obtain ⟨e0, he0, hce0, hte0⟩ := u.storeOk.symTy_iff.mp h2
                  injection hce0 with _ ha; injection ha with hm0 htl; injection htl with hc0 _
                  have hcn0 : e0.constName = e'.constName := by simp [SymEntry.constName, hm0, hc0]
                  have hlf0 := toLFTerm?_of_elab_noULam e0.tyElab (hnu.1 e0 he0).1
                  rw [← hte0, hlfTy] at hlf0
                  have hteqLF : e'.tyLF = e0.tyLF := Option.some.inj hlf0
                  exact (hold (by rw [← hcn0, hteqLF]; exact u.env.lookupType_of_mem he0)).elim
          | @thmInfer m c t0 T0 _ _ _ _ _ _ hinf hne =>
              rcases hsty' with h1 | ⟨h1, _⟩
              · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
              · rcases h1 with h2 | h2 | h2 | h2 | h2 | h2
                · injection h2 with _ ha; injection ha with _ htl; injection htl with hTeq _
                  have hnut : noULam t0 = true := hnuQ _ (List.mem_append_right _ List.mem_cons_self)
                  obtain ⟨_, eT, _, hlf', _, _, htt⟩ :=
                    infer_ty_sound_noE u.storeOk hll hnu hcr (Subsumed.refl _) hpDisj hfun hkind
                      hsortTop (Dedukti.Theory.Extends.refl _) (fun _ _ => trivial) hcr u.env.leftAlgebraic
                      u.env.closedBodies u.env.closedTypes hform u.noKindEnv hsr hnut hinf
                  rw [hTeq] at hlfTy; rw [hlfTy] at hlf'; cases Option.some.inj hlf'
                  rcases htt.correct u.env.closedBodies u.env.closedTypes hform .nil with
                    ⟨top, htopEq, htop⟩ | ⟨rs, hrs⟩
                  · have := hsortTop top htop; subst this; rw [htopEq] at hlfTy
                    exact (hne (eq_srt_kind_of_toLFTerm? hlfTy)).elim
                  · exact ⟨rs, hrs.mono hsubP hext⟩
                · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
                · obtain ⟨e0, he0, hce0, hte0⟩ := u.storeOk.symTy_iff.mp h2
                  injection hce0 with _ ha; injection ha with hm0 htl; injection htl with hc0 _
                  have hcn0 : e0.constName = e'.constName := by simp [SymEntry.constName, hm0, hc0]
                  have hlf0 := toLFTerm?_of_elab_noULam e0.tyElab (hnu.1 e0 he0).1
                  rw [← hte0, hlfTy] at hlf0
                  have hteqLF : e'.tyLF = e0.tyLF := Option.some.inj hlf0
                  exact (hold (by rw [← hcn0, hteqLF]; exact u.env.lookupType_of_mem he0)).elim
          | init _ _ | regMod _ _ _ | require _ _ _ | rule _ _ _ _ _ _ | beginRules _ _ _ _
          | stepRule _ _ _ _ | endRules _ _ | assertTy _ _ _ _ | assertEq _ _ _ _ _
          | assertNeq _ _ _ _ _ | infer _ _ _ =>
              have hsty0 : s (.app "sym-ty" [.app "Const" [e'.modTok, e'.nameTok], e'.tyRaw]) := by
                simp only [insertFact, removeFact, setLastOut] at hsty'
                rcases hsty' with h1 | h1 <;> first
                  | exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
                  | exact h1
                  | exact h1.1
                  | exact h1.1.1
                  | (rcases h1 with h2 | ⟨⟨h2, _⟩, _⟩
                     · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
                     · exact h2)
              obtain ⟨e0, he0, hce0, hte0⟩ := u.storeOk.symTy_iff.mp hsty0
              injection hce0 with _ ha; injection ha with hm0 htl; injection htl with hc0 _
              have hcn0 : e0.constName = e'.constName := by simp [SymEntry.constName, hm0, hc0]
              have hlf0 := toLFTerm?_of_elab_noULam e0.tyElab (hnu.1 e0 he0).1
              rw [← hte0, hlfTy] at hlf0
              have hteqLF : e'.tyLF = e0.tyLF := Option.some.inj hlf0
              exact (hold (by rw [← hcn0, hteqLF]; exact u.env.lookupType_of_mem he0)).elim
      have hbod' : u'.env.toTheory.TypedBodies u'.env.toProfile := by
        intro name body T hb hT
        by_cases hold : u.env.toTheory.body name = some body ∧ u.env.toTheory.constType name = some T
        · exact (hbod name body T hold.1 hold.2).mono hsubP hext
        · obtain ⟨e', he', rfl, hbd'⟩ := u'.env.mem_of_lookupBody hb
          have hTyE' : e'.tyLF = T := Option.some.inj ((u'.env.lookupType_of_mem he').symm.trans hT)
          subst hTyE'
          have hdm := e'.defMatch
          cases hdr : e'.defRaw with
          | none => rw [hdr, hbd'] at hdm; cases hdm
          | some bt =>
              rw [hdr, hbd'] at hdm
              have hnuTy : noULam e'.tyRaw = true := (hnu'.1 e' he').1
              have hnuBt : noULam bt = true := (hnu'.1 e' he').2 bt hdr
              have hlfTy : toLFTerm? 0 [] e'.tyRaw = some e'.tyLF :=
                toLFTerm?_of_elab_noULam e'.tyElab hnuTy
              have hlfBt : toLFTerm? 0 [] bt = some body :=
                toLFTerm?_of_elab_noULam hdm.1 hnuBt
              have hsdef' : s' (.app "sym-def" [.app "Const" [e'.modTok, e'.nameTok], .app "some" [bt]]) :=
                u'.storeOk.symDef_iff.mpr ⟨e', he', rfl, by rw [hdr]; rfl⟩
              have hsty' : s' (.app "sym-ty" [.app "Const" [e'.modTok, e'.nameTok], e'.tyRaw]) :=
                u'.storeOk.symTy_iff.mpr ⟨e', he', rfl, rfl⟩
              have fromOld : s (.app "sym-def" [.app "Const" [e'.modTok, e'.nameTok], .app "some" [bt]]) →
                  HasType u'.env.toProfile u'.env.toTheory [] body e'.tyLF := by
                intro hsd0
                obtain ⟨e0, he0, hce0, hde0⟩ := u.storeOk.symDef_iff.mp hsd0
                injection hce0 with _ ha; injection ha with hm0 htl; injection htl with hc0 _
                have hcn0 : e0.constName = e'.constName := by simp [SymEntry.constName, hm0, hc0]
                cases hdr0 : e0.defRaw with
                | none => rw [hdr0] at hde0; exact absurd (TCalcSpec.Term.app.inj hde0).1 (by decide)
                | some bt0 =>
                    rw [hdr0] at hde0; simp only [optToTerm] at hde0
                    injection hde0 with _ hda; have hbtEq : bt = bt0 := (List.cons.inj hda).1
                    have hdm0 := e0.defMatch; rw [hdr0] at hdm0
                    cases hdl0 : e0.defLF with
                    | none => rw [hdl0] at hdm0; cases hdm0
                    | some b0 =>
                        rw [hdl0] at hdm0
                        have hlf0 := toLFTerm?_of_elab_noULam hdm0.1 ((hnu.1 e0 he0).2 bt0 hdr0)
                        rw [← hbtEq, hlfBt] at hlf0; cases Option.some.inj hlf0
                        have hT0 := hext.constType _ _ (u.env.lookupType_of_mem he0)
                        rw [hcn0] at hT0
                        change sigT u'.env.toSig e'.constName = some e0.tyLF at hT0
                        rw [u'.env.lookupType_of_mem he'] at hT0
                        have heqT : e'.tyLF = e0.tyLF := Option.some.inj hT0
                        exact (hbod e'.constName body e'.tyLF
                          (hcn0 ▸ (u.env.lookupBody_of_mem he0).trans hdl0)
                          (by rw [← hcn0, heqT]; exact u.env.lookupType_of_mem he0)).mono hsubP hext
              cases hst with
              | @defn m c T0 _ t0 _ _ _ _ _ habs hsort hchk =>
                  rcases hsdef' with h1 | h1 | h1 | h1 | h1 | h1
                  · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
                  · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
                  · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
                  · injection h1 with _ ha; injection ha with hce htl; injection htl with hde _
                    injection hde with _ hda; have hbtEq : bt = t0 := (List.cons.inj hda).1
                    subst hbtEq
                    have hTeq : e'.tyRaw = T0 := by
                      rcases hsty' with h2 | h2 | h2 | h2 | h2 | h2
                      · injection h2 with _ ha2; injection ha2 with _ htl2; exact (List.cons.inj htl2).1
                      · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
                      · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
                      · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
                      · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
                      · rw [hce] at h2; exact (habs _ h2).elim
                    subst hTeq
                    obtain ⟨eT, rs, hlfT', _, hnpT', htT⟩ :=
                      infer_sort_sound_noE u.storeOk hll hnu hcr (Subsumed.refl _) hpDisj hfun hkind
                        hsortTop (Dedukti.Theory.Extends.refl _) (fun _ _ => trivial) hcr u.env.leftAlgebraic
                        u.env.closedBodies u.env.closedTypes hform u.noKindEnv hsr hnuTy hsort
                    rw [hlfTy] at hlfT'; cases Option.some.inj hlfT'
                    obtain ⟨et', hlfB', _, htB⟩ :=
                      check_ty_sound_noE u.storeOk hll hnu hcr (Subsumed.refl _) hpDisj hfun hkind
                        hsortTop (Dedukti.Theory.Extends.refl _) (fun _ _ => trivial) hcr u.env.leftAlgebraic
                        u.env.closedBodies u.env.closedTypes hform u.noKindEnv hsr hnuBt hlfTy hnpT' htT hchk
                    rw [hlfBt] at hlfB'; cases Option.some.inj hlfB'
                    exact htB.mono hsubP hext
                  · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
                  · exact fromOld h1
              | @defInfer m c t0 T0 _ _ _ _ _ habs hinf _ =>
                  rcases hsdef' with h1 | ⟨h1, _⟩
                  · exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
                  · rcases h1 with h2 | h2 | h2 | h2 | h2 | h2
                    · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
                    · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
                    · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
                    · injection h2 with _ ha; injection ha with hce htl; injection htl with hde _
                      injection hde with _ hda; have hbtEq : bt = t0 := (List.cons.inj hda).1
                      subst hbtEq
                      have hTeq : e'.tyRaw = T0 := by
                        rcases hsty' with h3 | ⟨h3, _⟩
                        · exact absurd (TCalcSpec.Term.app.inj h3).1 (by decide)
                        · rcases h3 with h4 | h4 | h4 | h4 | h4 | h4
                          · injection h4 with _ ha2; injection ha2 with _ htl2; exact (List.cons.inj htl2).1
                          · exact absurd (TCalcSpec.Term.app.inj h4).1 (by decide)
                          · exact absurd (TCalcSpec.Term.app.inj h4).1 (by decide)
                          · exact absurd (TCalcSpec.Term.app.inj h4).1 (by decide)
                          · exact absurd (TCalcSpec.Term.app.inj h4).1 (by decide)
                          · rw [hce] at h4; exact (habs _ h4).elim
                      subst hTeq
                      obtain ⟨et', eT', hlfB', hlfT', _, _, htB⟩ :=
                        infer_ty_sound_noE u.storeOk hll hnu hcr (Subsumed.refl _) hpDisj hfun hkind
                          hsortTop (Dedukti.Theory.Extends.refl _) (fun _ _ => trivial) hcr u.env.leftAlgebraic
                          u.env.closedBodies u.env.closedTypes hform u.noKindEnv hsr hnuBt hinf
                      rw [hlfBt] at hlfB'; cases Option.some.inj hlfB'
                      rw [hlfTy] at hlfT'; cases Option.some.inj hlfT'
                      exact htB.mono hsubP hext
                    · exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
                    · exact fromOld h2
              | decl _ _ _ _ _ _ | thm _ _ _ _ _ _ _ | thmInfer _ _ _ _ _ _ _
              | init _ _ | regMod _ _ _ | require _ _ _ | rule _ _ _ _ _ _ | beginRules _ _ _ _
              | stepRule _ _ _ _ | endRules _ _ | assertTy _ _ _ _ | assertEq _ _ _ _ _
              | assertNeq _ _ _ _ _ | infer _ _ _ =>
                  apply fromOld
                  simp only [insertFact, insertFacts, removeFact, setLastOut] at hsdef'
                  rcases hsdef' with h1 | h1 <;> first
                    | exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
                    | exact h1
                    | exact h1.1
                    | exact h1.1.1
                    | (rcases h1 with h2 | ⟨⟨h2, _⟩, _⟩ <;> first
                        | exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
                        | exact h2)
                    | (rcases h1 with h2 | h2 | h2 | h2 | h2 <;> first
                        | exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
                        | exact h2
                        | (injection h2 with _ ha; injection ha with _ htl
                           exact absurd (TCalcSpec.Term.app.inj (List.cons.inj htl).1).1 (by decide)))
                    | (rcases h1.1 with h2 | h2 | h2 | h2 | h2 | h2 <;> first
                        | exact absurd (TCalcSpec.Term.app.inj h2).1 (by decide)
                        | exact h2
                        | (injection h2 with _ ha; injection ha with _ htl
                           exact absurd (TCalcSpec.Term.app.inj (List.cons.inj htl).1).1 (by decide)))
      -- Re-derive full `SubjectReductionSub` on `u'.env` by uncircular stage induction!
      have hsr' : SubjectReductionSub u'.env.toProfile u'.env.toTheory (fun _ => True) :=
        sr_of_staged_witnesses u' hcr' hcrPre' hform' hbod' hob'
      -- Lift prior `pos` & `negs`, and append any newly checked query!
      have hposLift : ∀ q ∈ pos, q.Holds u'.env.toProfile u'.env.toTheory :=
        fun q hq => VerifiedPositive.mono hsubP hext (hpos q hq)
      have hnegsLift : ∀ ng ∈ negs, ng.snap.toTheory.Extends u'.env.toTheory ∧
          (ng.snap.toTheory.Orthogonal → ¬ Conv ng.snap.toTheory ng.et ng.eu) :=
        fun ng hng => ⟨(hnegs ng hng).1.trans hext, (hnegs ng hng).2⟩
      let mkOut (pos' : List VerifiedPositive) (negs' : List VerifiedNeg)
          (hp' : ∀ q ∈ pos', q.Holds u'.env.toProfile u'.env.toTheory)
          (hn' : ∀ ng ∈ negs', ng.snap.toTheory.Extends u'.env.toTheory ∧
            (ng.snap.toTheory.Orthogonal → ¬ Conv ng.snap.toTheory ng.et ng.eu)) :
          ∃ (u : UncondState s') (pos : List VerifiedPositive) (negs : List VerifiedNeg),
            (InitBeforeRules (pre ++ [cmd]) → u.profilesMatch) ∧
            u.env.toTheory.FormedSignature u.env.toProfile ∧
            u.env.toTheory.TypedBodies u.env.toProfile ∧
            SubjectReductionSub u.env.toProfile u.env.toTheory (fun _ => True) ∧
            (∀ q ∈ pos, q.Holds u.env.toProfile u.env.toTheory) ∧
            (∀ q ∈ pos, match q with
              | .thm _ _ et eT | .assertTy _ et eT | .inferred _ et eT =>
                  Mettapedia.Logic.TierZero.Scoped.Derives (Mettapedia.Logic.TierZero.Adequacy.Dedukti.theory u.env.toProfile u.env.toSig u.env.toRules) [] ([], .typing et eT) ∧
                  ∃ g root, checkGraph (T := Mettapedia.Logic.TierZero.Adequacy.Dedukti.theory u.env.toProfile u.env.toSig u.env.toRules)
                    [] g root ([], .typing et eT) = true
              | .assertEq _ et _ eu _ =>
                  Mettapedia.Logic.TierZero.Scoped.Derives (Mettapedia.Logic.TierZero.Adequacy.Dedukti.theory u.env.toProfile u.env.toSig u.env.toRules) [] ([], .convert et eu) ∧
                  ∃ g root, checkGraph (T := Mettapedia.Logic.TierZero.Adequacy.Dedukti.theory u.env.toProfile u.env.toSig u.env.toRules)
                    [] g root ([], .convert et eu) = true) ∧
            (∀ ng ∈ negs, ng.snap.toTheory.Extends u.env.toTheory ∧
              (ng.snap.toTheory.Orthogonal → ¬ Conv ng.snap.toTheory ng.et ng.eu)) :=
          ⟨u', pos', negs', hpmU', hform', hbod', hsr', hp',
           (fun q hq => by
             have h := (VerifiedPositive.toTierZero (sig := u'.env.toSig) (rs := u'.env.toRules) (hp' q hq))
             cases q with
             | thm | assertTy | inferred => exact h
             | assertEq => exact ⟨h.2.2.1, h.2.2.2⟩),
           hn'⟩
      cases hst with
      | @thm m c T _ t _ _ _ _ _ _ hsort hchk =>
          have hq : noULam T = true ∧ noULam t = true := hnuQ _ (List.mem_append_right _ List.mem_cons_self)
          obtain ⟨eT, _, hlfT, _, hnpT, htT⟩ :=
            infer_sort_sound_noE u.storeOk hll hnu hcr (Subsumed.refl _) hpDisj hfun hkind
              hsortTop (Dedukti.Theory.Extends.refl _) (fun _ _ => trivial) hcr u.env.leftAlgebraic
              u.env.closedBodies u.env.closedTypes hform u.noKindEnv hsr hq.1 hsort
          obtain ⟨et, _, _, htt⟩ :=
            check_ty_sound_noE u.storeOk hll hnu hcr (Subsumed.refl _) hpDisj hfun hkind
              hsortTop (Dedukti.Theory.Extends.refl _) (fun _ _ => trivial) hcr u.env.leftAlgebraic
              u.env.closedBodies u.env.closedTypes hform u.noKindEnv hsr hq.2 hlfT hnpT htT hchk
          exact mkOut (pos ++ [.thm m c et eT]) negs (fun q hq' => by
            rcases List.mem_append.mp hq' with h1 | h2
            · exact hposLift q h1
            · simp only [List.mem_singleton] at h2; subst h2; exact htt.mono hsubP hext) hnegsLift
      | @thmInfer m c t T _ _ _ _ _ _ hinf _ =>
          have hq : noULam t = true := hnuQ _ (List.mem_append_right _ List.mem_cons_self)
          obtain ⟨et, eT, _, _, _, _, htt⟩ :=
            infer_ty_sound_noE u.storeOk hll hnu hcr (Subsumed.refl _) hpDisj hfun hkind
              hsortTop (Dedukti.Theory.Extends.refl _) (fun _ _ => trivial) hcr u.env.leftAlgebraic
              u.env.closedBodies u.env.closedTypes hform u.noKindEnv hsr hq hinf
          exact mkOut (pos ++ [.thm m c et eT]) negs (fun q hq' => by
            rcases List.mem_append.mp hq' with h1 | h2
            · exact hposLift q h1
            · simp only [List.mem_singleton] at h2; subst h2; exact htt.mono hsubP hext) hnegsLift
      | @assertTy m T _ t _ _ hsort hchk =>
          have hq : noULam T = true ∧ noULam t = true := hnuQ _ (List.mem_append_right _ List.mem_cons_self)
          obtain ⟨eT, _, hlfT, _, hnpT, htT⟩ :=
            infer_sort_sound_noE u.storeOk hll hnu hcr (Subsumed.refl _) hpDisj hfun hkind
              hsortTop (Dedukti.Theory.Extends.refl _) (fun _ _ => trivial) hcr u.env.leftAlgebraic
              u.env.closedBodies u.env.closedTypes hform u.noKindEnv hsr hq.1 hsort
          obtain ⟨et, _, _, htt⟩ :=
            check_ty_sound_noE u.storeOk hll hnu hcr (Subsumed.refl _) hpDisj hfun hkind
              hsortTop (Dedukti.Theory.Extends.refl _) (fun _ _ => trivial) hcr u.env.leftAlgebraic
              u.env.closedBodies u.env.closedTypes hform u.noKindEnv hsr hq.2 hlfT hnpT htT hchk
          exact mkOut (pos ++ [.assertTy m et eT]) negs (fun q hq' => by
            rcases List.mem_append.mp hq' with h1 | h2
            · exact hposLift q h1
            · simp only [List.mem_singleton] at h2; subst h2; exact htt.mono hsubP hext) hnegsLift
      | @assertEq m t T1 u0 T2 _ _ ht hu htc =>
          have hq : noULam t = true ∧ noULam u0 = true := hnuQ _ (List.mem_append_right _ List.mem_cons_self)
          obtain ⟨et, eT1, hlft, hlfT1, _, _, htt⟩ :=
            infer_ty_sound_noE u.storeOk hll hnu hcr (Subsumed.refl _) hpDisj hfun hkind
              hsortTop (Dedukti.Theory.Extends.refl _) (fun _ _ => trivial) hcr u.env.leftAlgebraic
              u.env.closedBodies u.env.closedTypes hform u.noKindEnv hsr hq.1 ht
          obtain ⟨eu, eT2, hlfu, hlfT2, _, _, htu⟩ :=
            infer_ty_sound_noE u.storeOk hll hnu hcr (Subsumed.refl _) hpDisj hfun hkind
              hsortTop (Dedukti.Theory.Extends.refl _) (fun _ _ => trivial) hcr u.env.leftAlgebraic
              u.env.closedBodies u.env.closedTypes hform u.noKindEnv hsr hq.2 hu
          have hcv : Conv u.env.toTheory et eu := by
            rcases htt.correct u.env.closedBodies u.env.closedTypes hform .nil with
              ⟨top1, hte1, htop1⟩ | ⟨s1, hs1⟩
            · have := hsortTop top1 htop1; subst this; subst hte1
              rcases htu.correct u.env.closedBodies u.env.closedTypes hform .nil with
                ⟨top2, hte2, htop2⟩ | ⟨s2, hs2⟩
              · have := hsortTop top2 htop2; subst this; subst hte2
                -- Both `t` and `u` have type `Kind`: invert `typed-conv-b` to `conv-b t u tt`.
                have hcb := typed_conv_b_tt_inv_body u.storeOk htc
                exact conv_b_tt_sound u.storeOk hll hnu (Dedukti.Theory.Extends.refl _) (fun _ _ => trivial)
                  hfun hcr u.env.headed u.env.closedBodies u.env.closedTypes hsr ctxOnlyFamHeads_nil hcb
                  .nil hlft hlfu htt htu (Or.inl (.refl _))
              · obtain ⟨ecTy, _⟩ := typed_conv_b_erased_sound u.storeOk ctxOnlyFamHeads_nil htc
                  (elab_of_toLFTerm? hlfT1) (elab_of_toLFTerm? hlfT2)
                  (elab_of_toLFTerm? hlft) (elab_of_toLFTerm? hlfu)
                have hllT : ∀ r, u.env.toTheory.rule r → (patternVars r.lhs).Nodup := fun r hr => by
                  obtain ⟨rr, hrr, rfl⟩ := List.mem_map.mp hr; exact of_decide_eq_true (hll rr hrr)
                exact (not_erasedConv_kind_of_noKind hcr u.env.leftAlgebraic hllT u.noKindEnv
                  (hasType_noKind hkind hs2) ecTy).elim
            · rcases htu.correct u.env.closedBodies u.env.closedTypes hform .nil with
                ⟨top2, hte2, htop2⟩ | ⟨s2, hs2⟩
              · have := hsortTop top2 htop2; subst this; subst hte2
                obtain ⟨ecTy, _⟩ := typed_conv_b_erased_sound u.storeOk ctxOnlyFamHeads_nil htc
                  (elab_of_toLFTerm? hlfT1) (elab_of_toLFTerm? hlfT2)
                  (elab_of_toLFTerm? hlft) (elab_of_toLFTerm? hlfu)
                have hllT : ∀ r, u.env.toTheory.rule r → (patternVars r.lhs).Nodup := fun r hr => by
                  obtain ⟨rr, hrr, rfl⟩ := List.mem_map.mp hr; exact of_decide_eq_true (hll rr hrr)
                exact (not_erasedConv_kind_of_noKind hcr u.env.leftAlgebraic hllT u.noKindEnv
                  (hasType_noKind hkind hs1) (.symm _ _ ecTy)).elim
              · exact (typed_conv_b_tt_sound u.storeOk hll hnu (Dedukti.Theory.Extends.refl _) (fun _ _ => trivial)
                  hfun hcr u.env.headed u.env.closedBodies u.env.closedTypes hsr ctxOnlyFamHeads_nil htc
                  .nil hlfT1 hlfT2 hlft hlfu hs1 hs2 htt htu).2
          exact mkOut (pos ++ [.assertEq m et eT1 eu eT2]) negs (fun q hq' => by
            rcases List.mem_append.mp hq' with h1 | h2
            · exact hposLift q h1
            · simp only [List.mem_singleton] at h2; subst h2
              exact ⟨htt.mono hsubP hext, htu.mono hsubP hext, Dedukti.Conv.mono hext hcv⟩) hnegsLift
      | @assertNeq m t T1 u0 T2 _ _ ht hu htc =>
          have hq : noULam t = true ∧ noULam u0 = true := hnuQ _ (List.mem_append_right _ List.mem_cons_self)
          obtain ⟨et, eT1, hlft, hlfT1, _, _, htt⟩ :=
            infer_ty_sound_noE u.storeOk hll hnu hcr (Subsumed.refl _) hpDisj hfun hkind
              hsortTop (Dedukti.Theory.Extends.refl _) (fun _ _ => trivial) hcr u.env.leftAlgebraic
              u.env.closedBodies u.env.closedTypes hform u.noKindEnv hsr hq.1 ht
          obtain ⟨eu, eT2, hlfu, hlfT2, _, _, htu⟩ :=
            infer_ty_sound_noE u.storeOk hll hnu hcr (Subsumed.refl _) hpDisj hfun hkind
              hsortTop (Dedukti.Theory.Extends.refl _) (fun _ _ => trivial) hcr u.env.leftAlgebraic
              u.env.closedBodies u.env.closedTypes hform u.noKindEnv hsr hq.2 hu
          let ng : VerifiedNeg := {
            snap := u.env, m := m, et := et, eT1 := eT1, eu := eu, eT2 := eT2,
            ht := htt, hu := htu,
            hneq := fun horth =>
              typed_conv_b_ff_not_conv u.storeOk horth hnu hfun hsr ctxOnlyFamHeads_nil .nil htc
                hlfT1 hlfT2 hlft hlfu htt htu }
          exact mkOut pos (negs ++ [ng]) hposLift (fun ng' hng' => by
            rcases List.mem_append.mp hng' with h1 | h2
            · exact hnegsLift ng' h1
            · simp only [List.mem_singleton] at h2; subst h2; exact ⟨hext, ng.hneq⟩)
      | @infer m t T _ _ hinf =>
          have hq : noULam t = true := hnuQ _ (List.mem_append_right _ List.mem_cons_self)
          obtain ⟨et, eT, _, _, _, _, htt⟩ :=
            infer_ty_sound_noE u.storeOk hll hnu hcr (Subsumed.refl _) hpDisj hfun hkind
              hsortTop (Dedukti.Theory.Extends.refl _) (fun _ _ => trivial) hcr u.env.leftAlgebraic
              u.env.closedBodies u.env.closedTypes hform u.noKindEnv hsr hq hinf
          exact mkOut (pos ++ [.inferred m et eT]) negs (fun q hq' => by
            rcases List.mem_append.mp hq' with h1 | h2
            · exact hposLift q h1
            · simp only [List.mem_singleton] at h2; subst h2; exact htt.mono hsubP hext) hnegsLift
      | init _ _ | regMod _ _ _ | require _ _ _ | decl _ _ _ _ _ _ | defn _ _ _ _ _ _ _
      | defInfer _ _ _ _ _ _ _ | rule _ _ _ _ _ _ | beginRules _ _ _ _
      | stepRule _ _ _ _ | endRules _ _ =>
          exact mkOut pos negs hposLift hnegsLift

/-- **Headline Theorem 4 (General Document Soundness — Exact Per-Rule Scoped Obligations)**:
    Works for arbitrary Dedukti 2.7 documents (including transparent `def`s, opaque `thm`s,
    `dk/def-infer`, `dk/thm-infer`, mutual `begin-rules`/`step-rule`/`end-rules` groups,
    overlapping rules, `k-inj` heads, and `coc` impredicative products). -/
theorem deduktiKernel_general_soundness {cmds store}
    (htr : DeduktiTrace cmds store)
    (hhyp : ∀ {pre s}, DeduktiTrace pre s → (∃ suf, cmds = pre ++ suf) →
      ∀ u : UncondState s,
        u.env.allLeftLinear ∧
        u.env.allTransparentNoULam ∧
        Confluent (Step u.env.toTheory) ∧
        (∀ pv ∈ u.admittedProv, Confluent (Step pv.preEnv.toTheory)) ∧
        (∀ pv ∈ u.admittedProv, PrefixRuleOblig u.env pv))
    (hnuQ : ∀ c ∈ cmds, match c with
      | .thm _ _ T t _ => noULam T = true ∧ noULam t = true
      | .thmInfer _ _ t _ _ => noULam t = true
      | .assertTy _ T t => noULam T = true ∧ noULam t = true
      | .assertEq _ t _ u _ => noULam t = true ∧ noULam u = true
      | .assertNeq _ t _ u _ => noULam t = true ∧ noULam u = true
      | .infer _ t _ => noULam t = true
      | _ => True) :
    ∃ (u : UncondState store) (pos : List VerifiedPositive) (negs : List VerifiedNeg),
      u.env.toTheory.FormedSignature u.env.toProfile ∧
      u.env.toTheory.TypedBodies u.env.toProfile ∧
      SubjectReductionSub u.env.toProfile u.env.toTheory (fun _ => True) ∧
      (∀ q ∈ pos, q.Holds u.env.toProfile u.env.toTheory) ∧
      (∀ q ∈ pos, match q with
        | .thm _ _ et eT | .assertTy _ et eT | .inferred _ et eT =>
            Mettapedia.Logic.TierZero.Scoped.Derives (Mettapedia.Logic.TierZero.Adequacy.Dedukti.theory u.env.toProfile u.env.toSig u.env.toRules) [] ([], .typing et eT) ∧
            ∃ g root, checkGraph (T := Mettapedia.Logic.TierZero.Adequacy.Dedukti.theory u.env.toProfile u.env.toSig u.env.toRules)
              [] g root ([], .typing et eT) = true
        | .assertEq _ et _ eu _ =>
            Mettapedia.Logic.TierZero.Scoped.Derives (Mettapedia.Logic.TierZero.Adequacy.Dedukti.theory u.env.toProfile u.env.toSig u.env.toRules) [] ([], .convert et eu) ∧
            ∃ g root, checkGraph (T := Mettapedia.Logic.TierZero.Adequacy.Dedukti.theory u.env.toProfile u.env.toSig u.env.toRules)
              [] g root ([], .convert et eu) = true) ∧
      (∀ ng ∈ negs, ng.snap.toTheory.Extends u.env.toTheory ∧
        (ng.snap.toTheory.Orthogonal → ¬ Conv ng.snap.toTheory ng.et ng.eu)) := by
  obtain ⟨u, pos, negs, _, hform, hbod, hsr, hpos, htz, hnegs⟩ :=
    general_soundness_core htr (fun htp hsuf u0 _ => hhyp htp hsuf u0) hnuQ
  exact ⟨u, pos, negs, hform, hbod, hsr, hpos, htz, hnegs⟩

/-! ## Section 4: Zero-Confluence / Zero-SR Headline End Theorems (Rule-Free & Orthogonal) -/

private theorem step_det {env s cmd s₁ s₂} (hS : StoreOk env s)
    (h1 : DeduktiStep s cmd s₁) (h2 : DeduktiStep s cmd s₂) : s₁ = s₂ := by
  have symRulesUniq : ∀ {h r1 r2}, s (.app "sym-rules" [h, r1]) → s (.app "sym-rules" [h, r2]) → r1 = r2 := by
    intro h r1 r2 hm1 hm2
    obtain ⟨e1, he1, hh1, hr1⟩ := hS.symRules_iff.mp hm1
    obtain ⟨e2, he2, hh2, hr2⟩ := hS.symRules_iff.mp hm2
    rw [hh1] at hh2
    injection hh2 with _ ha; injection ha with hm htl; injection htl with hc _
    have : e1 = e2 := env.sym_unique he1 he2 hm hc
    subst this; exact hr1.trans hr2.symm
  have appUniq : ∀ {h old raw n1 n2}, s (.app "sym-rules" [h, old]) →
      SDerivable (DeduktiTheory s) [] (.app "append-list" [old, .app "cons" [raw, .app "nil" []], n1]) →
      SDerivable (DeduktiTheory s) [] (.app "append-list" [old, .app "cons" [raw, .app "nil" []], n2]) →
      n1 = n2 := by
    intro h old raw n1 n2 hsr ha1 ha2
    obtain ⟨e, _, _, hold⟩ := hS.symRules_iff.mp hsr
    have hs1 := struct_sound hS ctxOnlyFamHeads_nil ha1
    have hs2 := struct_sound hS ctxOnlyFamHeads_nil ha2
    dsimp only [StructCore] at hs1 hs2
    exact (hs1 (e.rules.map RuleRecord.raw) [raw] (by rw [hold, toTList?_mkTList]) rfl).trans
      (hs2 (e.rules.map RuleRecord.raw) [raw] (by rw [hold, toTList?_mkTList]) rfl).symm
  cases h1 with
  | init _ _ => cases h2; rfl
  | regMod _ _ _ => cases h2; rfl
  | require _ _ _ => cases h2; rfl
  | decl _ _ _ _ _ _ => cases h2; rfl
  | defn _ _ _ _ _ _ _ => cases h2; rfl
  | thm _ _ _ _ _ _ _ => cases h2; rfl
  | defInfer _ _ _ _ _ _ _ => cases h2; rfl
  | thmInfer _ _ _ _ _ _ _ => cases h2; rfl
  | beginRules _ _ _ _ => cases h2; rfl
  | endRules _ _ => cases h2; rfl
  | assertTy _ _ _ _ => cases h2; rfl
  | assertEq _ _ _ _ _ => cases h2; rfl
  | assertNeq _ _ _ _ _ => cases h2; rfl
  | infer _ _ _ => cases h2; rfl
  | rule _ _ _ _ hsr1 ha1 =>
      cases h2 with
      | rule _ _ _ _ hsr2 ha2 =>
          have ho := symRulesUniq hsr1 hsr2; subst ho
          have hn := appUniq hsr1 ha1 ha2; subst hn; rfl
  | stepRule _ _ hsr1 ha1 =>
      cases h2 with
      | stepRule _ _ hsr2 ha2 =>
          have ho := symRulesUniq hsr1 hsr2; subst ho
          have hn := appUniq hsr1 ha1 ha2; subst hn; rfl

private theorem trace_det {cmds s₁ s₂} (h1 : DeduktiTrace cmds s₁) (h2 : DeduktiTrace cmds s₂) :
    s₁ = s₂ := by
  induction cmds using List.reverseRecOn generalizing s₁ s₂ with
  | nil =>
      generalize hc1 : ([] : List DeduktiCmd) = cs1 at h1
      cases h1 with
      | nil =>
          generalize hc2 : ([] : List DeduktiCmd) = cs2 at h2
          cases h2 with
          | nil => rfl
          | snoc _ _ => exact absurd hc2.symm (List.append_ne_nil_of_right_ne_nil _ (by simp))
      | snoc _ _ => exact absurd hc1.symm (List.append_ne_nil_of_right_ne_nil _ (by simp))
  | append_singleton xs x ih =>
      generalize hc1 : xs ++ [x] = cs1 at h1
      cases h1 with
      | nil => exact absurd hc1 (List.append_ne_nil_of_right_ne_nil _ (by simp))
      | @snoc p1 sp1 c1 _ hp1 hs1 =>
          have h1eq := List.append_inj hc1.symm (by have hl := congrArg List.length hc1; simp at hl; omega)
          cases h1eq.1; cases (List.cons.inj h1eq.2).1
          generalize hc2 : xs ++ [x] = cs2 at h2
          cases h2 with
          | nil => exact absurd hc2 (List.append_ne_nil_of_right_ne_nil _ (by simp))
          | @snoc p2 sp2 c2 _ hp2 hs2 =>
              have h2eq := List.append_inj hc2.symm (by have hl := congrArg List.length hc2; simp at hl; omega)
              cases h2eq.1; cases (List.cons.inj h2eq.2).1
              have hsp := ih hp1 hp2; subst hsp
              obtain ⟨up⟩ := deduktiKernel_unconditional_obligations hp1
              exact step_det up.storeOk hs1 hs2

private theorem step_symRules_mono {env s cmd s'} (hS : StoreOk env s) (hst : DeduktiStep s cmd s')
    {h rs lrs} (hm : s (.app "sym-rules" [h, rs])) (hl : toTList? rs = some lrs) :
    ∃ rs' lrs', s' (.app "sym-rules" [h, rs']) ∧ toTList? rs' = some lrs' ∧
      ∀ x ∈ lrs, x ∈ lrs' := by
  cases hst with
  | init _ _ | regMod _ _ _ | beginRules _ _ _ _ =>
      exact ⟨rs, lrs, Or.inr hm, hl, fun _ hx => hx⟩
  | require _ _ _ | assertTy _ _ _ _ | assertEq _ _ _ _ _ | assertNeq _ _ _ _ _ | infer _ _ _ =>
      exact ⟨rs, lrs, Or.inr ⟨hm, fun _ heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩, hl, fun _ hx => hx⟩
  | endRules _ _ =>
      exact ⟨rs, lrs, Or.inr ⟨⟨hm, fun heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩,
        fun _ heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩, hl, fun _ hx => hx⟩
  | decl _ _ _ _ _ _ | defn _ _ _ _ _ _ _ | thm _ _ _ _ _ _ _ =>
      exact ⟨rs, lrs, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hm)))), hl, fun _ hx => hx⟩
  | defInfer _ _ _ _ _ _ _ | thmInfer _ _ _ _ _ _ _ =>
      exact ⟨rs, lrs, Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hm)))),
        fun _ heq => absurd (TCalcSpec.Term.app.inj heq).1 (by decide)⟩, hl, fun _ hx => hx⟩
  | @rule _ pc h0 ps rhs old new _ _ _ _ hsr happ =>
      by_cases heq : h = h0 ∧ rs = old
      · obtain ⟨rfl, rfl⟩ := heq
        have hs := struct_sound hS ctxOnlyFamHeads_nil happ
        dsimp only [StructCore] at hs
        have hnew := hs lrs [.app "rdef" [pc, .app "sp" [h, ps], rhs]] hl rfl
        exact ⟨new, lrs ++ [.app "rdef" [pc, .app "sp" [h, ps], rhs]], Or.inl rfl,
          by rw [hnew, toTList?_mkTList], fun _ hx => List.mem_append_left _ hx⟩
      · refine ⟨rs, lrs, Or.inr ⟨hm, fun hbad => heq ?_⟩, hl, fun _ hx => hx⟩
        injection hbad with _ ha; injection ha with h1 htl; exact ⟨h1, (List.cons.inj htl).1⟩
  | @stepRule pc h0 ps rhs _ old new _ _ hsr happ =>
      by_cases heq : h = h0 ∧ rs = old
      · obtain ⟨rfl, rfl⟩ := heq
        have hs := struct_sound hS ctxOnlyFamHeads_nil happ
        dsimp only [StructCore] at hs
        have hnew := hs lrs [.app "rdef" [pc, .app "sp" [h, ps], rhs]] hl rfl
        exact ⟨new, lrs ++ [.app "rdef" [pc, .app "sp" [h, ps], rhs]], Or.inr (Or.inl rfl),
          by rw [hnew, toTList?_mkTList], fun _ hx => List.mem_append_left _ hx⟩
      · refine ⟨rs, lrs, Or.inr (Or.inr ⟨⟨hm, fun hbad => absurd (TCalcSpec.Term.app.inj hbad).1 (by decide)⟩,
          fun hbad => heq ?_⟩), hl, fun _ hx => hx⟩
        injection hbad with _ ha; injection ha with h1 htl; exact ⟨h1, (List.cons.inj htl).1⟩

private theorem trace_symRules_mono {pre suf s_pre s_fin}
    (h1 : DeduktiTrace pre s_pre) (h2 : DeduktiTrace (pre ++ suf) s_fin)
    {h rs lrs} (hm : s_pre (.app "sym-rules" [h, rs])) (hl : toTList? rs = some lrs) :
    ∃ rs' lrs', s_fin (.app "sym-rules" [h, rs']) ∧ toTList? rs' = some lrs' ∧
      ∀ x ∈ lrs, x ∈ lrs' := by
  induction suf using List.reverseRecOn generalizing s_fin with
  | nil =>
      rw [List.append_nil] at h2
      have := trace_det h1 h2; subst this
      exact ⟨rs, lrs, hm, hl, fun _ hx => hx⟩
  | append_singleton ys y ih =>
      rw [← List.append_assoc] at h2
      generalize hcs : pre ++ ys ++ [y] = cs at h2
      cases h2 with
      | nil => exact absurd hcs (List.append_ne_nil_of_right_ne_nil _ (by simp))
      | @snoc p sp c _ hp hst =>
          have heq := List.append_inj hcs.symm (by
            have hl := congrArg List.length hcs
            simp only [List.length_append, List.length_singleton] at hl ⊢; omega)
          cases heq.1; cases (List.cons.inj heq.2).1
          obtain ⟨rs1, lrs1, hm1, hl1, hsub1⟩ := ih hp
          obtain ⟨up⟩ := deduktiKernel_unconditional_obligations hp
          obtain ⟨rs2, lrs2, hm2, hl2, hsub2⟩ := step_symRules_mono up.storeOk hst hm1 hl1
          exact ⟨rs2, lrs2, hm2, hl2, fun x hx => hsub2 x (hsub1 x hx)⟩

private theorem ruleRecord_lfRule_eq_of_raw_eq {r1 r2 : RuleRecord}
    (hraw : r1.raw = r2.raw) (hnu1 : noULam r1.rhs = true) (hnu2 : noULam r2.rhs = true) :
    r1.lfRule = r2.lfRule := by
  have he := r1.rawEq.symm.trans (hraw.trans r2.rawEq)
  injection he with _ ha; injection ha with _ ha1; injection ha1 with hsp ha2
  have hrhs : r1.rhs = r2.rhs := (List.cons.inj ha2).1
  injection hsp with _ hsa; injection hsa with hhd hsa1
  have hpsT : mkTList r1.ps = mkTList r2.ps := (List.cons.inj hsa1).1
  have hps : r1.ps = r2.ps := by
    have := congrArg toTList? hpsT
    rw [toTList?_mkTList, toTList?_mkTList] at this
    exact Option.some.inj this
  injection hhd with _ hca; injection hca with hm hca1
  have hc : r1.nameTok = r2.nameTok := (List.cons.inj hca1).1
  have heps : r1.eps = r2.eps := by
    have go : ∀ {ps : List TTerm} {l1 l2 : List LF.Term},
        List.Forall₂ (fun x y => toLFTerm? 0 [] x = some y) ps l1 →
        List.Forall₂ (fun x y => toLFTerm? 0 [] x = some y) ps l2 → l1 = l2 := by
      intro ps; induction ps with
      | nil => intro l1 l2 a b; cases a; cases b; rfl
      | cons z zs ihz =>
          intro l1 l2 a b; cases a with | cons ha1 ha2 =>
          cases b with | cons hb1 hb2 =>
            rw [Option.some.inj (ha1.symm.trans hb1), ihz ha2 hb2]
    exact go r1.psElab (hps ▸ r2.psElab)
  have herhs : r1.erhs = r2.erhs := by
    have h1 := toLFTerm?_of_elab_noULam r1.rhsElab hnu1
    have h2 := toLFTerm?_of_elab_noULam r2.rhsElab hnu2
    rw [hrhs] at h1; exact Option.some.inj (h1.symm.trans h2)
  cases hlf1 : r1.lfRule; cases hlf2 : r2.lfRule
  simp only [RuleRecord.lfRule, RuleRecord.lhsLF, RuleRecord.headName, RewriteRule.mk.injEq] at hlf1 hlf2
  obtain ⟨rfl, rfl⟩ := hlf1; obtain ⟨rfl, rfl⟩ := hlf2
  simp [hm, hc, heps, herhs]

/-- Helper: any two `StoreOk` environments for the same `store` agree on `sym-def` emptiness,
    `noULam` of raw terms, and rule raw lists. -/
theorem storeOk_agree_defs {e₁ e₂ s} (h1 : StoreOk e₁ s) (h2 : StoreOk e₂ s) :
    e₁.hasNoDefs ↔ e₂.hasNoDefs := by
  constructor
  · intro h x hx
    obtain ⟨y, hy, _, hd⟩ := h1.symDef_iff.mp (h2.symDef_iff.mpr ⟨x, hx, rfl, rfl⟩)
    rw [h y hy] at hd
    cases hx' : x.defRaw with
    | none => rfl
    | some _ => rw [hx'] at hd; exact absurd (TCalcSpec.Term.app.inj hd).1 (by decide)
  · intro h x hx
    obtain ⟨y, hy, _, hd⟩ := h2.symDef_iff.mp (h1.symDef_iff.mpr ⟨x, hx, rfl, rfl⟩)
    rw [h y hy] at hd
    cases hx' : x.defRaw with
    | none => rfl
    | some _ => rw [hx'] at hd; exact absurd (TCalcSpec.Term.app.inj hd).1 (by decide)

/-- **Headline Theorem 2 (Rule-Free Document Soundness — ZERO Confluence, ZERO SR, ZERO Cancellable)**:
    For any Dedukti 2.7 document without rewrite rules (arbitrary transparent `def`s, opaque
    `thm`s, `dk/def-infer`, `dk/thm-infer`, `lf` or `coc`, without `ULam`), discharges *every*
    obligation automatically via `Theory.orthogonal_of_no_rule` and `confluent_of_no_rule`,
    proving typing, conversion, **negative conversion (`dk/assert-neq`)**, and Tier-0
    `Adequacy.Dedukti` `Mettapedia.Logic.TierZero.Scoped.Derives` & verified `checkGraph = true` DAG certificates! -/
theorem deduktiKernel_rule_free_soundness {cmds store}
    (htr : DeduktiTrace cmds store)
    (hnoRules : ∀ c ∈ cmds, match c with
      | .rule _ _ _ _ _ | .stepRule _ _ _ _ _ => False
      | _ => True)
    (hnoULam : ∀ c ∈ cmds, match c with
      | .decl _ _ T _ _ => noULam T = true
      | .defn _ _ T t _ => noULam T = true ∧ noULam t = true
      | .thm _ _ T t _ => noULam T = true ∧ noULam t = true
      | .defInfer _ _ t T _ => noULam t = true ∧ noULam T = true
      | .thmInfer _ _ t T _ => noULam t = true ∧ noULam T = true
      | .assertTy _ T t => noULam T = true ∧ noULam t = true
      | .assertEq _ t _ u _ => noULam t = true ∧ noULam u = true
      | .assertNeq _ t _ u _ => noULam t = true ∧ noULam u = true
      | .infer _ t _ => noULam t = true
      | _ => True) :
    ∃ (u : UncondState store) (pos : List VerifiedPositive) (negs : List VerifiedNeg),
      u.env.allRules = [] ∧
      u.env.toTheory.FormedSignature u.env.toProfile ∧
      u.env.toTheory.TypedBodies u.env.toProfile ∧
      SubjectReductionSub u.env.toProfile u.env.toTheory (fun _ => True) ∧
      (∀ q ∈ pos, q.Holds u.env.toProfile u.env.toTheory) ∧
      (∀ q ∈ pos, match q with
        | .thm _ _ et eT | .assertTy _ et eT | .inferred _ et eT =>
            Mettapedia.Logic.TierZero.Scoped.Derives (Mettapedia.Logic.TierZero.Adequacy.Dedukti.theory u.env.toProfile u.env.toSig []) [] ([], .typing et eT) ∧
            ∃ g root, checkGraph (T := Mettapedia.Logic.TierZero.Adequacy.Dedukti.theory u.env.toProfile u.env.toSig [])
              [] g root ([], .typing et eT) = true
        | .assertEq _ et _ eu _ =>
            Mettapedia.Logic.TierZero.Scoped.Derives (Mettapedia.Logic.TierZero.Adequacy.Dedukti.theory u.env.toProfile u.env.toSig []) [] ([], .convert et eu) ∧
            ∃ g root, checkGraph (T := Mettapedia.Logic.TierZero.Adequacy.Dedukti.theory u.env.toProfile u.env.toSig [])
              [] g root ([], .convert et eu) = true) ∧
      (∀ ng ∈ negs, ¬ Conv ng.snap.toTheory ng.et ng.eu) := by
  have hprefNil : ∀ {p0 s0}, DeduktiTrace p0 s0 →
      (∀ c ∈ p0, match c with | .rule _ _ _ _ _ | .stepRule _ _ _ _ _ => False | _ => True) →
      (∀ c ∈ p0, match c with
        | .decl _ _ T _ _ => noULam T = true
        | .defn _ _ T t _ => noULam T = true ∧ noULam t = true
        | .thm _ _ T t _ => noULam T = true ∧ noULam t = true
        | .defInfer _ _ t T _ => noULam t = true ∧ noULam T = true
        | .thmInfer _ _ t T _ => noULam t = true ∧ noULam T = true
        | .assertTy _ T t => noULam T = true ∧ noULam t = true
        | .assertEq _ t _ u _ => noULam t = true ∧ noULam u = true
        | .assertNeq _ t _ u _ => noULam t = true ∧ noULam u = true
        | .infer _ t _ => noULam t = true
        | _ => True) →
      (∀ h rs, s0 (.app "sym-rules" [h, rs]) → rs = .app "nil" []) ∧
      (∀ h T, s0 (.app "sym-ty" [h, T]) → noULam T = true) ∧
      (∀ h b, s0 (.app "sym-def" [h, .app "some" [b]]) → noULam b = true) := by
    intro p0 s0 htp
    induction htp with
    | nil => intros; exact ⟨fun _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ h => h.elim⟩
    | @snoc p1 s1 c1 s2 _ hst ih =>
        intro hnr hnu
        obtain ⟨hr1, ht1, hd1⟩ := ih (fun c hc => hnr c (List.mem_append_left _ hc))
          (fun c hc => hnu c (List.mem_append_left _ hc))
        have hnr1 := hnr c1 (List.mem_append_right _ List.mem_cons_self)
        have hnu1 := hnu c1 (List.mem_append_right _ List.mem_cons_self)
        cases hst with
        | rule _ _ _ _ _ _ | stepRule _ _ _ _ => exact hnr1.elim
        | decl _ _ _ _ _ _ =>
            refine ⟨fun h rs hm => ?_, fun h T hm => ?_, fun h b hm => ?_⟩
            · rcases hm with h' | h' | h' | h' | h' | h'
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · injection h' with _ ha; injection ha with _ htl; exact (List.cons.inj htl).1
              · exact hr1 _ _ h'
            · rcases hm with h' | h' | h' | h' | h' | h'
              · injection h' with _ ha; injection ha with _ htl; rw [(List.cons.inj htl).1]; exact hnu1
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact ht1 _ _ h'
            · rcases hm with h' | h' | h' | h' | h' | h'
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · injection h' with _ ha; injection ha with _ htl
                exact absurd (TCalcSpec.Term.app.inj (List.cons.inj htl).1).1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact hd1 _ _ h'
        | defn _ _ _ _ _ _ _ =>
            refine ⟨fun h rs hm => ?_, fun h T hm => ?_, fun h b hm => ?_⟩
            · rcases hm with h' | h' | h' | h' | h' | h'
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · injection h' with _ ha; injection ha with _ htl; exact (List.cons.inj htl).1
              · exact hr1 _ _ h'
            · rcases hm with h' | h' | h' | h' | h' | h'
              · injection h' with _ ha; injection ha with _ htl; rw [(List.cons.inj htl).1]; exact hnu1.1
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact ht1 _ _ h'
            · rcases hm with h' | h' | h' | h' | h' | h'
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · injection h' with _ ha; injection ha with _ htl
                injection (List.cons.inj htl).1 with _ hb; rw [(List.cons.inj hb).1]; exact hnu1.2
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact hd1 _ _ h'
        | thm _ _ _ _ _ _ _ =>
            refine ⟨fun h rs hm => ?_, fun h T hm => ?_, fun h b hm => ?_⟩
            · rcases hm with h' | h' | h' | h' | h' | h'
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · injection h' with _ ha; injection ha with _ htl; exact (List.cons.inj htl).1
              · exact hr1 _ _ h'
            · rcases hm with h' | h' | h' | h' | h' | h'
              · injection h' with _ ha; injection ha with _ htl; rw [(List.cons.inj htl).1]; exact hnu1.1
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact ht1 _ _ h'
            · rcases hm with h' | h' | h' | h' | h' | h'
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · injection h' with _ ha; injection ha with _ htl
                exact absurd (TCalcSpec.Term.app.inj (List.cons.inj htl).1).1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact hd1 _ _ h'
        | defInfer _ _ _ _ _ _ _ =>
            refine ⟨fun h rs hm => ?_, fun h T hm => ?_, fun h b hm => ?_⟩
            · rcases hm with h' | ⟨h', _⟩
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · rcases h' with h'' | h'' | h'' | h'' | h'' | h''
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · injection h'' with _ ha; injection ha with _ htl; exact (List.cons.inj htl).1
                · exact hr1 _ _ h''
            · rcases hm with h' | ⟨h', _⟩
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · rcases h' with h'' | h'' | h'' | h'' | h'' | h''
                · injection h'' with _ ha; injection ha with _ htl; rw [(List.cons.inj htl).1]; exact hnu1.2
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · exact ht1 _ _ h''
            · rcases hm with h' | ⟨h', _⟩
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · rcases h' with h'' | h'' | h'' | h'' | h'' | h''
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · injection h'' with _ ha; injection ha with _ htl
                  injection (List.cons.inj htl).1 with _ hb; rw [(List.cons.inj hb).1]; exact hnu1.1
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · exact hd1 _ _ h''
        | thmInfer _ _ _ _ _ _ _ =>
            refine ⟨fun h rs hm => ?_, fun h T hm => ?_, fun h b hm => ?_⟩
            · rcases hm with h' | ⟨h', _⟩
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · rcases h' with h'' | h'' | h'' | h'' | h'' | h''
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · injection h'' with _ ha; injection ha with _ htl; exact (List.cons.inj htl).1
                · exact hr1 _ _ h''
            · rcases hm with h' | ⟨h', _⟩
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · rcases h' with h'' | h'' | h'' | h'' | h'' | h''
                · injection h'' with _ ha; injection ha with _ htl; rw [(List.cons.inj htl).1]; exact hnu1.2
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · exact ht1 _ _ h''
            · rcases hm with h' | ⟨h', _⟩
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · rcases h' with h'' | h'' | h'' | h'' | h'' | h''
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · injection h'' with _ ha; injection ha with _ htl
                  exact absurd (TCalcSpec.Term.app.inj (List.cons.inj htl).1).1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · exact hd1 _ _ h''
        | init _ _ | regMod _ _ _ | require _ _ _ | beginRules _ _ _ _ | endRules _ _
        | assertTy _ _ _ _ | assertEq _ _ _ _ _ | assertNeq _ _ _ _ _ | infer _ _ _ =>
            refine ⟨fun h rs hm => hr1 h rs ?_, fun h T hm => ht1 h T ?_, fun h b hm => hd1 h b ?_⟩ <;>
              (simp only [insertFact, removeFact, setLastOut] at hm; rcases hm with h' | h' <;>
                first | exact absurd (TCalcSpec.Term.app.inj h').1 (by decide) | exact h' | exact h'.1 | exact h'.1.1)
  have hrulesEmpty : ∀ {p0 s0}, DeduktiTrace p0 s0 → (∃ suf, cmds = p0 ++ suf) →
      ∀ u : UncondState s0, u.env.allRules = [] ∧ u.env.allTransparentNoULam := by
    intro p0 s0 htp ⟨suf, hpe⟩ u
    obtain ⟨hr0, ht0, hd0⟩ := hprefNil htp
      (fun c hc => hnoRules c (hpe ▸ List.mem_append_left _ hc))
      (fun c hc => hnoULam c (hpe ▸ List.mem_append_left _ hc))
    have hall : u.env.allRules = [] := by
      cases h : u.env.allRules with
      | nil => rfl
      | cons r _ =>
          obtain ⟨e, he, _, _, hre⟩ := u.env.allRulesHead r (h ▸ List.mem_cons_self)
          have hnil := hr0 _ _ (u.storeOk.symRules_iff.mpr ⟨e, he, rfl, rfl⟩)
          cases er : e.rules with
          | nil => rw [er] at hre; cases hre
          | cons _ _ => rw [er] at hnil; exact absurd (TCalcSpec.Term.app.inj hnil).1 (by decide)
    refine ⟨hall, ⟨fun e he => ⟨ht0 _ _ (u.storeOk.symTy_iff.mpr ⟨e, he, rfl, rfl⟩),
      fun b hb => hd0 _ _ (u.storeOk.symDef_iff.mpr ⟨e, he, rfl, by rw [hb]; rfl⟩)⟩,
      fun r hr => by rw [hall] at hr; cases hr⟩⟩
  obtain ⟨u, pos, negs, hform, hbod, hsr, hpos, htz, hnegs⟩ :=
    deduktiKernel_general_soundness htr
      (fun htp hsuf u0 => by
        obtain ⟨hempty, hnu0⟩ := hrulesEmpty htp hsuf u0
        have hpvNil : u0.admittedProv = [] := List.map_eq_nil_iff.mp (u0.provMatch.trans hempty)
        have hnoR : ∀ r, ¬ u0.env.toTheory.rule r := fun r hr => by
          change r ∈ u0.env.allRules.map RuleRecord.lfRule at hr; rw [hempty] at hr; cases hr
        exact ⟨(fun r hr => by rw [hempty] at hr; cases hr), hnu0,
          confluent_of_no_rule u0.env.closedBodies hnoR,
          (fun pv hpv => by rw [hpvNil] at hpv; cases hpv),
          (fun pv hpv => by rw [hpvNil] at hpv; cases hpv)⟩)
      (fun c hc => by
        have h := hnoULam c hc
        cases c <;> simp_all)
  obtain ⟨hempty, _⟩ := hrulesEmpty htr ⟨[], by simp⟩ u
  have htoR : u.env.toRules = [] := by simp [DeduktiEnv.toRules, hempty]
  rw [htoR] at htz
  refine ⟨u, pos, negs, hempty, hform, hbod, hsr, hpos, htz, fun ng hng => ?_⟩
  obtain ⟨hngExt, hngFn⟩ := hnegs ng hng
  refine hngFn (Theory.orthogonal_of_no_rule ng.snap.closedBodies (fun r hr => ?_))
  have := hngExt.rule r hr
  change r ∈ u.env.toRules at this; rw [htoR] at this; cases this

/-- **Headline Theorem 3 (Orthogonal Definition-Free Document Soundness — ZERO Confluence, ZERO SR)**:
    If a definition-free document's final rule list passes the executable checker
    `orthogonalCheck rules = true` (with no `ULam`), then *every prefix* is proved orthogonal,
    confluent, and left-linear automatically via `orthogonal_of_check` and
    `confluent_of_orthogonal`, and `InitBeforeRules` is discharged automatically from reachability
    via `initBeforeRules_of_trace`. Static-head cancellations carry **zero**
    obligations (`static_not_defines`). Only the exact obligations recorded by `cr/one` remain:
    `CancellableN` strictly on `rr.cancelledInjHeads`, `SortDisjoint` strictly when
    `rr.hasCrossSortAssign = true`, and `BetaNormalizing` strictly when `rr.hasFunEqHyp = true`! -/
theorem deduktiKernel_orthogonal_soundness {cmds store}
    (htr : DeduktiTrace cmds store)
    (hnoDefs : ∀ c ∈ cmds, match c with
      | .defn _ _ _ _ _ | .defInfer _ _ _ _ _ => False
      | _ => True)
    (hnoULam : ∀ c ∈ cmds, match c with
      | .decl _ _ T _ _ => noULam T = true
      | .thm _ _ T t _ => noULam T = true ∧ noULam t = true
      | .thmInfer _ _ t T _ => noULam t = true ∧ noULam T = true
      | .rule _ _ _ _ rhs => noULam rhs = true
      | .stepRule _ _ _ rhs _ => noULam rhs = true
      | .assertTy _ T t => noULam T = true ∧ noULam t = true
      | .assertEq _ t _ u _ => noULam t = true ∧ noULam u = true
      | .assertNeq _ t _ u _ => noULam t = true ∧ noULam u = true
      | .infer _ t _ => noULam t = true
      | _ => True)
    (horthRules : ∀ rules : List RewriteRule,
      (∀ u : UncondState store, u.env.toRules = rules → orthogonalCheck rules = true))
    (hinjOblig : ∀ {pre s}, DeduktiTrace pre s → (∃ suf, cmds = pre ++ suf) →
      ∀ u : UncondState s, ∀ pv ∈ u.admittedProv,
        ∀ cn ∈ pv.rr.cancelledInjHeads, CancellableN u.env.toTheory cn.1 cn.2)
    (hcsOblig : ∀ {pre s}, DeduktiTrace pre s → (∃ suf, cmds = pre ++ suf) →
      ∀ u : UncondState s, ∀ pv ∈ u.admittedProv,
        pv.rr.hasCrossSortAssign = true → SortDisjoint u.env.toProfile u.env.toTheory)
    (hfunOblig : ∀ {pre s}, DeduktiTrace pre s → (∃ suf, cmds = pre ++ suf) →
      ∀ u : UncondState s, ∀ pv ∈ u.admittedProv,
        pv.rr.hasFunEqHyp = true →
          SubjectReductionSub u.env.toProfile u.env.toTheory (fun _ => True) ∧
          BetaNormalizing u.env.toProfile u.env.toTheory) :
    ∃ (u : UncondState store) (pos : List VerifiedPositive) (negs : List VerifiedNeg),
      u.env.toTheory.Orthogonal ∧
      u.env.toTheory.FormedSignature u.env.toProfile ∧
      SubjectReductionSub u.env.toProfile u.env.toTheory (fun _ => True) ∧
      (∀ q ∈ pos, q.Holds u.env.toProfile u.env.toTheory) ∧
      (∀ q ∈ pos, match q with
        | .thm _ _ et eT | .assertTy _ et eT | .inferred _ et eT =>
            Mettapedia.Logic.TierZero.Scoped.Derives (Mettapedia.Logic.TierZero.Adequacy.Dedukti.theory u.env.toProfile u.env.toSig u.env.toRules) [] ([], .typing et eT) ∧
            ∃ g root, checkGraph (T := Mettapedia.Logic.TierZero.Adequacy.Dedukti.theory u.env.toProfile u.env.toSig u.env.toRules)
              [] g root ([], .typing et eT) = true
        | .assertEq _ et _ eu _ =>
            Mettapedia.Logic.TierZero.Scoped.Derives (Mettapedia.Logic.TierZero.Adequacy.Dedukti.theory u.env.toProfile u.env.toSig u.env.toRules) [] ([], .convert et eu) ∧
            ∃ g root, checkGraph (T := Mettapedia.Logic.TierZero.Adequacy.Dedukti.theory u.env.toProfile u.env.toSig u.env.toRules)
              [] g root ([], .convert et eu) = true) ∧
      (∀ ng ∈ negs, ¬ Conv ng.snap.toTheory ng.et ng.eu) := by
  obtain ⟨uf⟩ := deduktiKernel_unconditional_obligations htr
  have hchkFin : orthogonalCheck uf.env.toRules = true := horthRules uf.env.toRules uf rfl
  have hstoreProps : ∀ {p0 s0}, DeduktiTrace p0 s0 → (∃ suf, cmds = p0 ++ suf) →
      (∀ h d, s0 (.app "sym-def" [h, d]) → d = .app "none" []) ∧
      (∀ h T, s0 (.app "sym-ty" [h, T]) → noULam T = true) ∧
      (∀ h rs, s0 (.app "sym-rules" [h, rs]) → ∀ lrs, toTList? rs = some lrs →
        ∀ raw ∈ lrs, ∀ pc hd ps rhs, raw = .app "rdef" [pc, .app "sp" [hd, ps], rhs] → noULam rhs = true) := by
    intro p0 s0 htp ⟨suf, hpe⟩
    have hnd0 : ∀ c ∈ p0, match c with | .defn _ _ _ _ _ | .defInfer _ _ _ _ _ => False | _ => True :=
      fun c hc => hnoDefs c (hpe ▸ List.mem_append_left _ hc)
    have hnu0 : ∀ c ∈ p0, _ := fun c hc => hnoULam c (hpe ▸ List.mem_append_left _ hc)
    clear hpe suf
    induction htp with
    | nil => exact ⟨fun _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ h => h.elim⟩
    | @snoc p1 s1 c1 s2 htp1 hst ih =>
        obtain ⟨hd1, ht1, hr1⟩ := ih (fun c hc => hnd0 c (List.mem_append_left _ hc))
          (fun c hc => hnu0 c (List.mem_append_left _ hc))
        have hnd1 := hnd0 c1 (List.mem_append_right _ List.mem_cons_self)
        have hnu1 := hnu0 c1 (List.mem_append_right _ List.mem_cons_self)
        cases hst with
        | defn _ _ _ _ _ _ _ | defInfer _ _ _ _ _ _ _ => exact hnd1.elim
        | decl _ _ _ _ _ _ =>
            refine ⟨fun h d hm => ?_, fun h T hm => ?_, fun h rs hm lrs hlrs raw hraw => ?_⟩
            · rcases hm with h' | h' | h' | h' | h' | h'
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · injection h' with _ ha; injection ha with _ htl; exact (List.cons.inj htl).1
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact hd1 _ _ h'
            · rcases hm with h' | h' | h' | h' | h' | h'
              · injection h' with _ ha; injection ha with _ htl; rw [(List.cons.inj htl).1]; exact hnu1
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact ht1 _ _ h'
            · rcases hm with h' | h' | h' | h' | h' | h'
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · injection h' with _ ha; injection ha with _ htl; rw [(List.cons.inj htl).1] at hlrs
                cases hlrs; cases hraw
              · exact hr1 _ _ h' lrs hlrs raw hraw
        | thm _ _ _ _ _ _ _ =>
            refine ⟨fun h d hm => ?_, fun h T hm => ?_, fun h rs hm lrs hlrs raw hraw => ?_⟩
            · rcases hm with h' | h' | h' | h' | h' | h'
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · injection h' with _ ha; injection ha with _ htl; exact (List.cons.inj htl).1
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact hd1 _ _ h'
            · rcases hm with h' | h' | h' | h' | h' | h'
              · injection h' with _ ha; injection ha with _ htl; rw [(List.cons.inj htl).1]; exact hnu1.1
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact ht1 _ _ h'
            · rcases hm with h' | h' | h' | h' | h' | h'
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · injection h' with _ ha; injection ha with _ htl; rw [(List.cons.inj htl).1] at hlrs
                cases hlrs; cases hraw
              · exact hr1 _ _ h' lrs hlrs raw hraw
        | thmInfer _ _ _ _ _ _ _ =>
            refine ⟨fun h d hm => ?_, fun h T hm => ?_, fun h rs hm lrs hlrs raw hraw => ?_⟩
            · rcases hm with h' | ⟨h', _⟩
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · rcases h' with h'' | h'' | h'' | h'' | h'' | h''
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · injection h'' with _ ha; injection ha with _ htl; exact (List.cons.inj htl).1
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · exact hd1 _ _ h''
            · rcases hm with h' | ⟨h', _⟩
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · rcases h' with h'' | h'' | h'' | h'' | h'' | h''
                · injection h'' with _ ha; injection ha with _ htl; rw [(List.cons.inj htl).1]; exact hnu1.2
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · exact ht1 _ _ h''
            · rcases hm with h' | ⟨h', _⟩
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · rcases h' with h'' | h'' | h'' | h'' | h'' | h''
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h'').1 (by decide)
                · injection h'' with _ ha; injection ha with _ htl; rw [(List.cons.inj htl).1] at hlrs
                  cases hlrs; cases hraw
                · exact hr1 _ _ h'' lrs hlrs raw hraw
        | @rule _ _ _ _ _ old new _ _ _ _ hsr happ =>
            obtain ⟨u1⟩ := deduktiKernel_unconditional_obligations htp1
            have hstr := struct_sound u1.storeOk ctxOnlyFamHeads_nil happ
            dsimp only [StructCore] at hstr
            obtain ⟨e1, he1, _, holdEq⟩ := u1.storeOk.symRules_iff.mp hsr
            have hnewEq := hstr (e1.rules.map RuleRecord.raw) [_]
              (by rw [holdEq, toTList?_mkTList]) rfl
            refine ⟨fun h d hm => hd1 _ _ (hm.elim (fun h' => absurd (TCalcSpec.Term.app.inj h').1 (by decide)) And.left),
              fun h T hm => ht1 _ _ (hm.elim (fun h' => absurd (TCalcSpec.Term.app.inj h').1 (by decide)) And.left),
              fun h rs hm lrs hlrs raw hraw pc hd ps rhs hreq => ?_⟩
            rcases hm with h' | ⟨h', _⟩
            · injection h' with _ ha; injection ha with _ htl
              rw [(List.cons.inj htl).1, hnewEq, toTList?_mkTList] at hlrs
              cases Option.some.inj hlrs
              rcases List.mem_append.mp hraw with ho | hn
              · exact hr1 _ _ hsr _ (by rw [holdEq, toTList?_mkTList]) raw ho pc hd ps rhs hreq
              · simp only [List.mem_singleton] at hn; rw [hn] at hreq
                injection hreq with _ hra; injection hra with _ hrt; injection hrt with _ hrt2
                rw [← (List.cons.inj hrt2).1]; exact hnu1
            · exact hr1 _ _ h' lrs hlrs raw hraw pc hd ps rhs hreq
        | @stepRule _ _ _ _ _ old new _ _ hsr happ =>
            obtain ⟨u1⟩ := deduktiKernel_unconditional_obligations htp1
            have hstr := struct_sound u1.storeOk ctxOnlyFamHeads_nil happ
            dsimp only [StructCore] at hstr
            obtain ⟨e1, he1, _, holdEq⟩ := u1.storeOk.symRules_iff.mp hsr
            have hnewEq := hstr (e1.rules.map RuleRecord.raw) [_]
              (by rw [holdEq, toTList?_mkTList]) rfl
            refine ⟨fun h d hm => ?_, fun h T hm => ?_, fun h rs hm lrs hlrs raw hraw pc hd ps rhs hreq => ?_⟩
            · rcases hm with h' | h' | ⟨⟨h', _⟩, _⟩ <;>
                first | exact absurd (TCalcSpec.Term.app.inj h').1 (by decide) | exact hd1 _ _ h'
            · rcases hm with h' | h' | ⟨⟨h', _⟩, _⟩ <;>
                first | exact absurd (TCalcSpec.Term.app.inj h').1 (by decide) | exact ht1 _ _ h'
            · rcases hm with h' | h' | ⟨⟨h', _⟩, _⟩
              · exact absurd (TCalcSpec.Term.app.inj h').1 (by decide)
              · injection h' with _ ha; injection ha with _ htl
                rw [(List.cons.inj htl).1, hnewEq, toTList?_mkTList] at hlrs
                cases Option.some.inj hlrs
                rcases List.mem_append.mp hraw with ho | hn
                · exact hr1 _ _ hsr _ (by rw [holdEq, toTList?_mkTList]) raw ho pc hd ps rhs hreq
                · simp only [List.mem_singleton] at hn; rw [hn] at hreq
                  injection hreq with _ hra; injection hra with _ hrt; injection hrt with _ hrt2
                  rw [← (List.cons.inj hrt2).1]; exact hnu1
              · exact hr1 _ _ h' lrs hlrs raw hraw pc hd ps rhs hreq
        | init _ _ | regMod _ _ _ | require _ _ _ | beginRules _ _ _ _ | endRules _ _
        | assertTy _ _ _ _ | assertEq _ _ _ _ _ | assertNeq _ _ _ _ _ | infer _ _ _ =>
            refine ⟨fun h d hm => hd1 h d ?_, fun h T hm => ht1 h T ?_, fun h rs hm => hr1 h rs ?_⟩ <;>
              (simp only [insertFact, removeFact, setLastOut] at hm; rcases hm with h' | h' <;>
                first | exact absurd (TCalcSpec.Term.app.inj h').1 (by decide) | exact h' | exact h'.1 | exact h'.1.1)
  have hnuFinRhs : ∀ rr ∈ uf.env.allRules, noULam rr.rhs = true := by
    obtain ⟨_, _, hrF⟩ := hstoreProps htr ⟨[], by simp⟩
    intro rr hrr
    obtain ⟨e, he, _, _, hre⟩ := uf.env.allRulesHead rr hrr
    exact hrF _ _ (uf.storeOk.symRules_iff.mpr ⟨e, he, rfl, rfl⟩)
      (e.rules.map RuleRecord.raw) (toTList?_mkTList _) rr.raw
      (List.mem_map_of_mem hre) _ _ _ _ rr.rawEq
  have hprefixRules : ∀ {pre s}, DeduktiTrace pre s → (∃ suf, cmds = pre ++ suf) →
      ∀ u0 : UncondState s, ∀ r, u0.env.toTheory.rule r → r ∈ uf.env.toRules := by
    intro pre s htp ⟨suf, hpe⟩ u0 r hr
    obtain ⟨_, _, hr0⟩ := hstoreProps htp ⟨suf, hpe⟩
    obtain ⟨rr, hrr, rfl⟩ := List.mem_map.mp hr
    obtain ⟨e0, he0, _, _, hre0⟩ := u0.env.allRulesHead rr hrr
    have hnu0 : noULam rr.rhs = true :=
      hr0 _ _ (u0.storeOk.symRules_iff.mpr ⟨e0, he0, rfl, rfl⟩)
        (e0.rules.map RuleRecord.raw) (toTList?_mkTList _) rr.raw
        (List.mem_map_of_mem hre0) _ _ _ _ rr.rawEq
    have htr' : DeduktiTrace (pre ++ suf) store := hpe ▸ htr
    obtain ⟨rs', lrs', hmf, hlf, hsub⟩ :=
      trace_symRules_mono htp htr' (u0.storeOk.symRules_iff.mpr ⟨e0, he0, rfl, rfl⟩) (toTList?_mkTList _)
    obtain ⟨ef, hef, _, hrsf⟩ := uf.storeOk.symRules_iff.mp hmf
    rw [hrsf, toTList?_mkTList] at hlf; cases Option.some.inj hlf
    have hmemF : rr.raw ∈ ef.rules.map RuleRecord.raw := hsub rr.raw (List.mem_map_of_mem hre0)
    obtain ⟨rrf, hrrf, hrawEq⟩ := List.mem_map.mp hmemF
    have hrrfAll : rrf ∈ uf.env.allRules := uf.env.rulesSynced ef hef rrf hrrf
    have hlfeq := ruleRecord_lfRule_eq_of_raw_eq hrawEq.symm hnu0 (hnuFinRhs rrf hrrfAll)
    rw [hlfeq]; exact List.mem_map_of_mem hrrfAll
  have bodyNone : ∀ {e0 : DeduktiEnv}, e0.hasNoDefs → ∀ nm, e0.toTheory.body nm = none := by
    intro e0 hnd nm
    cases hb : e0.toTheory.body nm with
    | none => rfl
    | some b =>
        obtain ⟨x, hx, _, hxb⟩ := e0.mem_of_lookupBody hb
        have hdm := x.defMatch; rw [hnd x hx, hxb] at hdm; cases hdm
  have horthOf : ∀ {e0 : DeduktiEnv}, e0.hasNoDefs →
      (∀ r, e0.toTheory.rule r → r ∈ uf.env.toRules) →
      e0.toTheory.Orthogonal := fun hnd hcov =>
    orthogonal_of_check uf.env.toRules hcov (bodyNone hnd) hchkFin
  obtain ⟨u, pos, negs, _, hform, _, hsr, hpos, htz, hnegs⟩ :=
    general_soundness_core htr
      (fun {pre s} htp hsuf u0 hpmFn => by
        obtain ⟨suf, hpe⟩ := hsuf
        have hpm0 : u0.profilesMatch := hpmFn (initBeforeRules_of_trace htp)
        obtain ⟨hd0, ht0, hr0⟩ := hstoreProps htp ⟨suf, hpe⟩
        have hnd0 : u0.env.hasNoDefs := fun e he => by
          have h := hd0 _ _ (u0.storeOk.symDef_iff.mpr ⟨e, he, rfl, rfl⟩)
          cases hdr : e.defRaw with
          | none => rfl
          | some _ => rw [hdr] at h; exact absurd (TCalcSpec.Term.app.inj h).1 (by decide)
        have hnu0 : u0.env.allTransparentNoULam :=
          ⟨fun e he => ⟨ht0 _ _ (u0.storeOk.symTy_iff.mpr ⟨e, he, rfl, rfl⟩),
             fun b hb => by rw [hnd0 e he] at hb; cases hb⟩,
           fun rr hrr => by
             obtain ⟨e, he, _, _, hre⟩ := u0.env.allRulesHead rr hrr
             exact hr0 _ _ (u0.storeOk.symRules_iff.mpr ⟨e, he, rfl, rfl⟩)
               (e.rules.map RuleRecord.raw) (toTList?_mkTList _) rr.raw
               (List.mem_map_of_mem hre) _ _ _ _ rr.rawEq⟩
        have horth0 := horthOf hnd0 (hprefixRules htp ⟨suf, hpe⟩ u0)
        have hll0 : u0.env.allLeftLinear := fun rr hrr =>
          decide_eq_true (horth0.leftLinear rr.lfRule (List.mem_map_of_mem hrr))
        have hpreOrth : ∀ pv ∈ u0.admittedProv, pv.preEnv.toTheory.Orthogonal := fun pv hpv => by
          obtain ⟨hpeExt, _, _⟩ := u0.provExt pv (List.mem_append_left _ hpv)
          exact orthogonal_of_check uf.env.toRules
            (fun r hr => hprefixRules htp ⟨suf, hpe⟩ u0 r (hpeExt.rule r hr))
            (fun nm => by
              cases hb : pv.preEnv.toTheory.body nm with
              | none => rfl
              | some b =>
                  have := hpeExt.body nm b hb
                  rw [bodyNone hnd0 nm] at this; cases this)
            hchkFin
        refine ⟨hll0, hnu0, confluent_of_orthogonal horth0,
          fun pv hpv => confluent_of_orthogonal (hpreOrth pv hpv),
          fun pv hpv => ⟨hinjOblig htp ⟨suf, hpe⟩ u0 pv hpv,
            hcsOblig htp ⟨suf, hpe⟩ u0 pv hpv,
            fun hf => ⟨horth0.leftLinear, (hfunOblig htp ⟨suf, hpe⟩ u0 pv hpv hf).1,
              (hfunOblig htp ⟨suf, hpe⟩ u0 pv hpv hf).2⟩,
            fun hbad => (hbad ⟨fun rr hrr =>
                decide_eq_true ((hpreOrth pv hpv).leftLinear rr.lfRule (List.mem_map_of_mem hrr)),
              ⟨fun e he => by
                obtain ⟨hpeExt, _, hpeSym⟩ := u0.provExt pv (List.mem_append_left _ hpv)
                obtain ⟨e', he', _, _, htyRawEq⟩ := hpeSym e he
                have hndPre : e.defRaw = none := by
                  cases hdr : e.defRaw with
                  | none => rfl
                  | some b =>
                      have hdm := e.defMatch; rw [hdr] at hdm
                      cases hdl : e.defLF with
                      | none => rw [hdl] at hdm; cases hdm
                      | some blf =>
                          have := hpeExt.body _ _ ((pv.preEnv.lookupBody_of_mem he).trans hdl)
                          rw [bodyNone hnd0] at this; cases this
                exact ⟨htyRawEq ▸ (hnu0.1 e' he').1, fun _ hb => by rw [hndPre] at hb; cases hb⟩,
               fun rr hrr => hnu0.2 rr ((u0.provExt pv (List.mem_append_left _ hpv)).2.1 rr hrr)⟩,
              hnu0.2 pv.rr (by rw [← u0.provMatch]; exact List.mem_map_of_mem hpv),
              by unfold DeduktiEnv.toProfile; rw [hpm0 pv (List.mem_append_left _ hpv)]⟩).elim⟩⟩)
      (fun c hc => by have h := hnoULam c hc; cases c <;> simp_all)
  obtain ⟨hdF, _, _⟩ := hstoreProps htr ⟨[], by simp⟩
  have hndF : u.env.hasNoDefs := fun e he => by
    have h := hdF _ _ (u.storeOk.symDef_iff.mpr ⟨e, he, rfl, rfl⟩)
    cases hdr : e.defRaw with
    | none => rfl
    | some _ => rw [hdr] at h; exact absurd (TCalcSpec.Term.app.inj h).1 (by decide)
  have horthF := horthOf hndF (hprefixRules htr ⟨[], by simp⟩ u)
  refine ⟨u, pos, negs, horthF, hform, hsr, hpos, htz, fun ng hng => ?_⟩
  obtain ⟨hngExt, hngFn⟩ := hnegs ng hng
  exact hngFn (orthogonal_of_check uf.env.toRules
    (fun r hr => hprefixRules htr ⟨[], by simp⟩ u r (hngExt.rule r hr))
    (fun nm => by
      cases hb : ng.snap.toTheory.body nm with
      | none => rfl
      | some b =>
          have := hngExt.body nm b hb
          rw [bodyNone hndF nm] at this; cases this)
    hchkFin)

/-! ## Section 5: Positive and Negative Controls (15 Machine-Checked Theorems) -/

section Controls

/-! ### Positive Controls -/

/-- **Positive Control 1**: Rule-free LF typing `N : Type`, `Z : N` lifts to BOTH `HasType`
    and Tier-0 `Adequacy.Dedukti` `Mettapedia.Logic.TierZero.Scoped.Derives` & `checkGraph = true` DAG certificate! -/
theorem positive_control_rule_free_lf_dag :
    let sig : Sig := [.const "M.N" (.srt .type), .const "M.Z" (.con "M.N")]
    HasType LFProfile.standardLF (Theory.ofSig sig []) [] (.con "M.Z") (.con "M.N") ∧
    Mettapedia.Logic.TierZero.Scoped.Derives (Mettapedia.Logic.TierZero.Adequacy.Dedukti.theory LFProfile.standardLF sig []) [] ([], .typing (.con "M.Z") (.con "M.N")) ∧
    ∃ g root, checkGraph (T := Mettapedia.Logic.TierZero.Adequacy.Dedukti.theory LFProfile.standardLF sig [])
      [] g root ([], .typing (.con "M.Z") (.con "M.N")) = true := by
  intro sig
  have ht : HasType LFProfile.standardLF (Theory.ofSig sig []) [] (.con "M.Z") (.con "M.N") :=
    .con (by decide)
  exact ⟨ht, (Mettapedia.Logic.TierZero.Adequacy.Dedukti.derives_iff).mpr ht, (Mettapedia.Logic.TierZero.Adequacy.Dedukti.dag_iff ..).mpr ht⟩

/-- **Positive Control 2**: Orthogonal rule `plus Z y --> y` passes `orthogonalCheck = true`
    by kernel `decide`, yielding `Orthogonal` and `Confluent` with **zero** hypotheses! -/
theorem positive_control_orthogonal_plus_zero_hyps :
    let rPlus : RewriteRule :=
      ⟨.app (.app (.con "M.plus") (.con "M.Z")) (.var 0), .var 0⟩
    let sig : Sig :=
      [.const "M.N" (.srt .type),
       .const "M.Z" (.con "M.N"),
       .const "M.plus" (.pi (.con "M.N") (.pi (.con "M.N") (.con "M.N")))]
    let θ := Theory.ofSig sig [rPlus]
    orthogonalCheck [rPlus] = true ∧ θ.Orthogonal ∧ Confluent (Step θ) := by
  intro rPlus sig θ
  have hchk : orthogonalCheck [rPlus] = true := by decide
  have horth : θ.Orthogonal :=
    orthogonal_of_check [rPlus] (fun _ h => h) (fun nm => by
      change lookupBody sig nm = none
      simp [sig, lookupBody]) hchk
  exact ⟨hchk, horth, confluent_of_orthogonal horth⟩

/-- **Positive Control 3**: Static-head cancellation (`via`-style `eq x y` with static `eq`)
    is discharged automatically via `static_cancellableN` and matches Tier-0
    `DeduktiScopedObligations.static_cancellable` with **zero** `k-inj` obligations! -/
theorem positive_control_static_cancellation_via {θ : Theory}
    (hcr : Confluent (Step θ)) (hhead : θ.Headed) (hstat : ¬ θ.Defines "M.eq")
    {x₁ y₁ x₂ y₂ : LF.Term}
    (hcv : Conv θ (.app (.app (.con "M.eq") x₁) y₁) (.app (.app (.con "M.eq") x₂) y₂)) :
    Conv θ x₁ x₂ ∧ Conv θ y₁ y₂ := by
  have hfa := static_cancellableN hcr hhead hstat 2 [x₁, y₁] [x₂, y₂] rfl rfl hcv
  cases hfa with | cons hx hrest => cases hrest with | cons hy _ => exact ⟨hx, hy⟩

/-- **Positive Control 4**: First-order residual equations (`keep`-style `ttNoLam = true`)
    yield `NoLamReducts` automatically with **zero `BetaNormalizing`**! -/
theorem positive_control_keep_noLam_reducts :
    let rKeep : RewriteRule := ⟨.app (.con "M.keep") (.var 0), .var 0⟩
    let θ := Theory.ofSig [.const "M.A" (.srt .type), .const "M.keep" (.pi (.con "M.A") (.con "M.A"))] [rKeep]
    NoLamReducts θ (.app (.con "M.keep") (.var 0)) := by
  intro rKeep θ
  exact noLamReducts_of_theory_noLam
    (fun r hr => by simp [θ, Theory.ofSig, rKeep] at hr; subst hr; rfl)
    (fun c b hb => by
      change lookupBody _ c = some b at hb
      simp [lookupBody] at hb)
    (fun r hr => by
      simp [θ, Theory.ofSig, rKeep] at hr; subst hr; exact ⟨rfl, by decide⟩)
    rfl

/-- **Positive Control 5**: Impredicative product `(Kind, Type, Type)` holds under `cocProfile`
    (polymorphic identity type `∀ A : Type, A → A : Type`)! -/
theorem positive_control_coc_impredicative :
    HasType cocProfile (Theory.ofSig [] []) []
      (.pi (.srt .type) (.pi (.var 0) (.var 1))) (.srt .type) :=
  HasType.pi (domainSort := .kind) (codomainSort := .type) (resultSort := .type) (.sort rfl)
    (HasType.pi (domainSort := .type) (codomainSort := .type) (resultSort := .type)
      (.var rfl) (.var rfl) (by decide))
    (by decide)

/-- **Positive Control 6**: Rule-free `#ASSERTNOT` separates distinct static constructors `Z` and `S Z`! -/
theorem positive_control_rule_free_neq :
    let sig : Sig :=
      [.const "M.N" (.srt .type), .const "M.Z" (.con "M.N"),
       .const "M.S" (.pi (.con "M.N") (.con "M.N"))]
    let θ := Theory.ofSig sig []
    ¬ Conv θ (.con "M.Z") (.app (.con "M.S") (.con "M.Z")) := by
  intro sig θ hcv
  have hcr : Confluent (Step θ) :=
    confluent_of_no_rule (fun c b hb => by change lookupBody sig c = some b at hb; simp [sig, lookupBody] at hb)
      (fun _ h => nomatch h)
  obtain ⟨w, hw1, hw2⟩ := (conv_iff_joinable hcr).mp hcv
  have hroot : ∀ {a b}, RootStep θ a b →
      a = .con "M.Z" ∨ a = .con "M.S" ∨ a = .app (.con "M.S") (.con "M.Z") → False := by
    intro a b rs ha
    cases rs with
    | beta => rcases ha with h | h | h <;> cases h
    | @delta nm _ hb =>
        change lookupBody sig nm = some _ at hb; simp [sig, lookupBody] at hb
    | rule _ hr => cases hr
  have hnoStep : ∀ {t u}, Step θ t u → t = .con "M.Z" ∨ t = .app (.con "M.S") (.con "M.Z") → False := by
    intro t u st ht
    cases st with
    | inContext ctx rs =>
        rcases ht with h | h
        · cases ctx <;> simp only [Context.plug] at h
          · exact hroot rs (Or.inl h)
          all_goals cases h
        · cases ctx with
          | hole => exact hroot rs (Or.inr (Or.inr h))
          | appFunction c _ =>
              injection h with h1 _; cases c <;> simp only [Context.plug] at h1
              · exact hroot rs (Or.inr (Or.inl h1))
              all_goals cases h1
          | appArgument _ c =>
              injection h with _ h2; cases c <;> simp only [Context.plug] at h2
              · exact hroot rs (Or.inl h2)
              all_goals cases h2
          | piDomain _ _ | piBody _ _ | lamDomain _ _ | lamBody _ _ => cases h
  have hw1e : w = .con "M.Z" := by
    cases hw1 using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head st _ _ => exact (hnoStep st (Or.inl rfl)).elim
  have hw2e : w = .app (.con "M.S") (.con "M.Z") := by
    cases hw2 using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head st _ _ => exact (hnoStep st (Or.inr rfl)).elim
  rw [hw1e] at hw2e; cases hw2e

/-! ### Negative Controls -/

/-- **Negative Control 1**: `def k := Type.` is refused by `dk/def-infer` (`T ≠ Srt kind`). -/
theorem negative_control_def_infer_kind_refused {s m c t vis s'} :
    ¬ DeduktiStep s (.defInfer m c t (.app "Srt" [.app "kind" []]) vis) s' := by
  intro h; cases h with | defInfer _ _ _ _ _ _ hne => exact hne rfl

/-- **Negative Control 2**: Static-head symbol rewrite is refused by `head-definable` (`cr/one`). -/
theorem negative_control_static_head_rewrite_refused {env s} (hS : StoreOk env s)
    (hcan : EnvKindsCanonical env) {e} (he : e ∈ env.syms) (hst : e.kind = .static) :
    ¬ SDerivable (DeduktiTheory s) [] (.app "head-definable" [.app "Const" [e.modTok, e.nameTok]]) := by
  intro hd
  obtain ⟨e', he', heq, hk⟩ := head_definable_sound hS hcan ctxOnlyFamHeads_nil hd
  injection heq with _ ha; injection ha with hm htl; injection htl with hc _
  have := env.sym_unique he' he hm.symm hc.symm; subst this
  rcases hk with h | h <;> rw [hst] at h <;> cases h

/-- **Negative Control 3**: Forged `dk/step-rule` is refused when `checked-group` is empty,
    and mid-group `dk/decl` is refused when a rule group is open! -/
theorem negative_control_group_sealing_refused {env s} (hS : StoreOk env s) :
    (env.pendingGroup = none →
      ∀ pc h ps rhs rest s', ¬ DeduktiStep s (.stepRule pc h ps rhs rest) s') ∧
    (∀ pg, env.pendingGroup = some pg →
      ∀ m c T kind vis s', ¬ DeduktiStep s (.decl m c T kind vis) s') := by
  constructor
  · intro hnone pc h ps rhs rest s' hst
    cases hst with | stepRule _ hcg _ _ =>
      obtain ⟨_, _, hsome, _⟩ := hS.checkedGroup_iff.mp hcg
      rw [hnone] at hsome; cases hsome
  · intro pg hpg m c T kind vis s' hst
    rcases deduktiKernel_group_sealed hS hpg hst with ⟨_, _, _, _, _, _, _, h, _⟩ | ⟨h, _⟩ <;> cases h

/-- **Negative Control 4**: Impredicative `(Kind, Type, Type)` is refused under `lf` (`prod-rule`). -/
theorem negative_control_impredicative_refused_in_lf {env s} (hS : StoreOk env s) :
    ¬ SDerivable (DeduktiTheory s) []
      (.app "prod-rule" [.app "lf" [], .app "kind" [], .app "type" [], .app "type" []]) := by
  intro hd
  obtain ⟨r1, r2, r3, h1, h2, h3, hmem⟩ := prod_rule_sound hS ctxOnlyFamHeads_nil hd
  simp only [toSrt?] at h1 h2 h3
  cases Option.some.inj h1; cases Option.some.inj h2; cases Option.some.inj h3
  simp [toProfile, LFProfile.standardLF, LFProfile.typeTypeType, LFProfile.typeKindKind] at hmem

/-- **Negative Control 5 (Non-injective `k-inj` head)**: tagging a collapsing symbol `k-inj`
    violates `CancellableN`, showing why `CancellableN` on `cancelledInjHeads` cannot be omitted! -/
theorem negative_control_noninjective_kinj :
    let sig : Sig :=
      [.const "M.N" (.srt .type), .const "M.Z" (.con "M.N"),
       .const "M.S" (.pi (.con "M.N") (.con "M.N")),
       .const "M.c" (.pi (.con "M.N") (.con "M.N"))]
    let r1 : RewriteRule := ⟨.app (.con "M.c") (.con "M.Z"), .con "M.Z"⟩
    let r2 : RewriteRule := ⟨.app (.con "M.c") (.app (.con "M.S") (.con "M.Z")), .con "M.Z"⟩
    let θ := Theory.ofSig sig [r1, r2]
    ¬ CancellableN θ "M.c" 1 := by
  intro sig r1 r2 θ hcanc
  have hc1 : Conv θ (.app (.con "M.c") (.con "M.Z")) (.con "M.Z") := by
    simpa [r1, inst, instantiate] using
      Conv.rule (theory := θ) (rule := r1) List.mem_cons_self LF.Term.var
  have hc2 : Conv θ (.app (.con "M.c") (.app (.con "M.S") (.con "M.Z"))) (.con "M.Z") := by
    simpa [r2, inst, instantiate] using
      Conv.rule (theory := θ) (rule := r2) (List.mem_cons_of_mem _ List.mem_cons_self) LF.Term.var
  have heq : Conv θ (.con "M.Z") (.app (.con "M.S") (.con "M.Z")) := by
    have hfa := hcanc [.con "M.Z"] [.app (.con "M.S") (.con "M.Z")] rfl rfl
      (.trans _ _ _ hc1 (.symm _ _ hc2))
    cases hfa with | cons h _ => exact h
  have horth : θ.Orthogonal :=
    orthogonal_of_check [r1, r2] (fun _ h => h) (fun nm => by
      change lookupBody sig nm = none; simp [sig, lookupBody]) (by decide)
  obtain ⟨w, hw1, hw2⟩ := (conv_iff_joinable (confluent_of_orthogonal horth)).mp heq
  have hroot : ∀ {a b}, RootStep θ a b →
      a = .con "M.Z" ∨ a = .con "M.S" ∨ a = .app (.con "M.S") (.con "M.Z") → False := by
    intro a b rs ha
    cases rs with
    | beta => rcases ha with h | h | h <;> cases h
    | @delta nm _ hb =>
        change lookupBody sig nm = some _ at hb; simp [sig, lookupBody] at hb
    | rule σ hr =>
        simp only [θ, Theory.ofSig, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;>
          (simp only [r1, r2, inst, instantiate] at ha
           rcases ha with h | h | h <;> first | cases h | (injection h with h1 _; injection h1 with h2; exact absurd h2 (by decide)))
  have hno : ∀ {t u}, Step θ t u → t = .con "M.Z" ∨ t = .app (.con "M.S") (.con "M.Z") → False := by
    intro t u st ht
    cases st with
    | inContext ctx rs =>
        rcases ht with h | h
        · cases ctx <;> simp only [Context.plug] at h
          · exact hroot rs (Or.inl h)
          all_goals cases h
        · cases ctx with
          | hole => exact hroot rs (Or.inr (Or.inr h))
          | appFunction c _ =>
              injection h with h1 _; cases c <;> simp only [Context.plug] at h1
              · exact hroot rs (Or.inr (Or.inl h1))
              all_goals cases h1
          | appArgument _ c =>
              injection h with _ h2; cases c <;> simp only [Context.plug] at h2
              · exact hroot rs (Or.inl h2)
              all_goals cases h2
          | piDomain _ _ | piBody _ _ | lamDomain _ _ | lamBody _ _ => cases h
  have hw1e : w = .con "M.Z" := by
    cases hw1 using Relation.ReflTransGen.head_induction_on with
    | refl => rfl | head st _ _ => exact (hno st (Or.inl rfl)).elim
  have hw2e : w = .app (.con "M.S") (.con "M.Z") := by
    cases hw2 using Relation.ReflTransGen.head_induction_on with
    | refl => rfl | head st _ _ => exact (hno st (Or.inr rfl)).elim
  rw [hw1e] at hw2e; cases hw2e

/-- **Negative Control 6 (Non-left-linear Church-style counterexample: `[h] tag h h --> A`)**:
    In the signature `A : Type`, `B : Type`, `a : A`,
    `tag : (A → A) → (B → A) → Type`, with non-left-linear rule `[h] tag h h --> A`:
    * `ErasedConv` (matching `DeduktiKernel.tcalc`'s domain-ignoring `mp/pv-eq` + `cw/lam-ll`)
      equates `tag (λx:A. a) (λx:B. a)` with `A` in ONE erased rewrite step!
    * In Church-style `Dedukti`, BOTH `t = tag (λx:A. a) (λx:B. a)` and `A` are **strictly
      normal** (since `A ≠ B`), so unconditionally **`¬ Joinable θ t A`**!
    * Moreover, under `Confluent (Step θ)` (noting Klop 1980 on untyped `λβ + (D x x → E)`),
      **`¬ Conv θ t A`** AND **`¬ HasType standardLF θ [] a t`**!
    This shows why left-linearity cannot be omitted from Church-style conversion lifting. -/
theorem negative_control_nonlinear_lam_domain_cast :
    let sig : Sig :=
      [.const "M.A" (.srt .type),
       .const "M.B" (.srt .type),
       .const "M.a" (.con "M.A"),
       .const "M.tag" (.pi (.pi (.con "M.A") (.con "M.A"))
                        (.pi (.pi (.con "M.B") (.con "M.A")) (.srt .type)))]
    let rTag : RewriteRule :=
      ⟨.app (.app (.con "M.tag") (.var 0)) (.var 0), .con "M.A"⟩
    let θ := Theory.ofSig sig [rTag]
    let t := LF.Term.app (.app (.con "M.tag") (.lam (.con "M.A") (.con "M.a")))
               (.lam (.con "M.B") (.con "M.a"))
    ErasedConv θ (erase t) (erase (.con "M.A")) ∧
    (∀ u, ¬ Step θ t u) ∧
    (∀ u, ¬ Step θ (.con "M.A") u) ∧
    ¬ (∃ w, Reduces θ t w ∧ Reduces θ (.con "M.A") w) ∧
    (Confluent (Step θ) →
      ¬ Conv θ t (.con "M.A") ∧
      ¬ HasType LFProfile.standardLF θ [] (.con "M.a") t) := by
  intro sig rTag θ t
  have hec : ErasedConv θ (erase t) (erase (.con "M.A")) := by
    refine .rel _ _ ?_
    have hr : EStep θ (einst (fun _ => .lam (.con "M.a")) (erase rTag.lhs))
        (einst (fun _ => .lam (.con "M.a")) (erase rTag.rhs)) :=
      .rule (fun _ => .lam (.con "M.a")) List.mem_cons_self
    simpa [t, rTag, erase, einst, einstantiate, elift] using hr
  have hnoBody : ∀ c b, θ.body c = some b → False := fun c b hb => by
    change lookupBody sig c = some b at hb
    simp [sig, lookupBody] at hb
  have hroot : ∀ {a b}, RootStep θ a b →
      (∃ c, a = .con c) ∨ (∃ c, a = .lam (.con c) (.con "M.a")) ∨
      a = .app (.con "M.tag") (.lam (.con "M.A") (.con "M.a")) ∨ a = t → False := by
    intro a b rs ha
    cases rs with
    | beta =>
        dsimp only [t] at ha
        rcases ha with ⟨_, h⟩ | ⟨_, h⟩ | h | h <;> cases h
    | delta hb => exact hnoBody _ _ hb
    | rule σ hr =>
        simp only [θ, Theory.ofSig, List.mem_singleton] at hr; subst hr
        simp only [rTag, inst, instantiate, t] at ha
        rcases ha with ⟨_, h⟩ | ⟨_, h⟩ | h | h
        · cases h
        · cases h
        · cases h
        · injection h with h1 h2; injection h1 with _ h1'
          have hbad : LF.Term.lam (.con "M.A") (.con "M.a") = .lam (.con "M.B") (.con "M.a") :=
            h1'.symm.trans h2
          injection hbad with hd _; injection hd with hne; exact absurd hne (by decide)
  have hnormCon : ∀ c u, ¬ Step θ (.con c) u := by
    intro c u st
    generalize hs : LF.Term.con c = src at st
    cases st with | inContext ctx rs =>
      cases ctx <;> simp only [Context.plug] at hs
      · exact hroot rs (Or.inl ⟨c, hs.symm⟩)
      all_goals cases hs
  have hnormA : ∀ u, ¬ Step θ (.con "M.A") u := hnormCon "M.A"
  have hnormLam : ∀ c u, ¬ Step θ (.lam (.con c) (.con "M.a")) u := by
    intro c u st
    generalize hs : LF.Term.lam (.con c) (.con "M.a") = src at st
    cases st with | inContext ctx rs =>
      cases ctx with
      | hole => exact hroot rs (Or.inr (Or.inl ⟨c, hs.symm⟩))
      | lamDomain c' _ =>
          injection hs with h1 _
          exact hnormCon c _ (by rw [h1]; exact Step.inContext c' rs)
      | lamBody _ c' =>
          injection hs with _ h2
          exact hnormCon "M.a" _ (by rw [h2]; exact Step.inContext c' rs)
      | appFunction _ _ | appArgument _ _ | piDomain _ _ | piBody _ _ => cases hs
  have hnormT : ∀ u, ¬ Step θ t u := by
    intro u st
    generalize hs : t = src at st
    cases st with | inContext ctx rs =>
      cases ctx with
      | hole => exact hroot rs (Or.inr (Or.inr (Or.inr hs.symm)))
      | appFunction c' _ =>
          dsimp only [t, Context.plug] at hs; injection hs with h1 _
          cases c' with
          | hole => exact hroot rs (Or.inr (Or.inr (Or.inl h1.symm)))
          | appFunction c'' _ =>
              injection h1 with h2 _
              exact hnormCon "M.tag" _ (by rw [h2]; exact Step.inContext c'' rs)
          | appArgument _ c'' =>
              injection h1 with _ h2
              exact hnormLam "M.A" _ (by rw [h2]; exact Step.inContext c'' rs)
          | piDomain _ _ | piBody _ _ | lamDomain _ _ | lamBody _ _ => cases h1
      | appArgument _ c' =>
          dsimp only [t, Context.plug] at hs; injection hs with _ h2
          exact hnormLam "M.B" _ (by rw [h2]; exact Step.inContext c' rs)
      | piDomain _ _ | piBody _ _ | lamDomain _ _ | lamBody _ _ =>
          dsimp only [t, Context.plug] at hs; cases hs
  have hnotJoin : ¬ (∃ w, Reduces θ t w ∧ Reduces θ (.con "M.A") w) := by
    rintro ⟨w, hw1, hw2⟩
    have h1 : w = t := by
      cases hw1 using Relation.ReflTransGen.head_induction_on with
      | refl => rfl | head st _ _ => exact (hnormT _ st).elim
    have h2 : w = .con "M.A" := by
      cases hw2 using Relation.ReflTransGen.head_induction_on with
      | refl => rfl | head st _ _ => exact (hnormA _ st).elim
    rw [h1] at h2; dsimp only [t] at h2; cases h2
  refine ⟨hec, hnormT, hnormA, hnotJoin, fun hcr => ?_⟩
  have hncv : ¬ Conv θ t (.con "M.A") := fun hcv => hnotJoin ((conv_iff_joinable hcr).mp hcv)
  have hhead : θ.Headed := fun r hr => by
    simp [θ, Theory.ofSig, rTag] at hr; subst hr; exact ⟨"M.tag", rfl⟩
  have hcb : θ.ClosedBodies := fun c b hb => (hnoBody c b hb).elim
  have hfun : Functional LFProfile.standardLF := toProfile_functional none
  exact ⟨hncv, fun ht => hncv (.symm _ _ (HasType.unique hfun hcr hhead hcb (.con "M.a")
    (.con (by decide)) ht))⟩

/-- **Negative Control 7 (Unbound RHS pattern variable refused)**: `pvars-bound (PVar k)` cannot
    be derived in an empty `G` context (`pvars_bound_elab_sound`). -/
theorem negative_control_unbound_rhs_pvar_refused {env s} (hS : StoreOk env s)
    {k : TTerm} (hk : closedAtom k = true) :
    ¬ SDerivable (DeduktiTheory s) [] (.app "pvars-bound" [.app "PVar" [k]]) := by
  intro hd
  have hpv : Elab 0 [] (.app "PVar" [k]) (.var (encTermNat k)) := by
    simpa using (Elab.pvar (d := 0) (gs := []) hk)
  obtain ⟨e, _, huses, _, hdet⟩ :=
    pvars_bound_elab_sound hS ctxOnlyFamHeads_nil hd [] (.var (encTermNat k)) []
      hpv (fun _ _ hm => nomatch hm)
  have heq : e = .var (encTermNat k) := hdet (by simp [noULam])
  rw [heq] at huses; simp [usesOnly] at huses

/-- **Negative Control 8 (Overlapping rules break weak-head negative convertibility)**:
    With `g Z --> Z` and `f (g Z) --> Z`:
    * `orthogonalCheck [r1, r2] = false` (rejected by the orthogonality checker!),
    * `Conv θ (f (g Z)) Z` holds in 1 step via `r2`, yet
    * Inner weak-head reduction `g Z → Z` (as performed by `mp/app-ok`) yields `f Z`, where BOTH
      `f Z` and `Z` are strictly normal (`¬ Joinable θ (f Z) Z`).
    This shows why orthogonality cannot be dropped from `dk/assert-neq` (`typed-conv-b ... ff`). -/
theorem negative_control_overlapping_assert_neq :
    let sig : Sig :=
      [.const "M.N" (.srt .type), .const "M.Z" (.con "M.N"),
       .const "M.g" (.pi (.con "M.N") (.con "M.N")),
       .const "M.f" (.pi (.con "M.N") (.con "M.N"))]
    let r1 : RewriteRule := ⟨.app (.con "M.g") (.con "M.Z"), .con "M.Z"⟩
    let r2 : RewriteRule := ⟨.app (.con "M.f") (.app (.con "M.g") (.con "M.Z")), .con "M.Z"⟩
    let θ := Theory.ofSig sig [r1, r2]
    orthogonalCheck [r1, r2] = false ∧
    Conv θ (.app (.con "M.f") (.app (.con "M.g") (.con "M.Z"))) (.con "M.Z") ∧
    Step θ (.app (.con "M.f") (.app (.con "M.g") (.con "M.Z"))) (.app (.con "M.f") (.con "M.Z")) ∧
    (∀ u, ¬ Step θ (.app (.con "M.f") (.con "M.Z")) u) ∧
    (∀ u, ¬ Step θ (.con "M.Z") u) ∧
    ¬ (∃ w, Reduces θ (.app (.con "M.f") (.con "M.Z")) w ∧ Reduces θ (.con "M.Z") w) := by
  intro sig r1 r2 θ
  have hchk : orthogonalCheck [r1, r2] = false := by decide
  have hcv : Conv θ (.app (.con "M.f") (.app (.con "M.g") (.con "M.Z"))) (.con "M.Z") := by
    simpa [r2, inst, instantiate] using
      Conv.rule (theory := θ) (rule := r2) (List.mem_cons_of_mem _ List.mem_cons_self) LF.Term.var
  have hstep : Step θ (.app (.con "M.f") (.app (.con "M.g") (.con "M.Z")))
      (.app (.con "M.f") (.con "M.Z")) := by
    simpa [Context.plug, r1, inst, instantiate] using
      Step.inContext (theory := θ) (.appArgument (.con "M.f") .hole)
        (RootStep.rule (rule := r1) LF.Term.var List.mem_cons_self)
  have hnoBody : ∀ c b, θ.body c = some b → False := fun c b hb => by
    change lookupBody sig c = some b at hb; simp [sig, lookupBody] at hb
  have hroot : ∀ {a b}, RootStep θ a b →
      (∃ c, a = .con c) ∨ a = .app (.con "M.f") (.con "M.Z") → False := by
    intro a b rs ha
    cases rs with
    | beta => rcases ha with ⟨_, h⟩ | h <;> cases h
    | delta hb => exact hnoBody _ _ hb
    | rule σ hr =>
        simp only [θ, Theory.ofSig, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;>
          (simp only [r1, r2, inst, instantiate] at ha
           rcases ha with ⟨_, h⟩ | h <;> first
             | cases h
             | (injection h with h1 _; injection h1 with hne; exact absurd hne (by decide)))
  have hnormCon : ∀ c u, ¬ Step θ (.con c) u := by
    intro c u st
    generalize hs : LF.Term.con c = src at st
    cases st with | inContext ctx rs =>
      cases ctx <;> simp only [Context.plug] at hs
      · exact hroot rs (Or.inl ⟨c, hs.symm⟩)
      all_goals cases hs
  have hnormZ : ∀ u, ¬ Step θ (.con "M.Z") u := hnormCon "M.Z"
  have hnormFZ : ∀ u, ¬ Step θ (.app (.con "M.f") (.con "M.Z")) u := by
    intro u st
    generalize hs : LF.Term.app (.con "M.f") (.con "M.Z") = src at st
    cases st with | inContext ctx rs =>
      cases ctx with
      | hole => exact hroot rs (Or.inr hs.symm)
      | appFunction c' _ =>
          injection hs with h1 _
          exact hnormCon "M.f" _ (by rw [h1]; exact Step.inContext c' rs)
      | appArgument _ c' =>
          injection hs with _ h2
          exact hnormZ _ (by rw [h2]; exact Step.inContext c' rs)
      | piDomain _ _ | piBody _ _ | lamDomain _ _ | lamBody _ _ => cases hs
  have hnj : ¬ (∃ w, Reduces θ (.app (.con "M.f") (.con "M.Z")) w ∧ Reduces θ (.con "M.Z") w) := by
    rintro ⟨w, hw1, hw2⟩
    have h1 : w = .app (.con "M.f") (.con "M.Z") := by
      cases hw1 using Relation.ReflTransGen.head_induction_on with
      | refl => rfl | head st _ _ => exact (hnormFZ _ st).elim
    have h2 : w = .con "M.Z" := by
      cases hw2 using Relation.ReflTransGen.head_induction_on with
      | refl => rfl | head st _ _ => exact (hnormZ _ st).elim
    rw [h1] at h2; cases h2
  exact ⟨hchk, hcv, hstep, hnormFZ, hnormZ, hnj⟩

/-- **Negative Control 9**: `dk/init` initialization discipline and sealing:
    (1) `emptyStore` refuses every non-`dk/init` command (`15/15` admit rules);
    (2) any initialized store (`s (profile cur p)`) refuses a second `dk/init`;
    (3) any store with an open rule group (`env.pendingGroup = some pg`) refuses `dk/init`. -/
theorem negative_control_init_sealing_and_reinit_refused :
    (∀ cmd s', (∀ prof, cmd ≠ .init prof) → ¬ DeduktiStep emptyStore cmd s') ∧
    (∀ s p prof s', s (.app "profile" [.app "cur" [], p]) → ¬ DeduktiStep s (.init prof) s') ∧
    (∀ env s pg prof s', StoreOk env s → env.pendingGroup = some pg →
      ¬ DeduktiStep s (.init prof) s') := by
  refine ⟨fun cmd s' hne h => ?_, fun _ p _ _ hp h => ?_, fun _ _ _ _ _ hS hpg h => ?_⟩
  · cases h with
    | init _ _ => exact hne _ rfl
    | regMod hp _ _ | require hp _ _ | decl hp _ _ _ _ _ | defn hp _ _ _ _ _ _
    | thm hp _ _ _ _ _ _ | defInfer hp _ _ _ _ _ _ | thmInfer hp _ _ _ _ _ _
    | rule hp _ _ _ _ _ | beginRules hp _ _ _ | stepRule hp _ _ _ | endRules hp _
    | assertTy hp _ _ _ | assertEq hp _ _ _ _ | assertNeq hp _ _ _ _ | infer hp _ _ =>
        exact hp.elim fun _ hf => hf
  · cases h with | init habs _ => exact habs p hp
  · rcases deduktiKernel_group_sealed hS hpg h with ⟨_, _, _, _, _, _, _, heq, _⟩ | ⟨heq, _⟩ <;> cases heq

end Controls

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelSoundness
