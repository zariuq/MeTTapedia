module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
public meta import Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.MM0KernelHelpers
public meta import Mettapedia.GSLT.Compilation.Hosting.EngineStep.MM0KernelHelpers

/-!
# Soundness and Specification Pairing of `MM0Kernel.tcalc`

Proves end-to-end semantic soundness and `.mm0`/`.mmu` specification pairing of the
declarative 121-rule Metamath Zero (MM0) kernel `Mettapedia/metta/gslt/module/MM0Kernel.tcalc`
(`107` `infer` rules + `14` append-only `admit` rules, zero `take` rules), targeting
`Mettapedia.Languages.MM0.Kernel` through the single total positional translation in
`MM0KernelHelpers`.

1. **What is proved vs. what is checked (honest boundary):**
   * **Proved in the Lean kernel:** rule-count verification (`mm0Kernel_rule_counts`,
     zero axioms: `121` total = `107` `infer` + `14` `admit`, `14` `admit-step`,
     `18` `store-map`), preservation of all `106` non-`spec/eof` `infer` rules under
     unmodified `RuleFileReader.PaperTheory`, preservation of `spec/eof` under universal
     `store-map` key absence (`MM0Theory`), preservation of all `14` append-only `admit`
     transition steps (`mm0AdmitStep_preserves_inv`, `mm0Reachable_inv`), end-to-end
     specification pairing (`mm0Kernel_paired_soundness`, `mm0Kernel_paired_axioms_exact`,
     `mm0Kernel_paired_theorem_derives`, `mm0Kernel_paired_theorem_derives_no_dummies`,
     `mm0Kernel_paired_specAdmission_verify`), standalone `.mmu` soundness
     (`mm0Kernel_standalone_theorem_derives`), and positive and negative kernel controls
     (including the `blank_binder_alias` / MM0 issue #211 suite).
   * **Checked by build-time `#guard` evaluation (NOT a kernel proof term):**
     `mm0KernelText` embeds the entire `934`-line `MM0Kernel.tcalc` verbatim via
     `include_str` (zero header slicing needed). Elaboration-time `#guard` checks verify
     that `TCalcSpec.Text.readFile mm0KernelText` succeeds with `201` entries matching
     `mm0Rules` (`121` rules via `decodeRules (.spine "cons" "nil")`),
     `mm0AdmitStepForms` (`14` entries), and `mm0StoreMapForms` (`18` entries), with no
     unclassified top-level forms. The build fails if the `.tcalc` file drifts, but
     `#guard` is evaluation, not a kernel proof term. We omit `native_decide`
     (`Lean.ofReduceBool`).
2. **Shared MM0 semantics (honest boundary):**
   * `MM0Kernel.tcalc` checks declarative `.mmu` proof files paired directly against `.mm0`
     specifications targeting `Mettapedia.Languages.MM0.Kernel` (`Derives`, `Converts`,
     `Theory`, `SpecificationAdmission`, `DerivedTheoremExtension`) directly rather than
     compiling through `.mmb` bytecode (`kmVerify`). It reuses the exact same
     `Mettapedia.Languages.MM0.Kernel` proof system targeted by `RuleModuleSoundness`,
     `RuleModuleSemanticSoundness`, and `RuleModuleSpecSoundness`.
   * Theorem-elimination theorems prove that every theorem stated in the paired `.mm0`
     specification is derivable in `Kernel.Derives` from **only** the axioms stated in the
     paired `.mm0` specification (`(specificationAxioms specs).lookup`, eliminating all
     public and `local` derived theorems) in `decl.arguments ++ ds.map Binder.bound` for a
     finite list `ds` of declared non-strict, non-free dummy sorts (and in bare
     `decl.arguments` directly via `DerivedTheoremExtension.Derives.replaceTheorems` when
     no proof dummies are used).
3. **Wildcard, dummy-order, and C runner boundaries (honest boundaries):**
   * **In-kernel `.mm0` binder distinctness:** `mm0/spec-term`, `mm0/spec-def-abs`,
     `mm0/spec-def`, `mm0/spec-axiom`, and `mm0/spec-theorem` check `(wf-ctx nil nil $sbs)`
     directly inside `MM0Kernel.tcalc` (and `mm0/spec-def` additionally checks
     `(ctx-names $sbs $snames)` and `(wf-dummies $snames $sdms)`), mirroring the `.mmu`
     admission rules. Consequently `RawSpecEntry.bindersNodup` is **derived** from
     `MM0Reachable` (`mm0Reachable_spec_bindersNodup`), not assumed as an external hypothesis.
     (Syntactic tokenization of `.mm0` files — assigning distinct fresh tokens `"_#0"`,
     `"_#1"`, ... to blank `_` binders in `tests/mm0/mm0_spec_parse.h` — remains the reader
     step before `.tcalc` execution, and duplicate un-disambiguated tokens are rejected inside
     the kernel itself: see `negative_control_duplicate_spec_binder` and
     `negative_control_duplicate_spec_dummy`.)
   * **Wildcard negation in `spec/eof` and `admit`:** `RuleFileReader.PremInst.neq` and
     `PremInst.absent` read disequations and negated store scans directly through
     `TCalcSpec.HigherOrder.hoDiffers` with wildcard local slots (`$_` / `$_*`) left
     unbound (Law 6 sound disequation, matching both compiled C and interpreted reference
     engines). The existing `MM0Theory` / `AbsentKeySafe` wrapper is retained unchanged
     for API stability; all `106` `infer` rules other than `spec/eof` hold directly under
     raw `RuleFileReader.PaperTheory`. For the `14` `admit` rules, `MM0AdmitStep` enforces
     universal `store-map` key absence `∀ v, ¬ store (.app tbl [key, v])`. All
     `(/= a b)` disequations compare bound conclusion variables (zero wildcards).
   * **Definition dummy reordering:** `aed/dum` permits injective, sort-preserving dummy
     reordering in concrete `.mm0` definition bodies (`DefBodyAlphaMatches`); when dummy
     order matches literally, pairing refines directly onto
     `Kernel.SpecificationAdmission.verify?`.
   * **Active C runners:** `MM0Kernel.tcalc` is compiled by `rulec` into a standalone dual
     compiled/interpreted `.mmu`+`.mm0` runner (`tests/mm0/mm0_paper_bench.c` vs
     `tcalc/reference`), separate from the embedded `.mmb` and semantic checker
     (`native/mm0/mm0_compiled_kernel.c`, `mm0_spec_compiled.c`). This module does not
     verify the C code generator or `.mm0`/`.mmu` text parsers.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.MM0KernelSoundness

open TCalcSpec TCalcSpec.HigherOrder TCalcSpec.Text TCalcSpec.Theory
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.MM0KernelHelpers
open Mettapedia.Languages.MM0.Kernel

/-! ## Verbatim embedded `.tcalc` source and `#guard` alignment checks -/

/-- Exact verbatim text of `Mettapedia/metta/gslt/module/MM0Kernel.tcalc` (full file, no slice). -/
def mm0KernelText : String :=
  include_str "../../../../../../../metta/gslt/module/MM0Kernel.tcalc"

def mm0RulesPart2 : List PaperRule := [
  { kind := .infer, name := "bv/var", localNames := ["$G", "$v", "$s"], prems := [.atom "ctx-lookup" [.loc 0, .loc 1, .app "b-bound" [.loc 1, .loc 2]]], concls := [.app "is-bvar" [.loc 0, .app "Var" [.loc 1], .loc 2]] },
  { kind := .infer, name := "ty/bvar", localNames := ["$G", "$v", "$s"], prems := [.atom "ctx-lookup" [.loc 0, .loc 1, .app "b-bound" [.loc 1, .loc 2]]], concls := [.app "has-sort" [.loc 0, .app "Var" [.loc 1], .loc 2]] },
  { kind := .infer, name := "ty/rvar", localNames := ["$G", "$v", "$s", "$ds"], prems := [.atom "ctx-lookup" [.loc 0, .loc 1, .app "b-reg" [.loc 1, .loc 2, .loc 3]]], concls := [.app "has-sort" [.loc 0, .app "Var" [.loc 1], .loc 2]] },
  { kind := .infer, name := "ty/app", localNames := ["$c", "$bs", "$s", "$rd", "$G", "$args"], prems := [.atom "term-args" [.loc 0, .loc 1], .atom "term-ret" [.loc 0, .app "ret" [.loc 2, .loc 3]], .atom "fits-args" [.loc 4, .loc 5, .loc 1]], concls := [.app "has-sort" [.loc 4, .app "TApp" [.loc 0, .loc 5], .loc 2]] },
  { kind := .infer, name := "fit/bound", localNames := ["$G", "$e", "$s", "$v"], prems := [.atom "is-bvar" [.loc 0, .loc 1, .loc 2]], concls := [.app "fits-binder" [.loc 0, .loc 1, .app "b-bound" [.loc 3, .loc 2]]] },
  { kind := .infer, name := "fit/reg", localNames := ["$G", "$e", "$s", "$v", "$ds"], prems := [.atom "has-sort" [.loc 0, .loc 1, .loc 2]], concls := [.app "fits-binder" [.loc 0, .loc 1, .app "b-reg" [.loc 3, .loc 2, .loc 4]]] },
  { kind := .infer, name := "fits/nil", localNames := ["$G"], prems := [], concls := [.app "fits-args" [.loc 0, .app "nil" [], .app "nil" []]] },
  { kind := .infer, name := "fits/cons", localNames := ["$G", "$e", "$b", "$es", "$bs"], prems := [.atom "fits-binder" [.loc 0, .loc 1, .loc 2], .atom "fits-args" [.loc 0, .loc 3, .loc 4]], concls := [.app "fits-args" [.loc 0, .app "cons" [.loc 1, .loc 3], .app "cons" [.loc 2, .loc 4]]] },
  { kind := .infer, name := "stmt/ok", localNames := ["$G", "$e", "$s"], prems := [.atom "has-sort" [.loc 0, .loc 1, .loc 2], .atom "sort-prov" [.loc 2, .app "tt" []]], concls := [.app "is-stmt" [.loc 0, .loc 1]] },
  { kind := .infer, name := "cv/refl", localNames := ["$G", "$e", "$s"], prems := [.atom "has-sort" [.loc 0, .loc 1, .loc 2]], concls := [.app "conv-pf" [.loc 0, .app "CRefl" [.loc 1], .app "cres" [.loc 1, .loc 1, .loc 2]]] },
  { kind := .infer, name := "cv/sym", localNames := ["$G", "$c", "$l", "$r", "$s"], prems := [.atom "conv-pf" [.loc 0, .loc 1, .app "cres" [.loc 2, .loc 3, .loc 4]]], concls := [.app "conv-pf" [.loc 0, .app "CSym" [.loc 1], .app "cres" [.loc 3, .loc 2, .loc 4]]] },
  { kind := .infer, name := "cv/trans", localNames := ["$G", "$c1", "$l", "$m", "$s", "$c2", "$r"], prems := [.atom "conv-pf" [.loc 0, .loc 1, .app "cres" [.loc 2, .loc 3, .loc 4]], .atom "conv-pf" [.loc 0, .loc 5, .app "cres" [.loc 3, .loc 6, .loc 4]]], concls := [.app "conv-pf" [.loc 0, .app "CTrans" [.loc 1, .loc 5], .app "cres" [.loc 2, .loc 6, .loc 4]]] },
  { kind := .infer, name := "cv/cong", localNames := ["$c", "$bs", "$s", "$rd", "$G", "$cs", "$ls", "$rs"], prems := [.atom "term-args" [.loc 0, .loc 1], .atom "term-ret" [.loc 0, .app "ret" [.loc 2, .loc 3]], .atom "conv-args" [.loc 4, .loc 5, .loc 1, .app "lpair" [.loc 6, .loc 7]]], concls := [.app "conv-pf" [.loc 4, .app "CCong" [.loc 0, .loc 5], .app "cres" [.app "TApp" [.loc 0, .loc 6], .app "TApp" [.loc 0, .loc 7], .loc 2]]] },
  { kind := .infer, name := "cva/nil", localNames := ["$G"], prems := [], concls := [.app "conv-args" [.loc 0, .app "nil" [], .app "nil" [], .app "lpair" [.app "nil" [], .app "nil" []]]] },
  { kind := .infer, name := "cva/cons", localNames := ["$G", "$c", "$l", "$r", "$s", "$b", "$cs", "$bs", "$ls", "$rs"], prems := [.atom "conv-pf" [.loc 0, .loc 1, .app "cres" [.loc 2, .loc 3, .loc 4]], .atom "fits-binder" [.loc 0, .loc 2, .loc 5], .atom "fits-binder" [.loc 0, .loc 3, .loc 5], .atom "conv-args" [.loc 0, .loc 6, .loc 7, .app "lpair" [.loc 8, .loc 9]]], concls := [.app "conv-args" [.loc 0, .app "cons" [.loc 1, .loc 6], .app "cons" [.loc 5, .loc 7], .app "lpair" [.app "cons" [.loc 2, .loc 8], .app "cons" [.loc 3, .loc 9]]]] },
  { kind := .infer, name := "cv/unfold", localNames := ["$c", "$bs", "$s", "$rd", "$dms", "$body", "$G", "$args", "$imgs", "$sub1", "$sub", "$rhs"], prems := [.atom "term-args" [.loc 0, .loc 1], .atom "term-ret" [.loc 0, .app "ret" [.loc 2, .loc 3]], .atom "def-body" [.loc 0, .app "dbody" [.loc 4, .loc 5]], .atom "fits-args" [.loc 6, .loc 7, .loc 1], .atom "fresh-dummies" [.loc 6, .loc 7, .loc 4, .loc 8], .atom "zip-bind-args" [.loc 1, .loc 7, .loc 9], .atom "zip-dum-imgs" [.loc 4, .loc 8, .loc 9, .loc 10], .atom "subst-expr" [.loc 10, .loc 5, .loc 11], .atom "has-sort" [.loc 6, .loc 11, .loc 2]], concls := [.app "conv-pf" [.loc 6, .app "CUnfold" [.loc 0, .loc 7, .loc 8], .app "cres" [.app "TApp" [.loc 0, .loc 7], .loc 11, .loc 2]]] },
  { kind := .infer, name := "pf/hyp", localNames := ["$H", "$h", "$P", "$G"], prems := [.atom "hyp-lookup" [.loc 0, .loc 1, .loc 2]], concls := [.app "proves" [.loc 3, .loc 0, .app "PHyp" [.loc 1], .loc 2]] },
  { kind := .infer, name := "pf/let", localNames := ["$G", "$H", "$p1", "$P1", "", "$p2", "$P2"], prems := [.atom "proves" [.loc 0, .loc 1, .loc 2, .loc 3], .fresh 4 [.atom "proves" [.loc 0, .app "hbind" [.loc 4, .loc 3, .loc 1], .app "@apply" [.loc 5, .loc 4], .loc 6]]], concls := [.app "proves" [.loc 0, .loc 1, .app "PLet" [.loc 2, .lam (.app "@apply" [.loc 5, .bvar 0])], .loc 6]] },
  { kind := .infer, name := "pf/conv", localNames := ["$G", "$cw", "$tgt", "$src", "$s", "$H", "$p"], prems := [.atom "conv-pf" [.loc 0, .loc 1, .app "cres" [.loc 2, .loc 3, .loc 4]], .atom "sort-prov" [.loc 4, .app "tt" []], .atom "proves" [.loc 0, .loc 5, .loc 6, .loc 3]], concls := [.app "proves" [.loc 0, .loc 5, .app "PConv" [.loc 2, .loc 1, .loc 6], .loc 2]] },
  { kind := .infer, name := "pf/thm", localNames := ["$t", "$bs", "$hyps", "$concl", "$G", "$args", "$pairs", "$ihyps", "$H", "$subpfs", "$iconcl"], prems := [.atom "thm-decl" [.loc 0, .app "tdecl" [.loc 1, .loc 2, .loc 3]], .atom "fits-args" [.loc 4, .loc 5, .loc 1], .atom "zip-bind-args" [.loc 1, .loc 5, .loc 6], .atom "check-indep" [.loc 4, .loc 6, .loc 6], .atom "subst-list" [.loc 6, .loc 2, .loc 7], .atom "check-pfs" [.loc 4, .loc 8, .loc 9, .loc 7], .atom "subst-expr" [.loc 6, .loc 3, .loc 10]], concls := [.app "proves" [.loc 4, .loc 8, .app "PThm" [.loc 0, .loc 5, .loc 9], .loc 10]] },
  { kind := .infer, name := "pfs/nil", localNames := ["$G", "$H"], prems := [], concls := [.app "check-pfs" [.loc 0, .loc 1, .app "nil" [], .app "nil" []]] },
  { kind := .infer, name := "pfs/cons", localNames := ["$G", "$H", "$p", "$P", "$ps", "$Ps"], prems := [.atom "proves" [.loc 0, .loc 1, .loc 2, .loc 3], .atom "check-pfs" [.loc 0, .loc 1, .loc 4, .loc 5]], concls := [.app "check-pfs" [.loc 0, .loc 1, .app "cons" [.loc 2, .loc 4], .app "cons" [.loc 3, .loc 5]]] }
]

def mm0RulesPart3 : List PaperRule := [
  { kind := .infer, name := "wfc/nil", localNames := ["$seen", "$bnds"], prems := [], concls := [.app "wf-ctx" [.loc 0, .loc 1, .app "nil" []]] },
  { kind := .infer, name := "wfc/bound", localNames := ["$v", "$seen", "$s", "$bnds", "$rest"], prems := [.atom "not-in" [.loc 0, .loc 1], .atom "sort-strict" [.loc 2, .app "ff" []], .atom "wf-ctx" [.app "cons" [.loc 0, .loc 1], .app "cons" [.loc 0, .loc 3], .loc 4]], concls := [.app "wf-ctx" [.loc 1, .loc 3, .app "cons" [.app "b-bound" [.loc 0, .loc 2], .loc 4]]] },
  { kind := .infer, name := "wfc/reg", localNames := ["$v", "$seen", "$s", "$ds", "$bnds", "$rest"], prems := [.atom "not-in" [.loc 0, .loc 1], .atom "sort-def" [.loc 2, .app "ok" []], .atom "subset-list" [.loc 3, .loc 4], .atom "wf-ctx" [.app "cons" [.loc 0, .loc 1], .loc 4, .loc 5]], concls := [.app "wf-ctx" [.loc 1, .loc 4, .app "cons" [.app "b-reg" [.loc 0, .loc 2, .loc 3], .loc 5]]] },
  { kind := .infer, name := "wfd/nil", localNames := ["$seen"], prems := [], concls := [.app "wf-dummies" [.loc 0, .app "nil" []]] },
  { kind := .infer, name := "wfd/cons", localNames := ["$d", "$seen", "$s", "$rest"], prems := [.atom "not-in" [.loc 0, .loc 1], .atom "sort-strict" [.loc 2, .app "ff" []], .atom "sort-free" [.loc 2, .app "ff" []], .atom "wf-dummies" [.app "cons" [.loc 0, .loc 1], .loc 3]], concls := [.app "wf-dummies" [.loc 1, .app "cons" [.app "b-bound" [.loc 0, .loc 2], .loc 3]]] },
  { kind := .infer, name := "wfh/nil", localNames := ["$G"], prems := [], concls := [.app "wf-stmts" [.loc 0, .app "nil" []]] },
  { kind := .infer, name := "wfh/cons", localNames := ["$G", "$e", "$es"], prems := [.atom "is-stmt" [.loc 0, .loc 1], .atom "wf-stmts" [.loc 0, .loc 2]], concls := [.app "wf-stmts" [.loc 0, .app "cons" [.loc 1, .loc 2]]] },
  { kind := .infer, name := "wfhb/nil", localNames := ["$G", "$seen"], prems := [], concls := [.app "wf-hctx" [.loc 0, .loc 1, .app "hnil" [], .app "nil" []]] },
  { kind := .infer, name := "wfhb/cons", localNames := ["$h", "$seen", "$G", "$e", "$rest", "$es"], prems := [.atom "not-in" [.loc 0, .loc 1], .atom "is-stmt" [.loc 2, .loc 3], .atom "wf-hctx" [.loc 2, .app "cons" [.loc 0, .loc 1], .loc 4, .loc 5]], concls := [.app "wf-hctx" [.loc 2, .loc 1, .app "hbind" [.loc 0, .loc 3, .loc 4], .app "cons" [.loc 3, .loc 5]]] },
  { kind := .infer, name := "av/bound", localNames := ["$G", "$y", "$s", "$x"], prems := [.atom "ctx-lookup" [.loc 0, .loc 1, .app "b-bound" [.loc 1, .loc 2]], .neq (.loc 3) (.loc 1)], concls := [.app "absent-var" [.loc 0, .loc 3, .app "Var" [.loc 1]]] },
  { kind := .infer, name := "av/reg", localNames := ["$G", "$v", "$s", "$ds", "$x"], prems := [.atom "ctx-lookup" [.loc 0, .loc 1, .app "b-reg" [.loc 1, .loc 2, .loc 3]], .atom "not-in" [.loc 4, .loc 3]], concls := [.app "absent-var" [.loc 0, .loc 4, .app "Var" [.loc 1]]] },
  { kind := .infer, name := "av/app", localNames := ["$G", "$x", "$args", "$c"], prems := [.atom "absent-var-list" [.loc 0, .loc 1, .loc 2]], concls := [.app "absent-var" [.loc 0, .loc 1, .app "TApp" [.loc 3, .loc 2]]] },
  { kind := .infer, name := "avl/nil", localNames := ["$G", "$x"], prems := [], concls := [.app "absent-var-list" [.loc 0, .loc 1, .app "nil" []]] },
  { kind := .infer, name := "avl/cons", localNames := ["$G", "$x", "$e", "$es"], prems := [.atom "absent-var" [.loc 0, .loc 1, .loc 2], .atom "absent-var-list" [.loc 0, .loc 1, .loc 3]], concls := [.app "absent-var-list" [.loc 0, .loc 1, .app "cons" [.loc 2, .loc 3]]] },
  { kind := .infer, name := "ci/nil", localNames := ["$G", "$all"], prems := [], concls := [.app "check-indep" [.loc 0, .app "nil" [], .loc 1]] },
  { kind := .infer, name := "ci/reg", localNames := ["$G", "$rest", "$all", "$q", "$s", "$ds", "$e"], prems := [.atom "check-indep" [.loc 0, .loc 1, .loc 2]], concls := [.app "check-indep" [.loc 0, .app "cons" [.app "bpair" [.app "b-reg" [.loc 3, .loc 4, .loc 5], .loc 6], .loc 1], .loc 2]] },
  { kind := .infer, name := "ci/bound", localNames := ["$G", "$p", "$img", "$all", "$rest", "$s"], prems := [.atom "check-indep-row" [.loc 0, .loc 1, .loc 2, .loc 3], .atom "check-indep" [.loc 0, .loc 4, .loc 3]], concls := [.app "check-indep" [.loc 0, .app "cons" [.app "bpair" [.app "b-bound" [.loc 1, .loc 5], .app "Var" [.loc 2]], .loc 4], .loc 3]] },
  { kind := .infer, name := "cir/nil", localNames := ["$G", "$p", "$img"], prems := [], concls := [.app "check-indep-row" [.loc 0, .loc 1, .loc 2, .app "nil" []]] },
  { kind := .infer, name := "cir/self", localNames := ["$G", "$p", "$img", "$rest", "$s", "$e"], prems := [.atom "check-indep-row" [.loc 0, .loc 1, .loc 2, .loc 3]], concls := [.app "check-indep-row" [.loc 0, .loc 1, .loc 2, .app "cons" [.app "bpair" [.app "b-bound" [.loc 1, .loc 4], .loc 5], .loc 3]]] },
  { kind := .infer, name := "cir/bnd-diff", localNames := ["$p", "$q", "$G", "$img", "$e", "$rest", "$s"], prems := [.neq (.loc 0) (.loc 1), .atom "absent-var" [.loc 2, .loc 3, .loc 4], .atom "check-indep-row" [.loc 2, .loc 0, .loc 3, .loc 5]], concls := [.app "check-indep-row" [.loc 2, .loc 0, .loc 3, .app "cons" [.app "bpair" [.app "b-bound" [.loc 1, .loc 6], .loc 4], .loc 5]]] },
  { kind := .infer, name := "cir/reg-dep", localNames := ["$p", "$ds", "$G", "$img", "$rest", "$q", "$s", "$e"], prems := [.atom "in-list" [.loc 0, .loc 1], .atom "check-indep-row" [.loc 2, .loc 0, .loc 3, .loc 4]], concls := [.app "check-indep-row" [.loc 2, .loc 0, .loc 3, .app "cons" [.app "bpair" [.app "b-reg" [.loc 5, .loc 6, .loc 1], .loc 7], .loc 4]]] },
  { kind := .infer, name := "cir/reg-indep", localNames := ["$p", "$ds", "$G", "$img", "$e", "$rest", "$q", "$s"], prems := [.atom "not-in" [.loc 0, .loc 1], .atom "absent-var" [.loc 2, .loc 3, .loc 4], .atom "check-indep-row" [.loc 2, .loc 0, .loc 3, .loc 5]], concls := [.app "check-indep-row" [.loc 2, .loc 0, .loc 3, .app "cons" [.app "bpair" [.app "b-reg" [.loc 6, .loc 7, .loc 1], .loc 4], .loc 5]]] },
  { kind := .infer, name := "fd/nil", localNames := ["$G", "$seen_exprs"], prems := [], concls := [.app "fresh-dummies" [.loc 0, .loc 1, .app "nil" [], .app "nil" []]] },
  { kind := .infer, name := "fd/cons", localNames := ["$G", "$img", "$s", "$seen_exprs", "$dms", "$imgs", "$d"], prems := [.atom "is-bvar" [.loc 0, .app "Var" [.loc 1], .loc 2], .atom "absent-var-list" [.loc 0, .loc 1, .loc 3], .atom "fresh-dummies" [.loc 0, .app "cons" [.app "Var" [.loc 1], .loc 3], .loc 4, .loc 5]], concls := [.app "fresh-dummies" [.loc 0, .loc 3, .app "cons" [.app "b-bound" [.loc 6, .loc 2], .loc 4], .app "cons" [.loc 1, .loc 5]]] },
  { kind := .infer, name := "fv/bound", localNames := ["$G", "$y", "$s", "$allowed"], prems := [.atom "ctx-lookup" [.loc 0, .loc 1, .app "b-bound" [.loc 1, .loc 2]], .atom "in-list" [.loc 1, .loc 3]], concls := [.app "fv-sub" [.loc 0, .loc 3, .app "Var" [.loc 1]]] },
  { kind := .infer, name := "fv/reg", localNames := ["$G", "$v", "$s", "$ds", "$allowed"], prems := [.atom "ctx-lookup" [.loc 0, .loc 1, .app "b-reg" [.loc 1, .loc 2, .loc 3]], .atom "subset-list" [.loc 3, .loc 4]], concls := [.app "fv-sub" [.loc 0, .loc 4, .app "Var" [.loc 1]]] },
  { kind := .infer, name := "fv/app", localNames := ["$c", "$bs", "$s", "$rdeps", "$args", "$pairs", "$rimgs", "$allowed", "$G"], prems := [.atom "term-args" [.loc 0, .loc 1], .atom "term-ret" [.loc 0, .app "ret" [.loc 2, .loc 3]], .atom "zip-bind-args" [.loc 1, .loc 4, .loc 5], .atom "collect-imgs" [.loc 5, .loc 3, .loc 6], .atom "subset-list" [.loc 6, .loc 7], .atom "fv-sub-args" [.loc 8, .loc 5, .loc 7, .loc 5]], concls := [.app "fv-sub" [.loc 8, .loc 7, .app "TApp" [.loc 0, .loc 4]]] },
  { kind := .infer, name := "fva/nil", localNames := ["$G", "$all", "$allowed"], prems := [], concls := [.app "fv-sub-args" [.loc 0, .loc 1, .loc 2, .app "nil" []]] },
  { kind := .infer, name := "fva/bound", localNames := ["$G", "$all", "$allowed", "$rest", "$p", "$s", "$e"], prems := [.atom "fv-sub-args" [.loc 0, .loc 1, .loc 2, .loc 3]], concls := [.app "fv-sub-args" [.loc 0, .loc 1, .loc 2, .app "cons" [.app "bpair" [.app "b-bound" [.loc 4, .loc 5], .loc 6], .loc 3]]] },
  { kind := .infer, name := "fva/reg", localNames := ["$all", "$ds", "$bimgs", "$allowed", "$ext", "$G", "$e", "$rest", "$q", "$s"], prems := [.atom "collect-imgs" [.loc 0, .loc 1, .loc 2], .atom "append-list" [.loc 2, .loc 3, .loc 4], .atom "fv-sub" [.loc 5, .loc 4, .loc 6], .atom "fv-sub-args" [.loc 5, .loc 0, .loc 3, .loc 7]], concls := [.app "fv-sub-args" [.loc 5, .loc 0, .loc 3, .app "cons" [.app "bpair" [.app "b-reg" [.loc 8, .loc 9, .loc 1], .loc 6], .loc 7]]] }
]

def mm0RulesPart4 : List PaperRule := [
  { kind := .admit, name := "mm0/begin", localNames := ["$_old"], prems := [.absent (.app "pub-inited" [.app "ok" [], .loc 0])], concls := [.app "pub-inited" [.app "ok" [], .app "ok" []], .app "pub-at" [.app "p0" [], .app "ok" []], .app "spec-at" [.app "p0" [], .app "ok" []]] },
  { kind := .admit, name := "mm0/sort", localNames := ["$pp", "$_old", "$pq", "$s", "$pure", "$strict", "$prov", "$free"], prems := [.atom "pub-at" [.loc 0, .app "ok" []], .absent (.app "pub-past" [.loc 0, .loc 1]), .absent (.app "pub-at" [.loc 2, .loc 1]), .absent (.app "sort-def" [.loc 3, .loc 1])], concls := [.app "sort-def" [.loc 3, .app "ok" []], .app "sort-pure" [.loc 3, .loc 4], .app "sort-strict" [.loc 3, .loc 5], .app "sort-prov" [.loc 3, .loc 6], .app "sort-free" [.loc 3, .loc 7], .app "pub-past" [.loc 0, .app "ok" []], .app "pub-at" [.loc 2, .app "ok" []], .app "pub-link" [.loc 0, .loc 2], .app "pub-item" [.loc 2, .app "pitem" [.app "k-sort" [], .loc 3]]] },
  { kind := .admit, name := "mm0/term", localNames := ["$pp", "$_old", "$pq", "$c", "$bs", "$rs", "$bnds", "$rdeps"], prems := [.atom "pub-at" [.loc 0, .app "ok" []], .absent (.app "pub-past" [.loc 0, .loc 1]), .absent (.app "pub-at" [.loc 2, .loc 1]), .absent (.app "term-ret" [.loc 3, .loc 1]), .atom "wf-ctx" [.app "nil" [], .app "nil" [], .loc 4], .atom "sort-pure" [.loc 5, .app "ff" []], .atom "ctx-bounds" [.loc 4, .loc 6], .atom "subset-list" [.loc 7, .loc 6]], concls := [.app "term-args" [.loc 3, .loc 4], .app "term-ret" [.loc 3, .app "ret" [.loc 5, .loc 7]], .app "term-vis" [.loc 3, .app "v-pub" []], .app "pub-past" [.loc 0, .app "ok" []], .app "pub-at" [.loc 2, .app "ok" []], .app "pub-link" [.loc 0, .loc 2], .app "pub-item" [.loc 2, .app "pitem" [.app "k-term" [], .loc 3]]] },
  { kind := .admit, name := "mm0/def", localNames := ["$pp", "$_old", "$pq", "$c", "$bs", "$rs", "$names", "$bnds", "$rdeps", "$dms", "$G", "$body"], prems := [.atom "pub-at" [.loc 0, .app "ok" []], .absent (.app "pub-past" [.loc 0, .loc 1]), .absent (.app "pub-at" [.loc 2, .loc 1]), .absent (.app "term-ret" [.loc 3, .loc 1]), .atom "wf-ctx" [.app "nil" [], .app "nil" [], .loc 4], .atom "sort-pure" [.loc 5, .app "ff" []], .atom "ctx-names" [.loc 4, .loc 6], .atom "ctx-bounds" [.loc 4, .loc 7], .atom "subset-list" [.loc 8, .loc 7], .atom "wf-dummies" [.loc 6, .loc 9], .atom "append-list" [.loc 4, .loc 9, .loc 10], .atom "has-sort" [.loc 10, .loc 11, .loc 5], .atom "fv-sub" [.loc 10, .loc 8, .loc 11]], concls := [.app "term-args" [.loc 3, .loc 4], .app "term-ret" [.loc 3, .app "ret" [.loc 5, .loc 8]], .app "term-vis" [.loc 3, .app "v-pub" []], .app "def-body" [.loc 3, .app "dbody" [.loc 9, .loc 11]], .app "pub-past" [.loc 0, .app "ok" []], .app "pub-at" [.loc 2, .app "ok" []], .app "pub-link" [.loc 0, .loc 2], .app "pub-item" [.loc 2, .app "pitem" [.app "k-def" [], .loc 3]]] },
  { kind := .admit, name := "mm0/def-local", localNames := ["$c", "$_old", "$bs", "$rs", "$names", "$bnds", "$rdeps", "$dms", "$G", "$body"], prems := [.atom "pub-inited" [.app "ok" [], .app "ok" []], .absent (.app "term-ret" [.loc 0, .loc 1]), .atom "wf-ctx" [.app "nil" [], .app "nil" [], .loc 2], .atom "sort-pure" [.loc 3, .app "ff" []], .atom "ctx-names" [.loc 2, .loc 4], .atom "ctx-bounds" [.loc 2, .loc 5], .atom "subset-list" [.loc 6, .loc 5], .atom "wf-dummies" [.loc 4, .loc 7], .atom "append-list" [.loc 2, .loc 7, .loc 8], .atom "has-sort" [.loc 8, .loc 9, .loc 3], .atom "fv-sub" [.loc 8, .loc 6, .loc 9]], concls := [.app "term-args" [.loc 0, .loc 2], .app "term-ret" [.loc 0, .app "ret" [.loc 3, .loc 6]], .app "term-vis" [.loc 0, .app "v-local" []], .app "def-body" [.loc 0, .app "dbody" [.loc 7, .loc 9]]] },
  { kind := .admit, name := "mm0/axiom", localNames := ["$pp", "$_old", "$pq", "$t", "$bs", "$hyps", "$concl"], prems := [.atom "pub-at" [.loc 0, .app "ok" []], .absent (.app "pub-past" [.loc 0, .loc 1]), .absent (.app "pub-at" [.loc 2, .loc 1]), .absent (.app "thm-decl" [.loc 3, .loc 1]), .atom "wf-ctx" [.app "nil" [], .app "nil" [], .loc 4], .atom "wf-stmts" [.loc 4, .loc 5], .atom "is-stmt" [.loc 4, .loc 6]], concls := [.app "thm-decl" [.loc 3, .app "tdecl" [.loc 4, .loc 5, .loc 6]], .app "thm-vis" [.loc 3, .app "v-pub" []], .app "pub-past" [.loc 0, .app "ok" []], .app "pub-at" [.loc 2, .app "ok" []], .app "pub-link" [.loc 0, .loc 2], .app "pub-item" [.loc 2, .app "pitem" [.app "k-ax" [], .loc 3]]] },
  { kind := .admit, name := "mm0/theorem", localNames := ["$pp", "$_old", "$pq", "$t", "$bs", "$H", "$hyps", "$concl", "$names", "$dms", "$G", "$pf"], prems := [.atom "pub-at" [.loc 0, .app "ok" []], .absent (.app "pub-past" [.loc 0, .loc 1]), .absent (.app "pub-at" [.loc 2, .loc 1]), .absent (.app "thm-decl" [.loc 3, .loc 1]), .atom "wf-ctx" [.app "nil" [], .app "nil" [], .loc 4], .atom "wf-hctx" [.loc 4, .app "nil" [], .loc 5, .loc 6], .atom "is-stmt" [.loc 4, .loc 7], .atom "ctx-names" [.loc 4, .loc 8], .atom "wf-dummies" [.loc 8, .loc 9], .atom "append-list" [.loc 4, .loc 9, .loc 10], .atom "proves" [.loc 10, .loc 5, .loc 11, .loc 7]], concls := [.app "thm-decl" [.loc 3, .app "tdecl" [.loc 4, .loc 6, .loc 7]], .app "thm-vis" [.loc 3, .app "v-pub" []], .app "pub-past" [.loc 0, .app "ok" []], .app "pub-at" [.loc 2, .app "ok" []], .app "pub-link" [.loc 0, .loc 2], .app "pub-item" [.loc 2, .app "pitem" [.app "k-thm" [], .loc 3]]] },
  { kind := .admit, name := "mm0/thm-local", localNames := ["$t", "$_old", "$bs", "$H", "$hyps", "$concl", "$names", "$dms", "$G", "$pf"], prems := [.atom "pub-inited" [.app "ok" [], .app "ok" []], .absent (.app "thm-decl" [.loc 0, .loc 1]), .atom "wf-ctx" [.app "nil" [], .app "nil" [], .loc 2], .atom "wf-hctx" [.loc 2, .app "nil" [], .loc 3, .loc 4], .atom "is-stmt" [.loc 2, .loc 5], .atom "ctx-names" [.loc 2, .loc 6], .atom "wf-dummies" [.loc 6, .loc 7], .atom "append-list" [.loc 2, .loc 7, .loc 8], .atom "proves" [.loc 8, .loc 3, .loc 9, .loc 5]], concls := [.app "thm-decl" [.loc 0, .app "tdecl" [.loc 2, .loc 4, .loc 5]], .app "thm-vis" [.loc 0, .app "v-local" []]] },
  { kind := .admit, name := "mm0/spec-sort", localNames := ["$sp", "$_old", "$sq", "$s", "$pure", "$strict", "$prov", "$free"], prems := [.atom "spec-at" [.loc 0, .app "ok" []], .absent (.app "spec-past" [.loc 0, .loc 1]), .atom "pub-link" [.loc 0, .loc 2], .atom "pub-item" [.loc 2, .app "pitem" [.app "k-sort" [], .loc 3]], .atom "sort-pure" [.loc 3, .loc 4], .atom "sort-strict" [.loc 3, .loc 5], .atom "sort-prov" [.loc 3, .loc 6], .atom "sort-free" [.loc 3, .loc 7]], concls := [.app "spec-past" [.loc 0, .app "ok" []], .app "spec-at" [.loc 2, .app "ok" []]] },
  { kind := .admit, name := "mm0/spec-term", localNames := ["$sp", "$_old", "$sq", "$c", "$pbs", "$rs", "$prdeps", "$sbs", "$ren", "$srdeps"], prems := [.atom "spec-at" [.loc 0, .app "ok" []], .absent (.app "spec-past" [.loc 0, .loc 1]), .atom "pub-link" [.loc 0, .loc 2], .atom "pub-item" [.loc 2, .app "pitem" [.app "k-term" [], .loc 3]], .atom "term-args" [.loc 3, .loc 4], .atom "term-ret" [.loc 3, .app "ret" [.loc 5, .loc 6]], .atom "wf-ctx" [.app "nil" [], .app "nil" [], .loc 7], .atom "alpha-binders" [.app "nil" [], .loc 7, .loc 4, .loc 8], .atom "alpha-vars-sub" [.loc 8, .loc 9, .loc 6], .atom "alpha-vars-rev" [.loc 8, .loc 6, .loc 9]], concls := [.app "spec-past" [.loc 0, .app "ok" []], .app "spec-at" [.loc 2, .app "ok" []]] },
  { kind := .admit, name := "mm0/spec-def-abs", localNames := ["$sp", "$_old", "$sq", "$c", "$pbs", "$rs", "$prdeps", "$sbs", "$ren", "$srdeps"], prems := [.atom "spec-at" [.loc 0, .app "ok" []], .absent (.app "spec-past" [.loc 0, .loc 1]), .atom "pub-link" [.loc 0, .loc 2], .atom "pub-item" [.loc 2, .app "pitem" [.app "k-def" [], .loc 3]], .atom "term-args" [.loc 3, .loc 4], .atom "term-ret" [.loc 3, .app "ret" [.loc 5, .loc 6]], .atom "wf-ctx" [.app "nil" [], .app "nil" [], .loc 7], .atom "alpha-binders" [.app "nil" [], .loc 7, .loc 4, .loc 8], .atom "alpha-vars-sub" [.loc 8, .loc 9, .loc 6], .atom "alpha-vars-rev" [.loc 8, .loc 6, .loc 9]], concls := [.app "spec-past" [.loc 0, .app "ok" []], .app "spec-at" [.loc 2, .app "ok" []]] },
  { kind := .admit, name := "mm0/spec-def", localNames := ["$sp", "$_old", "$sq", "$c", "$pbs", "$rs", "$prdeps", "$pdms", "$pbody", "$sbs", "$snames", "$sdms", "$ren", "$srdeps", "$sbody", "$_st"], prems := [.atom "spec-at" [.loc 0, .app "ok" []], .absent (.app "spec-past" [.loc 0, .loc 1]), .atom "pub-link" [.loc 0, .loc 2], .atom "pub-item" [.loc 2, .app "pitem" [.app "k-def" [], .loc 3]], .atom "term-args" [.loc 3, .loc 4], .atom "term-ret" [.loc 3, .app "ret" [.loc 5, .loc 6]], .atom "def-body" [.loc 3, .app "dbody" [.loc 7, .loc 8]], .atom "wf-ctx" [.app "nil" [], .app "nil" [], .loc 9], .atom "ctx-names" [.loc 9, .loc 10], .atom "wf-dummies" [.loc 10, .loc 11], .atom "alpha-binders" [.app "nil" [], .loc 9, .loc 4, .loc 12], .atom "alpha-vars-sub" [.loc 12, .loc 13, .loc 6], .atom "alpha-vars-rev" [.loc 12, .loc 6, .loc 13], .atom "alpha-expr-d" [.loc 11, .loc 7, .app "lpair" [.loc 12, .app "nil" []], .loc 14, .loc 8, .loc 15]], concls := [.app "spec-past" [.loc 0, .app "ok" []], .app "spec-at" [.loc 2, .app "ok" []]] },
  { kind := .admit, name := "mm0/spec-axiom", localNames := ["$sp", "$_old", "$sq", "$t", "$pbs", "$phyps", "$pconcl", "$sbs", "$ren", "$shyps", "$_s1", "$sconcl", "$_s2"], prems := [.atom "spec-at" [.loc 0, .app "ok" []], .absent (.app "spec-past" [.loc 0, .loc 1]), .atom "pub-link" [.loc 0, .loc 2], .atom "pub-item" [.loc 2, .app "pitem" [.app "k-ax" [], .loc 3]], .atom "thm-decl" [.loc 3, .app "tdecl" [.loc 4, .loc 5, .loc 6]], .atom "wf-ctx" [.app "nil" [], .app "nil" [], .loc 7], .atom "alpha-binders" [.app "nil" [], .loc 7, .loc 4, .loc 8], .atom "alpha-exprs-d" [.app "nil" [], .app "nil" [], .app "lpair" [.loc 8, .app "nil" []], .loc 9, .loc 5, .loc 10], .atom "alpha-expr-d" [.app "nil" [], .app "nil" [], .app "lpair" [.loc 8, .app "nil" []], .loc 11, .loc 6, .loc 12]], concls := [.app "spec-past" [.loc 0, .app "ok" []], .app "spec-at" [.loc 2, .app "ok" []]] },
  { kind := .admit, name := "mm0/spec-theorem", localNames := ["$sp", "$_old", "$sq", "$t", "$pbs", "$phyps", "$pconcl", "$sbs", "$ren", "$shyps", "$_s1", "$sconcl", "$_s2"], prems := [.atom "spec-at" [.loc 0, .app "ok" []], .absent (.app "spec-past" [.loc 0, .loc 1]), .atom "pub-link" [.loc 0, .loc 2], .atom "pub-item" [.loc 2, .app "pitem" [.app "k-thm" [], .loc 3]], .atom "thm-decl" [.loc 3, .app "tdecl" [.loc 4, .loc 5, .loc 6]], .atom "wf-ctx" [.app "nil" [], .app "nil" [], .loc 7], .atom "alpha-binders" [.app "nil" [], .loc 7, .loc 4, .loc 8], .atom "alpha-exprs-d" [.app "nil" [], .app "nil" [], .app "lpair" [.loc 8, .app "nil" []], .loc 9, .loc 5, .loc 10], .atom "alpha-expr-d" [.app "nil" [], .app "nil" [], .app "lpair" [.loc 8, .app "nil" []], .loc 11, .loc 6, .loc 12]], concls := [.app "spec-past" [.loc 0, .app "ok" []], .app "spec-at" [.loc 2, .app "ok" []]] },
  { kind := .infer, name := "spec/eof", localNames := ["$sp", "$_old"], prems := [.atom "spec-at" [.loc 0, .app "ok" []], .absent (.app "spec-past" [.loc 0, .loc 1]), .atom "pub-at" [.loc 0, .app "ok" []], .absent (.app "pub-past" [.loc 0, .loc 1])], concls := [.app "spec-eof" [.loc 0]] },
  { kind := .infer, name := "ab/nil", localNames := ["$ren"], prems := [], concls := [.app "alpha-binders" [.loc 0, .app "nil" [], .app "nil" [], .loc 0]] },
  { kind := .infer, name := "ab/bound", localNames := ["$sv", "$pv", "$ren", "$srs", "$prs", "$out", "$s"], prems := [.atom "alpha-binders" [.app "cons" [.app "lpair" [.loc 0, .loc 1], .loc 2], .loc 3, .loc 4, .loc 5]], concls := [.app "alpha-binders" [.loc 2, .app "cons" [.app "b-bound" [.loc 0, .loc 6], .loc 3], .app "cons" [.app "b-bound" [.loc 1, .loc 6], .loc 4], .loc 5]] },
  { kind := .infer, name := "ab/reg", localNames := ["$ren", "$sds", "$pds", "$sv", "$pv", "$srs", "$prs", "$out", "$s"], prems := [.atom "alpha-vars-sub" [.loc 0, .loc 1, .loc 2], .atom "alpha-vars-rev" [.loc 0, .loc 2, .loc 1], .atom "alpha-binders" [.app "cons" [.app "lpair" [.loc 3, .loc 4], .loc 0], .loc 5, .loc 6, .loc 7]], concls := [.app "alpha-binders" [.loc 0, .app "cons" [.app "b-reg" [.loc 3, .loc 8, .loc 1], .loc 5], .app "cons" [.app "b-reg" [.loc 4, .loc 8, .loc 2], .loc 6], .loc 7]] },
  { kind := .infer, name := "aed/bound", localNames := ["$ren", "$sv", "$pv", "$sdms", "$pdms", "$used"], prems := [.atom "ren-lookup" [.loc 0, .loc 1, .loc 2]], concls := [.app "alpha-expr-d" [.loc 3, .loc 4, .app "lpair" [.loc 0, .loc 5], .app "Var" [.loc 1], .app "Var" [.loc 2], .app "lpair" [.loc 0, .loc 5]]] },
  { kind := .infer, name := "aed/dum", localNames := ["$ren", "$sv", "$sdms", "$s", "$pdms", "$pv", "$used"], prems := [.atom "ren-absent" [.loc 0, .loc 1], .atom "dum-sort" [.loc 2, .loc 1, .loc 3], .atom "dum-sort" [.loc 4, .loc 5, .loc 3], .atom "not-in" [.loc 5, .loc 6]], concls := [.app "alpha-expr-d" [.loc 2, .loc 4, .app "lpair" [.loc 0, .loc 6], .app "Var" [.loc 1], .app "Var" [.loc 5], .app "lpair" [.app "cons" [.app "lpair" [.loc 1, .loc 5], .loc 0], .app "cons" [.loc 5, .loc 6]]]] },
  { kind := .infer, name := "aed/app", localNames := ["$sdms", "$pdms", "$st", "$sas", "$pas", "$out", "$c"], prems := [.atom "alpha-exprs-d" [.loc 0, .loc 1, .loc 2, .loc 3, .loc 4, .loc 5]], concls := [.app "alpha-expr-d" [.loc 0, .loc 1, .loc 2, .app "TApp" [.loc 6, .loc 3], .app "TApp" [.loc 6, .loc 4], .loc 5]] },
  { kind := .infer, name := "aesd/nil", localNames := ["$sdms", "$pdms", "$st"], prems := [], concls := [.app "alpha-exprs-d" [.loc 0, .loc 1, .loc 2, .app "nil" [], .app "nil" [], .loc 2]] },
  { kind := .infer, name := "aesd/cons", localNames := ["$sdms", "$pdms", "$st", "$se", "$pe", "$st1", "$ses", "$pes", "$out"], prems := [.atom "alpha-expr-d" [.loc 0, .loc 1, .loc 2, .loc 3, .loc 4, .loc 5], .atom "alpha-exprs-d" [.loc 0, .loc 1, .loc 5, .loc 6, .loc 7, .loc 8]], concls := [.app "alpha-exprs-d" [.loc 0, .loc 1, .loc 2, .app "cons" [.loc 3, .loc 6], .app "cons" [.loc 4, .loc 7], .loc 8]] }
]

def mm0RulesPart5 : List PaperRule := [
  { kind := .infer, name := "ctx/hit-b", localNames := ["$v", "$s", "$rest"], prems := [], concls := [.app "ctx-lookup" [.app "cons" [.app "b-bound" [.loc 0, .loc 1], .loc 2], .loc 0, .app "b-bound" [.loc 0, .loc 1]]] },
  { kind := .infer, name := "ctx/hit-r", localNames := ["$v", "$s", "$ds", "$rest"], prems := [], concls := [.app "ctx-lookup" [.app "cons" [.app "b-reg" [.loc 0, .loc 1, .loc 2], .loc 3], .loc 0, .app "b-reg" [.loc 0, .loc 1, .loc 2]]] },
  { kind := .infer, name := "ctx/skip-b", localNames := ["$v", "$w", "$rest", "$out", "$s"], prems := [.neq (.loc 0) (.loc 1), .atom "ctx-lookup" [.loc 2, .loc 0, .loc 3]], concls := [.app "ctx-lookup" [.app "cons" [.app "b-bound" [.loc 1, .loc 4], .loc 2], .loc 0, .loc 3]] },
  { kind := .infer, name := "ctx/skip-r", localNames := ["$v", "$w", "$rest", "$out", "$s", "$ds"], prems := [.neq (.loc 0) (.loc 1), .atom "ctx-lookup" [.loc 2, .loc 0, .loc 3]], concls := [.app "ctx-lookup" [.app "cons" [.app "b-reg" [.loc 1, .loc 4, .loc 5], .loc 2], .loc 0, .loc 3]] },
  { kind := .infer, name := "cn/nil", localNames := [], prems := [], concls := [.app "ctx-names" [.app "nil" [], .app "nil" []]] },
  { kind := .infer, name := "cn/bound", localNames := ["$rest", "$ns", "$v", "$s"], prems := [.atom "ctx-names" [.loc 0, .loc 1]], concls := [.app "ctx-names" [.app "cons" [.app "b-bound" [.loc 2, .loc 3], .loc 0], .app "cons" [.loc 2, .loc 1]]] },
  { kind := .infer, name := "cn/reg", localNames := ["$rest", "$ns", "$v", "$s", "$ds"], prems := [.atom "ctx-names" [.loc 0, .loc 1]], concls := [.app "ctx-names" [.app "cons" [.app "b-reg" [.loc 2, .loc 3, .loc 4], .loc 0], .app "cons" [.loc 2, .loc 1]]] },
  { kind := .infer, name := "cb/nil", localNames := [], prems := [], concls := [.app "ctx-bounds" [.app "nil" [], .app "nil" []]] },
  { kind := .infer, name := "cb/bound", localNames := ["$rest", "$bs", "$v", "$s"], prems := [.atom "ctx-bounds" [.loc 0, .loc 1]], concls := [.app "ctx-bounds" [.app "cons" [.app "b-bound" [.loc 2, .loc 3], .loc 0], .app "cons" [.loc 2, .loc 1]]] },
  { kind := .infer, name := "cb/reg", localNames := ["$rest", "$bs", "$v", "$s", "$ds"], prems := [.atom "ctx-bounds" [.loc 0, .loc 1]], concls := [.app "ctx-bounds" [.app "cons" [.app "b-reg" [.loc 2, .loc 3, .loc 4], .loc 0], .loc 1]] },
  { kind := .infer, name := "hyp/hit", localNames := ["$h", "$P", "$rest"], prems := [], concls := [.app "hyp-lookup" [.app "hbind" [.loc 0, .loc 1, .loc 2], .loc 0, .loc 1]] },
  { kind := .infer, name := "hyp/skip", localNames := ["$h", "$k", "$rest", "$P", "$Q"], prems := [.neq (.loc 0) (.loc 1), .atom "hyp-lookup" [.loc 2, .loc 0, .loc 3]], concls := [.app "hyp-lookup" [.app "hbind" [.loc 1, .loc 4, .loc 2], .loc 0, .loc 3]] },
  { kind := .infer, name := "in/hit", localNames := ["$x", "$xs"], prems := [], concls := [.app "in-list" [.loc 0, .app "cons" [.loc 0, .loc 1]]] },
  { kind := .infer, name := "in/skip", localNames := ["$x", "$y", "$xs"], prems := [.neq (.loc 0) (.loc 1), .atom "in-list" [.loc 0, .loc 2]], concls := [.app "in-list" [.loc 0, .app "cons" [.loc 1, .loc 2]]] },
  { kind := .infer, name := "nin/nil", localNames := ["$x"], prems := [], concls := [.app "not-in" [.loc 0, .app "nil" []]] },
  { kind := .infer, name := "nin/cons", localNames := ["$x", "$y", "$xs"], prems := [.neq (.loc 0) (.loc 1), .atom "not-in" [.loc 0, .loc 2]], concls := [.app "not-in" [.loc 0, .app "cons" [.loc 1, .loc 2]]] },
  { kind := .infer, name := "sub/nil", localNames := ["$ys"], prems := [], concls := [.app "subset-list" [.app "nil" [], .loc 0]] },
  { kind := .infer, name := "sub/cons", localNames := ["$x", "$ys", "$xs"], prems := [.atom "in-list" [.loc 0, .loc 1], .atom "subset-list" [.loc 2, .loc 1]], concls := [.app "subset-list" [.app "cons" [.loc 0, .loc 2], .loc 1]] },
  { kind := .infer, name := "app/nil", localNames := ["$ys"], prems := [], concls := [.app "append-list" [.app "nil" [], .loc 0, .loc 0]] },
  { kind := .infer, name := "app/cons", localNames := ["$xs", "$ys", "$zs", "$x"], prems := [.atom "append-list" [.loc 0, .loc 1, .loc 2]], concls := [.app "append-list" [.app "cons" [.loc 3, .loc 0], .loc 1, .app "cons" [.loc 3, .loc 2]]] },
  { kind := .infer, name := "zba/nil", localNames := [], prems := [], concls := [.app "zip-bind-args" [.app "nil" [], .app "nil" [], .app "nil" []]] },
  { kind := .infer, name := "zba/cons", localNames := ["$bs", "$es", "$ps", "$b", "$e"], prems := [.atom "zip-bind-args" [.loc 0, .loc 1, .loc 2]], concls := [.app "zip-bind-args" [.app "cons" [.loc 3, .loc 0], .app "cons" [.loc 4, .loc 1], .app "cons" [.app "bpair" [.loc 3, .loc 4], .loc 2]]] },
  { kind := .infer, name := "zdi/nil", localNames := ["$acc"], prems := [], concls := [.app "zip-dum-imgs" [.app "nil" [], .app "nil" [], .loc 0, .loc 0]] },
  { kind := .infer, name := "zdi/cons", localNames := ["$dms", "$imgs", "$d", "$s", "$img", "$acc", "$out"], prems := [.atom "zip-dum-imgs" [.loc 0, .loc 1, .app "cons" [.app "bpair" [.app "b-bound" [.loc 2, .loc 3], .app "Var" [.loc 4]], .loc 5], .loc 6]], concls := [.app "zip-dum-imgs" [.app "cons" [.app "b-bound" [.loc 2, .loc 3], .loc 0], .app "cons" [.loc 4, .loc 1], .loc 5, .loc 6]] },
  { kind := .infer, name := "ci-img/nil", localNames := ["$pairs"], prems := [], concls := [.app "collect-imgs" [.loc 0, .app "nil" [], .app "nil" []]] },
  { kind := .infer, name := "ci-img/cons", localNames := ["$pairs", "$p", "$img", "$ps", "$imgs"], prems := [.atom "sub-lookup" [.loc 0, .loc 1, .app "Var" [.loc 2]], .atom "collect-imgs" [.loc 0, .loc 3, .loc 4]], concls := [.app "collect-imgs" [.loc 0, .app "cons" [.loc 1, .loc 3], .app "cons" [.loc 2, .loc 4]]] },
  { kind := .infer, name := "slk/hit-b", localNames := ["$v", "$s", "$e", "$rest"], prems := [], concls := [.app "sub-lookup" [.app "cons" [.app "bpair" [.app "b-bound" [.loc 0, .loc 1], .loc 2], .loc 3], .loc 0, .loc 2]] },
  { kind := .infer, name := "slk/hit-r", localNames := ["$v", "$s", "$ds", "$e", "$rest"], prems := [], concls := [.app "sub-lookup" [.app "cons" [.app "bpair" [.app "b-reg" [.loc 0, .loc 1, .loc 2], .loc 3], .loc 4], .loc 0, .loc 3]] },
  { kind := .infer, name := "slk/skip-b", localNames := ["$v", "$w", "$rest", "$out", "$s", "$e"], prems := [.neq (.loc 0) (.loc 1), .atom "sub-lookup" [.loc 2, .loc 0, .loc 3]], concls := [.app "sub-lookup" [.app "cons" [.app "bpair" [.app "b-bound" [.loc 1, .loc 4], .loc 5], .loc 2], .loc 0, .loc 3]] },
  { kind := .infer, name := "slk/skip-r", localNames := ["$v", "$w", "$rest", "$out", "$s", "$ds", "$e"], prems := [.neq (.loc 0) (.loc 1), .atom "sub-lookup" [.loc 2, .loc 0, .loc 3]], concls := [.app "sub-lookup" [.app "cons" [.app "bpair" [.app "b-reg" [.loc 1, .loc 4, .loc 5], .loc 6], .loc 2], .loc 0, .loc 3]] },
  { kind := .infer, name := "se/var", localNames := ["$sub", "$v", "$e"], prems := [.atom "sub-lookup" [.loc 0, .loc 1, .loc 2]], concls := [.app "subst-expr" [.loc 0, .app "Var" [.loc 1], .loc 2]] },
  { kind := .infer, name := "se/app", localNames := ["$sub", "$args", "$args2", "$c"], prems := [.atom "subst-list" [.loc 0, .loc 1, .loc 2]], concls := [.app "subst-expr" [.loc 0, .app "TApp" [.loc 3, .loc 1], .app "TApp" [.loc 3, .loc 2]]] },
  { kind := .infer, name := "sl/nil", localNames := ["$sub"], prems := [], concls := [.app "subst-list" [.loc 0, .app "nil" [], .app "nil" []]] },
  { kind := .infer, name := "sl/cons", localNames := ["$sub", "$e", "$e2", "$es", "$es2"], prems := [.atom "subst-expr" [.loc 0, .loc 1, .loc 2], .atom "subst-list" [.loc 0, .loc 3, .loc 4]], concls := [.app "subst-list" [.loc 0, .app "cons" [.loc 1, .loc 3], .app "cons" [.loc 2, .loc 4]]] },
  { kind := .infer, name := "rlk/hit", localNames := ["$sv", "$pv", "$rest"], prems := [], concls := [.app "ren-lookup" [.app "cons" [.app "lpair" [.loc 0, .loc 1], .loc 2], .loc 0, .loc 1]] },
  { kind := .infer, name := "rlk/skip", localNames := ["$sv", "$w", "$rest", "$pv", "$q"], prems := [.neq (.loc 0) (.loc 1), .atom "ren-lookup" [.loc 2, .loc 0, .loc 3]], concls := [.app "ren-lookup" [.app "cons" [.app "lpair" [.loc 1, .loc 4], .loc 2], .loc 0, .loc 3]] },
  { kind := .infer, name := "rrlk/hit", localNames := ["$sv", "$pv", "$rest"], prems := [], concls := [.app "ren-rev-lookup" [.app "cons" [.app "lpair" [.loc 0, .loc 1], .loc 2], .loc 1, .loc 0]] },
  { kind := .infer, name := "rrlk/skip", localNames := ["$pv", "$q", "$rest", "$sv", "$w"], prems := [.neq (.loc 0) (.loc 1), .atom "ren-rev-lookup" [.loc 2, .loc 0, .loc 3]], concls := [.app "ren-rev-lookup" [.app "cons" [.app "lpair" [.loc 4, .loc 1], .loc 2], .loc 0, .loc 3]] },
  { kind := .infer, name := "rab/nil", localNames := ["$sv"], prems := [], concls := [.app "ren-absent" [.app "nil" [], .loc 0]] },
  { kind := .infer, name := "rab/cons", localNames := ["$sv", "$w", "$rest", "$q"], prems := [.neq (.loc 0) (.loc 1), .atom "ren-absent" [.loc 2, .loc 0]], concls := [.app "ren-absent" [.app "cons" [.app "lpair" [.loc 1, .loc 3], .loc 2], .loc 0]] },
  { kind := .infer, name := "ds/hit", localNames := ["$d", "$s", "$rest"], prems := [], concls := [.app "dum-sort" [.app "cons" [.app "b-bound" [.loc 0, .loc 1], .loc 2], .loc 0, .loc 1]] },
  { kind := .infer, name := "ds/skip", localNames := ["$d", "$w", "$rest", "$s", "$s2"], prems := [.neq (.loc 0) (.loc 1), .atom "dum-sort" [.loc 2, .loc 0, .loc 3]], concls := [.app "dum-sort" [.app "cons" [.app "b-bound" [.loc 1, .loc 4], .loc 2], .loc 0, .loc 3]] },
  { kind := .infer, name := "avs/nil", localNames := ["$ren", "$pds"], prems := [], concls := [.app "alpha-vars-sub" [.loc 0, .app "nil" [], .loc 1]] },
  { kind := .infer, name := "avs/cons", localNames := ["$ren", "$sv", "$pv", "$pds", "$rest"], prems := [.atom "ren-lookup" [.loc 0, .loc 1, .loc 2], .atom "in-list" [.loc 2, .loc 3], .atom "alpha-vars-sub" [.loc 0, .loc 4, .loc 3]], concls := [.app "alpha-vars-sub" [.loc 0, .app "cons" [.loc 1, .loc 4], .loc 3]] },
  { kind := .infer, name := "avr/nil", localNames := ["$ren", "$sds"], prems := [], concls := [.app "alpha-vars-rev" [.loc 0, .app "nil" [], .loc 1]] },
  { kind := .infer, name := "avr/cons", localNames := ["$ren", "$pv", "$sv", "$sds", "$rest"], prems := [.atom "ren-rev-lookup" [.loc 0, .loc 1, .loc 2], .atom "in-list" [.loc 2, .loc 3], .atom "alpha-vars-rev" [.loc 0, .loc 4, .loc 3]], concls := [.app "alpha-vars-rev" [.loc 0, .app "cons" [.loc 1, .loc 4], .loc 3]] }
]

/-- All 121 authored rules (`107` `infer` + `14` `admit`) in exact file order. -/
def mm0Rules : List PaperRule :=
  mm0RulesPart2 ++ mm0RulesPart3 ++ mm0RulesPart4 ++ mm0RulesPart5

def mm0AdmitStepForms : List TCalcSpec.Term := [
  .app "admit-step" [.app "mm0/begin" [], .app "$tag" []],
  .app "admit-step" [.app "mm0/sort" [], .app "lpair" [.app "$pp" [], .app "$pq" []], .app "$s" [], .app "lpair" [.app "lpair" [.app "$pure" [], .app "$strict" []], .app "lpair" [.app "$prov" [], .app "$free" []]]],
  .app "admit-step" [.app "mm0/term" [], .app "lpair" [.app "$pp" [], .app "$pq" []], .app "$c" [], .app "$bs" [], .app "ret" [.app "$rs" [], .app "$rdeps" []]],
  .app "admit-step" [.app "mm0/def" [], .app "lpair" [.app "$pp" [], .app "$pq" []], .app "$c" [], .app "$bs" [], .app "ret" [.app "$rs" [], .app "$rdeps" []], .app "dbody" [.app "$dms" [], .app "$body" []]],
  .app "admit-step" [.app "mm0/def-local" [], .app "$c" [], .app "$bs" [], .app "ret" [.app "$rs" [], .app "$rdeps" []], .app "dbody" [.app "$dms" [], .app "$body" []]],
  .app "admit-step" [.app "mm0/axiom" [], .app "lpair" [.app "$pp" [], .app "$pq" []], .app "$t" [], .app "tdecl" [.app "$bs" [], .app "$hyps" [], .app "$concl" []]],
  .app "admit-step" [.app "mm0/theorem" [], .app "lpair" [.app "$pp" [], .app "$pq" []], .app "$t" [], .app "tdecl" [.app "$bs" [], .app "$H" [], .app "$concl" []], .app "tbody" [.app "$dms" [], .app "$pf" []]],
  .app "admit-step" [.app "mm0/thm-local" [], .app "$t" [], .app "tdecl" [.app "$bs" [], .app "$H" [], .app "$concl" []], .app "tbody" [.app "$dms" [], .app "$pf" []]],
  .app "admit-step" [.app "mm0/spec-sort" [], .app "lpair" [.app "$sp" [], .app "$sq" []], .app "$s" [], .app "lpair" [.app "lpair" [.app "$pure" [], .app "$strict" []], .app "lpair" [.app "$prov" [], .app "$free" []]]],
  .app "admit-step" [.app "mm0/spec-term" [], .app "lpair" [.app "$sp" [], .app "$sq" []], .app "$c" [], .app "$sbs" [], .app "ret" [.app "$rs" [], .app "$srdeps" []]],
  .app "admit-step" [.app "mm0/spec-def-abs" [], .app "lpair" [.app "$sp" [], .app "$sq" []], .app "$c" [], .app "$sbs" [], .app "ret" [.app "$rs" [], .app "$srdeps" []]],
  .app "admit-step" [.app "mm0/spec-def" [], .app "lpair" [.app "$sp" [], .app "$sq" []], .app "$c" [], .app "$sbs" [], .app "ret" [.app "$rs" [], .app "$srdeps" []], .app "dbody" [.app "$sdms" [], .app "$sbody" []]],
  .app "admit-step" [.app "mm0/spec-axiom" [], .app "lpair" [.app "$sp" [], .app "$sq" []], .app "$t" [], .app "tdecl" [.app "$sbs" [], .app "$shyps" [], .app "$sconcl" []]],
  .app "admit-step" [.app "mm0/spec-theorem" [], .app "lpair" [.app "$sp" [], .app "$sq" []], .app "$t" [], .app "tdecl" [.app "$sbs" [], .app "$shyps" [], .app "$sconcl" []]]
]

def mm0StoreMapForms : List TCalcSpec.Term := [
  .app "store-map" [.app "sort-def" []],
  .app "store-map" [.app "sort-pure" []],
  .app "store-map" [.app "sort-strict" []],
  .app "store-map" [.app "sort-prov" []],
  .app "store-map" [.app "sort-free" []],
  .app "store-map" [.app "term-args" []],
  .app "store-map" [.app "term-ret" []],
  .app "store-map" [.app "term-vis" []],
  .app "store-map" [.app "def-body" []],
  .app "store-map" [.app "thm-decl" []],
  .app "store-map" [.app "thm-vis" []],
  .app "store-map" [.app "pub-inited" []],
  .app "store-map" [.app "pub-at" []],
  .app "store-map" [.app "pub-past" []],
  .app "store-map" [.app "pub-link" []],
  .app "store-map" [.app "pub-item" []],
  .app "store-map" [.app "spec-at" []],
  .app "store-map" [.app "spec-past" []]
]

private def carrierBeq : TCalcSpec.Sets.Carrier → TCalcSpec.Sets.Carrier → Bool
  | .spine c1 n1, .spine c2 n2 => c1 == c2 && n1 == n2
  | .args h1, .args h2 => h1 == h2
  | .set, .set => true
  | _, _ => false

mutual
private def premBeq : PaperPrem → PaperPrem → Bool
  | .atom p1 a1, .atom p2 a2 => p1 == p2 && TCalcSpec.Term.beqList a1 a2
  | .neq l1 r1, .neq l2 r2 => l1 == l2 && r1 == r2
  | .absent g1, .absent g2 => g1 == g2
  | .fresh x1 b1, .fresh x2 b2 => x1 == x2 && premListBeq b1 b2
  | .each e1 c1 s1 b1, .each e2 c2 s2 b2 =>
      e1 == e2 && carrierBeq c1 c2 && s1 == s2 && premBeq b1 b2
  | .withAssump f1 a1 b1, .withAssump f2 a2 b2 =>
      f1 == f2 && TCalcSpec.Term.beqList a1 a2 && premListBeq b1 b2
  | .reset f1 b1, .reset f2 b2 => f1 == f2 && premListBeq b1 b2
  | .empty f1, .empty f2 => f1 == f2
  | _, _ => false

private def premListBeq : List PaperPrem → List PaperPrem → Bool
  | [], [] => true
  | x :: xs, y :: ys => premBeq x y && premListBeq xs ys
  | _, _ => false
end

private def ruleBeq (r1 r2 : PaperRule) : Bool :=
  r1.kind == r2.kind && r1.name == r2.name && r1.localNames == r2.localNames &&
    premListBeq r1.prems r2.prems && TCalcSpec.Term.beqList r1.concls r2.concls

private def ruleListBeq : List PaperRule → List PaperRule → Bool
  | [], [] => true
  | x :: xs, y :: ys => ruleBeq x y && ruleListBeq xs ys
  | _, _ => false

-- Build-time whole-file `#guard` checks (evaluation, NOT a kernel proof term).
#guard match readFile mm0KernelText with
  | .ok es =>
      let steps := es.filterMap fun | Entry.form t@(.app "admit-step" _) => some t | _ => none
      let smaps := es.filterMap fun | Entry.form t@(.app "store-map" _) => some t | _ => none
      let others := es.filterMap fun
        | Entry.form (.app h _) =>
            if h ∈ ["infer", "admit", "admit-step", "mode", "store-map",
                    "signature", "store", "native-binder", "prefix"]
            then none else some h
        | _ => some "other"
      match decodeRules (.spine "cons" "nil") es with
      | some rs =>
          es.length == 201 &&
          rs.length == 121 &&
          ruleListBeq rs mm0Rules &&
          TCalcSpec.Term.beqList steps mm0AdmitStepForms &&
          TCalcSpec.Term.beqList smaps mm0StoreMapForms &&
          others.isEmpty
      | none => false
  | .error _ => false

/-- Kernel-verified exact rule and declaration counts (zero axioms). -/
theorem mm0Kernel_rule_counts :
    mm0Rules.length = 121 ∧
    (mm0Rules.filter (·.kind == .infer)).length = 107 ∧
    (mm0Rules.filter (·.kind == .admit)).length = 14 ∧
    mm0RulesPart2.length = 22 ∧
    mm0RulesPart3.length = 30 ∧
    mm0RulesPart4.length = 23 ∧
    mm0RulesPart5.length = 46 ∧
    mm0AdmitStepForms.length = 14 ∧
    mm0StoreMapForms.length = 18 := by
  decide +kernel

/-! ## Environment model, tight `StoreOk`, and inductive invariant `EnvInv` -/

/-- One admitted sort row stored in the environment. -/
structure SortRow where
  name : TTerm
  pure : TTerm
  strict : TTerm
  prov : TTerm
  free : TTerm

namespace SortRow
def toInfo (r : SortRow) : SortInfo :=
  toSortInfo r.pure r.strict r.prov r.free
end SortRow

/-- One admitted term or definition row stored in the environment. -/
structure TermRow where
  name : TTerm
  binders : List RawBinder
  retSort : TTerm
  retDeps : List TTerm
  isLocal : Bool
  body : Option (List RawBinder × TTerm)

namespace TermRow
def toTermDecl (r : TermRow) : TermDecl :=
  ⟨toContext r.binders, encTermNat r.retSort, toDepSet (rawCtxNames r.binders) r.retDeps⟩

def toDefBody? (r : TermRow) : Option Definition.Body :=
  r.body.map fun (dms, e) =>
    ⟨dummySortsOf dms, toPreterm (rawCtxNames (r.binders ++ dms)) e⟩
end TermRow

/-- One admitted axiom or theorem row stored in the environment. -/
structure ThmRow where
  name : TTerm
  binders : List RawBinder
  hyps : List TTerm
  concl : TTerm
  isLocal : Bool
  isAxiom : Bool
  dummies : List Nat
  proof : ProofWitness

namespace ThmRow
def toTheoremDecl (r : ThmRow) : TheoremDecl :=
  ⟨toContext r.binders,
   r.hyps.map (toPreterm (rawCtxNames r.binders)),
   toPreterm (rawCtxNames r.binders) r.concl⟩
end ThmRow

/-- Declaration kind tags matching `k-sort`, `k-term`, `k-def`, `k-ax`, `k-thm`. -/
inductive PubKind where
  | sort | term | defn | axiomDecl | theoremDecl
  deriving DecidableEq

namespace PubKind
def toTerm : PubKind → TTerm
  | .sort => .app "k-sort" []
  | .term => .app "k-term" []
  | .defn => .app "k-def" []
  | .axiomDecl => .app "k-ax" []
  | .theoremDecl => .app "k-thm" []

theorem toTerm_inj {a b : PubKind} (h : a.toTerm = b.toTerm) : a = b := by
  cases a <;> cases b <;> simp [toTerm] at h ⊢
end PubKind

/-- One public declaration entry on the ordered `p0 → p₁ → ... → pₙ` chain. -/
structure PubItem where
  kind : PubKind
  name : TTerm

namespace PubItem
def toTerm (it : PubItem) : TTerm :=
  .app "pitem" [it.kind.toTerm, it.name]

theorem toTerm_inj {a b : PubItem} (h : a.toTerm = b.toTerm) : a = b := by
  cases a; cases b
  simp only [toTerm, TCalcSpec.Term.app.injEq, List.cons.injEq, and_true, true_and] at h
  rw [PubKind.toTerm_inj h.1, h.2]
end PubItem

/-- Visibility constructor encoding (`v-pub` / `v-local`). -/
def visTerm (isLocal : Bool) : TTerm :=
  if isLocal then .app "v-local" [] else .app "v-pub" []

/-- Complete ghost model accompanying an append-only `MM0Kernel.tcalc` store. -/
structure MM0Env where
  inited : Bool := false
  sorts : List SortRow := []
  terms : List TermRow := []
  thms : List ThmRow := []
  pubNodes : List TTerm := []
  pubItems : List PubItem := []
  decls : List ProofDeclaration := []
  specRaw : List RawSpecEntry := []

namespace MM0Env

/-- Empty initial environment (before `mm0/begin`). -/
def empty : MM0Env := {}

/-- Projected `Mettapedia.Languages.MM0.Kernel.Theory`. -/
def toTheory (env : MM0Env) : Theory where
  sorts := env.sorts.map fun r => (encTermNat r.name, r.toInfo)
  terms := env.terms.map fun r => (encTermNat r.name, r.toTermDecl)
  definitions := env.terms.filterMap fun r =>
    r.toDefBody?.map fun b => (encTermNat r.name, b)
  theorems := env.thms.map fun r => (encTermNat r.name, r.toTheoremDecl)

/-- Public admissions from `env.decls` in declaration order. -/
def pubAdmissions (env : MM0Env) : List Admission :=
  (env.decls.filter fun d => !d.isLocal).map ProofDeclaration.admission

/-- Ordered admitted axiom rows (`SpecificationAdmission.declarationAxioms env.decls`). -/
def axiomRows (env : MM0Env) : List (Nat × TheoremDecl) :=
  SpecificationAdmission.declarationAxioms env.decls

/-- Axiom-only theorem signature restricting `env.toTheory` strictly to admitted axioms. -/
def axiomSig (env : MM0Env) : TheoremSignature :=
  fun k => env.axiomRows.lookup k

end MM0Env

/-- Lookup a sort row by raw name. -/
def lookupSortRow (env : MM0Env) (s : TTerm) : Option SortRow :=
  env.sorts.find? fun r => termEqB r.name s

/-- Lookup a term/def row by raw name. -/
def lookupTermRow (env : MM0Env) (c : TTerm) : Option TermRow :=
  env.terms.find? fun r => termEqB r.name c

/-- Lookup a theorem/axiom row by raw name. -/
def lookupThmRow (env : MM0Env) (t : TTerm) : Option ThmRow :=
  env.thms.find? fun r => termEqB r.name t

/-- Tight biconditional specification of the sealed store: permits **only** the 18 declared
    `(store-map ...)` heads and rejects every derived `infer` judgment head. -/
def StoreOk (env : MM0Env) (store : TTerm → Prop) : Prop :=
  ∀ a : TTerm, store a ↔
    match a with
    | .app "sort-def" [s, v] => (∃ r ∈ env.sorts, r.name = s) ∧ v = .app "ok" []
    | .app "sort-pure" [s, v] => ∃ r ∈ env.sorts, r.name = s ∧ r.pure = v
    | .app "sort-strict" [s, v] => ∃ r ∈ env.sorts, r.name = s ∧ r.strict = v
    | .app "sort-prov" [s, v] => ∃ r ∈ env.sorts, r.name = s ∧ r.prov = v
    | .app "sort-free" [s, v] => ∃ r ∈ env.sorts, r.name = s ∧ r.free = v
    | .app "term-args" [c, bs] => ∃ r ∈ env.terms, r.name = c ∧ ofRawCtx r.binders = bs
    | .app "term-ret" [c, rt] =>
        ∃ r ∈ env.terms, r.name = c ∧ rt = .app "ret" [r.retSort, ofList r.retDeps]
    | .app "term-vis" [c, vis] => ∃ r ∈ env.terms, r.name = c ∧ visTerm r.isLocal = vis
    | .app "def-body" [c, db] =>
        ∃ r ∈ env.terms, r.name = c ∧
          ∃ dms e, r.body = some (dms, e) ∧ db = .app "dbody" [ofRawCtx dms, e]
    | .app "thm-decl" [t, td] =>
        ∃ r ∈ env.thms, r.name = t ∧
          td = .app "tdecl" [ofRawCtx r.binders, ofList r.hyps, r.concl]
    | .app "thm-vis" [t, vis] => ∃ r ∈ env.thms, r.name = t ∧ visTerm r.isLocal = vis
    | .app "pub-inited" [k, v] =>
        env.inited = true ∧ k = .app "ok" [] ∧ v = .app "ok" []
    | .app "pub-at" [p, v] => p ∈ env.pubNodes ∧ v = .app "ok" []
    | .app "pub-past" [p, v] => p ∈ env.pubNodes.dropLast ∧ v = .app "ok" []
    | .app "pub-link" [p, q] =>
        ∃ k : Nat, env.pubNodes[k]? = some p ∧ env.pubNodes[k + 1]? = some q
    | .app "pub-item" [q, it] =>
        ∃ k : Nat, ∃ item : PubItem,
          env.pubNodes[k + 1]? = some q ∧ env.pubItems[k]? = some item ∧ item.toTerm = it
    | .app "spec-at" [p, v] =>
        env.inited = true ∧ p ∈ env.pubNodes.take (env.specRaw.length + 1) ∧ v = .app "ok" []
    | .app "spec-past" [p, v] =>
        env.inited = true ∧ p ∈ env.pubNodes.take env.specRaw.length ∧ v = .app "ok" []
    | _ => False

/-- Correspondence between a public chain item and the matching `Kernel.Admission`. -/
def PubItemMatches (env : MM0Env) (it : PubItem) (adm : Admission) : Prop :=
  match it.kind, adm with
  | .sort, .sort idx info =>
      ∃ r ∈ env.sorts, r.name = it.name ∧ idx = encTermNat r.name ∧ info = r.toInfo
  | .term, .term idx decl =>
      ∃ r ∈ env.terms, r.name = it.name ∧ r.isLocal = false ∧ r.body = none ∧
        idx = encTermNat r.name ∧ decl = r.toTermDecl
  | .defn, .definition idx decl body =>
      ∃ r ∈ env.terms, r.name = it.name ∧ r.isLocal = false ∧
        idx = encTermNat r.name ∧ decl = r.toTermDecl ∧ r.toDefBody? = some body
  | .axiomDecl, .axiomDecl idx decl =>
      ∃ r ∈ env.thms, r.name = it.name ∧ r.isLocal = false ∧ r.isAxiom = true ∧
        idx = encTermNat r.name ∧ decl = r.toTheoremDecl
  | .theoremDecl, .theoremDecl idx decl dms pf =>
      ∃ r ∈ env.thms, r.name = it.name ∧ r.isLocal = false ∧ r.isAxiom = false ∧
        idx = encTermNat r.name ∧ decl = r.toTheoremDecl ∧ r.dummies = dms ∧ r.proof = pf
  | _, _ => False

/-- Well-formedness invariant on a raw `TermRow`. -/
def TermRowWf (r : TermRow) : Prop :=
  (rawCtxNames r.binders).Nodup ∧
  (∀ d ∈ r.retDeps, d ∈ rawCtxBounds r.binders) ∧
  (∀ v s ds, .reg v s ds ∈ r.binders → ∀ d ∈ ds, d ∈ rawCtxNames r.binders) ∧
  (∀ dms e, r.body = some (dms, e) →
    (rawCtxNames (r.binders ++ dms)).Nodup ∧
    (∀ b ∈ dms, ∃ d s, b = .bound d s) ∧
    ∃ e', toPreterm? (rawCtxNames (r.binders ++ dms)) e = some e')

/-- Well-formedness invariant on a raw `ThmRow`. -/
def ThmRowWf (r : ThmRow) : Prop :=
  (rawCtxNames r.binders).Nodup ∧
  (∀ v s ds, .reg v s ds ∈ r.binders → ∀ d ∈ ds, d ∈ rawCtxNames r.binders) ∧
  (∃ hs', r.hyps.mapM (toPreterm? (rawCtxNames r.binders)) = some hs') ∧
  (∃ c', toPreterm? (rawCtxNames r.binders) r.concl = some c') ∧
  (r.isAxiom = true → r.isLocal = false)

/-- Whole-environment inductive invariant preserved by all 14 `MM0AdmitStep` transitions. -/
structure EnvInv (env : MM0Env) : Prop where
  sortNamesNd : (env.sorts.map SortRow.name).Nodup
  termNamesNd : (env.terms.map TermRow.name).Nodup
  thmNamesNd : (env.thms.map ThmRow.name).Nodup
  uninitEmpty : env.inited = false →
    env.sorts = [] ∧ env.terms = [] ∧ env.thms = [] ∧
    env.pubNodes = [] ∧ env.pubItems = [] ∧ env.decls = [] ∧ env.specRaw = []
  pubNodesNd : env.pubNodes.Nodup
  pubLen : env.inited = true → env.pubNodes.length = env.pubItems.length + 1
  pubHead : env.inited = true → env.pubNodes[0]? = some (.app "p0" [])
  specLe : env.specRaw.length ≤ env.pubItems.length
  termsWf : ∀ r ∈ env.terms, TermRowWf r
  thmsWf : ∀ r ∈ env.thms, ThmRowWf r
  runs : Theory.Runs {} (env.decls.map ProofDeclaration.admission) env.toTheory
  auxLocal : ∀ d ∈ env.decls, d.isLocal = true → ProofDeclaration.Auxiliary d.admission
  pubCorr : List.Forall₂ (PubItemMatches env) env.pubItems env.pubAdmissions
  axiomKeysNd : (env.axiomRows.map Prod.fst).Nodup
  axiomRowsComplete : ∀ r ∈ env.thms, r.isAxiom = true →
    env.axiomSig (encTermNat r.name) = some r.toTheoremDecl
  axiomRowsSound : ∀ k d, env.axiomSig k = some d →
    ∃ r ∈ env.thms, r.isAxiom = true ∧ encTermNat r.name = k ∧ r.toTheoremDecl = d
  thmJustified : ∀ r ∈ env.thms, r.isAxiom = false →
    ∃ ds : List Nat,
      (∀ s ∈ ds, DummySortOk env.toTheory.sortSignature s) ∧
      Derives env.toTheory.termSignature env.toTheory.definitionSignature env.axiomSig
        (r.toTheoremDecl.arguments ++ ds.map Binder.bound)
        r.toTheoremDecl.hypotheses r.toTheoremDecl.conclusion
  thmNoDummyJust :
    (∀ r ∈ env.thms, r.isAxiom = false → r.dummies = []) →
    ∀ r ∈ env.thms, r.isAxiom = false →
      Derives env.toTheory.termSignature env.toTheory.definitionSignature env.axiomSig
        r.toTheoremDecl.arguments r.toTheoremDecl.hypotheses r.toTheoremDecl.conclusion
  specBindersNd : ∀ e ∈ env.specRaw, e.bindersNodup
  specPrefix : ∀ k : Nat, ∀ raw : RawSpecEntry, ∀ adm : Admission,
    env.specRaw[k]? = some raw →
    env.pubAdmissions[k]? = some adm →
    ∃ se, raw.toSpecEntry? = some se ∧ SpecEntryMatchesAlpha se adm

theorem EnvInv.theoryWf {env : MM0Env} (h : EnvInv env) : Theory.WellFormed env.toTheory :=
  h.runs.wellFormed Theory.empty_wellFormed

theorem empty_envInv : EnvInv MM0Env.empty where
  sortNamesNd := List.nodup_nil
  termNamesNd := List.nodup_nil
  thmNamesNd := List.nodup_nil
  uninitEmpty := fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  pubNodesNd := List.nodup_nil
  pubLen := fun h => by cases h
  pubHead := fun h => by cases h
  specLe := Nat.le_refl 0
  termsWf := fun _ h => by cases h
  thmsWf := fun _ h => by cases h
  runs := .nil {}
  auxLocal := fun _ h => by cases h
  pubCorr := .nil
  axiomKeysNd := List.nodup_nil
  axiomRowsComplete := fun _ h => by cases h
  axiomRowsSound := fun _ _ h => by cases h
  thmJustified := fun _ h => by cases h
  thmNoDummyJust := fun _ _ h => by cases h
  specBindersNd := fun _ h => by cases h
  specPrefix := fun _ _ _ h => by simp [MM0Env.empty] at h

theorem empty_storeOk : StoreOk MM0Env.empty (fun _ => False) := by
  intro a
  constructor
  · intro h; cases h
  · cases a with
    | app s args =>
        -- all 18 store-map heads are empty in `MM0Env.empty`
        split <;> simp [MM0Env.empty]
    | _ => simp

/-! ## Lookup agreement helpers for `EnvInv` -/

private theorem nodup_row_unique {α : Type} {f : α → TTerm} {xs : List α}
    (hNd : (xs.map f).Nodup) {r1 r2 : α} (h1 : r1 ∈ xs) (h2 : r2 ∈ xs) (heq : f r1 = f r2) :
    r1 = r2 := by
  induction xs with
  | nil => cases h1
  | cons hd rest ih =>
      rw [List.map_cons, List.nodup_cons] at hNd
      rcases List.mem_cons.mp h1 with rfl | h1' <;>
        rcases List.mem_cons.mp h2 with rfl | h2'
      · rfl
      · exfalso; exact hNd.1 (heq ▸ List.mem_map.mpr ⟨r2, h2', rfl⟩)
      · exfalso; exact hNd.1 (heq.symm ▸ List.mem_map.mpr ⟨r1, h1', rfl⟩)
      · exact ih hNd.2 h1' h2'

private theorem lookup_map_enc_eq {α β : Type} {nm : α → TTerm} {val : α → β} {xs : List α}
    (hNd : (xs.map nm).Nodup) {r : α} (hr : r ∈ xs) :
    (xs.map fun x => (encTermNat (nm x), val x)).lookup (encTermNat (nm r)) = some (val r) := by
  induction xs with
  | nil => cases hr
  | cons hd rest ih =>
      rw [List.map_cons, List.nodup_cons] at hNd
      rcases List.mem_cons.mp hr with rfl | hr'
      · simp
      · have hne : encTermNat (nm r) ≠ encTermNat (nm hd) := fun heq =>
          hNd.1 (encTermNat_inj heq ▸ List.mem_map.mpr ⟨r, hr', rfl⟩)
        simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hne, ih hNd.2 hr']

private theorem lookup_map_enc_none {α β : Type} {nm : α → TTerm} {val : α → β} {xs : List α}
    {k : TTerm} (habs : ∀ r ∈ xs, nm r ≠ k) :
    (xs.map fun x => (encTermNat (nm x), val x)).lookup (encTermNat k) = none := by
  induction xs with
  | nil => rfl
  | cons hd rest ih =>
      have hne : encTermNat k ≠ encTermNat (nm hd) := fun heq =>
        habs hd List.mem_cons_self (encTermNat_inj heq).symm
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hne,
        ih fun r hr => habs r (List.mem_cons_of_mem _ hr)]

theorem EnvInv.sortRow_unique {env : MM0Env} (h : EnvInv env) {r1 r2 : SortRow}
    (h1 : r1 ∈ env.sorts) (h2 : r2 ∈ env.sorts) (heq : r1.name = r2.name) : r1 = r2 :=
  nodup_row_unique h.sortNamesNd h1 h2 heq

theorem EnvInv.termRow_unique {env : MM0Env} (h : EnvInv env) {r1 r2 : TermRow}
    (h1 : r1 ∈ env.terms) (h2 : r2 ∈ env.terms) (heq : r1.name = r2.name) : r1 = r2 :=
  nodup_row_unique h.termNamesNd h1 h2 heq

theorem EnvInv.thmRow_unique {env : MM0Env} (h : EnvInv env) {r1 r2 : ThmRow}
    (h1 : r1 ∈ env.thms) (h2 : r2 ∈ env.thms) (heq : r1.name = r2.name) : r1 = r2 :=
  nodup_row_unique h.thmNamesNd h1 h2 heq

theorem EnvInv.sortSig_of_mem {env : MM0Env} (h : EnvInv env) {r : SortRow} (hr : r ∈ env.sorts) :
    env.toTheory.sortSignature (encTermNat r.name) = some r.toInfo :=
  lookup_map_enc_eq h.sortNamesNd hr

theorem EnvInv.termSig_of_mem {env : MM0Env} (h : EnvInv env) {r : TermRow} (hr : r ∈ env.terms) :
    env.toTheory.termSignature (encTermNat r.name) = some r.toTermDecl :=
  lookup_map_enc_eq h.termNamesNd hr

theorem EnvInv.defSig_of_mem {env : MM0Env} (h : EnvInv env) {r : TermRow} {b : Definition.Body}
    (hr : r ∈ env.terms) (hb : r.toDefBody? = some b) :
    env.toTheory.definitionSignature (encTermNat r.name) = some b := by
  have hNd := h.termNamesNd
  unfold Theory.definitionSignature MM0Env.toTheory
  dsimp only
  generalize env.terms = ts at hNd hr
  induction ts with
  | nil => cases hr
  | cons hd rest ih =>
      rw [List.map_cons, List.nodup_cons] at hNd
      rcases List.mem_cons.mp hr with rfl | hr'
      · simp [hb]
      · have hne : encTermNat r.name ≠ encTermNat hd.name := fun heq =>
          hNd.1 (encTermNat_inj heq ▸ List.mem_map.mpr ⟨r, hr', rfl⟩)
        cases hhd : hd.toDefBody? with
        | none => simp [hhd, ih hNd.2 hr']
        | some b0 =>
            simp [hhd, List.lookup_cons,
              beq_eq_false_iff_ne.mpr hne, ih hNd.2 hr']

theorem EnvInv.thmSig_of_mem {env : MM0Env} (h : EnvInv env) {r : ThmRow} (hr : r ∈ env.thms) :
    env.toTheory.theoremSignature (encTermNat r.name) = some r.toTheoremDecl :=
  lookup_map_enc_eq h.thmNamesNd hr

theorem EnvInv.sortSig_none_of_absent {env : MM0Env} (_h : EnvInv env) {s : TTerm}
    (habs : ∀ r ∈ env.sorts, r.name ≠ s) :
    env.toTheory.sortSignature (encTermNat s) = none :=
  lookup_map_enc_none habs

theorem EnvInv.termSig_none_of_absent {env : MM0Env} (_h : EnvInv env) {c : TTerm}
    (habs : ∀ r ∈ env.terms, r.name ≠ c) :
    env.toTheory.termSignature (encTermNat c) = none :=
  lookup_map_enc_none habs

theorem EnvInv.defSig_none_of_absent {env : MM0Env} (_h : EnvInv env) {c : TTerm}
    (habs : ∀ r ∈ env.terms, r.name ≠ c) :
    env.toTheory.definitionSignature (encTermNat c) = none := by
  unfold Theory.definitionSignature MM0Env.toTheory
  dsimp only
  generalize env.terms = ts at habs
  induction ts with
  | nil => rfl
  | cons hd rest ih =>
      have hne : encTermNat c ≠ encTermNat hd.name := fun heq =>
        habs hd List.mem_cons_self (encTermNat_inj heq).symm
      have iht := ih fun r hr => habs r (List.mem_cons_of_mem _ hr)
      cases hhd : hd.toDefBody? with
      | none => simp [hhd, iht]
      | some _ =>
          simp [hhd, List.lookup_cons,
            beq_eq_false_iff_ne.mpr hne, iht]

theorem EnvInv.thmSig_none_of_absent {env : MM0Env} (_h : EnvInv env) {t : TTerm}
    (habs : ∀ r ∈ env.thms, r.name ≠ t) :
    env.toTheory.theoremSignature (encTermNat t) = none :=
  lookup_map_enc_none habs

theorem map_toPreterm_of_mapM {names : List TTerm} {es : List TTerm} {ps : List Preterm}
    (h : es.mapM (toPreterm? names) = some ps) :
    es.map (toPreterm names) = ps := by
  induction es generalizing ps with
  | nil => simp at h; subst h; rfl
  | cons e rest ih =>
      obtain ⟨p, rest', hp, hrest, rfl⟩ := (mapM_opt_cons_iff _ _ _ _).mp h
      simp [toPreterm, hp, ih hrest]

theorem toPreterm_of_some {names : List TTerm} {e : TTerm} {p : Preterm}
    (h : toPreterm? names e = some p) : toPreterm names e = p := by
  simp [toPreterm, h]

/-! ## `MM0Theory`: raw `PaperTheory` on 106 `infer` rules + universal key absence on `spec/eof` -/

/-- All 120 rules other than `spec/eof` (zero `absent` premises among all 106 `infer` rules). -/
def mm0RulesNoEof : List PaperRule :=
  mm0Rules.filter (·.name != "spec/eof")

/-- Universal `store-map` key absence side condition for `spec/eof` (matching the declared
    `(store-map spec-past)` and `(store-map pub-past)` tables in compiled C and
    `tcalc/reference`). For all other 106 `infer` rules, this is `True`. -/
def AbsentKeySafe (store : TTerm → Prop) (r : PaperRule) (inst : ScopedInst String TTerm) : Prop :=
  r.name = "spec/eof" →
    ∃ sp, inst.concl = .app "spec-eof" [sp] ∧
      store (.app "spec-at" [sp, .app "ok" []]) ∧
      (∀ v, ¬ store (.app "spec-past" [sp, v])) ∧
      store (.app "pub-at" [sp, .app "ok" []]) ∧
      (∀ v, ¬ store (.app "pub-past" [sp, v]))

/-- Scoped rule theory for `MM0Kernel.tcalc`: identical to `RuleFileReader.PaperTheory` on
    all 106 non-`spec/eof` `infer` rules and all store facts, with universal key absence on
    `spec/eof`. -/
inductive MM0Theory (store : TTerm → Prop) : ScopedInst String TTerm → Prop where
  | storeFact {a : TTerm} (hs : store a) : MM0Theory store ⟨[], a⟩
  | inferRule {r : PaperRule} {inst : ScopedInst String TTerm}
      (hr : r ∈ mm0Rules) (hi : InferInst store id r inst)
      (hKey : AbsentKeySafe store r inst) :
      MM0Theory store inst

theorem mm0Theory_of_raw_noEof {store : TTerm → Prop} {inst : ScopedInst String TTerm}
    (h : PaperTheory store id mm0RulesNoEof inst) : MM0Theory store inst := by
  cases h with
  | storeFact hs => exact .storeFact hs
  | inferRule hr hi =>
      rw [mm0RulesNoEof, List.mem_filter] at hr
      refine MM0Theory.inferRule hr.1 hi ?_
      intro heq
      simp [heq] at hr

/-! ## Pair-list decoders and inductive motive `mm0Motive` -/

/-- Decode a single `(bpair binder expr)` entry. -/
def toBPair? : TTerm → Option (RawBinder × TTerm)
  | .app "bpair" [b, e] => (RawBinder.ofTerm? b).map (·, e)
  | _ => none

/-- Decode a `cons`/`nil` spine of `bpair` entries. -/
def toBPairList? (t : TTerm) : Option (List (RawBinder × TTerm)) := do
  let xs ← toList? t
  xs.mapM toBPair?

/-- Decode a single `(lpair a b)` entry. -/
def toLPair? : TTerm → Option (TTerm × TTerm)
  | .app "lpair" [a, b] => some (a, b)
  | _ => none

/-- Decode a `cons`/`nil` spine of `lpair` entries. -/
def toLPairList? (t : TTerm) : Option (List (TTerm × TTerm)) := do
  let xs ← toList? t
  xs.mapM toLPair?

private theorem toBPairList?_cons_iff (hd tl : TTerm) (ps : List (RawBinder × TTerm)) :
    toBPairList? (.app "cons" [hd, tl]) = some ps ↔
      ∃ p rest, toBPair? hd = some p ∧ toBPairList? tl = some rest ∧ ps = p :: rest := by
  unfold toBPairList?
  cases htl : toList? tl with
  | none => simp [toList?, htl]
  | some xs =>
      simp only [toList?, htl, Option.map_some]
      exact mapM_opt_cons_iff toBPair? hd xs ps

private theorem toLPairList?_cons_iff (hd tl : TTerm) (ps : List (TTerm × TTerm)) :
    toLPairList? (.app "cons" [hd, tl]) = some ps ↔
      ∃ p rest, toLPair? hd = some p ∧ toLPairList? tl = some rest ∧ ps = p :: rest := by
  unfold toLPairList?
  cases htl : toList? tl with
  | none => simp [toList?, htl]
  | some xs =>
      simp only [toList?, htl, Option.map_some]
      exact mapM_opt_cons_iff toLPair? hd xs ps

private theorem toRawCtx?_cons_iff (hd tl : TTerm) (rbs : List RawBinder) :
    toRawCtx? (.app "cons" [hd, tl]) = some rbs ↔
      ∃ b rest, RawBinder.ofTerm? hd = some b ∧ toRawCtx? tl = some rest ∧ rbs = b :: rest := by
  unfold toRawCtx?
  cases htl : toList? tl with
  | none => simp [toList?, htl]
  | some xs =>
      simp only [toList?, htl, Option.map_some]
      exact mapM_opt_cons_iff RawBinder.ofTerm? hd xs rbs

private theorem toList?_cons_iff (hd tl : TTerm) (xs : List TTerm) :
    toList? (.app "cons" [hd, tl]) = some xs ↔
      ∃ rest, toList? tl = some rest ∧ xs = hd :: rest := by
  cases htl : toList? tl with
  | none => simp [toList?, htl]
  | some rs => simp [toList?, htl, eq_comm]

/-- Soundness motive interpreting every declared store predicate and every one of the 43
    `infer` predicates of `MM0Kernel.tcalc` directly into `Mettapedia.Languages.MM0.Kernel`. -/
def mm0Motive (env : MM0Env) (store : TTerm → Prop) : TTerm → Prop
  -- 18 store-map predicates
  | a@(.app "sort-def" [_, _]) => store a
  | a@(.app "sort-pure" [_, _]) => store a
  | a@(.app "sort-strict" [_, _]) => store a
  | a@(.app "sort-prov" [_, _]) => store a
  | a@(.app "sort-free" [_, _]) => store a
  | a@(.app "term-args" [_, _]) => store a
  | a@(.app "term-ret" [_, _]) => store a
  | a@(.app "term-vis" [_, _]) => store a
  | a@(.app "def-body" [_, _]) => store a
  | a@(.app "thm-decl" [_, _]) => store a
  | a@(.app "thm-vis" [_, _]) => store a
  | a@(.app "pub-inited" [_, _]) => store a
  | a@(.app "pub-at" [_, _]) => store a
  | a@(.app "pub-past" [_, _]) => store a
  | a@(.app "pub-link" [_, _]) => store a
  | a@(.app "pub-item" [_, _]) => store a
  | a@(.app "spec-at" [_, _]) => store a
  | a@(.app "spec-past" [_, _]) => store a
  -- Part 2a: typing & binder fitting
  | .app "is-bvar" [g, e, s] =>
      ∃ v, e = .app "Var" [v] ∧
        ∀ gRbs, toRawCtx? g = some gRbs → ctxLookupRaw v gRbs = some (.bound v s)
  | .app "has-sort" [g, e, s] =>
      ∀ gRbs, toRawCtx? g = some gRbs →
        ∃ e', toPreterm? (rawCtxNames gRbs) e = some e' ∧
          Preterm.HasType env.toTheory.termSignature (toContext gRbs) e' [] (encTermNat s)
  | .app "fits-binder" [g, e, b] =>
      ∀ gRbs rb, toRawCtx? g = some gRbs → RawBinder.ofTerm? b = some rb →
        ∃ e', toPreterm? (rawCtxNames gRbs) e = some e' ∧
          ∀ names, Preterm.FitsBinder env.toTheory.termSignature (toContext gRbs) e'
            (toBinder names rb)
  | .app "fits-args" [g, args, bs] =>
      ∀ gRbs fRbs, toRawCtx? g = some gRbs → toRawCtx? bs = some fRbs →
        ∃ es es', toList? args = some es ∧
          es.mapM (toPreterm? (rawCtxNames gRbs)) = some es' ∧
          ∀ names, List.Forall₂ (Preterm.FitsBinder env.toTheory.termSignature (toContext gRbs))
            es' (toContextFrom names fRbs)
  | .app "is-stmt" [g, e] =>
      ∀ gRbs, toRawCtx? g = some gRbs →
        ∃ e', toPreterm? (rawCtxNames gRbs) e = some e' ∧
          Preterm.IsStatement env.toTheory.sortSignature env.toTheory.termSignature
            (toContext gRbs) e'
  -- Part 2b: typed conversion witnesses
  | .app "conv-pf" [g, _, res] =>
      ∃ l r s, res = .app "cres" [l, r, s] ∧
        ∀ gRbs, toRawCtx? g = some gRbs →
          ∃ l' r', toPreterm? (rawCtxNames gRbs) l = some l' ∧
            toPreterm? (rawCtxNames gRbs) r = some r' ∧
            Converts env.toTheory.termSignature env.toTheory.definitionSignature
              (toContext gRbs) l' r' (encTermNat s)
  | .app "conv-args" [g, _, bs, res] =>
      ∃ ls rs, res = .app "lpair" [ls, rs] ∧
        ∀ gRbs fRbs, toRawCtx? g = some gRbs → toRawCtx? bs = some fRbs →
          ∃ lsL rsL ls' rs',
            toList? ls = some lsL ∧ toList? rs = some rsL ∧
            lsL.mapM (toPreterm? (rawCtxNames gRbs)) = some ls' ∧
            rsL.mapM (toPreterm? (rawCtxNames gRbs)) = some rs' ∧
            ∀ names, ConvertsArgs env.toTheory.termSignature env.toTheory.definitionSignature
              (toContext gRbs) ls' rs' (toContextFrom names fRbs)
  -- Part 2c: proof derivations
  | .app "proves" [g, h, _, p] =>
      ∀ gRbs hList hPre,
        toRawCtx? g = some gRbs →
        toHCtx? h = some hList →
        (hList.map Prod.snd).mapM (toPreterm? (rawCtxNames gRbs)) = some hPre →
        ∃ p', toPreterm? (rawCtxNames gRbs) p = some p' ∧
          Derives env.toTheory.termSignature env.toTheory.definitionSignature
            env.toTheory.theoremSignature (toContext gRbs) hPre p'
  | .app "check-pfs" [g, h, _, ps] =>
      ∀ gRbs hList hPre psL ps',
        toRawCtx? g = some gRbs →
        toHCtx? h = some hList →
        (hList.map Prod.snd).mapM (toPreterm? (rawCtxNames gRbs)) = some hPre →
        toList? ps = some psL →
        psL.mapM (toPreterm? (rawCtxNames gRbs)) = some ps' →
        DerivesList env.toTheory.termSignature env.toTheory.definitionSignature
          env.toTheory.theoremSignature (toContext gRbs) hPre ps'
  -- Part 3: contexts, dummies, statements, support, admissibility, fresh dummies, free vars
  | .app "wf-ctx" [seen, bnds, bs] =>
      ∀ seenL bndsL, toList? seen = some seenL → toList? bnds = some bndsL →
        ∃ rbs, toRawCtx? bs = some rbs ∧
          WfCtxRel env.toTheory.sortSignature seenL bndsL rbs
  | .app "wf-dummies" [seen, dms] =>
      ∀ seenL, toList? seen = some seenL →
        ∃ dRbs, toRawCtx? dms = some dRbs ∧
          WfDummiesRel env.toTheory.sortSignature seenL dRbs
  | .app "wf-stmts" [g, es] =>
      ∃ esL, toList? es = some esL ∧
        ∀ gRbs, toRawCtx? g = some gRbs →
          ∃ es', esL.mapM (toPreterm? (rawCtxNames gRbs)) = some es' ∧
            ∀ e' ∈ es', Preterm.IsStatement env.toTheory.sortSignature
              env.toTheory.termSignature (toContext gRbs) e'
  | .app "wf-hctx" [g, seen, h, es] =>
      ∀ seenL, toList? seen = some seenL →
        ∃ hList esL, toHCtx? h = some hList ∧ toList? es = some esL ∧
          hList.map Prod.snd = esL ∧
          (hList.map Prod.fst).Nodup ∧
          (∀ k ∈ hList.map Prod.fst, k ∉ seenL) ∧
          ∀ gRbs, toRawCtx? g = some gRbs →
            ∃ es', esL.mapM (toPreterm? (rawCtxNames gRbs)) = some es' ∧
              ∀ e' ∈ es', Preterm.IsStatement env.toTheory.sortSignature
                env.toTheory.termSignature (toContext gRbs) e'
  | .app "absent-var" [g, x, e] =>
      ∀ gRbs, toRawCtx? g = some gRbs → AbsentVarRel gRbs x e
  | .app "absent-var-list" [g, x, es] =>
      ∀ gRbs esL, toRawCtx? g = some gRbs → toList? es = some esL →
        ∀ e ∈ esL, AbsentVarRel gRbs x e
  | .app "check-indep" [g, ps, all] =>
      ∀ gRbs psL allL, toRawCtx? g = some gRbs →
        toBPairList? ps = some psL → toBPairList? all = some allL →
        CheckIndepRel gRbs psL allL
  | .app "check-indep-row" [g, p, img, all] =>
      ∀ gRbs allL, toRawCtx? g = some gRbs → toBPairList? all = some allL →
        CheckIndepRowRel gRbs p img allL
  | .app "fresh-dummies" [g, seen, dms, imgs] =>
      ∀ gRbs seenL dRbs, toRawCtx? g = some gRbs → toList? seen = some seenL →
        toRawCtx? dms = some dRbs →
        ∃ imgsL, toList? imgs = some imgsL ∧ FreshDummiesRaw gRbs seenL dRbs imgsL
  | .app "fv-sub" [g, allowed, e] =>
      ∀ gRbs allowL, toRawCtx? g = some gRbs → toList? allowed = some allowL →
        FvSubRel env.toTheory.termSignature gRbs allowL e
  | .app "fv-sub-args" [g, all, allowed, ps] =>
      ∀ gRbs allL allowL psL, toRawCtx? g = some gRbs →
        toBPairList? all = some allL → toList? allowed = some allowL →
        toBPairList? ps = some psL →
        FvSubArgsRel env.toTheory.termSignature gRbs allL allowL psL
  -- Part 4: terminal spec cursor & positional alpha-equivalence
  | .app "spec-eof" [sp] =>
      env.inited = true ∧ env.specRaw.length = env.pubItems.length ∧
        env.pubNodes[env.pubItems.length]? = some sp
  | .app "alpha-binders" [ren, sbs, pbs, out] =>
      ∀ renL, toLPairList? ren = some renL →
        ∃ sRbs pRbs outL, toRawCtx? sbs = some sRbs ∧ toRawCtx? pbs = some pRbs ∧
          toLPairList? out = some outL ∧ AlphaBindersRel renL sRbs pRbs outL
  | .app "alpha-expr-d" [sdms, pdms, st, se, pe, out] =>
      ∀ sDRbs pDRbs ren used,
        toRawCtx? sdms = some sDRbs → toRawCtx? pdms = some pDRbs →
        st = .app "lpair" [ren, used] →
        ∀ renL usedL, toLPairList? ren = some renL → toList? used = some usedL →
        ∃ ren' used' renL' usedL',
          out = .app "lpair" [ren', used'] ∧
          toLPairList? ren' = some renL' ∧ toList? used' = some usedL' ∧
          AlphaExprDRel sDRbs pDRbs (renL, usedL) se pe (renL', usedL')
  | .app "alpha-exprs-d" [sdms, pdms, st, ses, pes, out] =>
      ∀ sDRbs pDRbs ren used,
        toRawCtx? sdms = some sDRbs → toRawCtx? pdms = some pDRbs →
        st = .app "lpair" [ren, used] →
        ∀ renL usedL, toLPairList? ren = some renL → toList? used = some usedL →
        ∃ sesL pesL ren' used' renL' usedL',
          toList? ses = some sesL ∧ toList? pes = some pesL ∧
          out = .app "lpair" [ren', used'] ∧
          toLPairList? ren' = some renL' ∧ toList? used' = some usedL' ∧
          AlphaExprsDRel sDRbs pDRbs (renL, usedL) sesL pesL (renL', usedL')
  -- Part 5: helper predicates
  | .app "ctx-lookup" [g, v, b] =>
      ∀ gRbs, toRawCtx? g = some gRbs →
        ∃ rb, RawBinder.ofTerm? b = some rb ∧ ctxLookupRaw v gRbs = some rb
  | .app "ctx-names" [bs, ns] =>
      ∀ rbs, toRawCtx? bs = some rbs → toList? ns = some (rawCtxNames rbs)
  | .app "ctx-bounds" [bs, bnds] =>
      ∀ rbs, toRawCtx? bs = some rbs → toList? bnds = some (rawCtxBounds rbs)
  | .app "hyp-lookup" [h, k, p] =>
      ∀ hList, toHCtx? h = some hList → (k, p) ∈ hList
  | .app "in-list" [x, xs] =>
      ∀ xsL, toList? xs = some xsL → x ∈ xsL
  | .app "not-in" [x, xs] =>
      ∃ xsL, toList? xs = some xsL ∧ x ∉ xsL
  | .app "subset-list" [xs, ys] =>
      ∃ xsL, toList? xs = some xsL ∧
        ∀ ysL, toList? ys = some ysL → ∀ x ∈ xsL, x ∈ ysL
  | .app "append-list" [xs, ys, zs] =>
      ∃ xsL, toList? xs = some xsL ∧
        ∀ ysL, toList? ys = some ysL → toList? zs = some (xsL ++ ysL)
  | .app "zip-bind-args" [bs, es, ps] =>
      ∀ fRbs, toRawCtx? bs = some fRbs →
        ∃ esL, toList? es = some esL ∧ fRbs.length = esL.length ∧
          toBPairList? ps = some (fRbs.zip esL)
  | .app "zip-dum-imgs" [dms, imgs, acc, out] =>
      ∀ dRbs accL, toRawCtx? dms = some dRbs → toBPairList? acc = some accL →
        ∃ imgsL outL, toList? imgs = some imgsL ∧
          toBPairList? out = some outL ∧
          zipDumImgsRaw dRbs imgsL accL = some outL
  | .app "collect-imgs" [pairs, vs, imgs] =>
      ∀ psL, toBPairList? pairs = some psL →
        ∃ vsL imgsL, toList? vs = some vsL ∧ toList? imgs = some imgsL ∧
          CollectImgsRel psL vsL imgsL
  | .app "sub-lookup" [sub, v, e] =>
      ∀ psL, toBPairList? sub = some psL → subLookupRaw v psL = some e
  | .app "subst-expr" [sub, e, out] =>
      ∀ psL, toBPairList? sub = some psL → SubstExprRaw psL e out
  | .app "subst-list" [sub, es, outs] =>
      ∀ psL, toBPairList? sub = some psL →
        ∃ esL outsL, toList? es = some esL ∧ toList? outs = some outsL ∧
          SubstListRaw psL esL outsL
  | .app "ren-lookup" [ren, sv, pv] =>
      ∀ renL, toLPairList? ren = some renL → renLookup sv renL = some pv
  | .app "ren-rev-lookup" [ren, pv, sv] =>
      ∀ renL, toLPairList? ren = some renL → renRevLookup pv renL = some sv
  | .app "ren-absent" [ren, sv] =>
      ∃ renL, toLPairList? ren = some renL ∧ ∀ w q, (w, q) ∈ renL → sv ≠ w
  | .app "dum-sort" [dms, d, s] =>
      ∀ dRbs, toRawCtx? dms = some dRbs → dumSortRaw d dRbs = some s
  | .app "alpha-vars-sub" [ren, sds, pds] =>
      ∃ sdsL, toList? sds = some sdsL ∧
        ∀ renL pdsL, toLPairList? ren = some renL → toList? pds = some pdsL →
          ∀ d ∈ sdsL, ∃ p, renLookup d renL = some p ∧ p ∈ pdsL
  | .app "alpha-vars-rev" [ren, pds, sds] =>
      ∃ pdsL, toList? pds = some pdsL ∧
        ∀ renL sdsL, toLPairList? ren = some renL → toList? sds = some sdsL →
          ∀ p ∈ pdsL, ∃ d, renRevLookup p renL = some d ∧ d ∈ sdsL
  | _ => False

theorem mm0Motive_of_store {env : MM0Env} {store : TTerm → Prop}
    (hS : StoreOk env store) {a : TTerm} (ha : store a) :
    mm0Motive env store a := by
  have hiff := (hS a).mp ha
  split at hiff <;> first | exact False.elim hiff | exact ha

/-! ## Helper for chain cursor uniqueness -/

private theorem nodup_getElem?_inj {α : Type} {xs : List α} (hNd : xs.Nodup)
    {i j : Nat} {x : α} (hi : xs[i]? = some x) (hj : xs[j]? = some x) : i = j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons hd rest ih =>
      rw [List.nodup_cons] at hNd
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
          cases j with
          | zero => rfl
          | succ j' =>
              simp only [List.getElem?_cons_succ] at hj
              exact absurd (List.mem_of_getElem? hj) hNd.1
      | succ i' =>
          simp only [List.getElem?_cons_succ] at hi
          cases j with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
              exact absurd (List.mem_of_getElem? hi) hNd.1
          | succ j' =>
              simp only [List.getElem?_cons_succ] at hj
              exact congrArg Nat.succ (ih hNd.2 hi hj)

private theorem mem_not_mem_dropLast_iff {α : Type} {xs : List α} {x : α} {n : Nat}
    (hNd : xs.Nodup) (hne : xs.length = n + 1) :
    (x ∈ xs ∧ x ∉ xs.dropLast) ↔ xs[n]? = some x := by
  have hDropEq : xs.dropLast = xs.take n := by
    rw [List.dropLast_eq_take, hne]; simp
  rw [hDropEq]
  constructor
  · rintro ⟨hm, hnt⟩
    obtain ⟨i, hiLt, hiEq⟩ := List.getElem_of_mem hm
    have hin : i = n := by
      by_contra hne'
      have hlt : i < n := by omega
      have hmemTake : xs[i] ∈ xs.take n := by
        refine List.mem_of_getElem? (i := i) ?_
        rw [List.getElem?_take_of_lt hlt, List.getElem?_eq_getElem hiLt]
      exact hnt (hiEq ▸ hmemTake)
    subst hin
    rw [List.getElem?_eq_getElem hiLt, hiEq]
  · intro hget
    refine ⟨List.mem_of_getElem? hget, ?_⟩
    intro hm
    obtain ⟨i, hiLt, hiEq⟩ := List.getElem_of_mem hm
    have hiLtN : i < n := by
      have : (xs.take n).length = n := by simp [hne]
      omega
    have hxi : xs[i]? = some x := by
      rw [← hiEq, List.getElem_take]
      exact List.getElem?_eq_getElem (by omega)
    have hEq := nodup_getElem?_inj hNd hxi hget
    omega

private theorem mem_take_succ_not_take_iff {α : Type} {xs : List α} {x : α} {k : Nat}
    (hNd : xs.Nodup) (hk : k < xs.length) :
    (x ∈ xs.take (k + 1) ∧ x ∉ xs.take k) ↔ xs[k]? = some x := by
  have hNd' : (xs.take (k + 1)).Nodup := hNd.sublist (List.take_sublist _ _)
  have hLen' : (xs.take (k + 1)).length = k + 1 := by simp [Nat.min_eq_left (Nat.succ_le_of_lt hk)]
  have hDrop : (xs.take (k + 1)).dropLast = xs.take k := by
    rw [List.dropLast_eq_take, hLen']; simp [List.take_take]
  have hiff := mem_not_mem_dropLast_iff (x := x) (n := k) hNd' hLen'
  rw [hDrop, List.getElem?_take_of_lt (Nat.lt_succ_self k)] at hiff
  exact hiff

/-! ## Helper for context append decoding -/

private theorem toRawCtx?_append_eq {a b c : TTerm} {ra rb : List RawBinder}
    (ha : toRawCtx? a = some ra) (hb : toRawCtx? b = some rb)
    (hc : ∀ ys, toList? b = some ys → ∃ xs, toList? a = some xs ∧ toList? c = some (xs ++ ys)) :
    toRawCtx? c = some (ra ++ rb) := by
  rw [ofRawCtx_of_toRawCtx? ha, ofRawCtx_of_toRawCtx? hb] at hc
  obtain ⟨xs, hxs, hcz⟩ := hc (rb.map RawBinder.toTerm) (toList?_ofList _)
  simp only [ofRawCtx, toList?_ofList, Option.some.injEq] at hxs
  subst hxs
  rw [← List.map_append] at hcz
  rw [ofList_of_toList? hcz]
  exact toRawCtx?_ofRawCtx (ra ++ rb)

private theorem toRawCtx?_nil : toRawCtx? (.app "nil" []) = some [] := rfl
private theorem toBPairList?_nil : toBPairList? (.app "nil" []) = some [] := rfl

private theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {x : α} (hx : x ∈ xs) : ∃ y ∈ ys, R x y := by
  induction h with
  | nil => cases hx
  | cons hr _ ih =>
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨_, List.mem_cons_self, hr⟩
      · obtain ⟨y, hy, hry⟩ := ih hx'; exact ⟨y, List.mem_cons_of_mem _ hy, hry⟩

private theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {y : β} (hy : y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction h with
  | nil => cases hy
  | cons hr _ ih =>
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact ⟨_, List.mem_cons_self, hr⟩
      · obtain ⟨x, hx, hrx⟩ := ih hy'; exact ⟨x, List.mem_cons_of_mem _ hx, hrx⟩

private theorem forall₂_append {α β : Type} {R : α → β → Prop}
    {xs1 xs2 : List α} {ys1 ys2 : List β}
    (h1 : List.Forall₂ R xs1 ys1) (h2 : List.Forall₂ R xs2 ys2) :
    List.Forall₂ R (xs1 ++ xs2) (ys1 ++ ys2) := by
  induction h1 with
  | nil => exact h2
  | cons hr _ ih => exact .cons hr ih

private theorem forall₂_getElem? {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys)
    {k : Nat} {x : α} {y : β}
    (hx : xs[k]? = some x) (hy : ys[k]? = some y) : R x y := by
  have hlt1 := (List.getElem?_eq_some_iff.mp hx).1
  have hlt2 := (List.getElem?_eq_some_iff.mp hy).1
  rw [List.getElem?_eq_getElem hlt1, Option.some.injEq] at hx
  rw [List.getElem?_eq_getElem hlt2, Option.some.injEq] at hy
  subst hx hy
  exact (List.forall₂_iff_get.mp h).2 k hlt1 hlt2

private theorem list_eq_dropLast_concat {α : Type} {xs : List α} {n : Nat} {p : α}
    (hLen : xs.length = n + 1) (hLast : xs[n]? = some p) :
    xs = xs.dropLast ++ [p] := by
  have hne : xs ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hgl : xs.getLast hne = p := by
    rw [List.getLast_eq_getElem]
    have hlt : n < xs.length := by omega
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hLast
    have hidx : xs.length - 1 = n := by omega
    simpa [hidx] using hLast
  rw [← hgl]
  exact (List.dropLast_append_getLast hne).symm

/-! ## Step-by-step preservation of all 121 rules (Parts 2, 3, 4, 5) -/

local macro "red_ho" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| (
    dsimp only [hoSW, hoSWList, List.map] $loc
    try simp only [hoSWAppFrom, String.reduceEq, ↓reduceIte] $loc
    dsimp only [mm0Motive] $loc))

local macro "red_ho_goal" : tactic =>
  `(tactic| (
    dsimp only [hoSW, hoSWList, List.map]
    try simp only [hoSWAppFrom, String.reduceEq, ↓reduceIte]
    dsimp only [mm0Motive]))

private theorem part2_rules_preserve {env : MM0Env} {store : TTerm → Prop}
    (hInv : EnvInv env) (hS : StoreOk env store)
    {r : PaperRule} (hr : r ∈ mm0RulesPart2) {inst : ScopedInst String TTerm}
    (hi : InferInst store id r inst)
    (hp : ∀ p ∈ inst.prems, PremHolds (mm0Motive env store) p) :
    mm0Motive env store inst.concl := by
  rcases hi with ⟨c, τ, bound, _, hconcl, _, hprems, hinst⟩
  simp only [mm0RulesPart2, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- bv/var
    cases hconcl
    obtain ⟨_, heq, hnil⟩ := inv_prem_atom hprems
    have := inv_prem_nil hnil; subst this
    have h1 : mm0Motive env store _ := hp (.req _) (heq ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h1 ⊢
    refine ⟨hoSWKey τ 0 (.vLocal 1), rfl, fun gRbs hg => ?_⟩
    obtain ⟨rb, hrb, hlk⟩ := h1 gRbs hg
    simp only [RawBinder.ofTerm?, Option.some.injEq] at hrb; subst hrb; exact hlk
  · -- ty/bvar
    cases hconcl
    obtain ⟨_, heq, hnil⟩ := inv_prem_atom hprems
    have := inv_prem_nil hnil; subst this
    have h1 : mm0Motive env store _ := hp (.req _) (heq ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h1 ⊢
    intro gRbs hg
    obtain ⟨rb, hrb, hlk⟩ := h1 gRbs hg
    simp only [RawBinder.ofTerm?, Option.some.injEq] at hrb; subst hrb
    obtain ⟨i, hi, hget, _⟩ := ctxLookupRaw_toContext hlk
    exact ⟨.var i, by simp [toPreterm?, hi], Preterm.HasType.var hget⟩
  · -- ty/rvar
    cases hconcl
    obtain ⟨_, heq, hnil⟩ := inv_prem_atom hprems
    have := inv_prem_nil hnil; subst this
    have h1 : mm0Motive env store _ := hp (.req _) (heq ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h1 ⊢
    intro gRbs hg
    obtain ⟨rb, hrb, hlk⟩ := h1 gRbs hg
    simp only [RawBinder.ofTerm?, Option.map_eq_some_iff] at hrb
    obtain ⟨ds, _, rfl⟩ := hrb
    obtain ⟨i, hi, hget, _⟩ := ctxLookupRaw_toContext hlk
    exact ⟨.var i, by simp [toPreterm?, hi], Preterm.HasType.var hget⟩
  · -- ty/app
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hr2⟩ := inv_prem_atom hr1
    obtain ⟨_, heq3, hnil⟩ := inv_prem_atom hr2
    have := inv_prem_nil hnil; subst this; subst heq2; subst heq3
    have h1 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have h3 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [hinst]; red_ho at h1 h2 h3 ⊢
    obtain ⟨r1, hr1m, hr1nm, hr1bs⟩ := (hS _).mp h1
    obtain ⟨r2, hr2m, hr2nm, hr2rt⟩ := (hS _).mp h2
    have hreq := hInv.termRow_unique hr1m hr2m (hr1nm.trans hr2nm.symm); subst hreq
    simp only [TCalcSpec.Term.app.injEq, List.cons.injEq, and_true, true_and] at hr2rt
    rcases hr2rt with ⟨hretS, _⟩
    intro gRbs hg
    have hbs : toRawCtx? (hoSWKey τ 0 (.vLocal 1)) = some r1.binders := by
      rw [← hr1bs]; exact toRawCtx?_ofRawCtx _
    obtain ⟨es, es', hes, hmap, hfits⟩ := h3 gRbs r1.binders hg hbs
    have hsp := (toPretermSpine?_eq_mapM (rawCtxNames gRbs) _ es').mpr ⟨es, hes, hmap⟩
    refine ⟨Preterm.applyArgs (.term (encTermNat (hoSWKey τ 0 (.vLocal 0)))) es',
      by simp [toPreterm?, hsp], ?_⟩
    rw [← hr1nm, hretS]
    exact (Preterm.HasType.term (hInv.termSig_of_mem hr1m)).applyArgs (hfits (rawCtxNames r1.binders))
  · -- fit/bound
    cases hconcl
    obtain ⟨_, heq, hnil⟩ := inv_prem_atom hprems
    have := inv_prem_nil hnil; subst this
    have h1 : mm0Motive env store _ := hp (.req _) (heq ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h1 ⊢
    obtain ⟨v, hveq, hlkFn⟩ := h1
    intro gRbs rb hg hrb
    simp only [RawBinder.ofTerm?, Option.some.injEq] at hrb; subst hrb
    obtain ⟨i, hi, hget, _⟩ := ctxLookupRaw_toContext (hlkFn gRbs hg)
    simp only [toBinder] at hget
    exact ⟨.var i, by rw [hveq]; simp [toPreterm?, hi], fun _ => .bound hget⟩
  · -- fit/reg
    cases hconcl
    obtain ⟨_, heq, hnil⟩ := inv_prem_atom hprems
    have := inv_prem_nil hnil; subst this
    have h1 : mm0Motive env store _ := hp (.req _) (heq ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h1 ⊢
    intro gRbs rb hg hrb
    simp only [RawBinder.ofTerm?, Option.map_eq_some_iff] at hrb
    obtain ⟨ds, _, rfl⟩ := hrb
    obtain ⟨e', he', hty⟩ := h1 gRbs hg
    exact ⟨e', he', fun _ => .regular hty⟩
  · -- fits/nil
    cases hconcl
    rw [hinst]; red_ho_goal
    intro gRbs fRbs _ hf
    rw [toRawCtx?_nil, Option.some.injEq] at hf
    subst hf
    exact ⟨[], [], rfl, rfl, fun _ => .nil⟩
  · -- fits/cons
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hnil⟩ := inv_prem_atom hr1
    have := inv_prem_nil hnil; subst this; subst heq2
    have h1 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    rw [hinst]; red_ho at h1 h2 ⊢
    intro gRbs fRbs hg hf
    obtain ⟨rb, rest, hrb, hrest, rfl⟩ := (toRawCtx?_cons_iff _ _ _).mp hf
    obtain ⟨e', he', hfit1⟩ := h1 gRbs rb hg hrb
    obtain ⟨es, es', hes, hmap, hfits⟩ := h2 gRbs rest hg hrest
    exact ⟨hoSWKey τ 0 (.vLocal 1) :: es, e' :: es',
      by simp [toList?, hes],
      (mapM_opt_cons_iff _ _ _ _).mpr ⟨e', es', he', hmap, rfl⟩,
      fun names => .cons (hfit1 names) (hfits names)⟩
  · -- stmt/ok
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hnil⟩ := inv_prem_atom hr1
    have := inv_prem_nil hnil; subst this; subst heq2
    have h1 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    rw [hinst]; red_ho at h1 h2 ⊢
    obtain ⟨sr, hsm, hsnm, hspr⟩ := (hS _).mp h2
    intro gRbs hg
    obtain ⟨e', he', hty⟩ := h1 gRbs hg
    refine ⟨e', he', encTermNat sr.name, sr.toInfo, hsnm ▸ hty, hInv.sortSig_of_mem hsm, ?_⟩
    exact (toSortInfo_provable_true_iff _ _ _ _).mpr hspr
  · -- cv/refl
    cases hconcl
    obtain ⟨_, heq, hnil⟩ := inv_prem_atom hprems
    have := inv_prem_nil hnil; subst this
    have h1 : mm0Motive env store _ := hp (.req _) (heq ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h1 ⊢
    refine ⟨_, _, _, rfl, fun gRbs hg => ?_⟩
    obtain ⟨e', he', hty⟩ := h1 gRbs hg
    exact ⟨e', e', he', he', .refl hty⟩
  · -- cv/sym
    cases hconcl
    obtain ⟨_, heq, hnil⟩ := inv_prem_atom hprems
    have := inv_prem_nil hnil; subst this
    have h1 : mm0Motive env store _ := hp (.req _) (heq ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h1 ⊢
    obtain ⟨l, r, s, hres, hfn⟩ := h1
    simp only [TCalcSpec.Term.app.injEq, List.cons.injEq, and_true, true_and] at hres
    rcases hres with ⟨rfl, rfl, rfl⟩
    refine ⟨_, _, _, rfl, fun gRbs hg => ?_⟩
    obtain ⟨l', r', hl', hr', hcv⟩ := hfn gRbs hg
    exact ⟨r', l', hr', hl', .symm hcv⟩
  · -- cv/trans
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hnil⟩ := inv_prem_atom hr1
    have := inv_prem_nil hnil; subst this; subst heq2
    have h1 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    rw [hinst]; red_ho at h1 h2 ⊢
    obtain ⟨l1, m1, s1, hr1e, hf1⟩ := h1
    obtain ⟨m2, r2, s2, hr2e, hf2⟩ := h2
    simp only [TCalcSpec.Term.app.injEq, List.cons.injEq, and_true, true_and] at hr1e hr2e
    rcases hr1e with ⟨rfl, rfl, rfl⟩
    rcases hr2e with ⟨hm, rfl, hs⟩
    refine ⟨_, _, _, rfl, fun gRbs hg => ?_⟩
    obtain ⟨l', m1', hl', hm1', hc1⟩ := hf1 gRbs hg
    obtain ⟨m2', r', hm2', hr', hc2⟩ := hf2 gRbs hg
    rw [← hm, hm1'] at hm2'; cases hm2'
    exact ⟨l', r', hl', hr', .trans hc1 (hs ▸ hc2)⟩
  · -- cv/cong
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hr2⟩ := inv_prem_atom hr1
    obtain ⟨_, heq3, hnil⟩ := inv_prem_atom hr2
    have := inv_prem_nil hnil; subst this; subst heq2; subst heq3
    have h1 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have h3 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [hinst]; red_ho at h1 h2 h3 ⊢
    obtain ⟨r1, hr1m, hr1nm, hr1bs⟩ := (hS _).mp h1
    obtain ⟨r2, hr2m, hr2nm, hr2rt⟩ := (hS _).mp h2
    have hreq := hInv.termRow_unique hr1m hr2m (hr1nm.trans hr2nm.symm); subst hreq
    simp only [TCalcSpec.Term.app.injEq, List.cons.injEq, and_true, true_and] at hr2rt
    obtain ⟨ls, rs, hlp, hfn⟩ := h3
    simp only [TCalcSpec.Term.app.injEq, List.cons.injEq, and_true, true_and] at hlp
    rcases hlp with ⟨rfl, rfl⟩
    refine ⟨_, _, _, rfl, fun gRbs hg => ?_⟩
    have hbs : toRawCtx? (hoSWKey τ 0 (.vLocal 1)) = some r1.binders := by
      rw [← hr1bs]; exact toRawCtx?_ofRawCtx _
    obtain ⟨lsL, rsL, ls', rs', hls, hrs, hml, hmr, hca⟩ := hfn gRbs r1.binders hg hbs
    have hspl := (toPretermSpine?_eq_mapM (rawCtxNames gRbs) _ ls').mpr ⟨lsL, hls, hml⟩
    have hspr := (toPretermSpine?_eq_mapM (rawCtxNames gRbs) _ rs').mpr ⟨rsL, hrs, hmr⟩
    refine ⟨Preterm.applyArgs (.term (encTermNat (hoSWKey τ 0 (.vLocal 0)))) ls',
      Preterm.applyArgs (.term (encTermNat (hoSWKey τ 0 (.vLocal 0)))) rs',
      by simp [toPreterm?, hspl], by simp [toPreterm?, hspr], ?_⟩
    rw [← hr1nm, hr2rt.1]
    exact .congruence (hInv.termSig_of_mem hr1m) (hca (rawCtxNames r1.binders))
  · -- cva/nil
    cases hconcl
    rw [hinst]; red_ho_goal
    refine ⟨_, _, rfl, fun gRbs fRbs _ hf => ?_⟩
    rw [toRawCtx?_nil, Option.some.injEq] at hf
    subst hf
    exact ⟨[], [], [], [], rfl, rfl, rfl, rfl, fun _ => .nil⟩
  · -- cva/cons
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hr2⟩ := inv_prem_atom hr1
    obtain ⟨_, heq3, hr3⟩ := inv_prem_atom hr2
    obtain ⟨_, heq4, hnil⟩ := inv_prem_atom hr3
    have := inv_prem_nil hnil; subst this; subst heq2; subst heq3; subst heq4
    have h1 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have h3 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have h4 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    rw [hinst]; red_ho at h1 h2 h3 h4 ⊢
    obtain ⟨l, r, s, hres, hcvFn⟩ := h1
    simp only [TCalcSpec.Term.app.injEq, List.cons.injEq, and_true, true_and] at hres
    rcases hres with ⟨rfl, rfl, rfl⟩
    obtain ⟨ls, rs, hlp, hcaFn⟩ := h4
    simp only [TCalcSpec.Term.app.injEq, List.cons.injEq, and_true, true_and] at hlp
    rcases hlp with ⟨rfl, rfl⟩
    refine ⟨_, _, rfl, fun gRbs fRbs hg hf => ?_⟩
    obtain ⟨rb, rest, hrb, hrest, rfl⟩ := (toRawCtx?_cons_iff _ _ _).mp hf
    obtain ⟨l', r', hl', hr', hcv⟩ := hcvFn gRbs hg
    obtain ⟨l2', hl2', hfl⟩ := h2 gRbs rb hg hrb
    obtain ⟨r2', hr2', hfr⟩ := h3 gRbs rb hg hrb
    rw [hl'] at hl2'; cases hl2'
    rw [hr'] at hr2'; cases hr2'
    obtain ⟨lsL, rsL, ls', rs', hls, hrs, hml, hmr, hca⟩ := hcaFn gRbs rest hg hrest
    refine ⟨_ :: lsL, _ :: rsL, l' :: ls', r' :: rs',
      (toList?_cons_iff _ _ _).mpr ⟨lsL, hls, rfl⟩,
      (toList?_cons_iff _ _ _).mpr ⟨rsL, hrs, rfl⟩,
      (mapM_opt_cons_iff _ _ _ _).mpr ⟨l', ls', hl', hml, rfl⟩,
      (mapM_opt_cons_iff _ _ _ _).mpr ⟨r', rs', hr', hmr, rfl⟩,
      fun names => ?_⟩
    have hsortEq : encTermNat _ = (toBinder names rb).sort :=
      (hcv.typed.1.deterministic (hfl names).hasType).2
    exact .cons (hfl names) (hfr names) (hsortEq ▸ hcv) (hca names)
  · -- cv/unfold
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hr2⟩ := inv_prem_atom hr1
    obtain ⟨_, heq3, hr3⟩ := inv_prem_atom hr2
    obtain ⟨_, heq4, hr4⟩ := inv_prem_atom hr3
    obtain ⟨_, heq5, hr5⟩ := inv_prem_atom hr4
    obtain ⟨_, heq6, hr6⟩ := inv_prem_atom hr5
    obtain ⟨_, heq7, hr7⟩ := inv_prem_atom hr6
    obtain ⟨_, heq8, hr8⟩ := inv_prem_atom hr7
    obtain ⟨_, heq9, hnil⟩ := inv_prem_atom hr8
    have := inv_prem_nil hnil; subst this
    subst heq2; subst heq3; subst heq4; subst heq5; subst heq6; subst heq7; subst heq8; subst heq9
    have h1 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have h3 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have h4 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have h5 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    have h6 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    have h7 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
    have h8 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
    have h9 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
    rw [hinst]; red_ho at h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢
    obtain ⟨r1, hr1m, hr1nm, hr1bs⟩ := (hS _).mp h1
    obtain ⟨r2, hr2m, hr2nm, hr2rt⟩ := (hS _).mp h2
    obtain ⟨r3, hr3m, hr3nm, dms, bodyE, hr3b, hr3db⟩ := (hS _).mp h3
    have heq12 := hInv.termRow_unique hr1m hr2m (hr1nm.trans hr2nm.symm); subst heq12
    have heq13 := hInv.termRow_unique hr1m hr3m (hr1nm.trans hr3nm.symm); subst heq13
    simp only [TCalcSpec.Term.app.injEq, List.cons.injEq, and_true, true_and] at hr2rt hr3db
    rcases hr3db with ⟨hdmsEq, hbodyEq⟩
    have hWfR := hInv.termsWf r1 hr1m
    obtain ⟨hAllNd, _, body', hBodyTr⟩ := hWfR.2.2.2 dms bodyE hr3b
    have hBs : toRawCtx? (hoSWKey τ 0 (.vLocal 1)) = some r1.binders := by
      rw [← hr1bs]; exact toRawCtx?_ofRawCtx _
    have hDms : toRawCtx? (hoSWKey τ 0 (.vLocal 4)) = some dms := by
      rw [hdmsEq]; exact toRawCtx?_ofRawCtx _
    refine ⟨_, _, _, rfl, fun gRbs hg => ?_⟩
    obtain ⟨es, es', hes, hmap, hfits⟩ := h4 gRbs r1.binders hg hBs
    obtain ⟨imgsL, himgs, hfdRaw⟩ := h5 gRbs es dms hg hes hDms
    obtain ⟨es2, hes2, hlenF, hsub1⟩ := h6 r1.binders hBs
    rw [hes] at hes2; cases hes2
    obtain ⟨imgsL2, outSub, himgs2, houtSub, hzipD⟩ := h7 dms (r1.binders.zip es) hDms hsub1
    rw [himgs] at himgs2; cases himgs2
    have hSubExpr := h8 outSub houtSub
    obtain ⟨rhs', hrhs', hRhsTy⟩ := h9 gRbs hg
    have hSeenSup : ∀ e' ∈ es', ∃ sup, Preterm.Supports (toContext gRbs) e' sup := by
      have hf := hfits (rawCtxNames r1.binders)
      intro e' he'
      obtain ⟨_, _, hfb⟩ := forall₂_mem_left hf he'
      exact hfb.support_exists
    obtain ⟨imgs', himgsMap, hFd⟩ :=
      freshDummies_of_raw (fun _ hm => mapM_opt_mem_left hmap hm) hSeenSup hfdRaw
    obtain ⟨rhs2', hrhs2', hSubst⟩ :=
      substitutes_of_substExprRaw
        (fun _ _ _ h1 h2 => subLookupRaw_unfold_agree hAllNd hlenF hmap himgsMap hzipD h1 h2)
        (hbodyEq ▸ hSubExpr) hBodyTr
    rw [hrhs'] at hrhs2'; cases hrhs2'
    have hsp := (toPretermSpine?_eq_mapM (rawCtxNames gRbs) _ es').mpr ⟨es, hes, hmap⟩
    have hDefBody : r1.toDefBody? = some ⟨dummySortsOf dms, body'⟩ := by
      simp [TermRow.toDefBody?, hr3b, toPreterm_of_some (rawCtxNames_append r1.binders dms ▸ hBodyTr)]
    refine ⟨Preterm.applyArgs (.term (encTermNat (hoSWKey τ 0 (.vLocal 0)))) es', rhs',
      by simp [toPreterm?, hsp], hrhs', ?_⟩
    rw [← hr1nm, hr2rt.1]
    exact .unfold (hInv.termSig_of_mem hr1m)
      (.intro (hInv.termSig_of_mem hr1m) (hInv.defSig_of_mem hr1m hDefBody)
        (hfits (rawCtxNames r1.binders)) hFd hSubst)
      (by dsimp only [TermRow.toTermDecl]; rw [← hr2rt.1]; exact hRhsTy)
  · -- pf/hyp
    cases hconcl
    obtain ⟨_, heq, hnil⟩ := inv_prem_atom hprems
    have := inv_prem_nil hnil; subst this
    have h1 : mm0Motive env store _ := hp (.req _) (heq ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h1 ⊢
    intro gRbs hList hPre _ hh hpm
    have hmem : (hoSWKey τ 0 (.vLocal 1), hoSWKey τ 0 (.vLocal 2)) ∈ hList := h1 hList hh
    have hmemSnd : hoSWKey τ 0 (.vLocal 2) ∈ hList.map Prod.snd :=
      List.mem_map.mpr ⟨_, hmem, rfl⟩
    obtain ⟨idx, hlt, hget⟩ := List.getElem_of_mem hmemSnd
    obtain ⟨p', hp'Get, hp'Tr⟩ := mapM_opt_getElem? hpm (by rw [List.getElem?_eq_getElem hlt, hget])
    exact ⟨p', hp'Tr, .hypothesis (List.mem_of_getElem? hp'Get)⟩
  · -- pf/let (HOAS `fresh $h` binder!)
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    have h1 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have hpTail : ∀ q ∈ _, PremHolds (mm0Motive env store) q :=
      fun q hq => hp q (heq1 ▸ List.mem_cons_of_mem _ hq)
    obtain ⟨⟨k, _, h2⟩, _, hnil, _⟩ := inv_prem_fresh_atom hr1 hpTail
    have := inv_prem_nil hnil
    rw [hinst]; red_ho at h1 h2 ⊢
    have hGeq : hoSWKey (updLoc τ 4 (freshAtom k)) 0 (.vLocal 0) = hoSWKey τ 0 (.vLocal 0) :=
      hoSW_updLoc_ne (by decide)
    have hHeq : hoSWKey (updLoc τ 4 (freshAtom k)) 0 (.vLocal 1) = hoSWKey τ 0 (.vLocal 1) :=
      hoSW_updLoc_ne (by decide)
    have hP1eq : hoSWKey (updLoc τ 4 (freshAtom k)) 0 (.vLocal 3) = hoSWKey τ 0 (.vLocal 3) :=
      hoSW_updLoc_ne (by decide)
    have hP2eq : hoSWKey (updLoc τ 4 (freshAtom k)) 0 (.vLocal 6) = hoSWKey τ 0 (.vLocal 6) :=
      hoSW_updLoc_ne (by decide)
    rw [hGeq, hHeq, hP1eq, hP2eq] at h2
    intro gRbs hList hPre hg hh hpm
    obtain ⟨p1', hp1', hder1⟩ := h1 gRbs hList hPre hg hh hpm
    have hh' : toHCtx? (.app "hbind" [hoSWKey (updLoc τ 4 (freshAtom k)) 0 (.vLocal 4),
        hoSWKey τ 0 (.vLocal 3), hoSWKey τ 0 (.vLocal 1)]) =
        some ((hoSWKey (updLoc τ 4 (freshAtom k)) 0 (.vLocal 4), hoSWKey τ 0 (.vLocal 3)) :: hList) := by
      simp [toHCtx?, hh]
    have hpm' : (((hoSWKey (updLoc τ 4 (freshAtom k)) 0 (.vLocal 4),
        hoSWKey τ 0 (.vLocal 3)) :: hList).map Prod.snd).mapM (toPreterm? (rawCtxNames gRbs)) =
        some (p1' :: hPre) :=
      (mapM_opt_cons_iff _ _ _ _).mpr ⟨p1', hPre, hp1', hpm, rfl⟩
    obtain ⟨p2', hp2', hder2⟩ := h2 gRbs _ (p1' :: hPre) hg hh' hpm'
    refine ⟨p2', hp2', hder2.replaceHypotheses ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact hder1
    · exact .hypothesis hq'
  · -- pf/conv
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hr2⟩ := inv_prem_atom hr1
    obtain ⟨_, heq3, hnil⟩ := inv_prem_atom hr2
    have := inv_prem_nil hnil; subst this; subst heq2; subst heq3
    have h1 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h3 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [hinst]; red_ho at h1 h3 ⊢
    obtain ⟨l, r, s, hres, hcvFn⟩ := h1
    simp only [TCalcSpec.Term.app.injEq, List.cons.injEq, and_true, true_and] at hres
    rcases hres with ⟨rfl, rfl, rfl⟩
    intro gRbs hList hPre hg hh hpm
    obtain ⟨tgt', src', htgt', hsrc', hcv⟩ := hcvFn gRbs hg
    obtain ⟨src2', hsrc2', hder⟩ := h3 gRbs hList hPre hg hh hpm
    rw [hsrc'] at hsrc2'; cases hsrc2'
    exact ⟨tgt', htgt', .conversion (.symm hcv) hder⟩
  · -- pf/thm
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hr2⟩ := inv_prem_atom hr1
    obtain ⟨_, heq3, hr3⟩ := inv_prem_atom hr2
    obtain ⟨_, heq4, hr4⟩ := inv_prem_atom hr3
    obtain ⟨_, heq5, hr5⟩ := inv_prem_atom hr4
    obtain ⟨_, heq6, hr6⟩ := inv_prem_atom hr5
    obtain ⟨_, heq7, hnil⟩ := inv_prem_atom hr6
    have := inv_prem_nil hnil; subst this
    subst heq2; subst heq3; subst heq4; subst heq5; subst heq6; subst heq7
    have h1 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have h3 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have h4 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have h5 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    have h6 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    have h7 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
    rw [hinst]; red_ho at h1 h2 h3 h4 h5 h6 h7 ⊢
    obtain ⟨tr, htrm, htrnm, htd⟩ := (hS _).mp h1
    simp only [TCalcSpec.Term.app.injEq, List.cons.injEq, and_true, true_and] at htd
    rcases htd with ⟨hbsEq, hhypsEq, hconclEq⟩
    have hWfT := hInv.thmsWf tr htrm
    obtain ⟨hyps', hHypsTr⟩ := hWfT.2.2.1
    obtain ⟨concl', hConclTr⟩ := hWfT.2.2.2.1
    have hBs : toRawCtx? (hoSWKey τ 0 (.vLocal 1)) = some tr.binders := by
      rw [hbsEq]; exact toRawCtx?_ofRawCtx _
    intro gRbs hList hPre hg hh hpm
    obtain ⟨argsL, args', hargs, hargsMap, hfits⟩ := h2 gRbs tr.binders hg hBs
    obtain ⟨argsL2, hargs2, hlen, hpairs⟩ := h3 tr.binders hBs
    rw [hargs] at hargs2; cases hargs2
    have hInd := h4 gRbs _ _ hg hpairs hpairs
    have hAdm : Substitution.Admissible env.toTheory.termSignature (toContext tr.binders)
        (toContext gRbs) args' :=
      admissible_of_checkIndep hWfT.1 hlen hargsMap (hfits (rawCtxNames tr.binders)) hInd
    obtain ⟨hypsL, ihypsL, hhypsL, hihypsL, hSubHyps⟩ := h5 _ hpairs
    have hHypsLEq : hypsL = tr.hyps := by
      rw [hhypsEq, toList?_ofList] at hhypsL; exact Option.some.inj hhypsL.symm
    subst hHypsLEq
    obtain ⟨ihyps', hihypsMap, hHypsSub⟩ := substitutes_of_substListRaw
      (fun _ _ _ h1 h2 => subLookupRaw_zip_agree hWfT.1 hargsMap h1 h2) hSubHyps hHypsTr
    have hPfs := h6 gRbs hList hPre ihypsL ihyps' hg hh hpm hihypsL hihypsMap
    have hSubConcl := h7 _ hpairs
    obtain ⟨iconcl', hiconclTr, hConclSub⟩ :=
      substitutes_of_substExprRaw
        (fun _ _ _ h1 h2 => subLookupRaw_zip_agree hWfT.1 hargsMap h1 h2)
        (hconclEq ▸ hSubConcl) hConclTr
    have hDeclEq : tr.toTheoremDecl = ⟨toContext tr.binders, hyps', concl'⟩ := by
      simp [ThmRow.toTheoremDecl, map_toPreterm_of_mapM hHypsTr, toPreterm_of_some hConclTr]
    have hInst : TheoremDecl.Instantiates env.toTheory.termSignature (toContext gRbs)
        tr.toTheoremDecl args' ⟨ihyps', iconcl'⟩ := by
      rw [hDeclEq]; exact ⟨hAdm, hHypsSub, hConclSub⟩
    exact ⟨iconcl', hiconclTr, .theoremApp (hInv.thmSig_of_mem htrm) hInst hPfs⟩
  · -- pfs/nil
    cases hconcl
    rw [hinst]; red_ho_goal
    intro _ _ _ psL ps' _ _ _ hps hpm
    simp only [toList?, Option.some.injEq] at hps; subst hps
    simp at hpm; subst hpm
    exact .nil
  · -- pfs/cons
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hnil⟩ := inv_prem_atom hr1
    have := inv_prem_nil hnil; subst this; subst heq2
    have h1 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    rw [hinst]; red_ho at h1 h2 ⊢
    intro gRbs hList hPre psL ps' hg hh hpm hps hpsm
    obtain ⟨rest, hrest, rfl⟩ := (toList?_cons_iff _ _ _).mp hps
    obtain ⟨p', rest', hp', hrest', rfl⟩ := (mapM_opt_cons_iff _ _ _ _).mp hpsm
    obtain ⟨p2', hp2', hd1⟩ := h1 gRbs hList hPre hg hh hpm
    rw [hp'] at hp2'; cases hp2'
    exact .cons hd1 (h2 gRbs hList hPre rest rest' hg hh hpm hrest hrest')

private theorem part3_rules_preserve {env : MM0Env} {store : TTerm → Prop}
    (hInv : EnvInv env) (hS : StoreOk env store)
    {r : PaperRule} (hr : r ∈ mm0RulesPart3) {inst : ScopedInst String TTerm}
    (hi : InferInst store id r inst)
    (hp : ∀ p ∈ inst.prems, PremHolds (mm0Motive env store) p) :
    mm0Motive env store inst.concl := by
  rcases hi with ⟨c, τ, bound, _, hconcl, hwf, hprems, hinst⟩
  simp only [mm0RulesPart3, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- wfc/nil
    cases hconcl; rw [hinst]; red_ho_goal
    intro _ _ _ _; exact ⟨[], rfl, trivial⟩
  · -- wfc/bound
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hr2⟩ := inv_prem_atom hr1
    obtain ⟨_, heq3, hnil⟩ := inv_prem_atom hr2
    have := inv_prem_nil hnil; subst this; subst heq2; subst heq3
    have h1 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have h3 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [hinst]; red_ho at h1 h2 h3 ⊢
    obtain ⟨sL, hsL, hnot⟩ := h1
    obtain ⟨sr, hsm, hsnm, hsst⟩ := (hS _).mp h2
    intro seenL bndsL hseen hbnds
    have hEqS : sL = seenL := Option.some.inj (hsL.symm.trans hseen); subst hEqS
    obtain ⟨rest, hrest, hwf⟩ := h3 (_ :: sL) (_ :: bndsL)
      ((toList?_cons_iff _ _ _).mpr ⟨sL, hsL, rfl⟩)
      ((toList?_cons_iff _ _ _).mpr ⟨bndsL, hbnds, rfl⟩)
    refine ⟨.bound _ _ :: rest, (toRawCtx?_cons_iff _ _ _).mpr ⟨_, rest, rfl, hrest, rfl⟩,
      hnot, ⟨sr.toInfo, hsnm ▸ hInv.sortSig_of_mem hsm,
        (toSortInfo_strict_false_iff _ _ _ _).mpr hsst⟩, hwf⟩
  · -- wfc/reg
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hr2⟩ := inv_prem_atom hr1
    obtain ⟨_, heq3, hr3⟩ := inv_prem_atom hr2
    obtain ⟨_, heq4, hnil⟩ := inv_prem_atom hr3
    have := inv_prem_nil hnil; subst this; subst heq2; subst heq3; subst heq4
    have h1 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have h3 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have h4 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    rw [hinst]; red_ho at h1 h2 h3 h4 ⊢
    obtain ⟨sL, hsL, hnot⟩ := h1
    obtain ⟨⟨sr, hsm, hsnm⟩, _⟩ := (hS _).mp h2
    obtain ⟨dsL, hdsL, hsub⟩ := h3
    intro seenL bndsL hseen hbnds
    have hEqS : sL = seenL := Option.some.inj (hsL.symm.trans hseen); subst hEqS
    obtain ⟨rest, hrest, hwf⟩ := h4 (_ :: sL) bndsL
      ((toList?_cons_iff _ _ _).mpr ⟨sL, hsL, rfl⟩) hbnds
    refine ⟨.reg _ _ dsL :: rest,
      (toRawCtx?_cons_iff _ _ _).mpr ⟨_, rest, by simp [RawBinder.ofTerm?, hdsL], hrest, rfl⟩,
      hnot, ⟨sr.toInfo, hsnm ▸ hInv.sortSig_of_mem hsm⟩, hsub bndsL hbnds, hwf⟩
  · -- wfd/nil
    cases hconcl; rw [hinst]; red_ho_goal
    intro _ _; exact ⟨[], rfl, trivial⟩
  · -- wfd/cons
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hr2⟩ := inv_prem_atom hr1
    obtain ⟨_, heq3, hr3⟩ := inv_prem_atom hr2
    obtain ⟨_, heq4, hnil⟩ := inv_prem_atom hr3
    have := inv_prem_nil hnil; subst this; subst heq2; subst heq3; subst heq4
    have h1 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have h3 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have h4 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    rw [hinst]; red_ho at h1 h2 h3 h4 ⊢
    obtain ⟨sL, hsL, hnot⟩ := h1
    obtain ⟨sr1, hsm1, hsnm1, hsst⟩ := (hS _).mp h2
    obtain ⟨sr2, hsm2, hsnm2, hsfr⟩ := (hS _).mp h3
    have hreq := hInv.sortRow_unique hsm1 hsm2 (hsnm1.trans hsnm2.symm); subst hreq
    intro seenL hseen
    have hEqS : sL = seenL := Option.some.inj (hsL.symm.trans hseen); subst hEqS
    obtain ⟨rest, hrest, hwf⟩ := h4 (_ :: sL) ((toList?_cons_iff _ _ _).mpr ⟨sL, hsL, rfl⟩)
    refine ⟨.bound _ _ :: rest, (toRawCtx?_cons_iff _ _ _).mpr ⟨_, rest, rfl, hrest, rfl⟩,
      hnot, ⟨sr1.toInfo, hsnm1 ▸ hInv.sortSig_of_mem hsm1,
        (toSortInfo_strict_false_iff _ _ _ _).mpr hsst,
        (toSortInfo_free_false_iff _ _ _ _).mpr hsfr⟩, hwf⟩
  · -- wfh/nil
    cases hconcl; rw [hinst]; red_ho_goal
    exact ⟨[], rfl, fun _ _ => ⟨[], rfl, fun _ h => by cases h⟩⟩
  · -- wfh/cons
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hnil⟩ := inv_prem_atom hr1
    have := inv_prem_nil hnil; subst this; subst heq2
    have h1 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    rw [hinst]; red_ho at h1 h2 ⊢
    obtain ⟨esL, hesL, hfn⟩ := h2
    refine ⟨_ :: esL, (toList?_cons_iff _ _ _).mpr ⟨esL, hesL, rfl⟩, fun gRbs hg => ?_⟩
    obtain ⟨e', he', hst⟩ := h1 gRbs hg
    obtain ⟨es', hes', hsts⟩ := hfn gRbs hg
    refine ⟨e' :: es', (mapM_opt_cons_iff _ _ _ _).mpr ⟨e', es', he', hes', rfl⟩, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hst
    · exact hsts x hx'
  · -- wfhb/nil
    cases hconcl; rw [hinst]; red_ho_goal
    intro _ _
    refine ⟨[], [], rfl, rfl, rfl, List.nodup_nil, ?_, ?_⟩
    · intro _ h; cases h
    · intro _ _; refine ⟨[], rfl, ?_⟩; intro _ h; cases h
  · -- wfhb/cons
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hr2⟩ := inv_prem_atom hr1
    obtain ⟨_, heq3, hnil⟩ := inv_prem_atom hr2
    have := inv_prem_nil hnil; subst this; subst heq2; subst heq3
    have h1 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have h3 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [hinst]; red_ho at h1 h2 h3 ⊢
    obtain ⟨sL, hsL, hnot⟩ := h1
    intro seenL hseen
    have hEqS : sL = seenL := Option.some.inj (hsL.symm.trans hseen); subst hEqS
    obtain ⟨hList, esL, hh, hes, hsnd, hnd, hdisj, hfn⟩ :=
      h3 (_ :: sL) ((toList?_cons_iff _ _ _).mpr ⟨sL, hsL, rfl⟩)
    refine ⟨(hoSWKey τ 0 (.vLocal 0), hoSWKey τ 0 (.vLocal 3)) :: hList,
      hoSWKey τ 0 (.vLocal 3) :: esL, by simp [toHCtx?, hh], by simp [toList?, hes],
      by simp [hsnd], List.nodup_cons.mpr ⟨fun hm => hdisj _ hm List.mem_cons_self, hnd⟩,
      fun k hk => ?_, fun gRbs hg => ?_⟩
    · rcases List.mem_cons.mp hk with rfl | hk'
      · exact hnot
      · exact fun h => hdisj k hk' (List.mem_cons_of_mem _ h)
    · obtain ⟨e', he', hst⟩ := h2 gRbs hg
      obtain ⟨es', hes', hsts⟩ := hfn gRbs hg
      refine ⟨e' :: es', (mapM_opt_cons_iff _ _ _ _).mpr ⟨e', es', he', hes', rfl⟩, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hst
      · exact hsts x hx'
  · -- av/bound
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨hned, hnil⟩ := inv_prem_neq hr1
    have hne := hoDiffers_neq_loc_loc hwf (by decide) (by decide) (by decide) (by decide) hned
    have := inv_prem_nil hnil; subst this
    have h1 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h1 hne ⊢
    intro gRbs hg
    obtain ⟨rb, hrb, hlk⟩ := h1 gRbs hg
    simp only [RawBinder.ofTerm?, Option.some.injEq] at hrb; subst hrb
    exact absentVarRel_bound hlk hne
  · -- av/reg
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hnil⟩ := inv_prem_atom hr1
    have := inv_prem_nil hnil; subst this; subst heq2
    have h1 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    rw [hinst]; red_ho at h1 h2 ⊢
    obtain ⟨dsL, hdsL, hnot⟩ := h2
    intro gRbs hg
    obtain ⟨rb, hrb, hlk⟩ := h1 gRbs hg
    simp only [RawBinder.ofTerm?, hdsL, Option.map_some, Option.some.injEq] at hrb; subst hrb
    exact absentVarRel_reg hlk hnot
  · -- av/app
    cases hconcl
    obtain ⟨_, heq, hnil⟩ := inv_prem_atom hprems
    have := inv_prem_nil hnil; subst this
    have h1 : mm0Motive env store _ := hp (.req _) (heq ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h1 ⊢
    intro gRbs hg ix e' hix he'
    have he0 := he'
    simp only [toPreterm?, Option.map_eq_some_iff] at he'
    obtain ⟨ps, hsp, rfl⟩ := he'
    obtain ⟨es, hes, hmap⟩ := (toPretermSpine?_eq_mapM _ _ _).mp hsp
    exact absentVarRel_app hes (h1 gRbs es hg hes) ix _ hix he0
  · -- avl/nil
    cases hconcl; rw [hinst]; red_ho_goal
    intro _ esL _ hes e he
    simp only [toList?, Option.some.injEq] at hes; subst hes; cases he
  · -- avl/cons
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hnil⟩ := inv_prem_atom hr1
    have := inv_prem_nil hnil; subst this; subst heq2
    have h1 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    rw [hinst]; red_ho at h1 h2 ⊢
    intro gRbs esL hg hes e he
    obtain ⟨rest, hrest, rfl⟩ := (toList?_cons_iff _ _ _).mp hes
    rcases List.mem_cons.mp he with rfl | he'
    · exact h1 gRbs hg
    · exact h2 gRbs rest hg hrest e he'
  · -- ci/nil
    cases hconcl; rw [hinst]; red_ho_goal
    intro _ psL _ _ hps _ b e hm
    rw [toBPairList?_nil, Option.some.injEq] at hps; subst hps; cases hm
  · -- ci/reg
    cases hconcl
    obtain ⟨_, heq, hnil⟩ := inv_prem_atom hprems
    have := inv_prem_nil hnil; subst this
    have h1 : mm0Motive env store _ := hp (.req _) (heq ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h1 ⊢
    intro gRbs psL allL hg hps hall b e hm
    obtain ⟨p0, rest, hp0, hrest, rfl⟩ := (toBPairList?_cons_iff _ _ _).mp hps
    rcases List.mem_cons.mp hm with h | hm'
    · subst h
      simp only [toBPair?, RawBinder.ofTerm?, Option.map_eq_some_iff] at hp0
      obtain ⟨_, ⟨_, _, rfl⟩, heq⟩ := hp0; cases heq; trivial
    · exact h1 gRbs rest allL hg hrest hall b e hm'
  · -- ci/bound
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hnil⟩ := inv_prem_atom hr1
    have := inv_prem_nil hnil; subst this; subst heq2
    have h1 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    rw [hinst]; red_ho at h1 h2 ⊢
    intro gRbs psL allL hg hps hall b e hm
    obtain ⟨p0, rest, hp0, hrest, rfl⟩ := (toBPairList?_cons_iff _ _ _).mp hps
    rcases List.mem_cons.mp hm with h | hm'
    · subst h
      simp only [toBPair?, RawBinder.ofTerm?, Option.map_some, Option.some.injEq] at hp0
      cases hp0
      exact ⟨_, rfl, h1 gRbs allL hg hall⟩
    · exact h2 gRbs rest allL hg hrest hall b e hm'
  · -- cir/nil
    cases hconcl; rw [hinst]; red_ho_goal
    intro _ allL _ hall _ _ hm
    rw [toBPairList?_nil, Option.some.injEq] at hall; subst hall; cases hm
  · -- cir/self
    cases hconcl
    obtain ⟨_, heq, hnil⟩ := inv_prem_atom hprems
    have := inv_prem_nil hnil; subst this
    have h1 : mm0Motive env store _ := hp (.req _) (heq ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h1 ⊢
    intro gRbs allL hg hall b e hm
    obtain ⟨p0, rest, hp0, hrest, rfl⟩ := (toBPairList?_cons_iff _ _ _).mp hall
    rcases List.mem_cons.mp hm with h | hm'
    · subst h
      simp only [toBPair?, RawBinder.ofTerm?, Option.map_some, Option.some.injEq] at hp0
      cases hp0; exact fun hne => absurd rfl hne
    · exact h1 gRbs rest hg hrest b e hm'
  · -- cir/bnd-diff
    cases hconcl
    obtain ⟨hned, hr1⟩ := inv_prem_neq hprems
    have hne := hoDiffers_neq_loc_loc hwf (by decide) (by decide) (by decide) (by decide) hned
    obtain ⟨_, heq2, hr2⟩ := inv_prem_atom hr1
    obtain ⟨_, heq3, hnil⟩ := inv_prem_atom hr2
    have := inv_prem_nil hnil; subst this; subst heq3
    have h2 : mm0Motive env store _ := hp (.req _) (heq2 ▸ List.mem_cons_self)
    have h3 : mm0Motive env store _ := hp (.req _) (heq2 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    rw [hinst]; red_ho at h2 h3 ⊢
    intro gRbs allL hg hall b e hm
    obtain ⟨p0, rest, hp0, hrest, rfl⟩ := (toBPairList?_cons_iff _ _ _).mp hall
    rcases List.mem_cons.mp hm with h | hm'
    · subst h
      simp only [toBPair?, RawBinder.ofTerm?, Option.map_some, Option.some.injEq] at hp0
      cases hp0; exact fun _ => h2 gRbs hg
    · exact h3 gRbs rest hg hrest b e hm'
  · -- cir/reg-dep
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hnil⟩ := inv_prem_atom hr1
    have := inv_prem_nil hnil; subst this; subst heq2
    have h1 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    rw [hinst]; red_ho at h1 h2 ⊢
    intro gRbs allL hg hall b e hm
    obtain ⟨p0, rest, hp0, hrest, rfl⟩ := (toBPairList?_cons_iff _ _ _).mp hall
    rcases List.mem_cons.mp hm with h | hm'
    · subst h
      simp only [toBPair?, RawBinder.ofTerm?, Option.map_eq_some_iff] at hp0
      obtain ⟨_, ⟨dsL, hdsL, rfl⟩, heq⟩ := hp0; cases heq
      exact fun hnot => absurd (h1 dsL hdsL) hnot
    · exact h2 gRbs rest hg hrest b e hm'
  · -- cir/reg-indep
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hr2⟩ := inv_prem_atom hr1
    obtain ⟨_, heq3, hnil⟩ := inv_prem_atom hr2
    have := inv_prem_nil hnil; subst this; subst heq2; subst heq3
    have h2 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have h3 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [hinst]; red_ho at h2 h3 ⊢
    intro gRbs allL hg hall b e hm
    obtain ⟨p0, rest, hp0, hrest, rfl⟩ := (toBPairList?_cons_iff _ _ _).mp hall
    rcases List.mem_cons.mp hm with h | hm'
    · subst h
      simp only [toBPair?, RawBinder.ofTerm?, Option.map_eq_some_iff] at hp0
      obtain ⟨_, ⟨_, _, rfl⟩, heq⟩ := hp0; cases heq
      exact fun _ => h2 gRbs hg
    · exact h3 gRbs rest hg hrest b e hm'
  · -- fd/nil
    cases hconcl; rw [hinst]; red_ho_goal
    intro _ _ dRbs _ _ hd
    rw [toRawCtx?_nil, Option.some.injEq] at hd; subst hd
    exact ⟨[], rfl, trivial⟩
  · -- fd/cons
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hr2⟩ := inv_prem_atom hr1
    obtain ⟨_, heq3, hnil⟩ := inv_prem_atom hr2
    have := inv_prem_nil hnil; subst this; subst heq2; subst heq3
    have h1 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have h3 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [hinst]; red_ho at h1 h2 h3 ⊢
    obtain ⟨v, hveq, hlkFn⟩ := h1
    simp only [TCalcSpec.Term.app.injEq, List.cons.injEq, and_true, true_and] at hveq
    subst hveq
    intro gRbs seenL dRbs hg hseen hd
    obtain ⟨rb, rest, hrb, hrest, rfl⟩ := (toRawCtx?_cons_iff _ _ _).mp hd
    simp only [RawBinder.ofTerm?, Option.some.injEq] at hrb; subst hrb
    obtain ⟨imgsL, himgs, hfd⟩ := h3 gRbs (_ :: seenL) rest hg
      ((toList?_cons_iff _ _ _).mpr ⟨seenL, hseen, rfl⟩) hrest
    exact ⟨_ :: imgsL, (toList?_cons_iff _ _ _).mpr ⟨imgsL, himgs, rfl⟩,
      hlkFn gRbs hg, h2 gRbs seenL hg hseen, hfd⟩
  · -- fv/bound
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hnil⟩ := inv_prem_atom hr1
    have := inv_prem_nil hnil; subst this; subst heq2
    have h1 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    rw [hinst]; red_ho at h1 h2 ⊢
    intro gRbs allowL hg hallow
    obtain ⟨rb, hrb, hlk⟩ := h1 gRbs hg
    simp only [RawBinder.ofTerm?, Option.some.injEq] at hrb; subst hrb
    exact fvSubRel_bound hlk (h2 allowL hallow)
  · -- fv/reg
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hnil⟩ := inv_prem_atom hr1
    have := inv_prem_nil hnil; subst this; subst heq2
    have h1 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    rw [hinst]; red_ho at h1 h2 ⊢
    obtain ⟨dsL, hdsL, hsub⟩ := h2
    intro gRbs allowL hg hallow
    obtain ⟨rb, hrb, hlk⟩ := h1 gRbs hg
    simp only [RawBinder.ofTerm?, hdsL, Option.map_some, Option.some.injEq] at hrb; subst hrb
    exact fvSubRel_reg hlk (hsub allowL hallow)
  · -- fv/app
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hr2⟩ := inv_prem_atom hr1
    obtain ⟨_, heq3, hr3⟩ := inv_prem_atom hr2
    obtain ⟨_, heq4, hr4⟩ := inv_prem_atom hr3
    obtain ⟨_, heq5, hr5⟩ := inv_prem_atom hr4
    obtain ⟨_, heq6, hnil⟩ := inv_prem_atom hr5
    have := inv_prem_nil hnil; subst this
    subst heq2; subst heq3; subst heq4; subst heq5; subst heq6
    have h1 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have h3 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have h4 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have h5 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    have h6 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    rw [hinst]; red_ho at h1 h2 h3 h4 h5 h6 ⊢
    obtain ⟨r1, hr1m, hr1nm, hr1bs⟩ := (hS _).mp h1
    obtain ⟨r2, hr2m, hr2nm, hr2rt⟩ := (hS _).mp h2
    have hreq := hInv.termRow_unique hr1m hr2m (hr1nm.trans hr2nm.symm); subst hreq
    simp only [TCalcSpec.Term.app.injEq, List.cons.injEq, and_true, true_and] at hr2rt
    rcases hr2rt with ⟨hretS, hretD⟩
    have hBs : toRawCtx? (hoSWKey τ 0 (.vLocal 1)) = some r1.binders := by
      rw [← hr1bs]; exact toRawCtx?_ofRawCtx _
    obtain ⟨argsL, hargsL, hlen, hpairs⟩ := h3 r1.binders hBs
    obtain ⟨rdL, rimgsL, hrdL, hrimgsL, hcol⟩ := h4 _ hpairs
    have hrdEq : rdL = r1.retDeps := by
      rw [hretD, toList?_ofList] at hrdL; exact Option.some.inj hrdL.symm
    subst hrdEq
    obtain ⟨rimgsL2, hrimgsL2, hsub⟩ := h5
    rw [hrimgsL] at hrimgsL2; cases hrimgsL2
    intro gRbs allowL hg hallow
    have hSig := hInv.termSig_of_mem hr1m
    rw [hr1nm] at hSig
    exact fvSubRel_app (hInv.termsWf r1 hr1m).1 hSig hargsL hlen hcol
      (hsub allowL hallow) (h6 gRbs _ allowL _ hg hpairs hallow hpairs)
  · -- fva/nil
    cases hconcl; rw [hinst]; red_ho_goal
    intro _ _ _ psL _ _ _ hps _ _ _ _ _ _ _ _ _ _ _ hC k hk
    rw [toBPairList?_nil, Option.some.injEq] at hps; subst hps
    cases hC; cases hk
  · -- fva/bound
    cases hconcl
    obtain ⟨_, heq, hnil⟩ := inv_prem_atom hprems
    have := inv_prem_nil hnil; subst this
    have h1 : mm0Motive env store _ := hp (.req _) (heq ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h1 ⊢
    intro gRbs allL allowL psL hg hall hallow hps
      fRbs fullArgs fullArgs' subArgs subFrees contributed fNd hAll hFullMap hSubEq
      ⟨subArgs', hSubMap, hSubFrees⟩ hContrib k hk
    obtain ⟨p0, rest, hp0, hrest, rfl⟩ := (toBPairList?_cons_iff _ _ _).mp hps
    simp only [toBPair?, RawBinder.ofTerm?, Option.map_some, Option.some.injEq] at hp0
    cases hp0
    subst hSubEq
    simp only [List.map_cons, toContextFrom, toBinder] at hContrib
    cases hContrib with
    | bound hRestC =>
        cases subArgs' with
        | nil => cases hSubFrees
        | cons _ as' =>
            cases hSubFrees with
            | cons _ hFreeAs =>
                obtain ⟨_, as0', _, has0', hEq⟩ := (mapM_opt_cons_iff _ _ _ _).mp hSubMap
                cases hEq
                exact h1 gRbs allL allowL rest hg hall hallow hrest
                  fRbs fullArgs fullArgs' (rest.map Prod.snd) _ contributed fNd hAll hFullMap rfl
                  ⟨as', has0', hFreeAs⟩ hRestC k hk
  · -- fva/reg
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hr2⟩ := inv_prem_atom hr1
    obtain ⟨_, heq3, hr3⟩ := inv_prem_atom hr2
    obtain ⟨_, heq4, hnil⟩ := inv_prem_atom hr3
    have := inv_prem_nil hnil; subst this; subst heq2; subst heq3; subst heq4
    have h1 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have h3 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have h4 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    rw [hinst]; red_ho at h1 h2 h3 h4 ⊢
    intro gRbs allL allowL psL hg hall hallow hps
    obtain ⟨p0, rest, hp0, hrest, rfl⟩ := (toBPairList?_cons_iff _ _ _).mp hps
    simp only [toBPair?, RawBinder.ofTerm?, Option.map_eq_some_iff] at hp0
    obtain ⟨_, ⟨dsL, hdsL, rfl⟩, heq⟩ := hp0; cases heq
    obtain ⟨dsL2, bimgsL, hdsL2, hbimgsL, hcol⟩ := h1 allL hall
    rw [hdsL] at hdsL2; cases hdsL2
    obtain ⟨bimgsL2, hbimgsL2, happ⟩ := h2
    rw [hbimgsL] at hbimgsL2; cases hbimgsL2
    exact fvSubArgsRel_reg hcol (h3 gRbs _ hg (happ allowL hallow))
      (h4 gRbs allL allowL rest hg hall hallow hrest)

private theorem part4_rules_preserve {env : MM0Env} {store : TTerm → Prop}
    (hInv : EnvInv env) (hS : StoreOk env store)
    {r : PaperRule} (hr : r ∈ mm0RulesPart4) {inst : ScopedInst String TTerm}
    (hi : InferInst store id r inst)
    (hKey : AbsentKeySafe store r inst)
    (hp : ∀ p ∈ inst.prems, PremHolds (mm0Motive env store) p) :
    mm0Motive env store inst.concl := by
  rcases hi with ⟨c, τ, bound, hkind, hconcl, _, hprems, hinst⟩
  simp only [mm0RulesPart4, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  -- First 14 rules are `admit` (vacuous under `r.kind = .infer`)
  all_goals cases hkind
  · -- spec/eof (uses universal `store-map` key absence `AbsentKeySafe`)
    obtain ⟨sp, hspEq, hSpecAt, hSpecNotPast, hPubAt, hPubNotPast⟩ := hKey rfl
    rw [hspEq]; dsimp only [mm0Motive]
    obtain ⟨hInit, hSpMem, _⟩ := (hS _).mp hSpecAt
    have hSpNot : sp ∉ env.pubNodes.take env.specRaw.length := fun hm =>
      hSpecNotPast (.app "ok" []) ((hS _).mpr ⟨hInit, hm, rfl⟩)
    obtain ⟨hPubMem, _⟩ := (hS _).mp hPubAt
    have hPubNot : sp ∉ env.pubNodes.dropLast := fun hm =>
      hPubNotPast (.app "ok" []) ((hS _).mpr ⟨hm, rfl⟩)
    have hLen := hInv.pubLen hInit
    have h1 : env.pubNodes[env.specRaw.length]? = some sp :=
      (mem_take_succ_not_take_iff hInv.pubNodesNd (by have := hInv.specLe; omega)).mp
        ⟨hSpMem, hSpNot⟩
    have h2 : env.pubNodes[env.pubItems.length]? = some sp :=
      (mem_not_mem_dropLast_iff hInv.pubNodesNd hLen).mp ⟨hPubMem, hPubNot⟩
    have hEqIdx : env.specRaw.length = env.pubItems.length :=
      nodup_getElem?_inj hInv.pubNodesNd h1 h2
    exact ⟨hInit, hEqIdx, h2⟩
  · -- ab/nil
    cases hconcl; rw [hinst]; red_ho_goal
    intro renL hren
    exact ⟨[], [], renL, rfl, rfl, hren, .nil renL⟩
  · -- ab/bound
    cases hconcl
    obtain ⟨_, heq, hnil⟩ := inv_prem_atom hprems
    have := inv_prem_nil hnil; subst this
    have h1 : mm0Motive env store _ := hp (.req _) (heq ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h1 ⊢
    intro renL hren
    obtain ⟨sRbs, pRbs, outL, hs, hp', hout, hrel⟩ :=
      h1 ((_, _) :: renL) ((toLPairList?_cons_iff _ _ _).mpr ⟨_, renL, rfl, hren, rfl⟩)
    exact ⟨.bound _ _ :: sRbs, .bound _ _ :: pRbs, outL,
      (toRawCtx?_cons_iff _ _ _).mpr ⟨_, sRbs, rfl, hs, rfl⟩,
      (toRawCtx?_cons_iff _ _ _).mpr ⟨_, pRbs, rfl, hp', rfl⟩,
      hout, .bound hrel⟩
  · -- ab/reg
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hr2⟩ := inv_prem_atom hr1
    obtain ⟨_, heq3, hnil⟩ := inv_prem_atom hr2
    have := inv_prem_nil hnil; subst this; subst heq2; subst heq3
    have h1 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have h3 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [hinst]; red_ho at h1 h2 h3 ⊢
    obtain ⟨sdsL, hsdsL, hfwd⟩ := h1
    obtain ⟨pdsL, hpdsL, hrev⟩ := h2
    intro renL hren
    obtain ⟨sRbs, pRbs, outL, hs, hp', hout, hrel⟩ :=
      h3 ((_, _) :: renL) ((toLPairList?_cons_iff _ _ _).mpr ⟨_, renL, rfl, hren, rfl⟩)
    exact ⟨.reg _ (hoSWKey τ 0 (.vLocal 8)) sdsL :: sRbs,
      .reg _ (hoSWKey τ 0 (.vLocal 8)) pdsL :: pRbs, outL,
      (toRawCtx?_cons_iff _ _ _).mpr ⟨_, sRbs, by simp [RawBinder.ofTerm?, hsdsL], hs, rfl⟩,
      (toRawCtx?_cons_iff _ _ _).mpr ⟨_, pRbs, by simp [RawBinder.ofTerm?, hpdsL], hp', rfl⟩,
      hout, .reg (hfwd renL pdsL hren hpdsL) (hrev renL sdsL hren hsdsL) hrel⟩
  · -- aed/bound
    cases hconcl
    obtain ⟨_, heq, hnil⟩ := inv_prem_atom hprems
    have := inv_prem_nil hnil; subst this
    have h1 : mm0Motive env store _ := hp (.req _) (heq ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h1 ⊢
    intro _ _ _ _ _ _ hst renL usedL hren hused
    simp only [TCalcSpec.Term.app.injEq, List.cons.injEq, and_true, true_and] at hst
    rcases hst with ⟨rfl, rfl⟩
    exact ⟨_, _, renL, usedL, rfl, hren, hused, .bound (h1 renL hren)⟩
  · -- aed/dum
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hr2⟩ := inv_prem_atom hr1
    obtain ⟨_, heq3, hr3⟩ := inv_prem_atom hr2
    obtain ⟨_, heq4, hnil⟩ := inv_prem_atom hr3
    have := inv_prem_nil hnil; subst this; subst heq2; subst heq3; subst heq4
    have h1 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have h3 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have h4 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    rw [hinst]; red_ho at h1 h2 h3 h4 ⊢
    obtain ⟨renL0, hren0, habs⟩ := h1
    obtain ⟨usedL0, hused0, hnot⟩ := h4
    intro sDRbs pDRbs _ _ hsd hpd hst renL usedL hren hused
    simp only [TCalcSpec.Term.app.injEq, List.cons.injEq, and_true, true_and] at hst
    rcases hst with ⟨rfl, rfl⟩
    rw [hren0] at hren; cases hren
    rw [hused0] at hused; cases hused
    exact ⟨_, _, (_, _) :: renL0, _ :: usedL0, rfl,
      (toLPairList?_cons_iff _ _ _).mpr ⟨_, renL0, rfl, hren0, rfl⟩,
      (toList?_cons_iff _ _ _).mpr ⟨usedL0, hused0, rfl⟩,
      .dum habs (h2 sDRbs hsd) (h3 pDRbs hpd) hnot⟩
  · -- aed/app
    cases hconcl
    obtain ⟨_, heq, hnil⟩ := inv_prem_atom hprems
    have := inv_prem_nil hnil; subst this
    have h1 : mm0Motive env store _ := hp (.req _) (heq ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h1 ⊢
    intro sDRbs pDRbs ren used hsd hpd hst renL usedL hren hused
    obtain ⟨sesL, pesL, ren', used', renL', usedL', hses, hpes, hout, hren', hused', hrel⟩ :=
      h1 sDRbs pDRbs ren used hsd hpd hst renL usedL hren hused
    exact ⟨ren', used', renL', usedL', hout, hren', hused', .app hses hpes hrel⟩
  · -- aesd/nil
    cases hconcl; rw [hinst]; red_ho_goal
    intro _ _ _ _ _ _ hst renL usedL hren hused
    exact ⟨[], [], _, _, renL, usedL, rfl, rfl, hst, hren, hused, .nil _⟩
  · -- aesd/cons
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hnil⟩ := inv_prem_atom hr1
    have := inv_prem_nil hnil; subst this; subst heq2
    have h1 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    rw [hinst]; red_ho at h1 h2 ⊢
    intro sDRbs pDRbs ren used hsd hpd hst renL usedL hren hused
    obtain ⟨ren1, used1, renL1, usedL1, hst1, hren1, hused1, hrel1⟩ :=
      h1 sDRbs pDRbs ren used hsd hpd hst renL usedL hren hused
    obtain ⟨sesL, pesL, ren', used', renL', usedL', hses, hpes, hout, hren', hused', hrel2⟩ :=
      h2 sDRbs pDRbs ren1 used1 hsd hpd hst1 renL1 usedL1 hren1 hused1
    exact ⟨_ :: sesL, _ :: pesL, ren', used', renL', usedL',
      by simp [toList?, hses], by simp [toList?, hpes],
      hout, hren', hused', .cons hrel1 hrel2⟩

private theorem part5_rules_preserve {env : MM0Env} {store : TTerm → Prop}
    {r : PaperRule} (hr : r ∈ mm0RulesPart5) {inst : ScopedInst String TTerm}
    (hi : InferInst store id r inst)
    (hp : ∀ p ∈ inst.prems, PremHolds (mm0Motive env store) p) :
    mm0Motive env store inst.concl := by
  rcases hi with ⟨c, τ, bound, _, hconcl, hwf, hprems, hinst⟩
  simp only [mm0RulesPart5, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · -- ctx/hit-b
    cases hconcl; rw [hinst]; red_ho_goal
    intro gRbs hg
    obtain ⟨rb, rest, hrb, _, rfl⟩ := (toRawCtx?_cons_iff _ _ _).mp hg
    simp only [RawBinder.ofTerm?, Option.some.injEq] at hrb; subst hrb
    exact ⟨.bound _ _, rfl, by simp [ctxLookupRaw, RawBinder.name]⟩
  · -- ctx/hit-r
    cases hconcl; rw [hinst]; red_ho_goal
    intro gRbs hg
    obtain ⟨rb, rest, hrb, _, rfl⟩ := (toRawCtx?_cons_iff _ _ _).mp hg
    simp only [RawBinder.ofTerm?, Option.map_eq_some_iff] at hrb
    obtain ⟨dsL, hdsL, rfl⟩ := hrb
    exact ⟨.reg (hoSWKey τ 0 (.vLocal 0)) (hoSWKey τ 0 (.vLocal 1)) dsL,
      by simp [RawBinder.ofTerm?, hdsL], by simp [ctxLookupRaw, RawBinder.name]⟩
  · -- ctx/skip-b
    cases hconcl
    obtain ⟨hned, hr1⟩ := inv_prem_neq hprems
    have hne := hoDiffers_neq_loc_loc hwf (by decide) (by decide) (by decide) (by decide) hned
    obtain ⟨_, heq2, hnil⟩ := inv_prem_atom hr1
    have := inv_prem_nil hnil; subst this
    have h2 : mm0Motive env store _ := hp (.req _) (heq2 ▸ List.mem_cons_self)
    rw [hinst]; red_ho at hne h2 ⊢
    intro gRbs hg
    obtain ⟨rb, rest, hrb, hrest, rfl⟩ := (toRawCtx?_cons_iff _ _ _).mp hg
    simp only [RawBinder.ofTerm?, Option.some.injEq] at hrb; subst hrb
    obtain ⟨out, hout, hlk⟩ := h2 rest hrest
    exact ⟨out, hout, by simp [ctxLookupRaw, RawBinder.name, (termEqB_eq_false _ _).mpr hne, hlk]⟩
  · -- ctx/skip-r
    cases hconcl
    obtain ⟨hned, hr1⟩ := inv_prem_neq hprems
    have hne := hoDiffers_neq_loc_loc hwf (by decide) (by decide) (by decide) (by decide) hned
    obtain ⟨_, heq2, hnil⟩ := inv_prem_atom hr1
    have := inv_prem_nil hnil; subst this
    have h2 : mm0Motive env store _ := hp (.req _) (heq2 ▸ List.mem_cons_self)
    rw [hinst]; red_ho at hne h2 ⊢
    intro gRbs hg
    obtain ⟨rb, rest, hrb, hrest, rfl⟩ := (toRawCtx?_cons_iff _ _ _).mp hg
    simp only [RawBinder.ofTerm?, Option.map_eq_some_iff] at hrb
    obtain ⟨dsL, _, rfl⟩ := hrb
    obtain ⟨out, hout, hlk⟩ := h2 rest hrest
    exact ⟨out, hout, by simp [ctxLookupRaw, RawBinder.name, (termEqB_eq_false _ _).mpr hne, hlk]⟩
  · -- cn/nil
    cases hconcl; rw [hinst]; red_ho_goal
    intro rbs hr; rw [toRawCtx?_nil, Option.some.injEq] at hr; subst hr; rfl
  · -- cn/bound
    cases hconcl
    obtain ⟨_, heq, hnil⟩ := inv_prem_atom hprems; have := inv_prem_nil hnil; subst this
    have h1 : mm0Motive env store _ := hp (.req _) (heq ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h1 ⊢
    intro rbs hr
    obtain ⟨rb, rest, hrb, hrest, rfl⟩ := (toRawCtx?_cons_iff _ _ _).mp hr
    simp only [RawBinder.ofTerm?, Option.some.injEq] at hrb; subst hrb
    simp [toList?, h1 rest hrest, rawCtxNames, RawBinder.name]
  · -- cn/reg
    cases hconcl
    obtain ⟨_, heq, hnil⟩ := inv_prem_atom hprems; have := inv_prem_nil hnil; subst this
    have h1 : mm0Motive env store _ := hp (.req _) (heq ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h1 ⊢
    intro rbs hr
    obtain ⟨rb, rest, hrb, hrest, rfl⟩ := (toRawCtx?_cons_iff _ _ _).mp hr
    simp only [RawBinder.ofTerm?, Option.map_eq_some_iff] at hrb
    obtain ⟨_, _, rfl⟩ := hrb
    simp [toList?, h1 rest hrest, rawCtxNames, RawBinder.name]
  · -- cb/nil
    cases hconcl; rw [hinst]; red_ho_goal
    intro rbs hr; rw [toRawCtx?_nil, Option.some.injEq] at hr; subst hr; rfl
  · -- cb/bound
    cases hconcl
    obtain ⟨_, heq, hnil⟩ := inv_prem_atom hprems; have := inv_prem_nil hnil; subst this
    have h1 : mm0Motive env store _ := hp (.req _) (heq ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h1 ⊢
    intro rbs hr
    obtain ⟨rb, rest, hrb, hrest, rfl⟩ := (toRawCtx?_cons_iff _ _ _).mp hr
    simp only [RawBinder.ofTerm?, Option.some.injEq] at hrb; subst hrb
    simp [toList?, h1 rest hrest, rawCtxBounds]
  · -- cb/reg
    cases hconcl
    obtain ⟨_, heq, hnil⟩ := inv_prem_atom hprems; have := inv_prem_nil hnil; subst this
    have h1 : mm0Motive env store _ := hp (.req _) (heq ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h1 ⊢
    intro rbs hr
    obtain ⟨rb, rest, hrb, hrest, rfl⟩ := (toRawCtx?_cons_iff _ _ _).mp hr
    simp only [RawBinder.ofTerm?, Option.map_eq_some_iff] at hrb
    obtain ⟨_, _, rfl⟩ := hrb
    exact h1 rest hrest
  · -- hyp/hit
    cases hconcl; rw [hinst]; red_ho_goal
    intro hList hh
    simp only [toHCtx?, Option.map_eq_some_iff] at hh
    obtain ⟨_, _, rfl⟩ := hh; exact List.mem_cons_self
  · -- hyp/skip
    cases hconcl
    obtain ⟨_, hr1⟩ := inv_prem_neq hprems
    obtain ⟨_, heq2, hnil⟩ := inv_prem_atom hr1; have := inv_prem_nil hnil; subst this
    have h2 : mm0Motive env store _ := hp (.req _) (heq2 ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h2 ⊢
    intro hList hh
    simp only [toHCtx?, Option.map_eq_some_iff] at hh
    obtain ⟨rest, hrest, rfl⟩ := hh; exact List.mem_cons_of_mem _ (h2 rest hrest)
  · -- in/hit
    cases hconcl; rw [hinst]; red_ho_goal
    intro xsL hxs
    obtain ⟨_, _, rfl⟩ := (toList?_cons_iff _ _ _).mp hxs; exact List.mem_cons_self
  · -- in/skip
    cases hconcl
    obtain ⟨_, hr1⟩ := inv_prem_neq hprems
    obtain ⟨_, heq2, hnil⟩ := inv_prem_atom hr1; have := inv_prem_nil hnil; subst this
    have h2 : mm0Motive env store _ := hp (.req _) (heq2 ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h2 ⊢
    intro xsL hxs
    obtain ⟨rest, hrest, rfl⟩ := (toList?_cons_iff _ _ _).mp hxs
    exact List.mem_cons_of_mem _ (h2 rest hrest)
  · -- nin/nil
    cases hconcl; rw [hinst]; red_ho_goal
    exact ⟨[], rfl, fun h => by cases h⟩
  · -- nin/cons
    cases hconcl
    obtain ⟨hned, hr1⟩ := inv_prem_neq hprems
    have hne := hoDiffers_neq_loc_loc hwf (by decide) (by decide) (by decide) (by decide) hned
    obtain ⟨_, heq2, hnil⟩ := inv_prem_atom hr1; have := inv_prem_nil hnil; subst this
    have h2 : mm0Motive env store _ := hp (.req _) (heq2 ▸ List.mem_cons_self)
    rw [hinst]; red_ho at hne h2 ⊢
    obtain ⟨rest, hrest, hnot⟩ := h2
    refine ⟨_ :: rest, (toList?_cons_iff _ _ _).mpr ⟨rest, hrest, rfl⟩, fun hm => ?_⟩
    rcases List.mem_cons.mp hm with h | h
    · exact hne h
    · exact hnot h
  · -- sub/nil
    cases hconcl; rw [hinst]; red_ho_goal
    exact ⟨[], rfl, fun _ _ _ h => by cases h⟩
  · -- sub/cons
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hnil⟩ := inv_prem_atom hr1; have := inv_prem_nil hnil; subst this; subst heq2
    have h1 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    rw [hinst]; red_ho at h1 h2 ⊢
    obtain ⟨rest, hrest, hsub⟩ := h2
    refine ⟨_ :: rest, (toList?_cons_iff _ _ _).mpr ⟨rest, hrest, rfl⟩, fun ysL hys x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h1 ysL hys
    · exact hsub ysL hys x hx'
  · -- app/nil
    cases hconcl; rw [hinst]; red_ho_goal
    exact ⟨[], rfl, fun _ h => h⟩
  · -- app/cons
    cases hconcl
    obtain ⟨_, heq, hnil⟩ := inv_prem_atom hprems; have := inv_prem_nil hnil; subst this
    have h1 : mm0Motive env store _ := hp (.req _) (heq ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h1 ⊢
    obtain ⟨xsL, hxs, happ⟩ := h1
    exact ⟨hoSWKey τ 0 (.vLocal 3) :: xsL, by simp [toList?, hxs],
      fun ysL hys => by simp [toList?, happ ysL hys]⟩
  · -- zba/nil
    cases hconcl; rw [hinst]; red_ho_goal
    intro fRbs hf; rw [toRawCtx?_nil, Option.some.injEq] at hf; subst hf
    exact ⟨[], rfl, rfl, rfl⟩
  · -- zba/cons
    cases hconcl
    obtain ⟨_, heq, hnil⟩ := inv_prem_atom hprems; have := inv_prem_nil hnil; subst this
    have h1 : mm0Motive env store _ := hp (.req _) (heq ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h1 ⊢
    intro fRbs hf
    obtain ⟨rb, rest, hrb, hrest, rfl⟩ := (toRawCtx?_cons_iff _ _ _).mp hf
    obtain ⟨esL, hes, hlen, hps⟩ := h1 rest hrest
    exact ⟨hoSWKey τ 0 (.vLocal 4) :: esL, by simp [toList?, hes], by simp [hlen],
      (toBPairList?_cons_iff _ _ _).mpr ⟨(rb, hoSWKey τ 0 (.vLocal 4)), rest.zip esL,
        by simp [toBPair?, hrb], hps, rfl⟩⟩
  · -- zdi/nil
    cases hconcl; rw [hinst]; red_ho_goal
    intro dRbs accL hd hacc
    rw [toRawCtx?_nil, Option.some.injEq] at hd; subst hd
    exact ⟨[], accL, rfl, hacc, rfl⟩
  · -- zdi/cons
    cases hconcl
    obtain ⟨_, heq, hnil⟩ := inv_prem_atom hprems; have := inv_prem_nil hnil; subst this
    have h1 : mm0Motive env store _ := hp (.req _) (heq ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h1 ⊢
    intro dRbs accL hd hacc
    obtain ⟨rb, rest, hrb, hrest, rfl⟩ := (toRawCtx?_cons_iff _ _ _).mp hd
    simp only [RawBinder.ofTerm?, Option.some.injEq] at hrb; subst hrb
    have hacc' : toBPairList?
        (.app "cons" [.app "bpair" [.app "b-bound" [hoSWKey τ 0 (.vLocal 2), hoSWKey τ 0 (.vLocal 3)],
          .app "Var" [hoSWKey τ 0 (.vLocal 4)]], hoSWKey τ 0 (.vLocal 5)]) =
        some ((.bound (hoSWKey τ 0 (.vLocal 2)) (hoSWKey τ 0 (.vLocal 3)),
          .app "Var" [hoSWKey τ 0 (.vLocal 4)]) :: accL) :=
      (toBPairList?_cons_iff _ _ _).mpr ⟨_, accL, rfl, hacc, rfl⟩
    obtain ⟨imgsL, outL, himgs, hout, hzip⟩ := h1 rest _ hrest hacc'
    exact ⟨_ :: imgsL, outL, (toList?_cons_iff _ _ _).mpr ⟨imgsL, himgs, rfl⟩, hout, hzip⟩
  · -- ci-img/nil
    cases hconcl; rw [hinst]; red_ho_goal
    intro _ _; exact ⟨[], [], rfl, rfl, trivial⟩
  · -- ci-img/cons
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hnil⟩ := inv_prem_atom hr1; have := inv_prem_nil hnil; subst this; subst heq2
    have h1 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    rw [hinst]; red_ho at h1 h2 ⊢
    intro psL hps
    obtain ⟨vsL, imgsL, hvs, himgs, hcol⟩ := h2 psL hps
    exact ⟨_ :: vsL, _ :: imgsL, by simp [toList?, hvs], by simp [toList?, himgs], h1 psL hps, hcol⟩
  · -- slk/hit-b
    cases hconcl; rw [hinst]; red_ho_goal
    intro psL hps
    obtain ⟨p0, _, hp0, _, rfl⟩ := (toBPairList?_cons_iff _ _ _).mp hps
    simp only [toBPair?, RawBinder.ofTerm?, Option.map_some, Option.some.injEq] at hp0; cases hp0
    simp [subLookupRaw, RawBinder.name]
  · -- slk/hit-r
    cases hconcl; rw [hinst]; red_ho_goal
    intro psL hps
    obtain ⟨p0, _, hp0, _, rfl⟩ := (toBPairList?_cons_iff _ _ _).mp hps
    simp only [toBPair?, RawBinder.ofTerm?, Option.map_eq_some_iff] at hp0
    obtain ⟨_, ⟨_, _, rfl⟩, heq⟩ := hp0; cases heq
    simp [subLookupRaw, RawBinder.name]
  · -- slk/skip-b
    cases hconcl
    obtain ⟨hned, hr1⟩ := inv_prem_neq hprems
    have hne := hoDiffers_neq_loc_loc hwf (by decide) (by decide) (by decide) (by decide) hned
    obtain ⟨_, heq2, hnil⟩ := inv_prem_atom hr1; have := inv_prem_nil hnil; subst this
    have h2 : mm0Motive env store _ := hp (.req _) (heq2 ▸ List.mem_cons_self)
    rw [hinst]; red_ho at hne h2 ⊢
    intro psL hps
    obtain ⟨p0, rest, hp0, hrest, rfl⟩ := (toBPairList?_cons_iff _ _ _).mp hps
    simp only [toBPair?, RawBinder.ofTerm?, Option.map_some, Option.some.injEq] at hp0; cases hp0
    simp [subLookupRaw, RawBinder.name, (termEqB_eq_false _ _).mpr hne, h2 rest hrest]
  · -- slk/skip-r
    cases hconcl
    obtain ⟨hned, hr1⟩ := inv_prem_neq hprems
    have hne := hoDiffers_neq_loc_loc hwf (by decide) (by decide) (by decide) (by decide) hned
    obtain ⟨_, heq2, hnil⟩ := inv_prem_atom hr1; have := inv_prem_nil hnil; subst this
    have h2 : mm0Motive env store _ := hp (.req _) (heq2 ▸ List.mem_cons_self)
    rw [hinst]; red_ho at hne h2 ⊢
    intro psL hps
    obtain ⟨p0, rest, hp0, hrest, rfl⟩ := (toBPairList?_cons_iff _ _ _).mp hps
    simp only [toBPair?, RawBinder.ofTerm?, Option.map_eq_some_iff] at hp0
    obtain ⟨_, ⟨_, _, rfl⟩, heq⟩ := hp0; cases heq
    simp [subLookupRaw, RawBinder.name, (termEqB_eq_false _ _).mpr hne, h2 rest hrest]
  · -- se/var
    cases hconcl
    obtain ⟨_, heq, hnil⟩ := inv_prem_atom hprems; have := inv_prem_nil hnil; subst this
    have h1 : mm0Motive env store _ := hp (.req _) (heq ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h1 ⊢
    intro psL hps; exact .var (h1 psL hps)
  · -- se/app
    cases hconcl
    obtain ⟨_, heq, hnil⟩ := inv_prem_atom hprems; have := inv_prem_nil hnil; subst this
    have h1 : mm0Motive env store _ := hp (.req _) (heq ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h1 ⊢
    intro psL hps
    obtain ⟨esL, outsL, hes, houts, hrel⟩ := h1 psL hps
    exact .app hes houts hrel
  · -- sl/nil
    cases hconcl; rw [hinst]; red_ho_goal
    intro _ _; exact ⟨[], [], rfl, rfl, .nil⟩
  · -- sl/cons
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hnil⟩ := inv_prem_atom hr1; have := inv_prem_nil hnil; subst this; subst heq2
    have h1 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    rw [hinst]; red_ho at h1 h2 ⊢
    intro psL hps
    obtain ⟨esL, outsL, hes, houts, hrel⟩ := h2 psL hps
    exact ⟨_ :: esL, _ :: outsL, by simp [toList?, hes], by simp [toList?, houts],
      .cons (h1 psL hps) hrel⟩
  · -- rlk/hit
    cases hconcl; rw [hinst]; red_ho_goal
    intro renL hren
    obtain ⟨p0, _, hp0, _, rfl⟩ := (toLPairList?_cons_iff _ _ _).mp hren
    simp only [toLPair?, Option.some.injEq] at hp0; cases hp0
    simp [renLookup]
  · -- rlk/skip
    cases hconcl
    obtain ⟨hned, hr1⟩ := inv_prem_neq hprems
    have hne := hoDiffers_neq_loc_loc hwf (by decide) (by decide) (by decide) (by decide) hned
    obtain ⟨_, heq2, hnil⟩ := inv_prem_atom hr1; have := inv_prem_nil hnil; subst this
    have h2 : mm0Motive env store _ := hp (.req _) (heq2 ▸ List.mem_cons_self)
    rw [hinst]; red_ho at hne h2 ⊢
    intro renL hren
    obtain ⟨p0, rest, hp0, hrest, rfl⟩ := (toLPairList?_cons_iff _ _ _).mp hren
    simp only [toLPair?, Option.some.injEq] at hp0; cases hp0
    simp [renLookup, (termEqB_eq_false _ _).mpr hne, h2 rest hrest]
  · -- rrlk/hit
    cases hconcl; rw [hinst]; red_ho_goal
    intro renL hren
    obtain ⟨p0, _, hp0, _, rfl⟩ := (toLPairList?_cons_iff _ _ _).mp hren
    simp only [toLPair?, Option.some.injEq] at hp0; cases hp0
    simp [renRevLookup]
  · -- rrlk/skip
    cases hconcl
    obtain ⟨hned, hr1⟩ := inv_prem_neq hprems
    have hne := hoDiffers_neq_loc_loc hwf (by decide) (by decide) (by decide) (by decide) hned
    obtain ⟨_, heq2, hnil⟩ := inv_prem_atom hr1; have := inv_prem_nil hnil; subst this
    have h2 : mm0Motive env store _ := hp (.req _) (heq2 ▸ List.mem_cons_self)
    rw [hinst]; red_ho at hne h2 ⊢
    intro renL hren
    obtain ⟨p0, rest, hp0, hrest, rfl⟩ := (toLPairList?_cons_iff _ _ _).mp hren
    simp only [toLPair?, Option.some.injEq] at hp0; cases hp0
    simp [renRevLookup, (termEqB_eq_false _ _).mpr hne, h2 rest hrest]
  · -- rab/nil
    cases hconcl; rw [hinst]; red_ho_goal
    exact ⟨[], rfl, fun _ _ h => by cases h⟩
  · -- rab/cons
    cases hconcl
    obtain ⟨hned, hr1⟩ := inv_prem_neq hprems
    have hne := hoDiffers_neq_loc_loc hwf (by decide) (by decide) (by decide) (by decide) hned
    obtain ⟨_, heq2, hnil⟩ := inv_prem_atom hr1; have := inv_prem_nil hnil; subst this
    have h2 : mm0Motive env store _ := hp (.req _) (heq2 ▸ List.mem_cons_self)
    rw [hinst]; red_ho at hne h2 ⊢
    obtain ⟨rest, hrest, habs⟩ := h2
    refine ⟨(_, _) :: rest, (toLPairList?_cons_iff _ _ _).mpr ⟨_, rest, rfl, hrest, rfl⟩,
      fun w q hm => ?_⟩
    rcases List.mem_cons.mp hm with h | h
    · cases h; exact hne
    · exact habs w q h
  · -- ds/hit
    cases hconcl; rw [hinst]; red_ho_goal
    intro dRbs hd
    obtain ⟨rb, _, hrb, _, rfl⟩ := (toRawCtx?_cons_iff _ _ _).mp hd
    simp only [RawBinder.ofTerm?, Option.some.injEq] at hrb; subst hrb
    simp [dumSortRaw]
  · -- ds/skip
    cases hconcl
    obtain ⟨hned, hr1⟩ := inv_prem_neq hprems
    have hne := hoDiffers_neq_loc_loc hwf (by decide) (by decide) (by decide) (by decide) hned
    obtain ⟨_, heq2, hnil⟩ := inv_prem_atom hr1; have := inv_prem_nil hnil; subst this
    have h2 : mm0Motive env store _ := hp (.req _) (heq2 ▸ List.mem_cons_self)
    rw [hinst]; red_ho at hne h2 ⊢
    intro dRbs hd
    obtain ⟨rb, rest, hrb, hrest, rfl⟩ := (toRawCtx?_cons_iff _ _ _).mp hd
    simp only [RawBinder.ofTerm?, Option.some.injEq] at hrb; subst hrb
    simp [dumSortRaw, (termEqB_eq_false _ _).mpr hne, h2 rest hrest]
  · -- avs/nil
    cases hconcl; rw [hinst]; red_ho_goal
    exact ⟨[], rfl, fun _ _ _ _ _ h => by cases h⟩
  · -- avs/cons
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hr2⟩ := inv_prem_atom hr1
    obtain ⟨_, heq3, hnil⟩ := inv_prem_atom hr2
    have := inv_prem_nil hnil; subst this; subst heq2; subst heq3
    have h1 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have h3 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [hinst]; red_ho at h1 h2 h3 ⊢
    obtain ⟨rest, hrest, hfn⟩ := h3
    refine ⟨_ :: rest, (toList?_cons_iff _ _ _).mpr ⟨rest, hrest, rfl⟩, fun renL pdsL hren hpds d hd => ?_⟩
    rcases List.mem_cons.mp hd with rfl | hd'
    · exact ⟨_, h1 renL hren, h2 pdsL hpds⟩
    · exact hfn renL pdsL hren hpds d hd'
  · -- avr/nil
    cases hconcl; rw [hinst]; red_ho_goal
    exact ⟨[], rfl, fun _ _ _ _ _ h => by cases h⟩
  · -- avr/cons
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hr2⟩ := inv_prem_atom hr1
    obtain ⟨_, heq3, hnil⟩ := inv_prem_atom hr2
    have := inv_prem_nil hnil; subst this; subst heq2; subst heq3
    have h1 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have h3 : mm0Motive env store _ := hp (.req _) (heq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [hinst]; red_ho at h1 h2 h3 ⊢
    obtain ⟨rest, hrest, hfn⟩ := h3
    refine ⟨_ :: rest, (toList?_cons_iff _ _ _).mpr ⟨rest, hrest, rfl⟩, fun renL sdsL hren hsds p hp' => ?_⟩
    rcases List.mem_cons.mp hp' with rfl | hp''
    · exact ⟨_, h1 renL hren, h2 sdsL hsds⟩
    · exact hfn renL sdsL hren hsds p hp''

/-- Every one of the 121 authored rules in `MM0Kernel.tcalc` preserves `mm0Motive`
    (`107` `infer` rules constructively, `14` `admit` rules vacuously). -/
theorem mm0Kernel_rules_preserve {env : MM0Env} {store : TTerm → Prop}
    (hInv : EnvInv env) (hS : StoreOk env store)
    {r : PaperRule} (hr : r ∈ mm0Rules) {inst : ScopedInst String TTerm}
    (hi : InferInst store id r inst)
    (hKey : AbsentKeySafe store r inst)
    (hp : ∀ p ∈ inst.prems, PremHolds (mm0Motive env store) p) :
    mm0Motive env store inst.concl := by
  simp only [mm0Rules, List.mem_append] at hr
  rcases hr with ((h2 | h3) | h4) | h5
  · exact part2_rules_preserve hInv hS h2 hi hp
  · exact part3_rules_preserve hInv hS h3 hi hp
  · exact part4_rules_preserve hInv hS h4 hi hKey hp
  · exact part5_rules_preserve h5 hi hp

/-- **Whole-rule-list soundness of `MM0Kernel.tcalc`** under `MM0Theory`. -/
theorem mm0Kernel_sound {env : MM0Env} {store : TTerm → Prop}
    (hInv : EnvInv env) (hS : StoreOk env store)
    {j : TTerm} (hd : SDerivable (MM0Theory store) [] j) :
    mm0Motive env store j :=
  hd.sound (fun _ hinst hprems =>
    match hinst with
    | .storeFact hs => mm0Motive_of_store hS hs
    | MM0Theory.inferRule hr hi hKey => mm0Kernel_rules_preserve hInv hS hr hi hKey hprems)
    (fun _ hm => by cases hm)

/-- **Unmodified `RuleFileReader.PaperTheory` soundness** for all 106 non-`spec/eof` `infer`
    rules (typing, conversion, proofs including HOAS `pf/let`, side conditions, alpha-matching,
    and all 46 list/lookup/substitution helpers). -/
theorem mm0Kernel_infer_raw_sound {env : MM0Env} {store : TTerm → Prop}
    (hInv : EnvInv env) (hS : StoreOk env store)
    {j : TTerm} (hd : SDerivable (PaperTheory store id mm0RulesNoEof) [] j) :
    mm0Motive env store j :=
  paper_sound (store := store) (famHead := id) (rules := mm0RulesNoEof)
    (fun _ hs => mm0Motive_of_store hS hs)
    (fun r hr inst hi hprems => by
      rw [mm0RulesNoEof, List.mem_filter] at hr
      exact mm0Kernel_rules_preserve hInv hS hr.1 hi
        (fun heq => by simp [heq] at hr) hprems)
    (fun _ hm => by cases hm) hd

/-! ## All 14 append-only `admit` transitions (`MM0AdmitStep`) & `MM0Reachable` -/

/-- Exact append-only store update predicate adding a finite list of facts. -/
def addFacts (store : TTerm → Prop) (fs : List TTerm) : TTerm → Prop :=
  fun a => store a ∨ a ∈ fs

/-- Single append-only admission transition matching the 14 `(admit ...)` rules of
    `MM0Kernel.tcalc` (lines 461–685) with universal `store-map` key absence. -/
inductive MM0AdmitStep : (TTerm → Prop) → Option RawSpecEntry → (TTerm → Prop) → Prop where
  | begin {store} :
      (∀ v, ¬ store (.app "pub-inited" [.app "ok" [], v])) →
      MM0AdmitStep store none (addFacts store [
        .app "pub-inited" [.app "ok" [], .app "ok" []],
        .app "pub-at" [.app "p0" [], .app "ok" []],
        .app "spec-at" [.app "p0" [], .app "ok" []]])
  | sort {store pp pq s pure strict prov free} :
      store (.app "pub-at" [pp, .app "ok" []]) →
      (∀ v, ¬ store (.app "pub-past" [pp, v])) →
      (∀ v, ¬ store (.app "pub-at" [pq, v])) →
      (∀ v, ¬ store (.app "sort-def" [s, v])) →
      MM0AdmitStep store none (addFacts store [
        .app "sort-def" [s, .app "ok" []],
        .app "sort-pure" [s, pure],
        .app "sort-strict" [s, strict],
        .app "sort-prov" [s, prov],
        .app "sort-free" [s, free],
        .app "pub-past" [pp, .app "ok" []],
        .app "pub-at" [pq, .app "ok" []],
        .app "pub-link" [pp, pq],
        .app "pub-item" [pq, .app "pitem" [.app "k-sort" [], s]]])
  | term {store pp pq c bs rs bnds rdeps} :
      store (.app "pub-at" [pp, .app "ok" []]) →
      (∀ v, ¬ store (.app "pub-past" [pp, v])) →
      (∀ v, ¬ store (.app "pub-at" [pq, v])) →
      (∀ v, ¬ store (.app "term-ret" [c, v])) →
      SDerivable (MM0Theory store) [] (.app "wf-ctx" [.app "nil" [], .app "nil" [], bs]) →
      store (.app "sort-pure" [rs, .app "ff" []]) →
      SDerivable (MM0Theory store) [] (.app "ctx-bounds" [bs, bnds]) →
      SDerivable (MM0Theory store) [] (.app "subset-list" [rdeps, bnds]) →
      MM0AdmitStep store none (addFacts store [
        .app "term-args" [c, bs],
        .app "term-ret" [c, .app "ret" [rs, rdeps]],
        .app "term-vis" [c, .app "v-pub" []],
        .app "pub-past" [pp, .app "ok" []],
        .app "pub-at" [pq, .app "ok" []],
        .app "pub-link" [pp, pq],
        .app "pub-item" [pq, .app "pitem" [.app "k-term" [], c]]])
  | defPub {store pp pq c bs rs names bnds rdeps dms g body} :
      store (.app "pub-at" [pp, .app "ok" []]) →
      (∀ v, ¬ store (.app "pub-past" [pp, v])) →
      (∀ v, ¬ store (.app "pub-at" [pq, v])) →
      (∀ v, ¬ store (.app "term-ret" [c, v])) →
      SDerivable (MM0Theory store) [] (.app "wf-ctx" [.app "nil" [], .app "nil" [], bs]) →
      store (.app "sort-pure" [rs, .app "ff" []]) →
      SDerivable (MM0Theory store) [] (.app "ctx-names" [bs, names]) →
      SDerivable (MM0Theory store) [] (.app "ctx-bounds" [bs, bnds]) →
      SDerivable (MM0Theory store) [] (.app "subset-list" [rdeps, bnds]) →
      SDerivable (MM0Theory store) [] (.app "wf-dummies" [names, dms]) →
      SDerivable (MM0Theory store) [] (.app "append-list" [bs, dms, g]) →
      SDerivable (MM0Theory store) [] (.app "has-sort" [g, body, rs]) →
      SDerivable (MM0Theory store) [] (.app "fv-sub" [g, rdeps, body]) →
      MM0AdmitStep store none (addFacts store [
        .app "term-args" [c, bs],
        .app "term-ret" [c, .app "ret" [rs, rdeps]],
        .app "term-vis" [c, .app "v-pub" []],
        .app "def-body" [c, .app "dbody" [dms, body]],
        .app "pub-past" [pp, .app "ok" []],
        .app "pub-at" [pq, .app "ok" []],
        .app "pub-link" [pp, pq],
        .app "pub-item" [pq, .app "pitem" [.app "k-def" [], c]]])
  | defLocal {store c bs rs names bnds rdeps dms g body} :
      store (.app "pub-inited" [.app "ok" [], .app "ok" []]) →
      (∀ v, ¬ store (.app "term-ret" [c, v])) →
      SDerivable (MM0Theory store) [] (.app "wf-ctx" [.app "nil" [], .app "nil" [], bs]) →
      store (.app "sort-pure" [rs, .app "ff" []]) →
      SDerivable (MM0Theory store) [] (.app "ctx-names" [bs, names]) →
      SDerivable (MM0Theory store) [] (.app "ctx-bounds" [bs, bnds]) →
      SDerivable (MM0Theory store) [] (.app "subset-list" [rdeps, bnds]) →
      SDerivable (MM0Theory store) [] (.app "wf-dummies" [names, dms]) →
      SDerivable (MM0Theory store) [] (.app "append-list" [bs, dms, g]) →
      SDerivable (MM0Theory store) [] (.app "has-sort" [g, body, rs]) →
      SDerivable (MM0Theory store) [] (.app "fv-sub" [g, rdeps, body]) →
      MM0AdmitStep store none (addFacts store [
        .app "term-args" [c, bs],
        .app "term-ret" [c, .app "ret" [rs, rdeps]],
        .app "term-vis" [c, .app "v-local" []],
        .app "def-body" [c, .app "dbody" [dms, body]]])
  | axiomDecl {store pp pq t bs hyps concl} :
      store (.app "pub-at" [pp, .app "ok" []]) →
      (∀ v, ¬ store (.app "pub-past" [pp, v])) →
      (∀ v, ¬ store (.app "pub-at" [pq, v])) →
      (∀ v, ¬ store (.app "thm-decl" [t, v])) →
      SDerivable (MM0Theory store) [] (.app "wf-ctx" [.app "nil" [], .app "nil" [], bs]) →
      SDerivable (MM0Theory store) [] (.app "wf-stmts" [bs, hyps]) →
      SDerivable (MM0Theory store) [] (.app "is-stmt" [bs, concl]) →
      MM0AdmitStep store none (addFacts store [
        .app "thm-decl" [t, .app "tdecl" [bs, hyps, concl]],
        .app "thm-vis" [t, .app "v-pub" []],
        .app "pub-past" [pp, .app "ok" []],
        .app "pub-at" [pq, .app "ok" []],
        .app "pub-link" [pp, pq],
        .app "pub-item" [pq, .app "pitem" [.app "k-ax" [], t]]])
  | thmPub {store pp pq t bs h hyps concl names dms g pf} :
      store (.app "pub-at" [pp, .app "ok" []]) →
      (∀ v, ¬ store (.app "pub-past" [pp, v])) →
      (∀ v, ¬ store (.app "pub-at" [pq, v])) →
      (∀ v, ¬ store (.app "thm-decl" [t, v])) →
      SDerivable (MM0Theory store) [] (.app "wf-ctx" [.app "nil" [], .app "nil" [], bs]) →
      SDerivable (MM0Theory store) [] (.app "wf-hctx" [bs, .app "nil" [], h, hyps]) →
      SDerivable (MM0Theory store) [] (.app "is-stmt" [bs, concl]) →
      SDerivable (MM0Theory store) [] (.app "ctx-names" [bs, names]) →
      SDerivable (MM0Theory store) [] (.app "wf-dummies" [names, dms]) →
      SDerivable (MM0Theory store) [] (.app "append-list" [bs, dms, g]) →
      SDerivable (MM0Theory store) [] (.app "proves" [g, h, pf, concl]) →
      MM0AdmitStep store none (addFacts store [
        .app "thm-decl" [t, .app "tdecl" [bs, hyps, concl]],
        .app "thm-vis" [t, .app "v-pub" []],
        .app "pub-past" [pp, .app "ok" []],
        .app "pub-at" [pq, .app "ok" []],
        .app "pub-link" [pp, pq],
        .app "pub-item" [pq, .app "pitem" [.app "k-thm" [], t]]])
  | thmLocal {store t bs h hyps concl names dms g pf} :
      store (.app "pub-inited" [.app "ok" [], .app "ok" []]) →
      (∀ v, ¬ store (.app "thm-decl" [t, v])) →
      SDerivable (MM0Theory store) [] (.app "wf-ctx" [.app "nil" [], .app "nil" [], bs]) →
      SDerivable (MM0Theory store) [] (.app "wf-hctx" [bs, .app "nil" [], h, hyps]) →
      SDerivable (MM0Theory store) [] (.app "is-stmt" [bs, concl]) →
      SDerivable (MM0Theory store) [] (.app "ctx-names" [bs, names]) →
      SDerivable (MM0Theory store) [] (.app "wf-dummies" [names, dms]) →
      SDerivable (MM0Theory store) [] (.app "append-list" [bs, dms, g]) →
      SDerivable (MM0Theory store) [] (.app "proves" [g, h, pf, concl]) →
      MM0AdmitStep store none (addFacts store [
        .app "thm-decl" [t, .app "tdecl" [bs, hyps, concl]],
        .app "thm-vis" [t, .app "v-local" []]])
  | specSort {store sp sq s pure strict prov free} :
      store (.app "spec-at" [sp, .app "ok" []]) →
      (∀ v, ¬ store (.app "spec-past" [sp, v])) →
      store (.app "pub-link" [sp, sq]) →
      store (.app "pub-item" [sq, .app "pitem" [.app "k-sort" [], s]]) →
      store (.app "sort-pure" [s, pure]) →
      store (.app "sort-strict" [s, strict]) →
      store (.app "sort-prov" [s, prov]) →
      store (.app "sort-free" [s, free]) →
      MM0AdmitStep store (some (.sort s pure strict prov free)) (addFacts store [
        .app "spec-past" [sp, .app "ok" []],
        .app "spec-at" [sq, .app "ok" []]])
  | specTerm {store sp sq c pbs rs prdeps sbs ren srdeps sRbs srL} :
      store (.app "spec-at" [sp, .app "ok" []]) →
      (∀ v, ¬ store (.app "spec-past" [sp, v])) →
      store (.app "pub-link" [sp, sq]) →
      store (.app "pub-item" [sq, .app "pitem" [.app "k-term" [], c]]) →
      store (.app "term-args" [c, pbs]) →
      store (.app "term-ret" [c, .app "ret" [rs, prdeps]]) →
      SDerivable (MM0Theory store) [] (.app "wf-ctx" [.app "nil" [], .app "nil" [], sbs]) →
      SDerivable (MM0Theory store) [] (.app "alpha-binders" [.app "nil" [], sbs, pbs, ren]) →
      SDerivable (MM0Theory store) [] (.app "alpha-vars-sub" [ren, srdeps, prdeps]) →
      SDerivable (MM0Theory store) [] (.app "alpha-vars-rev" [ren, prdeps, srdeps]) →
      toRawCtx? sbs = some sRbs →
      toList? srdeps = some srL →
      MM0AdmitStep store (some (.term c sRbs rs srL)) (addFacts store [
        .app "spec-past" [sp, .app "ok" []],
        .app "spec-at" [sq, .app "ok" []]])
  | specDefAbs {store sp sq c pbs rs prdeps sbs ren srdeps sRbs srL} :
      store (.app "spec-at" [sp, .app "ok" []]) →
      (∀ v, ¬ store (.app "spec-past" [sp, v])) →
      store (.app "pub-link" [sp, sq]) →
      store (.app "pub-item" [sq, .app "pitem" [.app "k-def" [], c]]) →
      store (.app "term-args" [c, pbs]) →
      store (.app "term-ret" [c, .app "ret" [rs, prdeps]]) →
      SDerivable (MM0Theory store) [] (.app "wf-ctx" [.app "nil" [], .app "nil" [], sbs]) →
      SDerivable (MM0Theory store) [] (.app "alpha-binders" [.app "nil" [], sbs, pbs, ren]) →
      SDerivable (MM0Theory store) [] (.app "alpha-vars-sub" [ren, srdeps, prdeps]) →
      SDerivable (MM0Theory store) [] (.app "alpha-vars-rev" [ren, prdeps, srdeps]) →
      toRawCtx? sbs = some sRbs →
      toList? srdeps = some srL →
      MM0AdmitStep store (some (.defAbs c sRbs rs srL)) (addFacts store [
        .app "spec-past" [sp, .app "ok" []],
        .app "spec-at" [sq, .app "ok" []]])
  | specDef {store sp sq c pbs rs prdeps pdms pbody sbs snames sdms ren srdeps sbody stOut
      sRbs srL sDRbs} :
      store (.app "spec-at" [sp, .app "ok" []]) →
      (∀ v, ¬ store (.app "spec-past" [sp, v])) →
      store (.app "pub-link" [sp, sq]) →
      store (.app "pub-item" [sq, .app "pitem" [.app "k-def" [], c]]) →
      store (.app "term-args" [c, pbs]) →
      store (.app "term-ret" [c, .app "ret" [rs, prdeps]]) →
      store (.app "def-body" [c, .app "dbody" [pdms, pbody]]) →
      SDerivable (MM0Theory store) [] (.app "wf-ctx" [.app "nil" [], .app "nil" [], sbs]) →
      SDerivable (MM0Theory store) [] (.app "ctx-names" [sbs, snames]) →
      SDerivable (MM0Theory store) [] (.app "wf-dummies" [snames, sdms]) →
      SDerivable (MM0Theory store) [] (.app "alpha-binders" [.app "nil" [], sbs, pbs, ren]) →
      SDerivable (MM0Theory store) [] (.app "alpha-vars-sub" [ren, srdeps, prdeps]) →
      SDerivable (MM0Theory store) [] (.app "alpha-vars-rev" [ren, prdeps, srdeps]) →
      SDerivable (MM0Theory store) []
        (.app "alpha-expr-d" [sdms, pdms, .app "lpair" [ren, .app "nil" []], sbody, pbody, stOut]) →
      toRawCtx? sbs = some sRbs →
      toList? srdeps = some srL →
      toRawCtx? sdms = some sDRbs →
      MM0AdmitStep store (some (.defBody c sRbs rs srL sDRbs sbody)) (addFacts store [
        .app "spec-past" [sp, .app "ok" []],
        .app "spec-at" [sq, .app "ok" []]])
  | specAxiom {store sp sq t pbs phyps pconcl sbs ren shyps sconcl s1 s2 sRbs shL} :
      store (.app "spec-at" [sp, .app "ok" []]) →
      (∀ v, ¬ store (.app "spec-past" [sp, v])) →
      store (.app "pub-link" [sp, sq]) →
      store (.app "pub-item" [sq, .app "pitem" [.app "k-ax" [], t]]) →
      store (.app "thm-decl" [t, .app "tdecl" [pbs, phyps, pconcl]]) →
      SDerivable (MM0Theory store) [] (.app "wf-ctx" [.app "nil" [], .app "nil" [], sbs]) →
      SDerivable (MM0Theory store) [] (.app "alpha-binders" [.app "nil" [], sbs, pbs, ren]) →
      SDerivable (MM0Theory store) []
        (.app "alpha-exprs-d" [.app "nil" [], .app "nil" [],
          .app "lpair" [ren, .app "nil" []], shyps, phyps, s1]) →
      SDerivable (MM0Theory store) []
        (.app "alpha-expr-d" [.app "nil" [], .app "nil" [],
          .app "lpair" [ren, .app "nil" []], sconcl, pconcl, s2]) →
      toRawCtx? sbs = some sRbs →
      toList? shyps = some shL →
      MM0AdmitStep store (some (.axiomDecl t sRbs shL sconcl)) (addFacts store [
        .app "spec-past" [sp, .app "ok" []],
        .app "spec-at" [sq, .app "ok" []]])
  | specTheorem {store sp sq t pbs phyps pconcl sbs ren shyps sconcl s1 s2 sRbs shL} :
      store (.app "spec-at" [sp, .app "ok" []]) →
      (∀ v, ¬ store (.app "spec-past" [sp, v])) →
      store (.app "pub-link" [sp, sq]) →
      store (.app "pub-item" [sq, .app "pitem" [.app "k-thm" [], t]]) →
      store (.app "thm-decl" [t, .app "tdecl" [pbs, phyps, pconcl]]) →
      SDerivable (MM0Theory store) [] (.app "wf-ctx" [.app "nil" [], .app "nil" [], sbs]) →
      SDerivable (MM0Theory store) [] (.app "alpha-binders" [.app "nil" [], sbs, pbs, ren]) →
      SDerivable (MM0Theory store) []
        (.app "alpha-exprs-d" [.app "nil" [], .app "nil" [],
          .app "lpair" [ren, .app "nil" []], shyps, phyps, s1]) →
      SDerivable (MM0Theory store) []
        (.app "alpha-expr-d" [.app "nil" [], .app "nil" [],
          .app "lpair" [ren, .app "nil" []], sconcl, pconcl, s2]) →
      toRawCtx? sbs = some sRbs →
      toList? shyps = some shL →
      MM0AdmitStep store (some (.theoremDecl t sRbs shL sconcl)) (addFacts store [
        .app "spec-past" [sp, .app "ok" []],
        .app "spec-at" [sq, .app "ok" []]])

/-- Multi-step reachability from the empty store, recording the exact sequence of matched
    `.mm0` specification entries in order. -/
inductive MM0Reachable : List RawSpecEntry → (TTerm → Prop) → Prop where
  | empty : MM0Reachable [] (fun _ => False)
  | stepNone {specs s1 s2} :
      MM0Reachable specs s1 →
      MM0AdmitStep s1 none s2 →
      MM0Reachable specs s2
  | stepSpec {specs e s1 s2} :
      MM0Reachable specs s1 →
      MM0AdmitStep s1 (some e) s2 →
      MM0Reachable (specs ++ [e]) s2

/-! ## Helper lemmas for `MM0AdmitStep` chain & `EnvInv` updates -/

private theorem pubNodes_append_helpers {nodes : List TTerm} {items : List PubItem}
    {pp pq : TTerm} {item : PubItem}
    (hNd : nodes.Nodup) (hLen : nodes.length = items.length + 1)
    (hLast : nodes[items.length]? = some pp) (hFresh : pq ∉ nodes) :
    (nodes ++ [pq]).Nodup ∧
    (nodes ++ [pq]).dropLast = nodes ∧
    (∀ p q, (∃ k : Nat, (nodes ++ [pq])[k]? = some p ∧ (nodes ++ [pq])[k + 1]? = some q) ↔
      (∃ k : Nat, nodes[k]? = some p ∧ nodes[k + 1]? = some q) ∨ (p = pp ∧ q = pq)) ∧
    (∀ q it, (∃ (k : Nat) (x : PubItem),
        (nodes ++ [pq])[k + 1]? = some q ∧ (items ++ [item])[k]? = some x ∧ x.toTerm = it) ↔
      (∃ (k : Nat) (x : PubItem),
        nodes[k + 1]? = some q ∧ items[k]? = some x ∧ x.toTerm = it) ∨
        (q = pq ∧ it = item.toTerm)) := by
  refine ⟨?_, List.dropLast_concat, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hNd, List.nodup_singleton _, fun x hx y hy heq => ?_⟩
    simp only [List.mem_singleton] at hy; subst hy heq; exact hFresh hx
  · intro p q
    constructor
    · rintro ⟨k, hk1, hk2⟩
      by_cases hlt : k + 1 < nodes.length
      · rw [List.getElem?_append_left (by omega)] at hk1
        rw [List.getElem?_append_left hlt] at hk2
        exact .inl ⟨k, hk1, hk2⟩
      · have hkLt : k + 1 < (nodes ++ [pq]).length := (List.getElem?_eq_some_iff.mp hk2).1
        simp only [List.length_append, List.length_singleton] at hkLt
        have hkEq : k = items.length := by omega
        subst hkEq
        rw [List.getElem?_append_left (by omega), hLast] at hk1
        rw [List.getElem?_append_right (by omega)] at hk2
        have : items.length + 1 - nodes.length = 0 := by omega
        rw [this] at hk2
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk1 hk2
        exact .inr ⟨hk1.symm, hk2.symm⟩
    · rintro (⟨k, hk1, hk2⟩ | ⟨rfl, rfl⟩)
      · have hlt := (List.getElem?_eq_some_iff.mp hk2).1
        exact ⟨k, by rw [List.getElem?_append_left (by omega)]; exact hk1,
                  by rw [List.getElem?_append_left hlt]; exact hk2⟩
      · refine ⟨items.length,
          by rw [List.getElem?_append_left (by omega)]; exact hLast, ?_⟩
        rw [List.getElem?_append_right (by omega)]
        have : items.length + 1 - nodes.length = 0 := by omega
        simp [this]
  · intro q it
    constructor
    · rintro ⟨k, x, hkq, hkx, hxt⟩
      by_cases hlt : k < items.length
      · rw [List.getElem?_append_left (by omega)] at hkq
        rw [List.getElem?_append_left hlt] at hkx
        exact .inl ⟨k, x, hkq, hkx, hxt⟩
      · have hkLt : k < (items ++ [item]).length := (List.getElem?_eq_some_iff.mp hkx).1
        simp only [List.length_append, List.length_singleton] at hkLt
        have hkEq : k = items.length := by omega
        subst hkEq
        rw [List.getElem?_append_right (by omega)] at hkq
        have hsub1 : items.length + 1 - nodes.length = 0 := by omega
        rw [hsub1] at hkq
        rw [List.getElem?_append_right (Nat.le_refl _)] at hkx
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hkq hkx
        subst hkq hkx
        exact .inr ⟨rfl, hxt.symm⟩
    · rintro (⟨k, x, hkq, hkx, hxt⟩ | ⟨rfl, rfl⟩)
      · have hlt := (List.getElem?_eq_some_iff.mp hkx).1
        exact ⟨k, x, by rw [List.getElem?_append_left (by omega)]; exact hkq,
                     by rw [List.getElem?_append_left hlt]; exact hkx, hxt⟩
      · refine ⟨items.length, item, ?_, by simp, rfl⟩
        rw [List.getElem?_append_right (by omega)]
        have : items.length + 1 - nodes.length = 0 := by omega
        simp [this]

private theorem env_inited_of_pubAt {env : MM0Env} (hInv : EnvInv env) {p : TTerm}
    (hp : p ∈ env.pubNodes) : env.inited = true := by
  cases hi : env.inited with
  | true => rfl
  | false =>
      have := (hInv.uninitEmpty hi).2.2.2.1
      rw [this] at hp; cases hp

private theorem declarationAxioms_append (a b : List ProofDeclaration) :
    SpecificationAdmission.declarationAxioms (a ++ b) =
      SpecificationAdmission.declarationAxioms a ++ SpecificationAdmission.declarationAxioms b := by
  induction a with
  | nil => rfl
  | cons d rest ih =>
      rcases d with ⟨adm, loc⟩
      cases adm <;> simp [SpecificationAdmission.declarationAxioms, ih]

private theorem lookup_append_singleton_fresh {α : Type} {xs : List (Nat × α)} {k : Nat} {v : α}
    (hNone : xs.lookup k = none) (q : Nat) :
    (xs ++ [(k, v)]).lookup q = if q = k then some v else xs.lookup q := by
  induction xs with
  | nil =>
      by_cases hqk : q = k
      · subst hqk; simp
      · simp [hqk]
  | cons hd rest ih =>
      rcases hd with ⟨a, b⟩
      by_cases hka : k = a
      · subst hka; simp at hNone
      · have hNone' : rest.lookup k = none := by
          simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr hka] using hNone
        by_cases hqa : q = a
        · subst hqa
          have hqk : q ≠ k := fun h => hka h.symm
          simp [hqk]
        · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hqa, ih hNone']

private theorem pubItemMatches_mono {e1 e2 : MM0Env}
    (hs : ∀ r ∈ e1.sorts, r ∈ e2.sorts)
    (ht : ∀ r ∈ e1.terms, r ∈ e2.terms)
    (hk : ∀ r ∈ e1.thms, r ∈ e2.thms)
    {it : PubItem} {adm : Admission} (h : PubItemMatches e1 it adm) :
    PubItemMatches e2 it adm := by
  cases it with | mk kd nm =>
  cases kd <;> cases adm <;> simp only [PubItemMatches] at h ⊢
  all_goals first
    | (obtain ⟨r, hr, rest⟩ := h; exact ⟨r, hs r hr, rest⟩)
    | (obtain ⟨r, hr, rest⟩ := h; exact ⟨r, ht r hr, rest⟩)
    | (obtain ⟨r, hr, rest⟩ := h; exact ⟨r, hk r hr, rest⟩)

private theorem specLink_unique {env : MM0Env} (hInv : EnvInv env) {sp sq : TTerm}
    (hInit : env.inited = true)
    (hAt : env.pubNodes[env.specRaw.length]? = some sp)
    (hLink : ∃ k : Nat, env.pubNodes[k]? = some sp ∧ env.pubNodes[k + 1]? = some sq) :
    env.specRaw.length < env.pubItems.length ∧
      env.pubNodes[env.specRaw.length + 1]? = some sq := by
  obtain ⟨k, hk1, hk2⟩ := hLink
  have hLen := hInv.pubLen hInit
  have hkeq : k = env.specRaw.length := nodup_getElem?_inj hInv.pubNodesNd hk1 hAt
  subst hkeq
  have hk1Lt : env.specRaw.length + 1 < env.pubNodes.length := (List.getElem?_eq_some_iff.mp hk2).1
  exact ⟨by omega, hk2⟩

private theorem specItem_unique {env : MM0Env} (hInv : EnvInv env) {sq : TTerm} {k : Nat}
    {it : PubItem}
    (hSq : env.pubNodes[k + 1]? = some sq)
    (hItem : ∃ (j : Nat) (x : PubItem),
      env.pubNodes[j + 1]? = some sq ∧ env.pubItems[j]? = some x ∧ x.toTerm = it.toTerm) :
    env.pubItems[k]? = some it := by
  obtain ⟨j, x, hjq, hjx, hxt⟩ := hItem
  have hjeq : j + 1 = k + 1 := nodup_getElem?_inj hInv.pubNodesNd hjq hSq
  have : j = k := by omega
  subst this
  rw [PubItem.toTerm_inj hxt] at hjx
  exact hjx

private theorem take_succ_eq_append_getElem {α : Type} {xs : List α} {k : Nat} {x : α}
    (h : xs[k]? = some x) : xs.take (k + 1) = xs.take k ++ [x] :=
  List.take_succ_eq_append_getElem (List.getElem?_eq_some_iff.mp h).1 |>.trans (by
    congr 1; congr 1
    have hlt := (List.getElem?_eq_some_iff.mp h).1
    rw [List.getElem?_eq_getElem hlt] at h
    exact Option.some.inj h)

private def mm0StoreHead : String → Prop
  | "sort-def" | "sort-pure" | "sort-strict" | "sort-prov" | "sort-free"
  | "term-args" | "term-ret" | "term-vis" | "def-body"
  | "thm-decl" | "thm-vis"
  | "pub-inited" | "pub-at" | "pub-past" | "pub-link" | "pub-item"
  | "spec-at" | "spec-past" => True
  | _ => False

private theorem storeOk_of_nonHead {env : MM0Env} {store : TTerm → Prop}
    (hS : StoreOk env store) {a : TTerm}
    (hNo : ∀ hd x y, mm0StoreHead hd → a ≠ .app hd [x, y]) :
    ¬ store a := by
  intro ha
  have hm := (hS a).mp ha
  cases a with
  | app s args =>
      cases args with
      | cons x r1 =>
          cases r1 with
          | cons y r2 =>
              cases r2 with
              | nil =>
                  by_cases h : mm0StoreHead s
                  · exact hNo s x y h rfl
                  · unfold mm0StoreHead at h
                    split at hm <;> simp_all
              | cons _ _ => simp at hm
          | nil => simp at hm
      | nil => simp at hm
  | _ => exact hm

private theorem storeOk_addFacts_intro {env env' : MM0Env} {store : TTerm → Prop}
    {fs : List TTerm} (hS : StoreOk env store)
    (hFs : ∀ f ∈ fs, ∃ hd x y, f = .app hd [x, y] ∧ mm0StoreHead hd)
    (hSortDef : ∀ x y, (store (.app "sort-def" [x, y]) ∨ .app "sort-def" [x, y] ∈ fs) ↔
      (∃ r ∈ env'.sorts, r.name = x) ∧ y = .app "ok" [])
    (hSortPure : ∀ x y, (store (.app "sort-pure" [x, y]) ∨ .app "sort-pure" [x, y] ∈ fs) ↔
      ∃ r ∈ env'.sorts, r.name = x ∧ r.pure = y)
    (hSortStrict : ∀ x y, (store (.app "sort-strict" [x, y]) ∨ .app "sort-strict" [x, y] ∈ fs) ↔
      ∃ r ∈ env'.sorts, r.name = x ∧ r.strict = y)
    (hSortProv : ∀ x y, (store (.app "sort-prov" [x, y]) ∨ .app "sort-prov" [x, y] ∈ fs) ↔
      ∃ r ∈ env'.sorts, r.name = x ∧ r.prov = y)
    (hSortFree : ∀ x y, (store (.app "sort-free" [x, y]) ∨ .app "sort-free" [x, y] ∈ fs) ↔
      ∃ r ∈ env'.sorts, r.name = x ∧ r.free = y)
    (hTermArgs : ∀ x y, (store (.app "term-args" [x, y]) ∨ .app "term-args" [x, y] ∈ fs) ↔
      ∃ r ∈ env'.terms, r.name = x ∧ ofRawCtx r.binders = y)
    (hTermRet : ∀ x y, (store (.app "term-ret" [x, y]) ∨ .app "term-ret" [x, y] ∈ fs) ↔
      ∃ r ∈ env'.terms, r.name = x ∧ y = .app "ret" [r.retSort, ofList r.retDeps])
    (hTermVis : ∀ x y, (store (.app "term-vis" [x, y]) ∨ .app "term-vis" [x, y] ∈ fs) ↔
      ∃ r ∈ env'.terms, r.name = x ∧ visTerm r.isLocal = y)
    (hDefBody : ∀ x y, (store (.app "def-body" [x, y]) ∨ .app "def-body" [x, y] ∈ fs) ↔
      ∃ r ∈ env'.terms, r.name = x ∧
        ∃ dms e, r.body = some (dms, e) ∧ y = .app "dbody" [ofRawCtx dms, e])
    (hThmDecl : ∀ x y, (store (.app "thm-decl" [x, y]) ∨ .app "thm-decl" [x, y] ∈ fs) ↔
      ∃ r ∈ env'.thms, r.name = x ∧
        y = .app "tdecl" [ofRawCtx r.binders, ofList r.hyps, r.concl])
    (hThmVis : ∀ x y, (store (.app "thm-vis" [x, y]) ∨ .app "thm-vis" [x, y] ∈ fs) ↔
      ∃ r ∈ env'.thms, r.name = x ∧ visTerm r.isLocal = y)
    (hPubInited : ∀ x y, (store (.app "pub-inited" [x, y]) ∨ .app "pub-inited" [x, y] ∈ fs) ↔
      env'.inited = true ∧ x = .app "ok" [] ∧ y = .app "ok" [])
    (hPubAt : ∀ x y, (store (.app "pub-at" [x, y]) ∨ .app "pub-at" [x, y] ∈ fs) ↔
      x ∈ env'.pubNodes ∧ y = .app "ok" [])
    (hPubPast : ∀ x y, (store (.app "pub-past" [x, y]) ∨ .app "pub-past" [x, y] ∈ fs) ↔
      x ∈ env'.pubNodes.dropLast ∧ y = .app "ok" [])
    (hPubLink : ∀ x y, (store (.app "pub-link" [x, y]) ∨ .app "pub-link" [x, y] ∈ fs) ↔
      ∃ k : Nat, env'.pubNodes[k]? = some x ∧ env'.pubNodes[k + 1]? = some y)
    (hPubItem : ∀ x y, (store (.app "pub-item" [x, y]) ∨ .app "pub-item" [x, y] ∈ fs) ↔
      ∃ k : Nat, ∃ item : PubItem,
        env'.pubNodes[k + 1]? = some x ∧ env'.pubItems[k]? = some item ∧ item.toTerm = y)
    (hSpecAt : ∀ x y, (store (.app "spec-at" [x, y]) ∨ .app "spec-at" [x, y] ∈ fs) ↔
      env'.inited = true ∧ x ∈ env'.pubNodes.take (env'.specRaw.length + 1) ∧ y = .app "ok" [])
    (hSpecPast : ∀ x y, (store (.app "spec-past" [x, y]) ∨ .app "spec-past" [x, y] ∈ fs) ↔
      env'.inited = true ∧ x ∈ env'.pubNodes.take env'.specRaw.length ∧ y = .app "ok" []) :
    StoreOk env' (addFacts store fs) := by
  intro a
  unfold addFacts
  by_cases h1 : ∃ x y, a = .app "sort-def" [x, y]; · obtain ⟨x, y, rfl⟩ := h1; exact hSortDef x y
  by_cases h2 : ∃ x y, a = .app "sort-pure" [x, y]; · obtain ⟨x, y, rfl⟩ := h2; exact hSortPure x y
  by_cases h3 : ∃ x y, a = .app "sort-strict" [x, y]; · obtain ⟨x, y, rfl⟩ := h3; exact hSortStrict x y
  by_cases h4 : ∃ x y, a = .app "sort-prov" [x, y]; · obtain ⟨x, y, rfl⟩ := h4; exact hSortProv x y
  by_cases h5 : ∃ x y, a = .app "sort-free" [x, y]; · obtain ⟨x, y, rfl⟩ := h5; exact hSortFree x y
  by_cases h6 : ∃ x y, a = .app "term-args" [x, y]; · obtain ⟨x, y, rfl⟩ := h6; exact hTermArgs x y
  by_cases h7 : ∃ x y, a = .app "term-ret" [x, y]; · obtain ⟨x, y, rfl⟩ := h7; exact hTermRet x y
  by_cases h8 : ∃ x y, a = .app "term-vis" [x, y]; · obtain ⟨x, y, rfl⟩ := h8; exact hTermVis x y
  by_cases h9 : ∃ x y, a = .app "def-body" [x, y]; · obtain ⟨x, y, rfl⟩ := h9; exact hDefBody x y
  by_cases h10 : ∃ x y, a = .app "thm-decl" [x, y]; · obtain ⟨x, y, rfl⟩ := h10; exact hThmDecl x y
  by_cases h11 : ∃ x y, a = .app "thm-vis" [x, y]; · obtain ⟨x, y, rfl⟩ := h11; exact hThmVis x y
  by_cases h12 : ∃ x y, a = .app "pub-inited" [x, y]; · obtain ⟨x, y, rfl⟩ := h12; exact hPubInited x y
  by_cases h13 : ∃ x y, a = .app "pub-at" [x, y]; · obtain ⟨x, y, rfl⟩ := h13; exact hPubAt x y
  by_cases h14 : ∃ x y, a = .app "pub-past" [x, y]; · obtain ⟨x, y, rfl⟩ := h14; exact hPubPast x y
  by_cases h15 : ∃ x y, a = .app "pub-link" [x, y]; · obtain ⟨x, y, rfl⟩ := h15; exact hPubLink x y
  by_cases h16 : ∃ x y, a = .app "pub-item" [x, y]; · obtain ⟨x, y, rfl⟩ := h16; exact hPubItem x y
  by_cases h17 : ∃ x y, a = .app "spec-at" [x, y]; · obtain ⟨x, y, rfl⟩ := h17; exact hSpecAt x y
  by_cases h18 : ∃ x y, a = .app "spec-past" [x, y]; · obtain ⟨x, y, rfl⟩ := h18; exact hSpecPast x y
  have hNo : ∀ hd x y, mm0StoreHead hd → a ≠ .app hd [x, y] := by
    intro hd x y hhd heq
    unfold mm0StoreHead at hhd
    split at hhd
    · exact h1 ⟨x, y, heq⟩
    · exact h2 ⟨x, y, heq⟩
    · exact h3 ⟨x, y, heq⟩
    · exact h4 ⟨x, y, heq⟩
    · exact h5 ⟨x, y, heq⟩
    · exact h6 ⟨x, y, heq⟩
    · exact h7 ⟨x, y, heq⟩
    · exact h8 ⟨x, y, heq⟩
    · exact h9 ⟨x, y, heq⟩
    · exact h10 ⟨x, y, heq⟩
    · exact h11 ⟨x, y, heq⟩
    · exact h12 ⟨x, y, heq⟩
    · exact h13 ⟨x, y, heq⟩
    · exact h14 ⟨x, y, heq⟩
    · exact h15 ⟨x, y, heq⟩
    · exact h16 ⟨x, y, heq⟩
    · exact h17 ⟨x, y, heq⟩
    · exact h18 ⟨x, y, heq⟩
    · exact hhd
  constructor
  · rintro (hs | hf)
    · exact absurd hs (storeOk_of_nonHead hS hNo)
    · obtain ⟨hd, x, y, rfl, hhd⟩ := hFs a hf
      exact absurd rfl (hNo hd x y hhd)
  · intro hr
    exact absurd hr (storeOk_of_nonHead (store := fun t => match t with
      | .app "sort-def" [s, v] => (∃ r ∈ env'.sorts, r.name = s) ∧ v = .app "ok" []
      | .app "sort-pure" [s, v] => ∃ r ∈ env'.sorts, r.name = s ∧ r.pure = v
      | .app "sort-strict" [s, v] => ∃ r ∈ env'.sorts, r.name = s ∧ r.strict = v
      | .app "sort-prov" [s, v] => ∃ r ∈ env'.sorts, r.name = s ∧ r.prov = v
      | .app "sort-free" [s, v] => ∃ r ∈ env'.sorts, r.name = s ∧ r.free = v
      | .app "term-args" [c, bs] => ∃ r ∈ env'.terms, r.name = c ∧ ofRawCtx r.binders = bs
      | .app "term-ret" [c, rt] => ∃ r ∈ env'.terms, r.name = c ∧ rt = .app "ret" [r.retSort, ofList r.retDeps]
      | .app "term-vis" [c, vis] => ∃ r ∈ env'.terms, r.name = c ∧ visTerm r.isLocal = vis
      | .app "def-body" [c, db] => ∃ r ∈ env'.terms, r.name = c ∧ ∃ dms e, r.body = some (dms, e) ∧ db = .app "dbody" [ofRawCtx dms, e]
      | .app "thm-decl" [t, td] => ∃ r ∈ env'.thms, r.name = t ∧ td = .app "tdecl" [ofRawCtx r.binders, ofList r.hyps, r.concl]
      | .app "thm-vis" [t, vis] => ∃ r ∈ env'.thms, r.name = t ∧ visTerm r.isLocal = vis
      | .app "pub-inited" [k, v] => env'.inited = true ∧ k = .app "ok" [] ∧ v = .app "ok" []
      | .app "pub-at" [p, v] => p ∈ env'.pubNodes ∧ v = .app "ok" []
      | .app "pub-past" [p, v] => p ∈ env'.pubNodes.dropLast ∧ v = .app "ok" []
      | .app "pub-link" [p, q] => ∃ k : Nat, env'.pubNodes[k]? = some p ∧ env'.pubNodes[k + 1]? = some q
      | .app "pub-item" [q, it] => ∃ k : Nat, ∃ item : PubItem, env'.pubNodes[k + 1]? = some q ∧ env'.pubItems[k]? = some item ∧ item.toTerm = it
      | .app "spec-at" [p, v] => env'.inited = true ∧ p ∈ env'.pubNodes.take (env'.specRaw.length + 1) ∧ v = .app "ok" []
      | .app "spec-past" [p, v] => env'.inited = true ∧ p ∈ env'.pubNodes.take env'.specRaw.length ∧ v = .app "ok" []
      | _ => False) (fun _ => Iff.rfl) hNo)

private theorem row_cons_ok_iff {α : Type} {nm : α → TTerm} {r0 : α} {rs : List α} {x v ok : TTerm} :
    (((∃ r ∈ rs, nm r = x) ∧ v = ok) ∨ (x = nm r0 ∧ v = ok)) ↔
      ((∃ r ∈ r0 :: rs, nm r = x) ∧ v = ok) := by
  constructor
  · rintro (⟨⟨r, hr, h⟩, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨⟨r, .tail _ hr, h⟩, rfl⟩
    · exact ⟨⟨r0, .head _, rfl⟩, rfl⟩
  · rintro ⟨⟨r, hr, h⟩, rfl⟩
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact .inr ⟨h.symm, rfl⟩
    · exact .inl ⟨⟨r, hr', h⟩, rfl⟩

private theorem row_cons_val_iff {α : Type} {nm val : α → TTerm} {r0 : α} {rs : List α} {x v : TTerm} :
    ((∃ r ∈ rs, nm r = x ∧ val r = v) ∨ (x = nm r0 ∧ v = val r0)) ↔
      (∃ r ∈ r0 :: rs, nm r = x ∧ val r = v) := by
  constructor
  · rintro (⟨r, hr, h1, h2⟩ | ⟨rfl, rfl⟩)
    · exact ⟨r, .tail _ hr, h1, h2⟩
    · exact ⟨r0, .head _, rfl, rfl⟩
  · rintro ⟨r, hr, h1, h2⟩
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact .inr ⟨h1.symm, h2.symm⟩
    · exact .inl ⟨r, hr', h1, h2⟩

private theorem row_cons_val_symm_iff {α : Type} {nm val : α → TTerm} {r0 : α} {rs : List α} {x v : TTerm} :
    ((∃ r ∈ rs, nm r = x ∧ v = val r) ∨ (x = nm r0 ∧ v = val r0)) ↔
      (∃ r ∈ r0 :: rs, nm r = x ∧ v = val r) := by
  constructor
  · rintro (⟨r, hr, h1, h2⟩ | ⟨rfl, rfl⟩)
    · exact ⟨r, .tail _ hr, h1, h2⟩
    · exact ⟨r0, .head _, rfl, rfl⟩
  · rintro ⟨r, hr, h1, h2⟩
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact .inr ⟨h1.symm, h2⟩
    · exact .inl ⟨r, hr', h1, h2⟩

private theorem mem_append_ok_iff {xs : List TTerm} {q x v ok : TTerm} :
    ((x ∈ xs ∧ v = ok) ∨ (x = q ∧ v = ok)) ↔ (x ∈ xs ++ [q] ∧ v = ok) := by
  constructor
  · rintro (⟨h, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨List.mem_append_left _ h, rfl⟩
    · exact ⟨List.mem_append_right _ List.mem_cons_self, rfl⟩
  · rintro ⟨h, rfl⟩
    rcases List.mem_append.mp h with h1 | h2
    · exact .inl ⟨h1, rfl⟩
    · simp only [List.mem_singleton] at h2; exact .inr ⟨h2, rfl⟩

private theorem defBody_cons_some_iff {r0 : TermRow} {rs : List TermRow}
    {dms0 : List RawBinder} {e0 x y : TTerm} (hb0 : r0.body = some (dms0, e0)) :
    ((∃ r ∈ rs, r.name = x ∧ ∃ dms e, r.body = some (dms, e) ∧ y = .app "dbody" [ofRawCtx dms, e]) ∨
      (x = r0.name ∧ y = .app "dbody" [ofRawCtx dms0, e0])) ↔
      (∃ r ∈ r0 :: rs, r.name = x ∧ ∃ dms e, r.body = some (dms, e) ∧ y = .app "dbody" [ofRawCtx dms, e]) := by
  constructor
  · rintro (⟨r, hr, h1, h2⟩ | ⟨rfl, rfl⟩)
    · exact ⟨r, .tail _ hr, h1, h2⟩
    · exact ⟨r0, .head _, rfl, dms0, e0, hb0, rfl⟩
  · rintro ⟨r, hr, h1, dms, e, hb, hy⟩
    rcases List.mem_cons.mp hr with rfl | hr'
    · rw [hb0, Option.some.injEq] at hb; rcases hb with ⟨rfl, rfl⟩
      exact .inr ⟨h1.symm, hy⟩
    · exact .inl ⟨r, hr', h1, dms, e, hb, hy⟩

local macro "st_red" hS:Lean.Parser.Tactic.rwRule : tactic =>
  `(tactic| (intro x y; rw [$hS]; simp only [List.mem_cons, List.not_mem_nil,
    TCalcSpec.Term.app.injEq, List.cons.injEq, String.reduceEq,
    false_and, and_false, or_false, false_or, and_true, true_and]))

local macro "st_same" hS:Lean.Parser.Tactic.rwRule : tactic =>
  `(tactic| (st_red $hS; rfl))

/-- Helper preserving `EnvInv` and `StoreOk` on every `mm0/spec-*` step once matching is
    established at index `env.specRaw.length`. -/
private theorem specStep_preserves {env : MM0Env} {store : TTerm → Prop}
    {sp sq : TTerm} {raw : RawSpecEntry}
    (hInv : EnvInv env) (hS : StoreOk env store)
    (hInit : env.inited = true)
    (hSp : env.pubNodes[env.specRaw.length]? = some sp)
    (hLt : env.specRaw.length < env.pubItems.length)
    (hSq : env.pubNodes[env.specRaw.length + 1]? = some sq)
    (hRawNd : raw.bindersNodup)
    (hMatch : ∀ adm, env.pubAdmissions[env.specRaw.length]? = some adm →
      ∃ se, raw.toSpecEntry? = some se ∧ SpecEntryMatchesAlpha se adm) :
    let env' : MM0Env := { env with specRaw := env.specRaw ++ [raw] }
    EnvInv env' ∧ StoreOk env' (addFacts store [
      .app "spec-past" [sp, .app "ok" []],
      .app "spec-at" [sq, .app "ok" []]]) := by
  intro env'
  have hTake1 : env.pubNodes.take (env.specRaw.length + 1) =
      env.pubNodes.take env.specRaw.length ++ [sp] := take_succ_eq_append_getElem hSp
  have hTake2 : env.pubNodes.take (env.specRaw.length + 2) =
      env.pubNodes.take (env.specRaw.length + 1) ++ [sq] := take_succ_eq_append_getElem hSq
  refine ⟨{
    sortNamesNd := hInv.sortNamesNd
    termNamesNd := hInv.termNamesNd
    thmNamesNd := hInv.thmNamesNd
    uninitEmpty := fun hf => by simp [env', hInit] at hf
    pubNodesNd := hInv.pubNodesNd
    pubLen := hInv.pubLen
    pubHead := hInv.pubHead
    specLe := by simp [env']; omega
    termsWf := hInv.termsWf
    thmsWf := hInv.thmsWf
    runs := hInv.runs
    auxLocal := hInv.auxLocal
    pubCorr := hInv.pubCorr
    axiomKeysNd := hInv.axiomKeysNd
    axiomRowsComplete := hInv.axiomRowsComplete
    axiomRowsSound := hInv.axiomRowsSound
    thmJustified := hInv.thmJustified
    thmNoDummyJust := hInv.thmNoDummyJust
    specBindersNd := fun e he => by
      simp only [env', List.mem_append, List.mem_singleton] at he
      rcases he with h1 | rfl
      · exact hInv.specBindersNd e h1
      · exact hRawNd
    specPrefix := fun k raw' adm hraw hadm => by
      simp only [env'] at hraw
      by_cases hk : k < env.specRaw.length
      · rw [List.getElem?_append_left hk] at hraw
        exact hInv.specPrefix k raw' adm hraw hadm
      · have hlt' := (List.getElem?_eq_some_iff.mp hraw).1
        simp only [List.length_append, List.length_singleton] at hlt'
        have hkeq : k = env.specRaw.length := by omega
        subst hkeq
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at hraw
        subst hraw
        exact hMatch adm hadm
  }, ?_⟩
  refine storeOk_addFacts_intro hS ?_
    (by st_same hS) (by st_same hS) (by st_same hS) (by st_same hS) (by st_same hS)
    (by st_same hS) (by st_same hS) (by st_same hS) (by st_same hS)
    (by st_same hS) (by st_same hS)
    (by st_same hS) (by st_same hS) (by st_same hS) (by st_same hS) (by st_same hS) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> exact ⟨_, _, _, rfl, trivial⟩
  · st_red hS
    simp only [env', List.length_append, List.length_singleton, hTake2, List.mem_append,
      List.mem_singleton]
    constructor
    · rintro (⟨hi, hm, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hi, .inl hm, rfl⟩
      · exact ⟨hInit, .inr rfl, rfl⟩
    · rintro ⟨hi, hm | rfl, rfl⟩
      · exact .inl ⟨hi, hm, rfl⟩
      · exact .inr ⟨rfl, rfl⟩
  · st_red hS
    simp only [env', List.length_append, List.length_singleton, hTake1, List.mem_append,
      List.mem_singleton]
    constructor
    · rintro (⟨hi, hm, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hi, .inl hm, rfl⟩
      · exact ⟨hInit, .inr rfl, rfl⟩
    · rintro ⟨hi, hm | rfl, rfl⟩
      · exact .inl ⟨hi, hm, rfl⟩
      · exact .inr ⟨rfl, rfl⟩

private theorem mm0AdmitStep_none_preserves_inv {env : MM0Env} {store store' : TTerm → Prop}
    (hInv : EnvInv env) (hS : StoreOk env store)
    (hStep : MM0AdmitStep store none store') :
    ∃ env', EnvInv env' ∧ StoreOk env' store' ∧ env'.specRaw = env.specRaw := by
  cases hStep with
  | begin hAbs =>
      have hUninit : env.inited = false := by
        cases hi : env.inited with
        | false => rfl
        | true =>
            exact absurd ((hS (.app "pub-inited" [.app "ok" [], .app "ok" []])).mpr ⟨hi, rfl, rfl⟩)
              (hAbs (.app "ok" []))
      obtain ⟨hs, ht, hk, hpn, hpi, hd, hsr⟩ := hInv.uninitEmpty hUninit
      let env' : MM0Env := {
        inited := true, sorts := [], terms := [], thms := [],
        pubNodes := [.app "p0" []], pubItems := [], decls := [], specRaw := [] }
      refine ⟨env', ?_, ?_, by simp [env', hsr]⟩
      · exact {
          sortNamesNd := List.nodup_nil
          termNamesNd := List.nodup_nil
          thmNamesNd := List.nodup_nil
          uninitEmpty := fun h => by cases h
          pubNodesNd := List.nodup_singleton _
          pubLen := fun _ => rfl
          pubHead := fun _ => rfl
          specLe := Nat.le_refl 0
          termsWf := fun _ h => by cases h
          thmsWf := fun _ h => by cases h
          runs := .nil {}
          auxLocal := fun _ h => by cases h
          pubCorr := .nil
          axiomKeysNd := List.nodup_nil
          axiomRowsComplete := fun _ h => by cases h
          axiomRowsSound := fun _ _ h => by cases h
          thmJustified := fun _ h => by cases h
          thmNoDummyJust := fun _ _ h => by cases h
          specBindersNd := fun _ h => by cases h
          specPrefix := fun _ _ _ h => by simp [env'] at h }
      · refine storeOk_addFacts_intro hS ?_
          (by st_red hS; simp [hs, env']) (by st_red hS; simp [hs, env'])
          (by st_red hS; simp [hs, env']) (by st_red hS; simp [hs, env'])
          (by st_red hS; simp [hs, env'])
          (by st_red hS; simp [ht, env']) (by st_red hS; simp [ht, env'])
          (by st_red hS; simp [ht, env']) (by st_red hS; simp [ht, env'])
          (by st_red hS; simp [hk, env']) (by st_red hS; simp [hk, env'])
          (by st_red hS; simp [hUninit, env'])
          (by st_red hS; simp [hpn, env'])
          (by st_red hS; simp [hpn, env'])
          (by st_red hS; simp [hpn, env'])
          (by st_red hS; simp [hpn, hpi, env'])
          (by st_red hS; simp [hUninit, env'])
          (by st_red hS; simp [hUninit, env'])
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl <;> exact ⟨_, _, _, rfl, trivial⟩
  | @sort pp pq s pure strict prov free hAt hNotPast hFreshPq hFreshS =>
      obtain ⟨hppMem, _⟩ := (hS _).mp hAt
      have hInit := env_inited_of_pubAt hInv hppMem
      have hLen := hInv.pubLen hInit
      have hNotDrop : pp ∉ env.pubNodes.dropLast := fun hm =>
        hNotPast (.app "ok" []) ((hS _).mpr ⟨hm, rfl⟩)
      have hLast : env.pubNodes[env.pubItems.length]? = some pp :=
        (mem_not_mem_dropLast_iff hInv.pubNodesNd hLen).mp ⟨hppMem, hNotDrop⟩
      have hPqNot : pq ∉ env.pubNodes := fun hm =>
        hFreshPq (.app "ok" []) ((hS _).mpr ⟨hm, rfl⟩)
      have hSNot : ∀ r ∈ env.sorts, r.name ≠ s := fun r hr heq =>
        hFreshS (.app "ok" []) ((hS _).mpr ⟨⟨r, hr, heq⟩, rfl⟩)
      let row : SortRow := ⟨s, pure, strict, prov, free⟩
      let adm : Admission := .sort (encTermNat s) row.toInfo
      let it : PubItem := ⟨.sort, s⟩
      let env' : MM0Env := {
        env with
        sorts := row :: env.sorts
        pubNodes := env.pubNodes ++ [pq]
        pubItems := env.pubItems ++ [it]
        decls := env.decls ++ [⟨adm, false⟩] }
      have hThStep : Theory.Step env.toTheory adm env'.toTheory :=
        .intro (.sort (hInv.sortSig_none_of_absent hSNot))
      have hExt := hThStep.extends
      have hChain := pubNodes_append_helpers hInv.pubNodesNd hLen hLast hPqNot (item := it)
      have hPubAdm : env'.pubAdmissions = env.pubAdmissions ++ [adm] := by
        simp [env', MM0Env.pubAdmissions, List.filter_append]
      have hAxEq : env'.axiomRows = env.axiomRows := by
        simp [env', MM0Env.axiomRows, declarationAxioms_append,
              SpecificationAdmission.declarationAxioms, adm]
      refine ⟨env', ?_, ?_, rfl⟩
      · exact {
          sortNamesNd := List.nodup_cons.mpr ⟨fun hm => by
            obtain ⟨r, hr, heq⟩ := List.mem_map.mp hm; exact hSNot r hr heq, hInv.sortNamesNd⟩
          termNamesNd := hInv.termNamesNd
          thmNamesNd := hInv.thmNamesNd
          uninitEmpty := fun hf => by simp [env', hInit] at hf
          pubNodesNd := hChain.1
          pubLen := fun _ => by simp [env', hLen]
          pubHead := fun _ => by
            simp only [env']
            rw [List.getElem?_append_left (by omega)]
            exact hInv.pubHead hInit
          specLe := by simp [env']; have := hInv.specLe; omega
          termsWf := hInv.termsWf
          thmsWf := hInv.thmsWf
          runs := by
            simp only [env', List.map_append, List.map_cons, List.map_nil]
            exact hInv.runs.append (.cons hThStep (.nil _))
          auxLocal := fun d hd hloc => by
            simp only [env', List.mem_append, List.mem_singleton] at hd
            rcases hd with h1 | rfl
            · exact hInv.auxLocal d h1 hloc
            · cases hloc
          pubCorr := by
            dsimp only [env']
            rw [hPubAdm]
            exact forall₂_append
              (hInv.pubCorr.imp fun _ _ hm =>
                pubItemMatches_mono (e1 := env) (e2 := env') (fun _ h => List.mem_cons_of_mem _ h)
                  (fun _ h => h) (fun _ h => h) hm)
              (.cons ⟨row, List.mem_cons_self, rfl, rfl, rfl⟩ .nil)
          axiomKeysNd := hAxEq ▸ hInv.axiomKeysNd
          axiomRowsComplete := fun r hr hax => by
            simpa [MM0Env.axiomSig, hAxEq] using hInv.axiomRowsComplete r hr hax
          axiomRowsSound := fun k d hd => by
            rw [show env'.axiomSig = env.axiomSig by funext q; simp [MM0Env.axiomSig, hAxEq]] at hd
            exact hInv.axiomRowsSound k d hd
          thmJustified := fun r hr hax => by
            obtain ⟨ds, hds, hder⟩ := hInv.thmJustified r hr hax
            refine ⟨ds, fun s0 hs0 => ?_, ?_⟩
            · obtain ⟨info, hso, hns, hnf⟩ := hds s0 hs0
              exact ⟨info, hExt.sorts _ _ hso, hns, hnf⟩
            · exact hder.extendSignatures hExt.terms hExt.definitions
                (fun q _ hq => by simpa [MM0Env.axiomSig, hAxEq] using hq)
          thmNoDummyJust := fun hnd r hr hax => by
            exact (hInv.thmNoDummyJust hnd r hr hax).extendSignatures hExt.terms hExt.definitions
              (fun q _ hq => by simpa [MM0Env.axiomSig, hAxEq] using hq)
          specBindersNd := hInv.specBindersNd
          specPrefix := fun k raw adm' hraw hadm => by
            dsimp only [env'] at hraw
            rw [hPubAdm, List.getElem?_append_left] at hadm
            · exact hInv.specPrefix k raw adm' hraw hadm
            · have hk := (List.getElem?_eq_some_iff.mp hraw).1
              have hcl := hInv.pubCorr.length_eq
              have := hInv.specLe; omega }
      · have hTake1 : (env.pubNodes ++ [pq]).take (env.specRaw.length + 1) =
            env.pubNodes.take (env.specRaw.length + 1) :=
          List.take_append_of_le_length (by have := hInv.specLe; omega)
        have hTake0 : (env.pubNodes ++ [pq]).take env.specRaw.length =
            env.pubNodes.take env.specRaw.length :=
          List.take_append_of_le_length (by have := hInv.specLe; omega)
        have hDrop : env.pubNodes = env.pubNodes.dropLast ++ [pp] :=
          list_eq_dropLast_concat hLen hLast
        refine storeOk_addFacts_intro hS ?_
          (by st_red hS; exact row_cons_ok_iff (nm := SortRow.name) (r0 := row))
          (by st_red hS; exact row_cons_val_iff (nm := SortRow.name) (val := SortRow.pure) (r0 := row))
          (by st_red hS; exact row_cons_val_iff (nm := SortRow.name) (val := SortRow.strict) (r0 := row))
          (by st_red hS; exact row_cons_val_iff (nm := SortRow.name) (val := SortRow.prov) (r0 := row))
          (by st_red hS; exact row_cons_val_iff (nm := SortRow.name) (val := SortRow.free) (r0 := row))
          (by st_same hS) (by st_same hS) (by st_same hS) (by st_same hS)
          (by st_same hS) (by st_same hS)
          (by st_same hS)
          (by st_red hS; exact mem_append_ok_iff)
          (by st_red hS; rw [show env'.pubNodes.dropLast = env.pubNodes from hChain.2.1]; (conv => rhs; rw [hDrop]); exact mem_append_ok_iff)
          (by st_red hS; exact (hChain.2.2.1 _ _).symm)
          (by st_red hS; exact (hChain.2.2.2 _ _).symm)
          (by st_red hS; simp only [env', hTake1])
          (by st_red hS; simp only [env', hTake0])
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨_, _, _, rfl, trivial⟩
  | @term pp pq c bs rs bnds rdeps hAt hNotPast hFreshPq hFreshC hWfD hPure hBndsD hSubD =>
      obtain ⟨hppMem, _⟩ := (hS _).mp hAt
      have hInit := env_inited_of_pubAt hInv hppMem
      have hLen := hInv.pubLen hInit
      have hLast : env.pubNodes[env.pubItems.length]? = some pp :=
        (mem_not_mem_dropLast_iff hInv.pubNodesNd hLen).mp
          ⟨hppMem, fun hm => hNotPast (.app "ok" []) ((hS _).mpr ⟨hm, rfl⟩)⟩
      have hPqNot : pq ∉ env.pubNodes := fun hm =>
        hFreshPq (.app "ok" []) ((hS _).mpr ⟨hm, rfl⟩)
      have hCNot : ∀ r ∈ env.terms, r.name ≠ c := fun r hr heq =>
        hFreshC (.app "ret" [r.retSort, ofList r.retDeps]) ((hS _).mpr ⟨r, hr, heq, rfl⟩)
      obtain ⟨rbs, hrbs, hWfRel⟩ := mm0Kernel_sound hInv hS hWfD [] [] rfl rfl
      obtain ⟨hCtxWf, hNd, hRegIn⟩ := wfCtxRel_wellFormed hWfRel
      obtain ⟨sr, hsm, hsnm, hspure⟩ := (hS _).mp hPure
      have hBndsL : toList? bnds = some (rawCtxBounds rbs) :=
        mm0Kernel_sound hInv hS hBndsD rbs hrbs
      obtain ⟨rdL, hrdL, hSubFn⟩ := mm0Kernel_sound hInv hS hSubD
      have hSubB : ∀ d ∈ rdL, d ∈ rawCtxBounds rbs := hSubFn (rawCtxBounds rbs) hBndsL
      let row : TermRow := ⟨c, rbs, rs, rdL, false, none⟩
      let adm : Admission := .term (encTermNat c) row.toTermDecl
      let it : PubItem := ⟨.term, c⟩
      let env' : MM0Env := {
        env with
        terms := row :: env.terms
        pubNodes := env.pubNodes ++ [pq]
        pubItems := env.pubItems ++ [it]
        decls := env.decls ++ [⟨adm, false⟩] }
      have hTermAdm : TermDecl.Admissible env.toTheory.sortSignature row.toTermDecl :=
        ⟨hCtxWf, ⟨sr.toInfo, by dsimp only [TermRow.toTermDecl, row]; rw [← hsnm]; exact hInv.sortSig_of_mem hsm,
          (toSortInfo_pure_false_iff _ _ _ _).mpr hspure⟩,
          rdeps_bound_of_sub_bounds hNd hSubB⟩
      have hThStep : Theory.Step env.toTheory adm env'.toTheory := by
        have hIns : adm.insert env.toTheory = env'.toTheory := by
          simp [adm, Admission.insert, env', MM0Env.toTheory, row, TermRow.toDefBody?]
        rw [← hIns]
        exact .intro (.term (hInv.termSig_none_of_absent hCNot) hTermAdm)
      have hExt := hThStep.extends
      have hChain := pubNodes_append_helpers hInv.pubNodesNd hLen hLast hPqNot (item := it)
      have hPubAdm : env'.pubAdmissions = env.pubAdmissions ++ [adm] := by
        simp [env', MM0Env.pubAdmissions, List.filter_append]
      have hAxEq : env'.axiomRows = env.axiomRows := by
        simp [env', MM0Env.axiomRows, declarationAxioms_append,
              SpecificationAdmission.declarationAxioms, adm]
      refine ⟨env', ?_, ?_, rfl⟩
      · exact {
          sortNamesNd := hInv.sortNamesNd
          termNamesNd := List.nodup_cons.mpr ⟨fun hm => by
            obtain ⟨r, hr, heq⟩ := List.mem_map.mp hm; exact hCNot r hr heq, hInv.termNamesNd⟩
          thmNamesNd := hInv.thmNamesNd
          uninitEmpty := fun hf => by simp [env', hInit] at hf
          pubNodesNd := hChain.1
          pubLen := fun _ => by simp [env', hLen]
          pubHead := fun _ => by
            simp only [env']; rw [List.getElem?_append_left (by omega)]; exact hInv.pubHead hInit
          specLe := by simp [env']; have := hInv.specLe; omega
          termsWf := fun r hr => by
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact ⟨hNd, hSubB, hRegIn, fun _ _ h => by cases h⟩
            · exact hInv.termsWf r hr'
          thmsWf := hInv.thmsWf
          runs := by
            simp only [env', List.map_append, List.map_cons, List.map_nil]
            exact hInv.runs.append (.cons hThStep (.nil _))
          auxLocal := fun d hd hloc => by
            simp only [env', List.mem_append, List.mem_singleton] at hd
            rcases hd with h1 | rfl
            · exact hInv.auxLocal d h1 hloc
            · cases hloc
          pubCorr := by
            dsimp only [env']
            rw [hPubAdm]
            exact forall₂_append
              (hInv.pubCorr.imp fun _ _ hm =>
                pubItemMatches_mono (e1 := env) (e2 := env') (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h)
                  (fun _ h => h) hm)
              (.cons ⟨row, List.mem_cons_self, rfl, rfl, rfl, rfl, rfl⟩ .nil)
          axiomKeysNd := hAxEq ▸ hInv.axiomKeysNd
          axiomRowsComplete := fun r hr hax => by
            simpa [MM0Env.axiomSig, hAxEq] using hInv.axiomRowsComplete r hr hax
          axiomRowsSound := fun k d hd => by
            rw [show env'.axiomSig = env.axiomSig by funext q; simp [MM0Env.axiomSig, hAxEq]] at hd
            exact hInv.axiomRowsSound k d hd
          thmJustified := fun r hr hax => by
            obtain ⟨ds, hds, hder⟩ := hInv.thmJustified r hr hax
            refine ⟨ds, hds, ?_⟩
            rw [show env'.axiomSig = env.axiomSig by funext q; simp [MM0Env.axiomSig, hAxEq]]
            exact hder.extendSignatures hExt.terms hExt.definitions (fun _ _ h => h)
          thmNoDummyJust := fun hnd r hr hax => by
            rw [show env'.axiomSig = env.axiomSig by funext q; simp [MM0Env.axiomSig, hAxEq]]
            exact (hInv.thmNoDummyJust hnd r hr hax).extendSignatures
              hExt.terms hExt.definitions (fun _ _ h => h)
          specBindersNd := hInv.specBindersNd
          specPrefix := fun k raw adm' hraw hadm => by
            dsimp only [env'] at hraw
            rw [hPubAdm, List.getElem?_append_left] at hadm
            · exact hInv.specPrefix k raw adm' hraw hadm
            · have hk := (List.getElem?_eq_some_iff.mp hraw).1
              have hcl := hInv.pubCorr.length_eq
              have := hInv.specLe; omega }
      · have hBsEq : bs = ofRawCtx rbs := ofRawCtx_of_toRawCtx? hrbs
        have hRdEq : rdeps = ofList rdL := ofList_of_toList? hrdL
        have hTake1 : (env.pubNodes ++ [pq]).take (env.specRaw.length + 1) =
            env.pubNodes.take (env.specRaw.length + 1) :=
          List.take_append_of_le_length (by have := hInv.specLe; omega)
        have hTake0 : (env.pubNodes ++ [pq]).take env.specRaw.length =
            env.pubNodes.take env.specRaw.length :=
          List.take_append_of_le_length (by have := hInv.specLe; omega)
        have hDrop : env.pubNodes = env.pubNodes.dropLast ++ [pp] :=
          list_eq_dropLast_concat hLen hLast
        refine storeOk_addFacts_intro hS ?_
          (by st_same hS) (by st_same hS) (by st_same hS) (by st_same hS) (by st_same hS)
          (by st_red hS; rw [hBsEq]; exact row_cons_val_iff (nm := TermRow.name) (val := fun r => ofRawCtx r.binders) (r0 := row))
          (by st_red hS; rw [hRdEq]; exact row_cons_val_symm_iff (nm := TermRow.name) (val := fun r => .app "ret" [r.retSort, ofList r.retDeps]) (r0 := row))
          (by st_red hS; exact row_cons_val_iff (nm := TermRow.name) (val := fun r => visTerm r.isLocal) (r0 := row))
          (by st_red hS; simp [env', row])
          (by st_same hS) (by st_same hS)
          (by st_same hS)
          (by st_red hS; exact mem_append_ok_iff)
          (by st_red hS; rw [show env'.pubNodes.dropLast = env.pubNodes from hChain.2.1]; (conv => rhs; rw [hDrop]); exact mem_append_ok_iff)
          (by st_red hS; exact (hChain.2.2.1 _ _).symm)
          (by st_red hS; exact (hChain.2.2.2 _ _).symm)
          (by st_red hS; simp only [env', hTake1])
          (by st_red hS; simp only [env', hTake0])
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨_, _, _, rfl, trivial⟩
  | @defPub pp pq c bs rs names bnds rdeps dms g body
      hAt hNotPast hFreshPq hFreshC hWfD hPure hNamesD hBndsD hSubD hDmsD hAppD hTyD hFvD =>
      obtain ⟨hppMem, _⟩ := (hS _).mp hAt
      have hInit := env_inited_of_pubAt hInv hppMem
      have hLen := hInv.pubLen hInit
      have hLast : env.pubNodes[env.pubItems.length]? = some pp :=
        (mem_not_mem_dropLast_iff hInv.pubNodesNd hLen).mp
          ⟨hppMem, fun hm => hNotPast (.app "ok" []) ((hS _).mpr ⟨hm, rfl⟩)⟩
      have hPqNot : pq ∉ env.pubNodes := fun hm =>
        hFreshPq (.app "ok" []) ((hS _).mpr ⟨hm, rfl⟩)
      have hCNot : ∀ r ∈ env.terms, r.name ≠ c := fun r hr heq =>
        hFreshC (.app "ret" [r.retSort, ofList r.retDeps]) ((hS _).mpr ⟨r, hr, heq, rfl⟩)
      obtain ⟨rbs, hrbs, hWfRel⟩ := mm0Kernel_sound hInv hS hWfD [] [] rfl rfl
      obtain ⟨hCtxWf, hNd, hRegIn⟩ := wfCtxRel_wellFormed hWfRel
      obtain ⟨sr, hsm, hsnm, hspure⟩ := (hS _).mp hPure
      have hNamesL := mm0Kernel_sound hInv hS hNamesD rbs hrbs
      have hBndsL := mm0Kernel_sound hInv hS hBndsD rbs hrbs
      obtain ⟨rdL, hrdL, hSubFn⟩ := mm0Kernel_sound hInv hS hSubD
      have hSubB : ∀ d ∈ rdL, d ∈ rawCtxBounds rbs := hSubFn _ hBndsL
      obtain ⟨dRbs, hdRbs, hDmsRel⟩ := mm0Kernel_sound hInv hS hDmsD _ hNamesL
      obtain ⟨_, _, hAllBnd, hDumSorts⟩ := wfDummiesRel_props hDmsRel
      have hAllNd := nodup_append_of_wfDummies hNd hDmsRel
      obtain ⟨xsApp, hxsApp, happFn⟩ := mm0Kernel_sound hInv hS hAppD
      have hgRbs : toRawCtx? g = some (rbs ++ dRbs) :=
        toRawCtx?_append_eq hrbs hdRbs fun ys hys => ⟨xsApp, hxsApp, happFn ys hys⟩
      obtain ⟨body', hBodyTr, hBodyTy⟩ := mm0Kernel_sound hInv hS hTyD _ hgRbs
      have hFvRel := mm0Kernel_sound hInv hS hFvD _ rdL hgRbs hrdL
      have hCtxApp : toContext (rbs ++ dRbs) =
          toContext rbs ++ (dummySortsOf dRbs).map Binder.bound :=
        toContext_append_dummies hRegIn hAllBnd
      have hDepsBound : ∀ sym d, env.toTheory.termSignature sym = some d → d.DependenciesBound :=
        fun sym d hd => termDecl_dependenciesBound_of_admissible (hInv.theoryWf.terms sym d hd)
      obtain ⟨freeSet, hFreeEval⟩ := hBodyTy.freeVariables_exists hDepsBound
      have hFreeVars := (Preterm.freeVariables_eq_some_iff _ _ _ _).mp hFreeEval
      have hFreeSub : freeSet ⊆ toDepSet (rawCtxNames rbs) rdL := by
        intro k hk
        obtain ⟨v, hv, hvi⟩ := hFvRel body' freeSet hBodyTr hFreeVars k hk
        have hvIn : v ∈ rawCtxNames rbs := rawCtxBounds_sub_names (hSubB v hv)
        obtain ⟨j, hj⟩ := idxOf?_isSome_of_mem hvIn
        have hj' : idxOf? v (rawCtxNames (rbs ++ dRbs)) = some j := by
          rw [rawCtxNames_append]; exact idxOf?_append_left hj
        rw [hvi] at hj'; cases hj'
        exact (mem_toDepSet_iff _ _ _).mpr ⟨v, hv, hj⟩
      let row : TermRow := ⟨c, rbs, rs, rdL, false, some (dRbs, body)⟩
      let dBody : Definition.Body := ⟨dummySortsOf dRbs, body'⟩
      let adm : Admission := .definition (encTermNat c) row.toTermDecl dBody
      let it : PubItem := ⟨.defn, c⟩
      let env' : MM0Env := {
        env with
        terms := row :: env.terms
        pubNodes := env.pubNodes ++ [pq]
        pubItems := env.pubItems ++ [it]
        decls := env.decls ++ [⟨adm, false⟩] }
      have hRowBody : row.toDefBody? = some dBody := by
        simp [row, TermRow.toDefBody?, dBody, toPreterm_of_some (rawCtxNames_append rbs dRbs ▸ hBodyTr)]
      have hTermAdm : TermDecl.Admissible env.toTheory.sortSignature row.toTermDecl :=
        ⟨hCtxWf, ⟨sr.toInfo, by dsimp only [TermRow.toTermDecl, row]; rw [← hsnm]; exact hInv.sortSig_of_mem hsm,
          (toSortInfo_pure_false_iff _ _ _ _).mpr hspure⟩,
          rdeps_bound_of_sub_bounds hNd hSubB⟩
      have hBodyAdm : Definition.AdmissibleBody env.toTheory.sortSignature
          env.toTheory.termSignature row.toTermDecl dBody :=
        ⟨hDumSorts, by simpa [Definition.Body.context, row, TermRow.toTermDecl, dBody, ← hCtxApp] using hBodyTy,
          ⟨freeSet, by simpa [Definition.Body.context, row, TermRow.toTermDecl, dBody, ← hCtxApp] using hFreeVars,
            hFreeSub⟩⟩
      have hThStep : Theory.Step env.toTheory adm env'.toTheory := by
        have hIns : adm.insert env.toTheory = env'.toTheory := by
          simp [adm, Admission.insert, env', MM0Env.toTheory, hRowBody, row]
        rw [← hIns]
        exact .intro (.definition (hInv.termSig_none_of_absent hCNot)
          (hInv.defSig_none_of_absent hCNot) hTermAdm hBodyAdm)
      have hExt := hThStep.extends
      have hChain := pubNodes_append_helpers hInv.pubNodesNd hLen hLast hPqNot (item := it)
      have hPubAdm : env'.pubAdmissions = env.pubAdmissions ++ [adm] := by
        simp [env', MM0Env.pubAdmissions, List.filter_append]
      have hAxEq : env'.axiomRows = env.axiomRows := by
        simp [env', MM0Env.axiomRows, declarationAxioms_append,
              SpecificationAdmission.declarationAxioms, adm]
      refine ⟨env', ?_, ?_, rfl⟩
      · exact {
          sortNamesNd := hInv.sortNamesNd
          termNamesNd := List.nodup_cons.mpr ⟨fun hm => by
            obtain ⟨r, hr, heq⟩ := List.mem_map.mp hm; exact hCNot r hr heq, hInv.termNamesNd⟩
          thmNamesNd := hInv.thmNamesNd
          uninitEmpty := fun hf => by simp [env', hInit] at hf
          pubNodesNd := hChain.1
          pubLen := fun _ => by simp [env', hLen]
          pubHead := fun _ => by
            simp only [env']; rw [List.getElem?_append_left (by omega)]; exact hInv.pubHead hInit
          specLe := by simp [env']; have := hInv.specLe; omega
          termsWf := fun r hr => by
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact ⟨hNd, hSubB, hRegIn, fun d0 e0 h => by
                cases h; exact ⟨hAllNd, hAllBnd, body', hBodyTr⟩⟩
            · exact hInv.termsWf r hr'
          thmsWf := hInv.thmsWf
          runs := by
            simp only [env', List.map_append, List.map_cons, List.map_nil]
            exact hInv.runs.append (.cons hThStep (.nil _))
          auxLocal := fun d hd hloc => by
            simp only [env', List.mem_append, List.mem_singleton] at hd
            rcases hd with h1 | rfl
            · exact hInv.auxLocal d h1 hloc
            · cases hloc
          pubCorr := by
            dsimp only [env']
            rw [hPubAdm]
            exact forall₂_append
              (hInv.pubCorr.imp fun _ _ hm =>
                pubItemMatches_mono (e1 := env) (e2 := env') (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h)
                  (fun _ h => h) hm)
              (.cons ⟨row, List.mem_cons_self, rfl, rfl, rfl, rfl, hRowBody⟩ .nil)
          axiomKeysNd := hAxEq ▸ hInv.axiomKeysNd
          axiomRowsComplete := fun r hr hax => by
            simpa [MM0Env.axiomSig, hAxEq] using hInv.axiomRowsComplete r hr hax
          axiomRowsSound := fun k d hd => by
            rw [show env'.axiomSig = env.axiomSig by funext q; simp [MM0Env.axiomSig, hAxEq]] at hd
            exact hInv.axiomRowsSound k d hd
          thmJustified := fun r hr hax => by
            obtain ⟨ds, hds, hder⟩ := hInv.thmJustified r hr hax
            refine ⟨ds, hds, ?_⟩
            rw [show env'.axiomSig = env.axiomSig by funext q; simp [MM0Env.axiomSig, hAxEq]]
            exact hder.extendSignatures hExt.terms hExt.definitions (fun _ _ h => h)
          thmNoDummyJust := fun hnd r hr hax => by
            rw [show env'.axiomSig = env.axiomSig by funext q; simp [MM0Env.axiomSig, hAxEq]]
            exact (hInv.thmNoDummyJust hnd r hr hax).extendSignatures
              hExt.terms hExt.definitions (fun _ _ h => h)
          specBindersNd := hInv.specBindersNd
          specPrefix := fun k raw adm' hraw hadm => by
            dsimp only [env'] at hraw
            rw [hPubAdm, List.getElem?_append_left] at hadm
            · exact hInv.specPrefix k raw adm' hraw hadm
            · have hk := (List.getElem?_eq_some_iff.mp hraw).1
              have hcl := hInv.pubCorr.length_eq
              have := hInv.specLe; omega }
      · have hBsEq : bs = ofRawCtx rbs := ofRawCtx_of_toRawCtx? hrbs
        have hRdEq : rdeps = ofList rdL := ofList_of_toList? hrdL
        have hDmEq : dms = ofRawCtx dRbs := ofRawCtx_of_toRawCtx? hdRbs
        have hTake1 : (env.pubNodes ++ [pq]).take (env.specRaw.length + 1) =
            env.pubNodes.take (env.specRaw.length + 1) :=
          List.take_append_of_le_length (by have := hInv.specLe; omega)
        have hTake0 : (env.pubNodes ++ [pq]).take env.specRaw.length =
            env.pubNodes.take env.specRaw.length :=
          List.take_append_of_le_length (by have := hInv.specLe; omega)
        have hDrop : env.pubNodes = env.pubNodes.dropLast ++ [pp] :=
          list_eq_dropLast_concat hLen hLast
        refine storeOk_addFacts_intro hS ?_
          (by st_same hS) (by st_same hS) (by st_same hS) (by st_same hS) (by st_same hS)
          (by st_red hS; rw [hBsEq]; exact row_cons_val_iff (nm := TermRow.name) (val := fun r => ofRawCtx r.binders) (r0 := row))
          (by st_red hS; rw [hRdEq]; exact row_cons_val_symm_iff (nm := TermRow.name) (val := fun r => .app "ret" [r.retSort, ofList r.retDeps]) (r0 := row))
          (by st_red hS; exact row_cons_val_iff (nm := TermRow.name) (val := fun r => visTerm r.isLocal) (r0 := row))
          (by st_red hS; rw [hDmEq]; exact defBody_cons_some_iff (r0 := row) rfl)
          (by st_same hS) (by st_same hS)
          (by st_same hS)
          (by st_red hS; exact mem_append_ok_iff)
          (by st_red hS; rw [show env'.pubNodes.dropLast = env.pubNodes from hChain.2.1]; (conv => rhs; rw [hDrop]); exact mem_append_ok_iff)
          (by st_red hS; exact (hChain.2.2.1 _ _).symm)
          (by st_red hS; exact (hChain.2.2.2 _ _).symm)
          (by st_red hS; simp only [env', hTake1])
          (by st_red hS; simp only [env', hTake0])
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨_, _, _, rfl, trivial⟩
  | @defLocal c bs rs names bnds rdeps dms g body
      hInited hFreshC hWfD hPure hNamesD hBndsD hSubD hDmsD hAppD hTyD hFvD =>
      obtain ⟨hInit, _, _⟩ := (hS _).mp hInited
      have hCNot : ∀ r ∈ env.terms, r.name ≠ c := fun r hr heq =>
        hFreshC (.app "ret" [r.retSort, ofList r.retDeps]) ((hS _).mpr ⟨r, hr, heq, rfl⟩)
      obtain ⟨rbs, hrbs, hWfRel⟩ := mm0Kernel_sound hInv hS hWfD [] [] rfl rfl
      obtain ⟨hCtxWf, hNd, hRegIn⟩ := wfCtxRel_wellFormed hWfRel
      obtain ⟨sr, hsm, hsnm, hspure⟩ := (hS _).mp hPure
      have hNamesL := mm0Kernel_sound hInv hS hNamesD rbs hrbs
      have hBndsL := mm0Kernel_sound hInv hS hBndsD rbs hrbs
      obtain ⟨rdL, hrdL, hSubFn⟩ := mm0Kernel_sound hInv hS hSubD
      have hSubB : ∀ d ∈ rdL, d ∈ rawCtxBounds rbs := hSubFn _ hBndsL
      obtain ⟨dRbs, hdRbs, hDmsRel⟩ := mm0Kernel_sound hInv hS hDmsD _ hNamesL
      obtain ⟨_, _, hAllBnd, hDumSorts⟩ := wfDummiesRel_props hDmsRel
      have hAllNd := nodup_append_of_wfDummies hNd hDmsRel
      obtain ⟨xsApp, hxsApp, happFn⟩ := mm0Kernel_sound hInv hS hAppD
      have hgRbs : toRawCtx? g = some (rbs ++ dRbs) :=
        toRawCtx?_append_eq hrbs hdRbs fun ys hys => ⟨xsApp, hxsApp, happFn ys hys⟩
      obtain ⟨body', hBodyTr, hBodyTy⟩ := mm0Kernel_sound hInv hS hTyD _ hgRbs
      have hFvRel := mm0Kernel_sound hInv hS hFvD _ rdL hgRbs hrdL
      have hCtxApp : toContext (rbs ++ dRbs) =
          toContext rbs ++ (dummySortsOf dRbs).map Binder.bound :=
        toContext_append_dummies hRegIn hAllBnd
      have hDepsBound : ∀ sym d, env.toTheory.termSignature sym = some d → d.DependenciesBound :=
        fun sym d hd => termDecl_dependenciesBound_of_admissible (hInv.theoryWf.terms sym d hd)
      obtain ⟨freeSet, hFreeEval⟩ := hBodyTy.freeVariables_exists hDepsBound
      have hFreeVars := (Preterm.freeVariables_eq_some_iff _ _ _ _).mp hFreeEval
      have hFreeSub : freeSet ⊆ toDepSet (rawCtxNames rbs) rdL := by
        intro k hk
        obtain ⟨v, hv, hvi⟩ := hFvRel body' freeSet hBodyTr hFreeVars k hk
        have hvIn : v ∈ rawCtxNames rbs := rawCtxBounds_sub_names (hSubB v hv)
        obtain ⟨j, hj⟩ := idxOf?_isSome_of_mem hvIn
        have hj' : idxOf? v (rawCtxNames (rbs ++ dRbs)) = some j := by
          rw [rawCtxNames_append]; exact idxOf?_append_left hj
        rw [hvi] at hj'; cases hj'
        exact (mem_toDepSet_iff _ _ _).mpr ⟨v, hv, hj⟩
      let row : TermRow := ⟨c, rbs, rs, rdL, true, some (dRbs, body)⟩
      let dBody : Definition.Body := ⟨dummySortsOf dRbs, body'⟩
      let adm : Admission := .definition (encTermNat c) row.toTermDecl dBody
      let env' : MM0Env := {
        env with
        terms := row :: env.terms
        decls := env.decls ++ [⟨adm, true⟩] }
      have hRowBody : row.toDefBody? = some dBody := by
        simp [row, TermRow.toDefBody?, dBody, toPreterm_of_some (rawCtxNames_append rbs dRbs ▸ hBodyTr)]
      have hTermAdm : TermDecl.Admissible env.toTheory.sortSignature row.toTermDecl :=
        ⟨hCtxWf, ⟨sr.toInfo, by dsimp only [TermRow.toTermDecl, row]; rw [← hsnm]; exact hInv.sortSig_of_mem hsm,
          (toSortInfo_pure_false_iff _ _ _ _).mpr hspure⟩,
          rdeps_bound_of_sub_bounds hNd hSubB⟩
      have hBodyAdm : Definition.AdmissibleBody env.toTheory.sortSignature
          env.toTheory.termSignature row.toTermDecl dBody :=
        ⟨hDumSorts, by simpa [Definition.Body.context, row, TermRow.toTermDecl, dBody, ← hCtxApp] using hBodyTy,
          ⟨freeSet, by simpa [Definition.Body.context, row, TermRow.toTermDecl, dBody, ← hCtxApp] using hFreeVars,
            hFreeSub⟩⟩
      have hThStep : Theory.Step env.toTheory adm env'.toTheory := by
        have hIns : adm.insert env.toTheory = env'.toTheory := by
          simp [adm, Admission.insert, env', MM0Env.toTheory, hRowBody, row]
        rw [← hIns]
        exact .intro (.definition (hInv.termSig_none_of_absent hCNot)
          (hInv.defSig_none_of_absent hCNot) hTermAdm hBodyAdm)
      have hExt := hThStep.extends
      have hPubAdm : env'.pubAdmissions = env.pubAdmissions := by
        simp [env', MM0Env.pubAdmissions, List.filter_append]
      have hAxEq : env'.axiomRows = env.axiomRows := by
        simp [env', MM0Env.axiomRows, declarationAxioms_append,
              SpecificationAdmission.declarationAxioms, adm]
      refine ⟨env', ?_, ?_, rfl⟩
      · exact {
          sortNamesNd := hInv.sortNamesNd
          termNamesNd := List.nodup_cons.mpr ⟨fun hm => by
            obtain ⟨r, hr, heq⟩ := List.mem_map.mp hm; exact hCNot r hr heq, hInv.termNamesNd⟩
          thmNamesNd := hInv.thmNamesNd
          uninitEmpty := fun hf => by simp [env', hInit] at hf
          pubNodesNd := hInv.pubNodesNd
          pubLen := hInv.pubLen
          pubHead := hInv.pubHead
          specLe := hInv.specLe
          termsWf := fun r hr => by
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact ⟨hNd, hSubB, hRegIn, fun d0 e0 h => by
                cases h; exact ⟨hAllNd, hAllBnd, body', hBodyTr⟩⟩
            · exact hInv.termsWf r hr'
          thmsWf := hInv.thmsWf
          runs := by
            simp only [env', List.map_append, List.map_cons, List.map_nil]
            exact hInv.runs.append (.cons hThStep (.nil _))
          auxLocal := fun d hd hloc => by
            simp only [env', List.mem_append, List.mem_singleton] at hd
            rcases hd with h1 | rfl
            · exact hInv.auxLocal d h1 hloc
            · exact .definition _ _ _
          pubCorr := by
            rw [hPubAdm]
            exact hInv.pubCorr.imp fun _ _ hm =>
              pubItemMatches_mono (e1 := env) (e2 := env') (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h)
                (fun _ h => h) hm
          axiomKeysNd := hAxEq ▸ hInv.axiomKeysNd
          axiomRowsComplete := fun r hr hax => by
            simpa [MM0Env.axiomSig, hAxEq] using hInv.axiomRowsComplete r hr hax
          axiomRowsSound := fun k d hd => by
            rw [show env'.axiomSig = env.axiomSig by funext q; simp [MM0Env.axiomSig, hAxEq]] at hd
            exact hInv.axiomRowsSound k d hd
          thmJustified := fun r hr hax => by
            obtain ⟨ds, hds, hder⟩ := hInv.thmJustified r hr hax
            refine ⟨ds, hds, ?_⟩
            rw [show env'.axiomSig = env.axiomSig by funext q; simp [MM0Env.axiomSig, hAxEq]]
            exact hder.extendSignatures hExt.terms hExt.definitions (fun _ _ h => h)
          thmNoDummyJust := fun hnd r hr hax => by
            rw [show env'.axiomSig = env.axiomSig by funext q; simp [MM0Env.axiomSig, hAxEq]]
            exact (hInv.thmNoDummyJust hnd r hr hax).extendSignatures
              hExt.terms hExt.definitions (fun _ _ h => h)
          specBindersNd := hInv.specBindersNd
          specPrefix := fun k raw adm' hraw hadm => by
            rw [hPubAdm] at hadm
            exact hInv.specPrefix k raw adm' hraw hadm }
      · have hBsEq : bs = ofRawCtx rbs := ofRawCtx_of_toRawCtx? hrbs
        have hRdEq : rdeps = ofList rdL := ofList_of_toList? hrdL
        have hDmEq : dms = ofRawCtx dRbs := ofRawCtx_of_toRawCtx? hdRbs
        refine storeOk_addFacts_intro hS ?_
          (by st_same hS) (by st_same hS) (by st_same hS) (by st_same hS) (by st_same hS)
          (by st_red hS; rw [hBsEq]; exact row_cons_val_iff (nm := TermRow.name) (val := fun r => ofRawCtx r.binders) (r0 := row))
          (by st_red hS; rw [hRdEq]; exact row_cons_val_symm_iff (nm := TermRow.name) (val := fun r => .app "ret" [r.retSort, ofList r.retDeps]) (r0 := row))
          (by st_red hS; exact row_cons_val_iff (nm := TermRow.name) (val := fun r => visTerm r.isLocal) (r0 := row))
          (by st_red hS; rw [hDmEq]; exact defBody_cons_some_iff (r0 := row) rfl)
          (by st_same hS) (by st_same hS)
          (by st_same hS) (by st_same hS) (by st_same hS) (by st_same hS) (by st_same hS)
          (by st_same hS) (by st_same hS)
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> exact ⟨_, _, _, rfl, trivial⟩
  | @axiomDecl pp pq t bs hyps concl hAt hNotPast hFreshPq hFreshT hWfD hHypsD hConclD =>
      obtain ⟨hppMem, _⟩ := (hS _).mp hAt
      have hInit := env_inited_of_pubAt hInv hppMem
      have hLen := hInv.pubLen hInit
      have hLast : env.pubNodes[env.pubItems.length]? = some pp :=
        (mem_not_mem_dropLast_iff hInv.pubNodesNd hLen).mp
          ⟨hppMem, fun hm => hNotPast (.app "ok" []) ((hS _).mpr ⟨hm, rfl⟩)⟩
      have hPqNot : pq ∉ env.pubNodes := fun hm =>
        hFreshPq (.app "ok" []) ((hS _).mpr ⟨hm, rfl⟩)
      have hTNot : ∀ r ∈ env.thms, r.name ≠ t := fun r hr heq =>
        hFreshT (.app "tdecl" [ofRawCtx r.binders, ofList r.hyps, r.concl])
          ((hS _).mpr ⟨r, hr, heq, rfl⟩)
      obtain ⟨rbs, hrbs, hWfRel⟩ := mm0Kernel_sound hInv hS hWfD [] [] rfl rfl
      obtain ⟨hCtxWf, hNd, hRegIn⟩ := wfCtxRel_wellFormed hWfRel
      obtain ⟨hypsL, hHypsL, hHypsFn⟩ := mm0Kernel_sound hInv hS hHypsD
      obtain ⟨hyps', hHypsTr, hHypsSt⟩ := hHypsFn rbs hrbs
      obtain ⟨concl', hConclTr, hConclSt⟩ := mm0Kernel_sound hInv hS hConclD rbs hrbs
      let row : ThmRow := ⟨t, rbs, hypsL, concl, false, true, [], .hyp 0⟩
      let adm : Admission := .axiomDecl (encTermNat t) row.toTheoremDecl
      let it : PubItem := ⟨.axiomDecl, t⟩
      let env' : MM0Env := {
        env with
        thms := row :: env.thms
        pubNodes := env.pubNodes ++ [pq]
        pubItems := env.pubItems ++ [it]
        decls := env.decls ++ [⟨adm, false⟩] }
      have hDeclEq : row.toTheoremDecl = ⟨toContext rbs, hyps', concl'⟩ := by
        simp [row, ThmRow.toTheoremDecl, map_toPreterm_of_mapM hHypsTr, toPreterm_of_some hConclTr]
      have hThmAdm : TheoremDecl.Admissible env.toTheory.sortSignature
          env.toTheory.termSignature row.toTheoremDecl := by
        rw [hDeclEq]; exact ⟨hCtxWf, hHypsSt, hConclSt⟩
      have hThStep : Theory.Step env.toTheory adm env'.toTheory :=
        .intro (.axiomDecl (hInv.thmSig_none_of_absent hTNot) hThmAdm)
      have hChain := pubNodes_append_helpers hInv.pubNodesNd hLen hLast hPqNot (item := it)
      have hPubAdm : env'.pubAdmissions = env.pubAdmissions ++ [adm] := by
        simp [env', MM0Env.pubAdmissions, List.filter_append]
      have hAxEq : env'.axiomRows = env.axiomRows ++ [(encTermNat t, row.toTheoremDecl)] := by
        simp [env', MM0Env.axiomRows, declarationAxioms_append,
              SpecificationAdmission.declarationAxioms, adm]
      have hAxFresh : env.axiomRows.lookup (encTermNat t) = none := by
        cases hl : env.axiomRows.lookup (encTermNat t) with
        | none => rfl
        | some d =>
            obtain ⟨r, hr, _, hkeq, _⟩ := hInv.axiomRowsSound _ d hl
            exact absurd (encTermNat_inj hkeq) (hTNot r hr)
      have hAxSigEq : ∀ q, env'.axiomSig q =
          if q = encTermNat t then some row.toTheoremDecl else env.axiomSig q := by
        intro q; unfold MM0Env.axiomSig; rw [hAxEq]
        exact lookup_append_singleton_fresh hAxFresh q
      have hAxExt : ∀ q d, env.axiomSig q = some d → env'.axiomSig q = some d := by
        intro q d hqd
        rw [hAxSigEq q]
        by_cases hqt : q = encTermNat t
        · subst hqt; rw [show env.axiomSig (encTermNat t) = none from hAxFresh] at hqd; cases hqd
        · simp [hqt, hqd]
      refine ⟨env', ?_, ?_, rfl⟩
      · exact {
          sortNamesNd := hInv.sortNamesNd
          termNamesNd := hInv.termNamesNd
          thmNamesNd := List.nodup_cons.mpr ⟨fun hm => by
            obtain ⟨r, hr, heq⟩ := List.mem_map.mp hm; exact hTNot r hr heq, hInv.thmNamesNd⟩
          uninitEmpty := fun hf => by simp [env', hInit] at hf
          pubNodesNd := hChain.1
          pubLen := fun _ => by simp [env', hLen]
          pubHead := fun _ => by
            simp only [env']; rw [List.getElem?_append_left (by omega)]; exact hInv.pubHead hInit
          specLe := by simp [env']; have := hInv.specLe; omega
          termsWf := hInv.termsWf
          thmsWf := fun r hr => by
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact ⟨hNd, hRegIn, ⟨hyps', hHypsTr⟩, ⟨concl', hConclTr⟩, fun _ => rfl⟩
            · exact hInv.thmsWf r hr'
          runs := by
            simp only [env', List.map_append, List.map_cons, List.map_nil]
            exact hInv.runs.append (.cons hThStep (.nil _))
          auxLocal := fun d hd hloc => by
            simp only [env', List.mem_append, List.mem_singleton] at hd
            rcases hd with h1 | rfl
            · exact hInv.auxLocal d h1 hloc
            · cases hloc
          pubCorr := by
            dsimp only [env']
            rw [hPubAdm]
            exact forall₂_append
              (hInv.pubCorr.imp fun _ _ hm =>
                pubItemMatches_mono (e1 := env) (e2 := env') (fun _ h => h) (fun _ h => h)
                  (fun _ h => List.mem_cons_of_mem _ h) hm)
              (.cons ⟨row, List.mem_cons_self, rfl, rfl, rfl, rfl, rfl⟩ .nil)
          axiomKeysNd := by
            rw [hAxEq, List.map_append, List.nodup_append]
            refine ⟨hInv.axiomKeysNd, List.nodup_singleton _, fun x hx y hy heq => ?_⟩
            simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
            subst hy heq
            obtain ⟨⟨k0, d0⟩, hkm, hkf⟩ := List.mem_map.mp hx
            simp only at hkf; subst hkf
            have hSome : ∃ d1, env.axiomRows.lookup (encTermNat t) = some d1 := by
              have go : ∀ (xs : List (Nat × TheoremDecl)),
                  (encTermNat t, d0) ∈ xs → ∃ d1, xs.lookup (encTermNat t) = some d1 := by
                intro xs hmem
                induction xs with
                | nil => cases hmem
                | cons hd rest ih =>
                    rcases hd with ⟨a, b⟩
                    by_cases ha : encTermNat t = a
                    · subst ha; exact ⟨b, by simp⟩
                    · rcases List.mem_cons.mp hmem with h | h
                      · cases h; exact absurd rfl ha
                      · obtain ⟨d1, hd1⟩ := ih h
                        exact ⟨d1, by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr ha, hd1]⟩
              exact go _ hkm
            obtain ⟨d1, hd1⟩ := hSome; rw [hAxFresh] at hd1; cases hd1
          axiomRowsComplete := fun r hr hax => by
            rcases List.mem_cons.mp hr with rfl | hr'
            · simp [hAxSigEq, row]
            · exact hAxExt _ _ (hInv.axiomRowsComplete r hr' hax)
          axiomRowsSound := fun k d hd => by
            rw [hAxSigEq k] at hd
            by_cases hkt : k = encTermNat t
            · subst hkt; simp only [↓reduceIte, Option.some.injEq] at hd; subst hd
              exact ⟨row, List.mem_cons_self, rfl, rfl, rfl⟩
            · simp only [hkt, ↓reduceIte] at hd
              obtain ⟨r, hr, rest⟩ := hInv.axiomRowsSound k d hd
              exact ⟨r, List.mem_cons_of_mem _ hr, rest⟩
          thmJustified := fun r hr hax => by
            rcases List.mem_cons.mp hr with rfl | hr'
            · cases hax
            · obtain ⟨ds, hds, hder⟩ := hInv.thmJustified r hr' hax
              exact ⟨ds, hds, hder.extendSignatures (fun _ _ h => h) (fun _ _ h => h) hAxExt⟩
          thmNoDummyJust := fun hnd r hr hax => by
            rcases List.mem_cons.mp hr with rfl | hr'
            · cases hax
            · exact (hInv.thmNoDummyJust
                (fun x hx hxax => hnd x (List.mem_cons_of_mem _ hx) hxax) r hr' hax).extendSignatures
                (fun _ _ h => h) (fun _ _ h => h) hAxExt
          specBindersNd := hInv.specBindersNd
          specPrefix := fun k raw adm' hraw hadm => by
            dsimp only [env'] at hraw
            rw [hPubAdm, List.getElem?_append_left] at hadm
            · exact hInv.specPrefix k raw adm' hraw hadm
            · have hk := (List.getElem?_eq_some_iff.mp hraw).1
              have hcl := hInv.pubCorr.length_eq
              have := hInv.specLe; omega }
      · have hBsEq : bs = ofRawCtx rbs := ofRawCtx_of_toRawCtx? hrbs
        have hHyEq : hyps = ofList hypsL := ofList_of_toList? hHypsL
        have hTake1 : (env.pubNodes ++ [pq]).take (env.specRaw.length + 1) =
            env.pubNodes.take (env.specRaw.length + 1) :=
          List.take_append_of_le_length (by have := hInv.specLe; omega)
        have hTake0 : (env.pubNodes ++ [pq]).take env.specRaw.length =
            env.pubNodes.take env.specRaw.length :=
          List.take_append_of_le_length (by have := hInv.specLe; omega)
        have hDrop : env.pubNodes = env.pubNodes.dropLast ++ [pp] :=
          list_eq_dropLast_concat hLen hLast
        refine storeOk_addFacts_intro hS ?_
          (by st_same hS) (by st_same hS) (by st_same hS) (by st_same hS) (by st_same hS)
          (by st_same hS) (by st_same hS) (by st_same hS) (by st_same hS)
          (by st_red hS; rw [hBsEq, hHyEq]; exact row_cons_val_symm_iff (nm := ThmRow.name) (val := fun r => .app "tdecl" [ofRawCtx r.binders, ofList r.hyps, r.concl]) (r0 := row))
          (by st_red hS; exact row_cons_val_iff (nm := ThmRow.name) (val := fun r => visTerm r.isLocal) (r0 := row))
          (by st_same hS)
          (by st_red hS; exact mem_append_ok_iff)
          (by st_red hS; rw [show env'.pubNodes.dropLast = env.pubNodes from hChain.2.1]; (conv => rhs; rw [hDrop]); exact mem_append_ok_iff)
          (by st_red hS; exact (hChain.2.2.1 _ _).symm)
          (by st_red hS; exact (hChain.2.2.2 _ _).symm)
          (by st_red hS; simp only [env', hTake1])
          (by st_red hS; simp only [env', hTake0])
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨_, _, _, rfl, trivial⟩
  | @thmPub pp pq t bs h hyps concl names dms g pf
      hAt hNotPast hFreshPq hFreshT hWfD hHCtxD hConclD hNamesD hDmsD hAppD hPrvD =>
      obtain ⟨hppMem, _⟩ := (hS _).mp hAt
      have hInit := env_inited_of_pubAt hInv hppMem
      have hLen := hInv.pubLen hInit
      have hLast : env.pubNodes[env.pubItems.length]? = some pp :=
        (mem_not_mem_dropLast_iff hInv.pubNodesNd hLen).mp
          ⟨hppMem, fun hm => hNotPast (.app "ok" []) ((hS _).mpr ⟨hm, rfl⟩)⟩
      have hPqNot : pq ∉ env.pubNodes := fun hm =>
        hFreshPq (.app "ok" []) ((hS _).mpr ⟨hm, rfl⟩)
      have hTNot : ∀ r ∈ env.thms, r.name ≠ t := fun r hr heq =>
        hFreshT (.app "tdecl" [ofRawCtx r.binders, ofList r.hyps, r.concl])
          ((hS _).mpr ⟨r, hr, heq, rfl⟩)
      obtain ⟨rbs, hrbs, hWfRel⟩ := mm0Kernel_sound hInv hS hWfD [] [] rfl rfl
      obtain ⟨hCtxWf, hNd, hRegIn⟩ := wfCtxRel_wellFormed hWfRel
      obtain ⟨hList, hypsL, hhList, hHypsL, hSndEq, _, _, hHypsFn⟩ :=
        mm0Kernel_sound hInv hS hHCtxD [] rfl
      obtain ⟨hyps', hHypsTr, hHypsSt⟩ := hHypsFn rbs hrbs
      obtain ⟨concl', hConclTr, hConclSt⟩ := mm0Kernel_sound hInv hS hConclD rbs hrbs
      have hNamesL := mm0Kernel_sound hInv hS hNamesD rbs hrbs
      obtain ⟨dRbs, hdRbs, hDmsRel⟩ := mm0Kernel_sound hInv hS hDmsD _ hNamesL
      obtain ⟨_, _, hAllBnd, hDumSorts⟩ := wfDummiesRel_props hDmsRel
      obtain ⟨xsApp, hxsApp, happFn⟩ := mm0Kernel_sound hInv hS hAppD
      have hgRbs : toRawCtx? g = some (rbs ++ dRbs) :=
        toRawCtx?_append_eq hrbs hdRbs fun ys hys => ⟨xsApp, hxsApp, happFn ys hys⟩
      have hHypsExt : (hList.map Prod.snd).mapM (toPreterm? (rawCtxNames (rbs ++ dRbs))) =
          some hyps' := by
        rw [hSndEq, rawCtxNames_append]; exact toPreterm?_list_append_left hHypsTr
      obtain ⟨concl2', hConcl2Tr, hDerExt⟩ :=
        mm0Kernel_sound hInv hS hPrvD _ hList hyps' hgRbs hhList hHypsExt
      have hConclApp : toPreterm? (rawCtxNames (rbs ++ dRbs)) concl = some concl' := by
        rw [rawCtxNames_append]; exact toPreterm?_append_left hConclTr
      rw [hConclApp] at hConcl2Tr; cases hConcl2Tr
      have hCtxApp : toContext (rbs ++ dRbs) =
          toContext rbs ++ (dummySortsOf dRbs).map Binder.bound :=
        toContext_append_dummies hRegIn hAllBnd
      rw [hCtxApp] at hDerExt
      obtain ⟨wit, hWit⟩ := hDerExt.certificate_exists
      let row : ThmRow := ⟨t, rbs, hypsL, concl, false, false, dummySortsOf dRbs, wit⟩
      let adm : Admission := .theoremDecl (encTermNat t) row.toTheoremDecl (dummySortsOf dRbs) wit
      let it : PubItem := ⟨.theoremDecl, t⟩
      let env' : MM0Env := {
        env with
        thms := row :: env.thms
        pubNodes := env.pubNodes ++ [pq]
        pubItems := env.pubItems ++ [it]
        decls := env.decls ++ [⟨adm, false⟩] }
      have hDeclEq : row.toTheoremDecl = ⟨toContext rbs, hyps', concl'⟩ := by
        simp [row, ThmRow.toTheoremDecl, map_toPreterm_of_mapM hHypsTr, toPreterm_of_some hConclTr]
      have hThmAdm : TheoremDecl.Admissible env.toTheory.sortSignature
          env.toTheory.termSignature row.toTheoremDecl := by
        rw [hDeclEq]; exact ⟨hCtxWf, hHypsSt, hConclSt⟩
      have hThStep : Theory.Step env.toTheory adm env'.toTheory :=
        .intro (.theoremDecl (hInv.thmSig_none_of_absent hTNot) hThmAdm hDumSorts
          (by simpa [Admission.proofContext, hDeclEq] using hWit))
      have hGCtxWf : Context.WellFormed env.toTheory.sortSignature
          (toContext rbs ++ (dummySortsOf dRbs).map Binder.bound) :=
        context_wellFormed_append_dummies hCtxWf fun s0 hs0 => by
          obtain ⟨info, hso, hns, _⟩ := hDumSorts s0 hs0; exact ⟨info, hso, hns⟩
      have hJustFn : ∀ idx d, env.toTheory.theoremSignature idx = some d →
          env.axiomSig idx = some d ∨
            ∃ ds : List Nat, (∀ s0 ∈ ds, DummySortOk env.toTheory.sortSignature s0) ∧
              Derives env.toTheory.termSignature env.toTheory.definitionSignature env.axiomSig
                (d.arguments ++ ds.map Binder.bound) d.hypotheses d.conclusion := by
        intro idx d hd
        have go : ∀ (xs : List ThmRow),
            (xs.map fun r => (encTermNat r.name, r.toTheoremDecl)).lookup idx = some d →
            ∃ r ∈ xs, encTermNat r.name = idx ∧ r.toTheoremDecl = d := by
          intro xs hlk
          induction xs with
          | nil => simp at hlk
          | cons hd0 rest ih =>
              by_cases hia : idx = encTermNat hd0.name
              · subst hia; simp only [List.map_cons, List.lookup_cons, beq_self_eq_true,
                  Option.some.injEq] at hlk; subst hlk
                exact ⟨hd0, List.mem_cons_self, rfl, rfl⟩
              · simp only [List.map_cons, List.lookup_cons,
                  beq_eq_false_iff_ne.mpr hia] at hlk
                obtain ⟨r, hr, rest'⟩ := ih hlk
                exact ⟨r, List.mem_cons_of_mem _ hr, rest'⟩
        obtain ⟨r, hr, rfl, rfl⟩ := go env.thms hd
        cases hax : r.isAxiom with
        | true => exact .inl (hInv.axiomRowsComplete r hr hax)
        | false => exact .inr (hInv.thmJustified r hr hax)
      obtain ⟨postDs, hPostOk, hElim⟩ :=
        derives_replaceTheorems_withDummies hInv.theoryWf.theorems hJustFn hGCtxWf hDerExt
      have hChain := pubNodes_append_helpers hInv.pubNodesNd hLen hLast hPqNot (item := it)
      have hPubAdm : env'.pubAdmissions = env.pubAdmissions ++ [adm] := by
        simp [env', MM0Env.pubAdmissions, List.filter_append]
      have hAxEq : env'.axiomRows = env.axiomRows := by
        simp [env', MM0Env.axiomRows, declarationAxioms_append,
              SpecificationAdmission.declarationAxioms, adm]
      refine ⟨env', ?_, ?_, rfl⟩
      · exact {
          sortNamesNd := hInv.sortNamesNd
          termNamesNd := hInv.termNamesNd
          thmNamesNd := List.nodup_cons.mpr ⟨fun hm => by
            obtain ⟨r, hr, heq⟩ := List.mem_map.mp hm; exact hTNot r hr heq, hInv.thmNamesNd⟩
          uninitEmpty := fun hf => by simp [env', hInit] at hf
          pubNodesNd := hChain.1
          pubLen := fun _ => by simp [env', hLen]
          pubHead := fun _ => by
            simp only [env']; rw [List.getElem?_append_left (by omega)]; exact hInv.pubHead hInit
          specLe := by simp [env']; have := hInv.specLe; omega
          termsWf := hInv.termsWf
          thmsWf := fun r hr => by
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact ⟨hNd, hRegIn, ⟨hyps', hHypsTr⟩, ⟨concl', hConclTr⟩, fun h => by cases h⟩
            · exact hInv.thmsWf r hr'
          runs := by
            simp only [env', List.map_append, List.map_cons, List.map_nil]
            exact hInv.runs.append (.cons hThStep (.nil _))
          auxLocal := fun d hd hloc => by
            simp only [env', List.mem_append, List.mem_singleton] at hd
            rcases hd with h1 | rfl
            · exact hInv.auxLocal d h1 hloc
            · cases hloc
          pubCorr := by
            dsimp only [env']
            rw [hPubAdm]
            exact forall₂_append
              (hInv.pubCorr.imp fun _ _ hm =>
                pubItemMatches_mono (e1 := env) (e2 := env') (fun _ h => h) (fun _ h => h)
                  (fun _ h => List.mem_cons_of_mem _ h) hm)
              (.cons ⟨row, List.mem_cons_self, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ .nil)
          axiomKeysNd := hAxEq ▸ hInv.axiomKeysNd
          axiomRowsComplete := fun r hr hax => by
            rcases List.mem_cons.mp hr with rfl | hr'
            · cases hax
            · simpa [MM0Env.axiomSig, hAxEq] using hInv.axiomRowsComplete r hr' hax
          axiomRowsSound := fun k d hd => by
            rw [show env'.axiomSig = env.axiomSig by funext q; simp [MM0Env.axiomSig, hAxEq]] at hd
            obtain ⟨r, hr, rest⟩ := hInv.axiomRowsSound k d hd
            exact ⟨r, List.mem_cons_of_mem _ hr, rest⟩
          thmJustified := fun r hr hax => by
            rcases List.mem_cons.mp hr with rfl | hr'
            · refine ⟨dummySortsOf dRbs ++ postDs, fun s0 hs0 => ?_, ?_⟩
              · rcases List.mem_append.mp hs0 with h1 | h2
                · exact hDumSorts s0 h1
                · exact hPostOk s0 h2
              · rw [hDeclEq, show env'.axiomSig = env.axiomSig by funext q; simp [MM0Env.axiomSig, hAxEq]]
                have hElim' : Derives env.toTheory.termSignature env.toTheory.definitionSignature
                    env.axiomSig (toContext rbs ++ (dummySortsOf dRbs ++ postDs).map Binder.bound)
                    hyps' concl' := by
                  simpa [List.map_append, List.append_assoc] using hElim
                exact hElim'
            · obtain ⟨ds, hds, hder⟩ := hInv.thmJustified r hr' hax
              refine ⟨ds, hds, ?_⟩
              rw [show env'.axiomSig = env.axiomSig by funext q; simp [MM0Env.axiomSig, hAxEq]]
              exact hder
          thmNoDummyJust := fun hnd r hr hax => by
            have hOldNd : ∀ x ∈ env.thms, x.isAxiom = false → x.dummies = [] :=
              fun x hx hxax => hnd x (List.mem_cons_of_mem _ hx) hxax
            rcases List.mem_cons.mp hr with rfl | hr'
            · have hDsNil : dummySortsOf dRbs = [] := hnd row List.mem_cons_self rfl
              have hDer0 : Derives env.toTheory.termSignature env.toTheory.definitionSignature
                  env.toTheory.theoremSignature (toContext rbs) hyps' concl' := by
                simpa [hDsNil] using hDerExt
              have hRep : Derives env.toTheory.termSignature env.toTheory.definitionSignature
                  env.axiomSig (toContext rbs) hyps' concl' := by
                apply hDer0.replaceTheorems
                intro idx d hd
                have go : ∀ (xs : List ThmRow),
                    (xs.map fun x => (encTermNat x.name, x.toTheoremDecl)).lookup idx = some d →
                    ∃ x ∈ xs, encTermNat x.name = idx ∧ x.toTheoremDecl = d := by
                  intro xs hlk
                  induction xs with
                  | nil => simp at hlk
                  | cons hd0 rest ih =>
                      by_cases hia : idx = encTermNat hd0.name
                      · subst hia; simp only [List.map_cons, List.lookup_cons, beq_self_eq_true,
                          Option.some.injEq] at hlk; subst hlk
                        exact ⟨hd0, List.mem_cons_self, rfl, rfl⟩
                      · simp only [List.map_cons, List.lookup_cons,
                          beq_eq_false_iff_ne.mpr hia] at hlk
                        obtain ⟨x, hx, rest'⟩ := ih hlk
                        exact ⟨x, List.mem_cons_of_mem _ hx, rest'⟩
                obtain ⟨x, hx, rfl, rfl⟩ := go env.thms hd
                cases hxax : x.isAxiom with
                | true => exact .inl (hInv.axiomRowsComplete x hx hxax)
                | false => exact .inr (hInv.thmNoDummyJust hOldNd x hx hxax)
              rw [hDeclEq, show env'.axiomSig = env.axiomSig by funext q; simp [MM0Env.axiomSig, hAxEq]]
              exact hRep
            · rw [show env'.axiomSig = env.axiomSig by funext q; simp [MM0Env.axiomSig, hAxEq]]
              exact hInv.thmNoDummyJust hOldNd r hr' hax
          specBindersNd := hInv.specBindersNd
          specPrefix := fun k raw adm' hraw hadm => by
            dsimp only [env'] at hraw
            rw [hPubAdm, List.getElem?_append_left] at hadm
            · exact hInv.specPrefix k raw adm' hraw hadm
            · have hk := (List.getElem?_eq_some_iff.mp hraw).1
              have hcl := hInv.pubCorr.length_eq
              have := hInv.specLe; omega }
      · have hBsEq : bs = ofRawCtx rbs := ofRawCtx_of_toRawCtx? hrbs
        have hHyEq : hyps = ofList hypsL := ofList_of_toList? hHypsL
        have hTake1 : (env.pubNodes ++ [pq]).take (env.specRaw.length + 1) =
            env.pubNodes.take (env.specRaw.length + 1) :=
          List.take_append_of_le_length (by have := hInv.specLe; omega)
        have hTake0 : (env.pubNodes ++ [pq]).take env.specRaw.length =
            env.pubNodes.take env.specRaw.length :=
          List.take_append_of_le_length (by have := hInv.specLe; omega)
        have hDrop : env.pubNodes = env.pubNodes.dropLast ++ [pp] :=
          list_eq_dropLast_concat hLen hLast
        refine storeOk_addFacts_intro hS ?_
          (by st_same hS) (by st_same hS) (by st_same hS) (by st_same hS) (by st_same hS)
          (by st_same hS) (by st_same hS) (by st_same hS) (by st_same hS)
          (by st_red hS; rw [hBsEq, hHyEq]; exact row_cons_val_symm_iff (nm := ThmRow.name) (val := fun r => .app "tdecl" [ofRawCtx r.binders, ofList r.hyps, r.concl]) (r0 := row))
          (by st_red hS; exact row_cons_val_iff (nm := ThmRow.name) (val := fun r => visTerm r.isLocal) (r0 := row))
          (by st_same hS)
          (by st_red hS; exact mem_append_ok_iff)
          (by st_red hS; rw [show env'.pubNodes.dropLast = env.pubNodes from hChain.2.1]; (conv => rhs; rw [hDrop]); exact mem_append_ok_iff)
          (by st_red hS; exact (hChain.2.2.1 _ _).symm)
          (by st_red hS; exact (hChain.2.2.2 _ _).symm)
          (by st_red hS; simp only [env', hTake1])
          (by st_red hS; simp only [env', hTake0])
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨_, _, _, rfl, trivial⟩
  | @thmLocal t bs h hyps concl names dms g pf
      hInited hFreshT hWfD hHCtxD hConclD hNamesD hDmsD hAppD hPrvD =>
      obtain ⟨hInit, _, _⟩ := (hS _).mp hInited
      have hTNot : ∀ r ∈ env.thms, r.name ≠ t := fun r hr heq =>
        hFreshT (.app "tdecl" [ofRawCtx r.binders, ofList r.hyps, r.concl])
          ((hS _).mpr ⟨r, hr, heq, rfl⟩)
      obtain ⟨rbs, hrbs, hWfRel⟩ := mm0Kernel_sound hInv hS hWfD [] [] rfl rfl
      obtain ⟨hCtxWf, hNd, hRegIn⟩ := wfCtxRel_wellFormed hWfRel
      obtain ⟨hList, hypsL, hhList, hHypsL, hSndEq, _, _, hHypsFn⟩ :=
        mm0Kernel_sound hInv hS hHCtxD [] rfl
      obtain ⟨hyps', hHypsTr, hHypsSt⟩ := hHypsFn rbs hrbs
      obtain ⟨concl', hConclTr, hConclSt⟩ := mm0Kernel_sound hInv hS hConclD rbs hrbs
      have hNamesL := mm0Kernel_sound hInv hS hNamesD rbs hrbs
      obtain ⟨dRbs, hdRbs, hDmsRel⟩ := mm0Kernel_sound hInv hS hDmsD _ hNamesL
      obtain ⟨_, _, hAllBnd, hDumSorts⟩ := wfDummiesRel_props hDmsRel
      obtain ⟨xsApp, hxsApp, happFn⟩ := mm0Kernel_sound hInv hS hAppD
      have hgRbs : toRawCtx? g = some (rbs ++ dRbs) :=
        toRawCtx?_append_eq hrbs hdRbs fun ys hys => ⟨xsApp, hxsApp, happFn ys hys⟩
      have hHypsExt : (hList.map Prod.snd).mapM (toPreterm? (rawCtxNames (rbs ++ dRbs))) =
          some hyps' := by
        rw [hSndEq, rawCtxNames_append]; exact toPreterm?_list_append_left hHypsTr
      obtain ⟨concl2', hConcl2Tr, hDerExt⟩ :=
        mm0Kernel_sound hInv hS hPrvD _ hList hyps' hgRbs hhList hHypsExt
      have hConclApp : toPreterm? (rawCtxNames (rbs ++ dRbs)) concl = some concl' := by
        rw [rawCtxNames_append]; exact toPreterm?_append_left hConclTr
      rw [hConclApp] at hConcl2Tr; cases hConcl2Tr
      have hCtxApp : toContext (rbs ++ dRbs) =
          toContext rbs ++ (dummySortsOf dRbs).map Binder.bound :=
        toContext_append_dummies hRegIn hAllBnd
      rw [hCtxApp] at hDerExt
      obtain ⟨wit, hWit⟩ := hDerExt.certificate_exists
      let row : ThmRow := ⟨t, rbs, hypsL, concl, true, false, dummySortsOf dRbs, wit⟩
      let adm : Admission := .theoremDecl (encTermNat t) row.toTheoremDecl (dummySortsOf dRbs) wit
      let env' : MM0Env := {
        env with
        thms := row :: env.thms
        decls := env.decls ++ [⟨adm, true⟩] }
      have hDeclEq : row.toTheoremDecl = ⟨toContext rbs, hyps', concl'⟩ := by
        simp [row, ThmRow.toTheoremDecl, map_toPreterm_of_mapM hHypsTr, toPreterm_of_some hConclTr]
      have hThmAdm : TheoremDecl.Admissible env.toTheory.sortSignature
          env.toTheory.termSignature row.toTheoremDecl := by
        rw [hDeclEq]; exact ⟨hCtxWf, hHypsSt, hConclSt⟩
      have hThStep : Theory.Step env.toTheory adm env'.toTheory :=
        .intro (.theoremDecl (hInv.thmSig_none_of_absent hTNot) hThmAdm hDumSorts
          (by simpa [Admission.proofContext, hDeclEq] using hWit))
      have hGCtxWf : Context.WellFormed env.toTheory.sortSignature
          (toContext rbs ++ (dummySortsOf dRbs).map Binder.bound) :=
        context_wellFormed_append_dummies hCtxWf fun s0 hs0 => by
          obtain ⟨info, hso, hns, _⟩ := hDumSorts s0 hs0; exact ⟨info, hso, hns⟩
      have hJustFn : ∀ idx d, env.toTheory.theoremSignature idx = some d →
          env.axiomSig idx = some d ∨
            ∃ ds : List Nat, (∀ s0 ∈ ds, DummySortOk env.toTheory.sortSignature s0) ∧
              Derives env.toTheory.termSignature env.toTheory.definitionSignature env.axiomSig
                (d.arguments ++ ds.map Binder.bound) d.hypotheses d.conclusion := by
        intro idx d hd
        have go : ∀ (xs : List ThmRow),
            (xs.map fun r => (encTermNat r.name, r.toTheoremDecl)).lookup idx = some d →
            ∃ r ∈ xs, encTermNat r.name = idx ∧ r.toTheoremDecl = d := by
          intro xs hlk
          induction xs with
          | nil => simp at hlk
          | cons hd0 rest ih =>
              by_cases hia : idx = encTermNat hd0.name
              · subst hia; simp only [List.map_cons, List.lookup_cons, beq_self_eq_true,
                  Option.some.injEq] at hlk; subst hlk
                exact ⟨hd0, List.mem_cons_self, rfl, rfl⟩
              · simp only [List.map_cons, List.lookup_cons,
                  beq_eq_false_iff_ne.mpr hia] at hlk
                obtain ⟨r, hr, rest'⟩ := ih hlk
                exact ⟨r, List.mem_cons_of_mem _ hr, rest'⟩
        obtain ⟨r, hr, rfl, rfl⟩ := go env.thms hd
        cases hax : r.isAxiom with
        | true => exact .inl (hInv.axiomRowsComplete r hr hax)
        | false => exact .inr (hInv.thmJustified r hr hax)
      obtain ⟨postDs, hPostOk, hElim⟩ :=
        derives_replaceTheorems_withDummies hInv.theoryWf.theorems hJustFn hGCtxWf hDerExt
      have hPubAdm : env'.pubAdmissions = env.pubAdmissions := by
        simp [env', MM0Env.pubAdmissions, List.filter_append]
      have hAxEq : env'.axiomRows = env.axiomRows := by
        simp [env', MM0Env.axiomRows, declarationAxioms_append,
              SpecificationAdmission.declarationAxioms, adm]
      refine ⟨env', ?_, ?_, rfl⟩
      · exact {
          sortNamesNd := hInv.sortNamesNd
          termNamesNd := hInv.termNamesNd
          thmNamesNd := List.nodup_cons.mpr ⟨fun hm => by
            obtain ⟨r, hr, heq⟩ := List.mem_map.mp hm; exact hTNot r hr heq, hInv.thmNamesNd⟩
          uninitEmpty := fun hf => by simp [env', hInit] at hf
          pubNodesNd := hInv.pubNodesNd
          pubLen := hInv.pubLen
          pubHead := hInv.pubHead
          specLe := hInv.specLe
          termsWf := hInv.termsWf
          thmsWf := fun r hr => by
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact ⟨hNd, hRegIn, ⟨hyps', hHypsTr⟩, ⟨concl', hConclTr⟩, fun h => by cases h⟩
            · exact hInv.thmsWf r hr'
          runs := by
            simp only [env', List.map_append, List.map_cons, List.map_nil]
            exact hInv.runs.append (.cons hThStep (.nil _))
          auxLocal := fun d hd hloc => by
            simp only [env', List.mem_append, List.mem_singleton] at hd
            rcases hd with h1 | rfl
            · exact hInv.auxLocal d h1 hloc
            · exact .theoremDecl _ _ _ _
          pubCorr := by
            rw [hPubAdm]
            exact hInv.pubCorr.imp fun _ _ hm =>
              pubItemMatches_mono (e1 := env) (e2 := env') (fun _ h => h) (fun _ h => h)
                (fun _ h => List.mem_cons_of_mem _ h) hm
          axiomKeysNd := hAxEq ▸ hInv.axiomKeysNd
          axiomRowsComplete := fun r hr hax => by
            rcases List.mem_cons.mp hr with rfl | hr'
            · cases hax
            · simpa [MM0Env.axiomSig, hAxEq] using hInv.axiomRowsComplete r hr' hax
          axiomRowsSound := fun k d hd => by
            rw [show env'.axiomSig = env.axiomSig by funext q; simp [MM0Env.axiomSig, hAxEq]] at hd
            obtain ⟨r, hr, rest⟩ := hInv.axiomRowsSound k d hd
            exact ⟨r, List.mem_cons_of_mem _ hr, rest⟩
          thmJustified := fun r hr hax => by
            rcases List.mem_cons.mp hr with rfl | hr'
            · refine ⟨dummySortsOf dRbs ++ postDs, fun s0 hs0 => ?_, ?_⟩
              · rcases List.mem_append.mp hs0 with h1 | h2
                · exact hDumSorts s0 h1
                · exact hPostOk s0 h2
              · rw [hDeclEq, show env'.axiomSig = env.axiomSig by funext q; simp [MM0Env.axiomSig, hAxEq]]
                have hElim' : Derives env.toTheory.termSignature env.toTheory.definitionSignature
                    env.axiomSig (toContext rbs ++ (dummySortsOf dRbs ++ postDs).map Binder.bound)
                    hyps' concl' := by
                  simpa [List.map_append, List.append_assoc] using hElim
                exact hElim'
            · obtain ⟨ds, hds, hder⟩ := hInv.thmJustified r hr' hax
              refine ⟨ds, hds, ?_⟩
              rw [show env'.axiomSig = env.axiomSig by funext q; simp [MM0Env.axiomSig, hAxEq]]
              exact hder
          thmNoDummyJust := fun hnd r hr hax => by
            have hOldNd : ∀ x ∈ env.thms, x.isAxiom = false → x.dummies = [] :=
              fun x hx hxax => hnd x (List.mem_cons_of_mem _ hx) hxax
            rcases List.mem_cons.mp hr with rfl | hr'
            · have hDsNil : dummySortsOf dRbs = [] := hnd row List.mem_cons_self rfl
              have hDer0 : Derives env.toTheory.termSignature env.toTheory.definitionSignature
                  env.toTheory.theoremSignature (toContext rbs) hyps' concl' := by
                simpa [hDsNil] using hDerExt
              have hRep : Derives env.toTheory.termSignature env.toTheory.definitionSignature
                  env.axiomSig (toContext rbs) hyps' concl' := by
                apply hDer0.replaceTheorems
                intro idx d hd
                have go : ∀ (xs : List ThmRow),
                    (xs.map fun x => (encTermNat x.name, x.toTheoremDecl)).lookup idx = some d →
                    ∃ x ∈ xs, encTermNat x.name = idx ∧ x.toTheoremDecl = d := by
                  intro xs hlk
                  induction xs with
                  | nil => simp at hlk
                  | cons hd0 rest ih =>
                      by_cases hia : idx = encTermNat hd0.name
                      · subst hia; simp only [List.map_cons, List.lookup_cons, beq_self_eq_true,
                          Option.some.injEq] at hlk; subst hlk
                        exact ⟨hd0, List.mem_cons_self, rfl, rfl⟩
                      · simp only [List.map_cons, List.lookup_cons,
                          beq_eq_false_iff_ne.mpr hia] at hlk
                        obtain ⟨x, hx, rest'⟩ := ih hlk
                        exact ⟨x, List.mem_cons_of_mem _ hx, rest'⟩
                obtain ⟨x, hx, rfl, rfl⟩ := go env.thms hd
                cases hxax : x.isAxiom with
                | true => exact .inl (hInv.axiomRowsComplete x hx hxax)
                | false => exact .inr (hInv.thmNoDummyJust hOldNd x hx hxax)
              rw [hDeclEq, show env'.axiomSig = env.axiomSig by funext q; simp [MM0Env.axiomSig, hAxEq]]
              exact hRep
            · rw [show env'.axiomSig = env.axiomSig by funext q; simp [MM0Env.axiomSig, hAxEq]]
              exact hInv.thmNoDummyJust hOldNd r hr' hax
          specBindersNd := hInv.specBindersNd
          specPrefix := fun k raw adm' hraw hadm => by
            rw [hPubAdm] at hadm
            exact hInv.specPrefix k raw adm' hraw hadm }
      · have hBsEq : bs = ofRawCtx rbs := ofRawCtx_of_toRawCtx? hrbs
        have hHyEq : hyps = ofList hypsL := ofList_of_toList? hHypsL
        refine storeOk_addFacts_intro hS ?_
          (by st_same hS) (by st_same hS) (by st_same hS) (by st_same hS) (by st_same hS)
          (by st_same hS) (by st_same hS) (by st_same hS) (by st_same hS)
          (by st_red hS; rw [hBsEq, hHyEq]; exact row_cons_val_symm_iff (nm := ThmRow.name) (val := fun r => .app "tdecl" [ofRawCtx r.binders, ofList r.hyps, r.concl]) (r0 := row))
          (by st_red hS; exact row_cons_val_iff (nm := ThmRow.name) (val := fun r => visTerm r.isLocal) (r0 := row))
          (by st_same hS) (by st_same hS) (by st_same hS) (by st_same hS) (by st_same hS)
          (by st_same hS) (by st_same hS)
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl <;> exact ⟨_, _, _, rfl, trivial⟩
private theorem mm0AdmitStep_spec_preserves_inv {env : MM0Env} {store store' : TTerm → Prop}
    {e : RawSpecEntry}
    (hInv : EnvInv env) (hS : StoreOk env store)
    (hStep : MM0AdmitStep store (some e) store') :
    ∃ env', EnvInv env' ∧ StoreOk env' store' ∧ env'.specRaw = env.specRaw ++ [e] := by
  cases hStep with
  | @specSort sp sq s pure strict prov free
      hAt hNotPast hLink hItem hP hSt hPr hFr =>
      obtain ⟨hInit, hSpMem, _⟩ := (hS _).mp hAt
      have hSp : env.pubNodes[env.specRaw.length]? = some sp :=
        (mem_take_succ_not_take_iff hInv.pubNodesNd (by have := hInv.pubLen hInit; have := hInv.specLe; omega)).mp
          ⟨hSpMem, fun hm => hNotPast (.app "ok" []) ((hS _).mpr ⟨hInit, hm, rfl⟩)⟩
      obtain ⟨hLt, hSq⟩ := specLink_unique hInv hInit hSp ((hS _).mp hLink)
      have hIt : env.pubItems[env.specRaw.length]? = some ⟨.sort, s⟩ :=
        specItem_unique hInv hSq ((hS _).mp hItem)
      obtain ⟨r1, hr1, hn1, hp1⟩ := (hS _).mp hP
      obtain ⟨r2, hr2, hn2, hst2⟩ := (hS _).mp hSt
      obtain ⟨r3, hr3, hn3, hpr3⟩ := (hS _).mp hPr
      obtain ⟨r4, hr4, hn4, hfr4⟩ := (hS _).mp hFr
      have := hInv.sortRow_unique hr1 hr2 (hn1.trans hn2.symm); subst this
      have := hInv.sortRow_unique hr1 hr3 (hn1.trans hn3.symm); subst this
      have := hInv.sortRow_unique hr1 hr4 (hn1.trans hn4.symm); subst this
      obtain ⟨hI', hS'⟩ := specStep_preserves (raw := .sort s pure strict prov free)
        hInv hS hInit hSp hLt hSq trivial (fun adm hadm => by
          have hm := forall₂_getElem? hInv.pubCorr hIt hadm
          cases adm <;> simp only [PubItemMatches] at hm
          obtain ⟨r0, hr0, hn0, rfl, rfl⟩ := hm
          have := hInv.sortRow_unique hr1 hr0 (hn1.trans hn0.symm); subst this
          exact ⟨_, rfl, by subst hp1 hst2 hpr3 hfr4 hn1; exact .sort _ _⟩)
      exact ⟨_, hI', hS', rfl⟩
  | @specTerm sp sq c pbs rs prdeps sbs ren srdeps sRbs srL
      hAt hNotPast hLink hItem hArgs hRet hWfSD hAbD hAvsD hAvrD hsRbs hsrL =>
      obtain ⟨hInit, hSpMem, _⟩ := (hS _).mp hAt
      have hSp : env.pubNodes[env.specRaw.length]? = some sp :=
        (mem_take_succ_not_take_iff hInv.pubNodesNd (by have := hInv.pubLen hInit; have := hInv.specLe; omega)).mp
          ⟨hSpMem, fun hm => hNotPast (.app "ok" []) ((hS _).mpr ⟨hInit, hm, rfl⟩)⟩
      obtain ⟨hLt, hSq⟩ := specLink_unique hInv hInit hSp ((hS _).mp hLink)
      have hIt : env.pubItems[env.specRaw.length]? = some ⟨.term, c⟩ :=
        specItem_unique hInv hSq ((hS _).mp hItem)
      obtain ⟨r1, hr1, hn1, hbs1⟩ := (hS _).mp hArgs
      obtain ⟨r2, hr2, hn2, hrt2⟩ := (hS _).mp hRet
      have := hInv.termRow_unique hr1 hr2 (hn1.trans hn2.symm); subst this
      simp only [TCalcSpec.Term.app.injEq, List.cons.injEq, and_true, true_and] at hrt2
      rcases hrt2 with ⟨hrsEq, hrdEq⟩
      obtain ⟨sRbsW, hsW, hWfS⟩ := mm0Kernel_sound hInv hS hWfSD [] [] rfl rfl
      rw [hsRbs] at hsW; cases hsW
      have hSNd : (rawCtxNames sRbs).Nodup := (wfCtxRel_wellFormed hWfS).2.1
      obtain ⟨sRbs2, pRbs2, renL, hs2, hp2, hrenL, hAbRel⟩ :=
        mm0Kernel_sound hInv hS hAbD [] rfl
      rw [hsRbs] at hs2; cases hs2
      have hpEq : pRbs2 = r1.binders := by
        rw [← hbs1, toRawCtx?_ofRawCtx] at hp2; exact Option.some.inj hp2.symm
      subst hpEq
      obtain ⟨srL2, hsr2, hFwdFn⟩ := mm0Kernel_sound hInv hS hAvsD
      rw [hsrL] at hsr2; cases hsr2
      obtain ⟨prL2, hpr2, hRevFn⟩ := mm0Kernel_sound hInv hS hAvrD
      have hprEq : prL2 = r1.retDeps := by
        rw [hrdEq, toList?_ofList] at hpr2; exact Option.some.inj hpr2.symm
      subst hprEq
      obtain ⟨hI', hS'⟩ := specStep_preserves (raw := .term c sRbs rs srL)
        hInv hS hInit hSp hLt hSq hSNd (fun adm hadm => by
          have hm := forall₂_getElem? hInv.pubCorr hIt hadm
          cases adm <;> simp only [PubItemMatches] at hm
          obtain ⟨r0, hr0, hn0, _, _, rfl, rfl⟩ := hm
          have := hInv.termRow_unique hr1 hr0 (hn1.trans hn0.symm); subst this
          have hPNd := (hInv.termsWf r1 hr1).1
          obtain ⟨hLenEq, hRenEq, hCtxEq⟩ := alphaBinders_sound hSNd hPNd hAbRel
          have hDepEq : toDepSet (rawCtxNames sRbs) srL =
              toDepSet (rawCtxNames r1.binders) r1.retDeps :=
            alphaVars_depSet_eq (by simp [rawCtxNames, hLenEq]) hSNd hPNd hRenEq
              (hFwdFn renL r1.retDeps hrenL (hrdEq ▸ toList?_ofList _))
              (hRevFn renL srL hrenL hsrL)
          refine ⟨_, rfl, ?_⟩
          dsimp only [TermRow.toTermDecl]
          rw [hn1, ← hrsEq, ← hCtxEq, ← hDepEq]
          exact .term _ _)
      exact ⟨_, hI', hS', rfl⟩
  | @specDefAbs sp sq c pbs rs prdeps sbs ren srdeps sRbs srL
      hAt hNotPast hLink hItem hArgs hRet hWfSD hAbD hAvsD hAvrD hsRbs hsrL =>
      obtain ⟨hInit, hSpMem, _⟩ := (hS _).mp hAt
      have hSp : env.pubNodes[env.specRaw.length]? = some sp :=
        (mem_take_succ_not_take_iff hInv.pubNodesNd (by have := hInv.pubLen hInit; have := hInv.specLe; omega)).mp
          ⟨hSpMem, fun hm => hNotPast (.app "ok" []) ((hS _).mpr ⟨hInit, hm, rfl⟩)⟩
      obtain ⟨hLt, hSq⟩ := specLink_unique hInv hInit hSp ((hS _).mp hLink)
      have hIt : env.pubItems[env.specRaw.length]? = some ⟨.defn, c⟩ :=
        specItem_unique hInv hSq ((hS _).mp hItem)
      obtain ⟨r1, hr1, hn1, hbs1⟩ := (hS _).mp hArgs
      obtain ⟨r2, hr2, hn2, hrt2⟩ := (hS _).mp hRet
      have := hInv.termRow_unique hr1 hr2 (hn1.trans hn2.symm); subst this
      simp only [TCalcSpec.Term.app.injEq, List.cons.injEq, and_true, true_and] at hrt2
      rcases hrt2 with ⟨hrsEq, hrdEq⟩
      obtain ⟨sRbsW, hsW, hWfS⟩ := mm0Kernel_sound hInv hS hWfSD [] [] rfl rfl
      rw [hsRbs] at hsW; cases hsW
      have hSNd : (rawCtxNames sRbs).Nodup := (wfCtxRel_wellFormed hWfS).2.1
      obtain ⟨sRbs2, pRbs2, renL, hs2, hp2, hrenL, hAbRel⟩ :=
        mm0Kernel_sound hInv hS hAbD [] rfl
      rw [hsRbs] at hs2; cases hs2
      have hpEq : pRbs2 = r1.binders := by
        rw [← hbs1, toRawCtx?_ofRawCtx] at hp2; exact Option.some.inj hp2.symm
      subst hpEq
      obtain ⟨srL2, hsr2, hFwdFn⟩ := mm0Kernel_sound hInv hS hAvsD
      rw [hsrL] at hsr2; cases hsr2
      obtain ⟨prL2, hpr2, hRevFn⟩ := mm0Kernel_sound hInv hS hAvrD
      have hprEq : prL2 = r1.retDeps := by
        rw [hrdEq, toList?_ofList] at hpr2; exact Option.some.inj hpr2.symm
      subst hprEq
      obtain ⟨hI', hS'⟩ := specStep_preserves (raw := .defAbs c sRbs rs srL)
        hInv hS hInit hSp hLt hSq hSNd (fun adm hadm => by
          have hm := forall₂_getElem? hInv.pubCorr hIt hadm
          cases adm <;> simp only [PubItemMatches] at hm
          obtain ⟨r0, hr0, hn0, _, rfl, rfl, _⟩ := hm
          have := hInv.termRow_unique hr1 hr0 (hn1.trans hn0.symm); subst this
          have hPNd := (hInv.termsWf r1 hr1).1
          obtain ⟨hLenEq, hRenEq, hCtxEq⟩ := alphaBinders_sound hSNd hPNd hAbRel
          have hDepEq : toDepSet (rawCtxNames sRbs) srL =
              toDepSet (rawCtxNames r1.binders) r1.retDeps :=
            alphaVars_depSet_eq (by simp [rawCtxNames, hLenEq]) hSNd hPNd hRenEq
              (hFwdFn renL r1.retDeps hrenL (hrdEq ▸ toList?_ofList _))
              (hRevFn renL srL hrenL hsrL)
          refine ⟨_, rfl, ?_⟩
          dsimp only [TermRow.toTermDecl]
          rw [hn1, ← hrsEq, ← hCtxEq, ← hDepEq]
          exact .defAbs _ _ _)
      exact ⟨_, hI', hS', rfl⟩
  | @specDef sp sq c pbs rs prdeps pdms pbody sbs snames sdms ren srdeps sbody stOut
      sRbs srL sDRbs hAt hNotPast hLink hItem hArgs hRet hDefB hWfSD hNamesSD hWfDmsSD
      hAbD hAvsD hAvrD hAedD hsRbs hsrL hsDRbs =>
      obtain ⟨hInit, hSpMem, _⟩ := (hS _).mp hAt
      have hSp : env.pubNodes[env.specRaw.length]? = some sp :=
        (mem_take_succ_not_take_iff hInv.pubNodesNd (by have := hInv.pubLen hInit; have := hInv.specLe; omega)).mp
          ⟨hSpMem, fun hm => hNotPast (.app "ok" []) ((hS _).mpr ⟨hInit, hm, rfl⟩)⟩
      obtain ⟨hLt, hSq⟩ := specLink_unique hInv hInit hSp ((hS _).mp hLink)
      have hIt : env.pubItems[env.specRaw.length]? = some ⟨.defn, c⟩ :=
        specItem_unique hInv hSq ((hS _).mp hItem)
      obtain ⟨r1, hr1, hn1, hbs1⟩ := (hS _).mp hArgs
      obtain ⟨r2, hr2, hn2, hrt2⟩ := (hS _).mp hRet
      obtain ⟨r3, hr3, hn3, pDRbs, pBodyE, hr3b, hdb3⟩ := (hS _).mp hDefB
      have := hInv.termRow_unique hr1 hr2 (hn1.trans hn2.symm); subst this
      have := hInv.termRow_unique hr1 hr3 (hn1.trans hn3.symm); subst this
      simp only [TCalcSpec.Term.app.injEq, List.cons.injEq, and_true, true_and] at hrt2 hdb3
      rcases hrt2 with ⟨hrsEq, hrdEq⟩
      rcases hdb3 with ⟨hpdmEq, hpbodyEq⟩
      obtain ⟨sRbsW, hsW, hWfS⟩ := mm0Kernel_sound hInv hS hWfSD [] [] rfl rfl
      rw [hsRbs] at hsW; cases hsW
      have hSNd : (rawCtxNames sRbs).Nodup := (wfCtxRel_wellFormed hWfS).2.1
      have hSNamesL : toList? snames = some (rawCtxNames sRbs) :=
        mm0Kernel_sound hInv hS hNamesSD sRbs hsRbs
      obtain ⟨sDRbsW, hsdW, hWfDms⟩ :=
        mm0Kernel_sound hInv hS hWfDmsSD (rawCtxNames sRbs) hSNamesL
      rw [hsDRbs] at hsdW; cases hsdW
      have hSAllNd : (rawCtxNames sRbs ++ rawCtxNames sDRbs).Nodup := by
        rw [← rawCtxNames_append]
        exact nodup_append_of_wfDummies hSNd hWfDms
      have hSDmsBnd : ∀ b ∈ sDRbs, ∃ d s, b = .bound d s :=
        (wfDummiesRel_props hWfDms).2.2.1
      obtain ⟨sRbs2, pRbs2, renL, hs2, hp2, hrenL, hAbRel⟩ :=
        mm0Kernel_sound hInv hS hAbD [] rfl
      rw [hsRbs] at hs2; cases hs2
      have hpEq : pRbs2 = r1.binders := by
        rw [← hbs1, toRawCtx?_ofRawCtx] at hp2; exact Option.some.inj hp2.symm
      subst hpEq
      obtain ⟨srL2, hsr2, hFwdFn⟩ := mm0Kernel_sound hInv hS hAvsD
      rw [hsrL] at hsr2; cases hsr2
      obtain ⟨prL2, hpr2, hRevFn⟩ := mm0Kernel_sound hInv hS hAvrD
      have hprEq : prL2 = r1.retDeps := by
        rw [hrdEq, toList?_ofList] at hpr2; exact Option.some.inj hpr2.symm
      subst hprEq
      obtain ⟨_, _, renL', usedL', _, _, _, hAedRel⟩ :=
        mm0Kernel_sound hInv hS hAedD sDRbs pDRbs ren (.app "nil" [])
          hsDRbs (hpdmEq ▸ toRawCtx?_ofRawCtx _) rfl renL [] hrenL rfl
      obtain ⟨hPAllNd, _, pbody', hPBodyTr⟩ := (hInv.termsWf r1 hr1).2.2.2 pDRbs pBodyE hr3b
      obtain ⟨hI', hS'⟩ := specStep_preserves (raw := .defBody c sRbs rs srL sDRbs sbody)
        hInv hS hInit hSp hLt hSq ⟨hSAllNd, hSDmsBnd⟩ (fun adm hadm => by
          have hm := forall₂_getElem? hInv.pubCorr hIt hadm
          cases adm <;> simp only [PubItemMatches] at hm
          obtain ⟨r0, hr0, hn0, _, rfl, rfl, hBodyEq⟩ := hm
          have := hInv.termRow_unique hr1 hr0 (hn1.trans hn0.symm); subst this
          have hPNd := (hInv.termsWf r1 hr1).1
          obtain ⟨hLenEq, hRenEq, hCtxEq⟩ := alphaBinders_sound hSNd hPNd hAbRel
          have hDepEq : toDepSet (rawCtxNames sRbs) srL =
              toDepSet (rawCtxNames r1.binders) r1.retDeps :=
            alphaVars_depSet_eq (by simp [rawCtxNames, hLenEq]) hSNd hPNd hRenEq
              (hFwdFn renL r1.retDeps hrenL (hrdEq ▸ toList?_ofList _))
              (hRevFn renL srL hrenL hsrL)
          have hPBodyTr' : toPreterm? (rawCtxNames r1.binders ++ rawCtxNames pDRbs) pbody =
              some pbody' := by
            rw [hpbodyEq, ← rawCtxNames_append]; exact hPBodyTr
          obtain ⟨sbody', hSBodyTr, hAlpha⟩ := alphaExpr_dum_sound hLenEq hSAllNd
            (by rw [← rawCtxNames_append]; exact hPAllNd) hRenEq hAedRel hPBodyTr'
          have hActEq : r1.toDefBody? = some ⟨dummySortsOf pDRbs, pbody'⟩ := by
            simp [TermRow.toDefBody?, hr3b, toPreterm_of_some (rawCtxNames_append r1.binders pDRbs ▸ hPBodyTr)]
          rw [hActEq] at hBodyEq
          cases hBodyEq
          refine ⟨_, by unfold RawSpecEntry.toSpecEntry?; dsimp only; rw [hSBodyTr]; rfl, ?_⟩
          dsimp only [TermRow.toTermDecl]
          rw [hn1, ← hrsEq, ← hCtxEq, ← hDepEq]
          exact .defBody _ _ _ _ (by simpa [toContext_length] using hAlpha))
      exact ⟨_, hI', hS', rfl⟩
  | @specAxiom sp sq t pbs phyps pconcl sbs ren shyps sconcl s1 s2 sRbs shL
      hAt hNotPast hLink hItem hDecl hWfSD hAbD hAesD hAedD hsRbs hshL =>
      obtain ⟨hInit, hSpMem, _⟩ := (hS _).mp hAt
      have hSp : env.pubNodes[env.specRaw.length]? = some sp :=
        (mem_take_succ_not_take_iff hInv.pubNodesNd (by have := hInv.pubLen hInit; have := hInv.specLe; omega)).mp
          ⟨hSpMem, fun hm => hNotPast (.app "ok" []) ((hS _).mpr ⟨hInit, hm, rfl⟩)⟩
      obtain ⟨hLt, hSq⟩ := specLink_unique hInv hInit hSp ((hS _).mp hLink)
      have hIt : env.pubItems[env.specRaw.length]? = some ⟨.axiomDecl, t⟩ :=
        specItem_unique hInv hSq ((hS _).mp hItem)
      obtain ⟨tr, htrm, htrnm, htd⟩ := (hS _).mp hDecl
      simp only [TCalcSpec.Term.app.injEq, List.cons.injEq, and_true, true_and] at htd
      rcases htd with ⟨hpbsEq, hphypsEq, hpconclEq⟩
      obtain ⟨sRbsW, hsW, hWfS⟩ := mm0Kernel_sound hInv hS hWfSD [] [] rfl rfl
      rw [hsRbs] at hsW; cases hsW
      have hSNd : (rawCtxNames sRbs).Nodup := (wfCtxRel_wellFormed hWfS).2.1
      obtain ⟨sRbs2, pRbs2, renL, hs2, hp2, hrenL, hAbRel⟩ :=
        mm0Kernel_sound hInv hS hAbD [] rfl
      rw [hsRbs] at hs2; cases hs2
      have hpEq : pRbs2 = tr.binders := by
        rw [hpbsEq, toRawCtx?_ofRawCtx] at hp2; exact Option.some.inj hp2.symm
      subst hpEq
      obtain ⟨shL2, phL2, _, _, _, _, hsh2, hph2, _, _, _, hAesRel⟩ :=
        mm0Kernel_sound hInv hS hAesD [] [] ren (.app "nil" []) rfl rfl rfl renL [] hrenL rfl
      rw [hshL] at hsh2; cases hsh2
      have hphEq : phL2 = tr.hyps := by
        rw [hphypsEq, toList?_ofList] at hph2; exact Option.some.inj hph2.symm
      subst hphEq
      obtain ⟨_, _, _, _, _, _, _, hAedRel⟩ :=
        mm0Kernel_sound hInv hS hAedD [] [] ren (.app "nil" []) rfl rfl rfl renL [] hrenL rfl
      have hWfT := hInv.thmsWf tr htrm
      obtain ⟨hyps', hHypsTr⟩ := hWfT.2.2.1
      obtain ⟨concl', hConclTr⟩ := hWfT.2.2.2.1
      obtain ⟨hI', hS'⟩ := specStep_preserves (raw := .axiomDecl t sRbs shL sconcl)
        hInv hS hInit hSp hLt hSq hSNd (fun adm hadm => by
          have hm := forall₂_getElem? hInv.pubCorr hIt hadm
          cases adm <;> simp only [PubItemMatches] at hm
          obtain ⟨r0, hr0, hn0, _, _, rfl, rfl⟩ := hm
          have := hInv.thmRow_unique htrm hr0 (htrnm.trans hn0.symm); subst this
          obtain ⟨hLenEq, hRenEq, hCtxEq⟩ := alphaBinders_sound hSNd hWfT.1 hAbRel
          have hSHyps := alphaExprs_nodum_eq (by simp [rawCtxNames, hLenEq]) hSNd hWfT.1
            hRenEq hAesRel hHypsTr
          have hSConcl := (alphaExpr_nodum_eq (by simp [rawCtxNames, hLenEq]) hSNd hWfT.1
            hRenEq hAedRel (hpconclEq ▸ hConclTr)).2
          have hDeclEq : tr.toTheoremDecl = ⟨toContext tr.binders, hyps', concl'⟩ := by
            simp [ThmRow.toTheoremDecl, map_toPreterm_of_mapM hHypsTr, toPreterm_of_some hConclTr]
          refine ⟨_, by unfold RawSpecEntry.toSpecEntry?; dsimp only; rw [hSHyps]; dsimp only [bind, Option.bind]; rw [hSConcl]; rfl, ?_⟩
          rw [htrnm, hDeclEq, ← hCtxEq]
          exact .axiomDecl _ _)
      exact ⟨_, hI', hS', rfl⟩
  | @specTheorem sp sq t pbs phyps pconcl sbs ren shyps sconcl s1 s2 sRbs shL
      hAt hNotPast hLink hItem hDecl hWfSD hAbD hAesD hAedD hsRbs hshL =>
      obtain ⟨hInit, hSpMem, _⟩ := (hS _).mp hAt
      have hSp : env.pubNodes[env.specRaw.length]? = some sp :=
        (mem_take_succ_not_take_iff hInv.pubNodesNd (by have := hInv.pubLen hInit; have := hInv.specLe; omega)).mp
          ⟨hSpMem, fun hm => hNotPast (.app "ok" []) ((hS _).mpr ⟨hInit, hm, rfl⟩)⟩
      obtain ⟨hLt, hSq⟩ := specLink_unique hInv hInit hSp ((hS _).mp hLink)
      have hIt : env.pubItems[env.specRaw.length]? = some ⟨.theoremDecl, t⟩ :=
        specItem_unique hInv hSq ((hS _).mp hItem)
      obtain ⟨tr, htrm, htrnm, htd⟩ := (hS _).mp hDecl
      simp only [TCalcSpec.Term.app.injEq, List.cons.injEq, and_true, true_and] at htd
      rcases htd with ⟨hpbsEq, hphypsEq, hpconclEq⟩
      obtain ⟨sRbsW, hsW, hWfS⟩ := mm0Kernel_sound hInv hS hWfSD [] [] rfl rfl
      rw [hsRbs] at hsW; cases hsW
      have hSNd : (rawCtxNames sRbs).Nodup := (wfCtxRel_wellFormed hWfS).2.1
      obtain ⟨sRbs2, pRbs2, renL, hs2, hp2, hrenL, hAbRel⟩ :=
        mm0Kernel_sound hInv hS hAbD [] rfl
      rw [hsRbs] at hs2; cases hs2
      have hpEq : pRbs2 = tr.binders := by
        rw [hpbsEq, toRawCtx?_ofRawCtx] at hp2; exact Option.some.inj hp2.symm
      subst hpEq
      obtain ⟨shL2, phL2, _, _, _, _, hsh2, hph2, _, _, _, hAesRel⟩ :=
        mm0Kernel_sound hInv hS hAesD [] [] ren (.app "nil" []) rfl rfl rfl renL [] hrenL rfl
      rw [hshL] at hsh2; cases hsh2
      have hphEq : phL2 = tr.hyps := by
        rw [hphypsEq, toList?_ofList] at hph2; exact Option.some.inj hph2.symm
      subst hphEq
      obtain ⟨_, _, _, _, _, _, _, hAedRel⟩ :=
        mm0Kernel_sound hInv hS hAedD [] [] ren (.app "nil" []) rfl rfl rfl renL [] hrenL rfl
      have hWfT := hInv.thmsWf tr htrm
      obtain ⟨hyps', hHypsTr⟩ := hWfT.2.2.1
      obtain ⟨concl', hConclTr⟩ := hWfT.2.2.2.1
      obtain ⟨hI', hS'⟩ := specStep_preserves (raw := .theoremDecl t sRbs shL sconcl)
        hInv hS hInit hSp hLt hSq hSNd (fun adm hadm => by
          have hm := forall₂_getElem? hInv.pubCorr hIt hadm
          cases adm <;> simp only [PubItemMatches] at hm
          obtain ⟨r0, hr0, hn0, _, _, rfl, rfl, rfl, rfl⟩ := hm
          have := hInv.thmRow_unique htrm hr0 (htrnm.trans hn0.symm); subst this
          obtain ⟨hLenEq, hRenEq, hCtxEq⟩ := alphaBinders_sound hSNd hWfT.1 hAbRel
          have hSHyps := alphaExprs_nodum_eq (by simp [rawCtxNames, hLenEq]) hSNd hWfT.1
            hRenEq hAesRel hHypsTr
          have hSConcl := (alphaExpr_nodum_eq (by simp [rawCtxNames, hLenEq]) hSNd hWfT.1
            hRenEq hAedRel (hpconclEq ▸ hConclTr)).2
          have hDeclEq : tr.toTheoremDecl = ⟨toContext tr.binders, hyps', concl'⟩ := by
            simp [ThmRow.toTheoremDecl, map_toPreterm_of_mapM hHypsTr, toPreterm_of_some hConclTr]
          refine ⟨_, by unfold RawSpecEntry.toSpecEntry?; dsimp only; rw [hSHyps]; dsimp only [bind, Option.bind]; rw [hSConcl]; rfl, ?_⟩
          rw [htrnm, hDeclEq, ← hCtxEq]
          exact .theoremDecl _ _ _ _)
      exact ⟨_, hI', hS', rfl⟩

/-- Every `MM0AdmitStep` preserves `EnvInv` and `StoreOk`, updating `specRaw` exactly when a
    `mm0/spec-*` step fires. -/
theorem mm0AdmitStep_preserves_inv {env : MM0Env} {store store' : TTerm → Prop}
    {mSpec : Option RawSpecEntry}
    (hInv : EnvInv env) (hS : StoreOk env store)
    (hStep : MM0AdmitStep store mSpec store') :
    ∃ env', EnvInv env' ∧ StoreOk env' store' ∧
      env'.specRaw = match mSpec with | none => env.specRaw | some e => env.specRaw ++ [e] := by
  cases mSpec with
  | none => exact mm0AdmitStep_none_preserves_inv hInv hS hStep
  | some _ => exact mm0AdmitStep_spec_preserves_inv hInv hS hStep

/-- Every reachable store carries a sound `MM0Env` satisfying `EnvInv` and `StoreOk`. -/
theorem mm0Reachable_inv {rawSpecs : List RawSpecEntry} {store : TTerm → Prop}
    (hReach : MM0Reachable rawSpecs store) :
    ∃ env : MM0Env, EnvInv env ∧ StoreOk env store ∧ env.specRaw = rawSpecs := by
  induction hReach with
  | empty => exact ⟨MM0Env.empty, empty_envInv, empty_storeOk, rfl⟩
  | stepNone _ hstep ih =>
      obtain ⟨env, hInv, hS, hEq⟩ := ih
      obtain ⟨env', hInv', hS', hEq'⟩ := mm0AdmitStep_preserves_inv hInv hS hstep
      exact ⟨env', hInv', hS', hEq'.trans hEq⟩
  | stepSpec _ hstep ih =>
      obtain ⟨env, hInv, hS, hEq⟩ := ih
      obtain ⟨env', hInv', hS', hEq'⟩ := mm0AdmitStep_preserves_inv hInv hS hstep
      exact ⟨env', hInv', hS', by simp [hEq', hEq]⟩

/-- Every accepted `.mm0` specification entry in any reachable store has distinct binder
    names (and, for concrete `def`s, distinct bound dummies disjoint from parameters), derived
    directly from the kernel's `wf-ctx` and `wf-dummies` premises with zero external parser
    assumption. -/
theorem mm0Reachable_spec_bindersNodup {rawSpecs : List RawSpecEntry} {store : TTerm → Prop}
    (hReach : MM0Reachable rawSpecs store) :
    ∀ e ∈ rawSpecs, e.bindersNodup := by
  obtain ⟨env, hInv, _, hEq⟩ := mm0Reachable_inv hReach
  subst hEq
  exact hInv.specBindersNd

/-! ## Headline Specification-Pairing & Standalone Soundness Theorems -/

private theorem build_spec_match_list {env : MM0Env} (hInv : EnvInv env)
    (hFull : env.specRaw.length = env.pubItems.length) :
    ∃ specs : List SpecificationEntry,
      env.specRaw.mapM RawSpecEntry.toSpecEntry? = some specs ∧
      List.Forall₂ SpecEntryMatchesAlpha specs env.pubAdmissions := by
  have hLenAdm : env.specRaw.length = env.pubAdmissions.length :=
    hFull.trans hInv.pubCorr.length_eq
  have go : ∀ (k : Nat), k ≤ env.specRaw.length →
      ∃ specs : List SpecificationEntry,
        (env.specRaw.drop k).mapM RawSpecEntry.toSpecEntry? = some specs ∧
        List.Forall₂ SpecEntryMatchesAlpha specs (env.pubAdmissions.drop k) := by
    intro k
    induction hdiff : env.specRaw.length - k generalizing k with
    | zero =>
        intro hle
        have hkeq : k = env.specRaw.length := by omega
        subst hkeq
        exact ⟨[], by simp, by simp [hLenAdm]⟩
    | succ d ih =>
        intro hle
        have hkLt : k < env.specRaw.length := by omega
        have hkAdm : k < env.pubAdmissions.length := by omega
        obtain ⟨se, hse, hm⟩ := hInv.specPrefix k env.specRaw[k] env.pubAdmissions[k]
          (List.getElem?_eq_getElem hkLt) (List.getElem?_eq_getElem hkAdm)
        obtain ⟨rest, hrest, hrm⟩ := ih (k + 1) (by omega) (by omega)
        refine ⟨se :: rest, ?_, ?_⟩
        · rw [List.drop_eq_getElem_cons hkLt]
          exact (mapM_opt_cons_iff _ _ _ _).mpr ⟨se, rest, hse, hrest, rfl⟩
        · rw [List.drop_eq_getElem_cons hkAdm]
          exact .cons hm hrm
  simpa using go 0 (Nat.zero_le _)

/-- **Headline Paired `.mm0`/`.mmu` Soundness Theorem for `MM0Kernel.tcalc`:**
    Whenever `MM0Kernel.tcalc` reaches a store from `{}` accepting a sequence of `.mm0`
    specification entries `rawSpecs` and derives `(spec-eof sp)` (with binder distinctness
    checked in-kernel by `wf-ctx` and `wf-dummies` — no external parser hypothesis!):
    1. `rawSpecs` translates via the single total translation `RawSpecEntry.toSpecEntry?` to
       `specs : List SpecificationEntry`;
    2. the admitted `.mmu` declarations form a checked `Kernel.Theory.Runs` ending in a
       `Kernel.Theory.WellFormed` `theory` (with every `local` declaration auxiliary);
    3. `specs` matches every public declaration 1-to-1 in exact order via
       `SpecEntryMatchesAlpha` (literal equality on `sort`, `term`, `def` signature,
       `axiom`, and `theorem`, and injective sort-preserving dummy renaming on concrete
       `def` bodies);
    4. the admitted axiom list equals `SpecificationAdmission.specificationAxioms specs`
       **identically** (same identifiers, order, multiplicity, and full `TheoremDecl`
       payloads); and
    5. every theorem `.theoremDecl idx decl ∈ specs` stated by the `.mm0` specification is
       admissible (`TheoremDecl.Admissible`), has a provable conclusion (`Preterm.IsStatement`),
       and is **derivable in `Kernel.Derives` from ONLY the axioms stated in `specs`**
       (`fun k => (SpecificationAdmission.specificationAxioms specs).lookup k`, eliminating
       all public and `local` derived theorems!) in `decl.arguments ++ ds.map Binder.bound`
       for a finite list `ds` of declared non-strict, non-free dummy sorts. -/
theorem mm0Kernel_paired_soundness
    {rawSpecs : List RawSpecEntry} {store : TTerm → Prop} {sp : TTerm}
    (hReach : MM0Reachable rawSpecs store)
    (hEof : SDerivable (MM0Theory store) [] (.app "spec-eof" [sp])) :
    ∃ (specs : List SpecificationEntry) (decls : List ProofDeclaration) (theory : Theory),
      rawSpecs.mapM RawSpecEntry.toSpecEntry? = some specs ∧
      Theory.Runs {} (decls.map ProofDeclaration.admission) theory ∧
      Theory.WellFormed theory ∧
      (∀ d ∈ decls, d.isLocal = true → ProofDeclaration.Auxiliary d.admission) ∧
      List.Forall₂ SpecEntryMatchesAlpha specs
        ((decls.filter fun d => !d.isLocal).map ProofDeclaration.admission) ∧
      SpecificationAdmission.declarationAxioms decls =
        SpecificationAdmission.specificationAxioms specs ∧
      ∀ idx decl, SpecificationEntry.theoremDecl idx decl ∈ specs →
        TheoremDecl.Admissible theory.sortSignature theory.termSignature decl ∧
        Preterm.IsStatement theory.sortSignature theory.termSignature
          decl.arguments decl.conclusion ∧
        ∃ ds : List Nat,
          (∀ s ∈ ds, DummySortOk theory.sortSignature s) ∧
          Derives theory.termSignature theory.definitionSignature
            (fun k => (SpecificationAdmission.specificationAxioms specs).lookup k)
            (decl.arguments ++ ds.map Binder.bound) decl.hypotheses decl.conclusion := by
  obtain ⟨env, hInv, hS, hSpecEq⟩ := mm0Reachable_inv hReach
  subst hSpecEq
  have hEofM := mm0Kernel_sound hInv hS hEof
  dsimp only [mm0Motive] at hEofM
  obtain ⟨_, hFull, _⟩ := hEofM
  obtain ⟨specs, hSpecsMap, hMatch⟩ := build_spec_match_list hInv hFull
  have hAxExact : SpecificationAdmission.declarationAxioms env.decls =
      SpecificationAdmission.specificationAxioms specs := by
    rw [declarationAxioms_filter_public env.decls hInv.auxLocal,
        specificationAxioms_eq_of_alphaMatches hMatch]
    unfold MM0Env.pubAdmissions
    generalize (env.decls.filter fun d => !d.isLocal) = pubDecls
    induction pubDecls with
    | nil => rfl
    | cons d rest ih =>
        rcases d with ⟨adm, loc⟩
        cases adm <;> simp [SpecificationAdmission.declarationAxioms, ih]
  refine ⟨specs, env.decls, env.toTheory, hSpecsMap, hInv.runs, hInv.theoryWf,
    hInv.auxLocal, hMatch, hAxExact, ?_⟩
  intro idx decl hMem
  obtain ⟨adm, hadmMem, hma⟩ := forall₂_mem_left hMatch hMem
  cases hma with
  | theoremDecl _ _ dms pf =>
      obtain ⟨it, _, hitm⟩ := forall₂_mem_right hInv.pubCorr hadmMem
      cases it with | mk kd nm =>
      cases kd <;> simp only [PubItemMatches] at hitm
      obtain ⟨r, hr, _, _, haxF, rfl, rfl, _, _⟩ := hitm
      have hAdm := hInv.theoryWf.theorems _ _ (hInv.thmSig_of_mem hr)
      obtain ⟨ds, hds, hder⟩ := hInv.thmJustified r hr haxF
      refine ⟨hAdm, hAdm.conclusion, ds, hds, ?_⟩
      have hSigEq : env.axiomSig =
          fun k => (SpecificationAdmission.specificationAxioms specs).lookup k := by
        funext k; simp [MM0Env.axiomSig, MM0Env.axiomRows, hAxExact]
      rw [← hSigEq]; exact hder

/-- **Exact axiom-pairing corollary:** the admitted `.mmu` axioms equal the `.mm0`
    specification's declared axioms identically (order, count, names, and full payloads). -/
theorem mm0Kernel_paired_axioms_exact
    {rawSpecs : List RawSpecEntry} {store : TTerm → Prop} {sp : TTerm}
    (hReach : MM0Reachable rawSpecs store)
    (hEof : SDerivable (MM0Theory store) [] (.app "spec-eof" [sp])) :
    ∃ (specs : List SpecificationEntry) (decls : List ProofDeclaration),
      rawSpecs.mapM RawSpecEntry.toSpecEntry? = some specs ∧
      SpecificationAdmission.declarationAxioms decls =
        SpecificationAdmission.specificationAxioms specs := by
  obtain ⟨specs, decls, _, hm, _, _, _, _, hax, _⟩ :=
    mm0Kernel_paired_soundness hReach hEof
  exact ⟨specs, decls, hm, hax⟩

/-- **Paired theorem derivability from `.mm0` axioms only:** every theorem stated in the
    paired `.mm0` file is derivable in `Mettapedia.Languages.MM0.Kernel.Derives` from
    **only** the axioms stated in the `.mm0` file (reusing the exact same `Kernel.Derives`
    proof system targeted by `RuleModuleSoundness.kmVerify_strict_theorem_derives`). -/
theorem mm0Kernel_paired_theorem_derives
    {rawSpecs : List RawSpecEntry} {store : TTerm → Prop} {sp : TTerm}
    (hReach : MM0Reachable rawSpecs store)
    (hEof : SDerivable (MM0Theory store) [] (.app "spec-eof" [sp]))
    {specs : List SpecificationEntry}
    (hSpecs : rawSpecs.mapM RawSpecEntry.toSpecEntry? = some specs)
    {idx : Nat} {decl : TheoremDecl}
    (hThm : SpecificationEntry.theoremDecl idx decl ∈ specs) :
    ∃ (theory : Theory) (ds : List Nat),
      Theory.WellFormed theory ∧
      (∀ s ∈ ds, DummySortOk theory.sortSignature s) ∧
      Derives theory.termSignature theory.definitionSignature
        (fun k => (SpecificationAdmission.specificationAxioms specs).lookup k)
        (decl.arguments ++ ds.map Binder.bound) decl.hypotheses decl.conclusion := by
  obtain ⟨specs', _, theory, hSpecs', _, hWf, _, _, _, hAll⟩ :=
    mm0Kernel_paired_soundness hReach hEof
  rw [hSpecs] at hSpecs'; cases hSpecs'
  obtain ⟨_, _, ds, hds, hder⟩ := hAll idx decl hThm
  exact ⟨theory, ds, hWf, hds, hder⟩

/-- **Dummy-free theorem-elimination corollary:** for any sound admitted environment `env`
    (`EnvInv env`, `StoreOk env store`) in which no admitted theorem uses proof dummies
    (`r.dummies = []`), once `(spec-eof sp)` holds every `.mm0`-stated theorem is derivable
    in its **bare** formal context `decl.arguments` directly from
    `(specificationAxioms specs).lookup`. -/
theorem mm0Kernel_paired_theorem_derives_no_dummies
    {env : MM0Env} {store : TTerm → Prop} {sp : TTerm}
    (hInv : EnvInv env) (hS : StoreOk env store)
    (hEof : SDerivable (MM0Theory store) [] (.app "spec-eof" [sp]))
    (hNoDum : ∀ r ∈ env.thms, r.isAxiom = false → r.dummies = []) :
    ∃ (specs : List SpecificationEntry),
      env.specRaw.mapM RawSpecEntry.toSpecEntry? = some specs ∧
      Theory.WellFormed env.toTheory ∧
      ∀ idx decl, SpecificationEntry.theoremDecl idx decl ∈ specs →
        Derives env.toTheory.termSignature env.toTheory.definitionSignature
          (fun k => (SpecificationAdmission.specificationAxioms specs).lookup k)
          decl.arguments decl.hypotheses decl.conclusion := by
  have hEofM := mm0Kernel_sound hInv hS hEof
  dsimp only [mm0Motive] at hEofM
  obtain ⟨_, hFull, _⟩ := hEofM
  obtain ⟨specs, hSpecsMap, hMatch⟩ := build_spec_match_list hInv hFull
  have hAxExact : SpecificationAdmission.declarationAxioms env.decls =
      SpecificationAdmission.specificationAxioms specs := by
    rw [declarationAxioms_filter_public env.decls hInv.auxLocal,
        specificationAxioms_eq_of_alphaMatches hMatch]
    unfold MM0Env.pubAdmissions
    generalize (env.decls.filter fun d => !d.isLocal) = pubDecls
    induction pubDecls with
    | nil => rfl
    | cons d rest ih =>
        rcases d with ⟨adm, loc⟩
        cases adm <;> simp [SpecificationAdmission.declarationAxioms, ih]
  refine ⟨specs, hSpecsMap, hInv.theoryWf, fun idx decl hMem => ?_⟩
  obtain ⟨adm, hadmMem, hma⟩ := forall₂_mem_left hMatch hMem
  cases hma with
  | theoremDecl _ _ dms pf =>
      obtain ⟨it, _, hitm⟩ := forall₂_mem_right hInv.pubCorr hadmMem
      cases it with | mk kd nm =>
      cases kd <;> simp only [PubItemMatches] at hitm
      obtain ⟨r, hr, _, _, haxF, rfl, rfl, _, _⟩ := hitm
      have hder := hInv.thmNoDummyJust hNoDum r hr haxF
      have hSigEq : env.axiomSig =
          fun k => (SpecificationAdmission.specificationAxioms specs).lookup k := by
        funext k; simp [MM0Env.axiomSig, MM0Env.axiomRows, hAxExact]
      rw [← hSigEq]; exact hder

/-- **Direct refinement onto `Kernel.SpecificationAdmission.verify?` (dummy-free definitions):**
    When concrete `.mm0` and `.mmu` definitions carry empty dummy lists (so injective dummy
    reordering is automatically the identity), an accepted paired run refines directly to
    `SpecificationAdmission.verify? specs decls = some theory` (inheriting
    `SpecificationAdmission.verified_wellFormed` and `verified_axioms_exact`). -/
theorem mm0Kernel_paired_specAdmission_verify
    {rawSpecs : List RawSpecEntry} {store : TTerm → Prop} {sp : TTerm}
    (hReach : MM0Reachable rawSpecs store)
    (hEof : SDerivable (MM0Theory store) [] (.app "spec-eof" [sp]))
    (hSpecDefNoDum : ∀ e ∈ rawSpecs, match e with
      | .defBody _ _ _ _ sdms _ => sdms = []
      | _ => True)
    (hStoreDefNoDum : ∀ c dms body,
      store (.app "def-body" [c, .app "dbody" [dms, body]]) → dms = .app "nil" []) :
    ∃ (specs : List SpecificationEntry) (decls : List ProofDeclaration) (theory : Theory),
      rawSpecs.mapM RawSpecEntry.toSpecEntry? = some specs ∧
      SpecificationAdmission.verify? specs decls = some theory ∧
      SpecificationAdmission.declarationAxioms decls =
        SpecificationAdmission.specificationAxioms specs := by
  obtain ⟨env, hInv, hS, hSpecEq⟩ := mm0Reachable_inv hReach
  subst hSpecEq
  have hEofM := mm0Kernel_sound hInv hS hEof
  dsimp only [mm0Motive] at hEofM
  obtain ⟨_, hFull, _⟩ := hEofM
  obtain ⟨specs, hSpecsMap, hAlpha⟩ := build_spec_match_list hInv hFull
  have hSpecDmsNil : ∀ idx decl b,
      SpecificationEntry.definition idx decl (some b) ∈ specs → b.dummies = [] := by
    intro idx decl b hMem
    have hex : ∀ {rs : List RawSpecEntry} {ss : List SpecificationEntry},
        rs.mapM RawSpecEntry.toSpecEntry? = some ss →
        ∀ se ∈ ss, ∃ r ∈ rs, r.toSpecEntry? = some se := by
      intro rs
      induction rs with
      | nil =>
          intro ss hm se hse
          simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
          subst hm; cases hse
      | cons r rest ih =>
          intro ss hm se hse
          obtain ⟨s0, srest, hs0, hsrest, rfl⟩ := (mapM_opt_cons_iff _ _ _ _).mp hm
          rcases List.mem_cons.mp hse with rfl | hse'
          · exact ⟨r, List.mem_cons_self, hs0⟩
          · obtain ⟨r', hr', htr'⟩ := ih hsrest se hse'
            exact ⟨r', List.mem_cons_of_mem _ hr', htr'⟩
    obtain ⟨r, hr, htr⟩ := hex hSpecsMap _ hMem
    have hnd := hSpecDefNoDum r hr
    cases r with
    | sort _ _ _ _ _ => simp [RawSpecEntry.toSpecEntry?] at htr
    | term _ _ _ _ => simp [RawSpecEntry.toSpecEntry?] at htr
    | defAbs _ _ _ _ => simp [RawSpecEntry.toSpecEntry?] at htr
    | axiomDecl _ sbs hyps concl =>
        simp only [RawSpecEntry.toSpecEntry?, bind, Option.bind_eq_some_iff,
          Option.pure_def, Option.some.injEq] at htr
        rcases htr with ⟨_, _, _, _, hEq⟩; cases hEq
    | theoremDecl _ sbs hyps concl =>
        simp only [RawSpecEntry.toSpecEntry?, bind, Option.bind_eq_some_iff,
          Option.pure_def, Option.some.injEq] at htr
        rcases htr with ⟨_, _, _, _, hEq⟩; cases hEq
    | defBody _ sbs _ _ sdms body =>
        dsimp only at hnd; subst hnd
        unfold RawSpecEntry.toSpecEntry? at htr
        cases htp : toPreterm? (rawCtxNames sbs ++ rawCtxNames []) body with
        | none => simp [htp] at htr
        | some body' =>
            simp only [htp] at htr
            cases htr; rfl
  have hPubDmsNil : ∀ idx decl b,
      Admission.definition idx decl b ∈ env.pubAdmissions → b.dummies = [] := by
    intro idx decl b hMem
    obtain ⟨it, _, hitm⟩ := forall₂_mem_right hInv.pubCorr hMem
    cases it with | mk kd nm =>
    cases kd <;> simp only [PubItemMatches] at hitm
    obtain ⟨r, hr, _, _, _, _, htb⟩ := hitm
    cases hrb : r.body with
    | none => simp [TermRow.toDefBody?, hrb] at htb
    | some p =>
        rcases p with ⟨dms, bodyE⟩
        have hStored : store (.app "def-body" [r.name, .app "dbody" [ofRawCtx dms, bodyE]]) :=
          (hS _).mpr ⟨r, hr, rfl, dms, bodyE, hrb, rfl⟩
        have hNil := hStoreDefNoDum r.name (ofRawCtx dms) bodyE hStored
        have hdmsNil : dms = [] := by
          cases dms with
          | nil => rfl
          | cons _ _ => simp [ofRawCtx, ofList] at hNil
        subst hdmsNil
        simp only [TermRow.toDefBody?, hrb, Option.map_some, Option.some.injEq] at htb
        cases htb; rfl
  have hExact : List.Forall₂ SpecificationEntry.Matches specs env.pubAdmissions := by
    have go : ∀ {ss : List SpecificationEntry} {aa : List Admission},
        List.Forall₂ SpecEntryMatchesAlpha ss aa →
        (∀ idx decl b, SpecificationEntry.definition idx decl (some b) ∈ ss → b.dummies = []) →
        (∀ idx decl b, Admission.definition idx decl b ∈ aa → b.dummies = []) →
        List.Forall₂ SpecificationEntry.Matches ss aa := by
      intro ss aa hall hss haa
      induction hall with
      | nil => exact .nil
      | cons hhd _ ih =>
          refine .cons ?_ (ih (fun i d b hm => hss i d b (.tail _ hm))
                              (fun i d b hm => haa i d b (.tail _ hm)))
          cases hhd with
          | sort idx info => exact .sort idx info
          | term idx decl => exact .term idx decl
          | defAbs idx decl body => exact .definition idx decl none body (.inl rfl)
          | @defBody idx decl sBody pBody hdm =>
              have hsd : sBody.dummies = [] := hss idx decl sBody List.mem_cons_self
              have hpd : pBody.dummies = [] := haa idx decl pBody List.mem_cons_self
              obtain ⟨ren, hok⟩ := hdm
              have hEq : sBody = pBody := hok.eq_of_identity (hsd.trans hpd.symm) fun k j hkj => by
                have hlt := hok.dummyRange k j hkj
                rw [hsd, List.length_nil, Nat.add_zero] at hlt
                rw [hok.fixParam k hlt, Option.some.injEq] at hkj
                exact hkj.symm
              subst hEq
              exact .definition idx decl (some sBody) sBody (.inr rfl)
          | axiomDecl idx decl => exact .axiomDecl idx decl
          | theoremDecl idx decl dms pf => exact .theoremDecl idx decl dms pf
    exact go hAlpha hSpecDmsNil hPubDmsNil
  have hAxExact : SpecificationAdmission.declarationAxioms env.decls =
      SpecificationAdmission.specificationAxioms specs := by
    rw [declarationAxioms_filter_public env.decls hInv.auxLocal,
        specificationAxioms_eq_of_alphaMatches hAlpha]
    unfold MM0Env.pubAdmissions
    generalize (env.decls.filter fun d => !d.isLocal) = pubDecls
    induction pubDecls with
    | nil => rfl
    | cons d rest ih =>
        rcases d with ⟨adm, loc⟩
        cases adm <;> simp [SpecificationAdmission.declarationAxioms, ih]
  have hRuns := specAdmission_runs_of_theory_runs hInv.runs hInv.auxLocal hExact
  exact ⟨specs, env.decls, env.toTheory, hSpecsMap,
    (SpecificationAdmission.verify_eq_some_iff _ _ _).mpr hRuns, hAxExact⟩

/-- **Standalone `.mmu` soundness** (explicit `--proof-only` mode, without `spec-eof`):
    every derivable `(proves G H pf P)` judgment in a reachable store translates to a
    genuine `Kernel.Derives` proof against the admitted `.mmu` theory. -/
theorem mm0Kernel_standalone_proves_sound
    {rawSpecs : List RawSpecEntry} {store : TTerm → Prop}
    {g h pf p : TTerm} {gRbs : List RawBinder} {hList : List (TTerm × TTerm)}
    {hPre : List Preterm}
    (hReach : MM0Reachable rawSpecs store)
    (hPrv : SDerivable (PaperTheory store id mm0RulesNoEof) [] (.app "proves" [g, h, pf, p]))
    (hg : toRawCtx? g = some gRbs)
    (hh : toHCtx? h = some hList)
    (hpm : (hList.map Prod.snd).mapM (toPreterm? (rawCtxNames gRbs)) = some hPre) :
    ∃ (theory : Theory) (p' : Preterm),
      Theory.WellFormed theory ∧
      toPreterm? (rawCtxNames gRbs) p = some p' ∧
      Derives theory.termSignature theory.definitionSignature theory.theoremSignature
        (toContext gRbs) hPre p' := by
  obtain ⟨env, hInv, hS, _⟩ := mm0Reachable_inv hReach
  obtain ⟨p', hp', hder⟩ := mm0Kernel_infer_raw_sound hInv hS hPrv gRbs hList hPre hg hh hpm
  exact ⟨env.toTheory, p', hInv.theoryWf, hp', hder⟩

/-! ## Positive and Negative Kernel-Proved Controls -/

section Controls

def sym (s : String) : TTerm := .app s []
def mkNil : TTerm := .app "nil" []
def mkCons (a b : TTerm) : TTerm := .app "cons" [a, b]
def mkLPair (a b : TTerm) : TTerm := .app "lpair" [a, b]
def mkVar (v : String) : TTerm := .app "Var" [sym v]
private def mkTApp (c : String) (args : TTerm) : TTerm := .app "TApp" [sym c, args]
def mkBReg (v s : String) (ds : TTerm := mkNil) : TTerm :=
  .app "b-reg" [sym v, sym s, ds]
def mkBBound (v s : String) : TTerm := .app "b-bound" [sym v, sym s]

/-- Helper constructing `solWf n 0 τ` for a list of closed ground terms. -/
private def groundSol (vals : List TTerm) : HOSolution
  | .vLocal i => vals[i]?
  | _ => none

private theorem groundSol_wf {n : Nat} {vals : List TTerm}
    (hlc : ∀ v ∈ vals, locallyClosed 0 v = true)
    (hnm : ∀ v ∈ vals, noMeta v = true)
    (hnb : ∀ v ∈ vals, namesOf v = [])
    (hnorm : ∀ v ∈ vals, TCalcSpec.HigherOrder.hoIsNormal v = true := by decide)
    (htxt : ∀ v ∈ vals, TCalcSpec.HigherOrder.hoHasText v = false := by decide)
    (hlen : n = vals.length := by rfl) :
    solWf n 0 (groundSol vals) := by
  subst hlen
  intro i hi
  have hm : vals[i] ∈ vals := List.getElem_mem hi
  exact ⟨vals[i], by simp [groundSol, List.getElem?_eq_getElem hi],
    hlc _ hm, hnm _ hm, namesBelow_zero_iff.mpr (hnb _ hm), hnorm _ hm, htxt _ hm⟩

private theorem alphaExprDRel_var_inv {sdms pdms : List RawBinder}
    {st1 st2 : List (TTerm × TTerm) × List TTerm} {sv pv : TTerm}
    (h : AlphaExprDRel sdms pdms st1 (.app "Var" [sv]) (.app "Var" [pv]) st2) :
    (renLookup sv st1.1 = some pv ∧ st2 = st1) ∨
      (∃ s, (∀ w q, (w, q) ∈ st1.1 → sv ≠ w) ∧
        dumSortRaw sv sdms = some s ∧ dumSortRaw pv pdms = some s ∧
        pv ∉ st1.2 ∧ st2 = ((sv, pv) :: st1.1, pv :: st1.2)) := by
  generalize he1 : TCalcSpec.Term.app "Var" [sv] = e1 at h
  generalize he2 : TCalcSpec.Term.app "Var" [pv] = e2 at h
  cases h with
  | bound hlk =>
      have h1 := (TCalcSpec.Term.app.inj he1).2
      have h2 := (TCalcSpec.Term.app.inj he2).2
      simp only [List.cons.injEq, and_true] at h1 h2
      subst h1 h2
      exact .inl ⟨hlk, rfl⟩
  | dum habs hsd hpd hnin =>
      have h1 := (TCalcSpec.Term.app.inj he1).2
      have h2 := (TCalcSpec.Term.app.inj he2).2
      simp only [List.cons.injEq, and_true] at h1 h2
      subst h1 h2
      exact .inr ⟨_, habs, hsd, hpd, hnin, rfl⟩
  | app _ _ _ =>
      exact absurd (TCalcSpec.Term.app.inj he1).1 (by decide)

/-! ### Controls 1–5: MM0 Issue #211 (`blank_binder_alias.mm0` + `blank_binder_alias.mmu`) -/

/-- Exact raw `.mm0` binders for `axiom cast (_ b: wff): $ b $ > $ b $;` with distinct
    fresh blank token `"_#0"`. -/
def blankAliasSpecBinders : TTerm :=
  mkCons (mkBReg "_#0" "wff") (mkCons (mkBReg "u_b" "wff") mkNil)

/-- Exact raw `.mmu` binders for `(axiom cast ((a wff ()) (b wff ())) (a) b)`. -/
def blankAliasProofBinders : TTerm :=
  mkCons (mkBReg "u_a" "wff") (mkCons (mkBReg "u_b" "wff") mkNil)

/-- Expected renaming `[(u_b, u_b), (_#0, u_a)]` produced by `alpha-binders` on `cast`. -/
def blankAliasRen : TTerm :=
  mkCons (mkLPair (sym "u_b") (sym "u_b"))
    (mkCons (mkLPair (sym "_#0") (sym "u_a")) mkNil)

/-- **Required Negative Control (MM0 issue #211, `blank_binder_alias.mm0` + `.mmu`):**
    Under ANY `EnvInv` + `StoreOk` store (even unconditionally under raw `MM0Theory`,
    with zero extra assumptions), `alpha-binders` followed by `alpha-exprs-d` **CANNOT**
    pair `axiom cast (_ b: wff): $ b $ > $ b $;` (`shyps = [Var "u_b"]`, distinct blank
    `"_#0"`) with `(axiom cast ((a wff ()) (b wff ())) (a) b)` (`phyps = [Var "u_a"]`). -/
theorem negative_control_blank_binder_alias
    {env : MM0Env} {store : TTerm → Prop}
    (hInv : EnvInv env) (hS : StoreOk env store)
    (ren stOut : TTerm)
    (hAb : SDerivable (MM0Theory store) []
      (.app "alpha-binders" [mkNil, blankAliasSpecBinders, blankAliasProofBinders, ren]))
    (hAes : SDerivable (MM0Theory store) []
      (.app "alpha-exprs-d" [mkNil, mkNil, mkLPair ren mkNil,
        mkCons (mkVar "u_b") mkNil, mkCons (mkVar "u_a") mkNil, stOut])) :
    False := by
  have hAbM := mm0Kernel_sound hInv hS hAb [] rfl
  obtain ⟨sRbs, pRbs, renL, hs, hp, hrenL, hAbRel⟩ := hAbM
  have hs0 : toRawCtx? blankAliasSpecBinders =
      some [.reg (sym "_#0") (sym "wff") [], .reg (sym "u_b") (sym "wff") []] := rfl
  have hp0 : toRawCtx? blankAliasProofBinders =
      some [.reg (sym "u_a") (sym "wff") [], .reg (sym "u_b") (sym "wff") []] := rfl
  rw [hs0, Option.some.injEq] at hs
  rw [hp0, Option.some.injEq] at hp
  subst hs hp
  cases hAbRel with
  | reg _ _ htail =>
      cases htail with
      | reg _ _ hnil =>
          cases hnil
          have hAesM := mm0Kernel_sound hInv hS hAes [] [] ren mkNil rfl rfl rfl
            [(sym "u_b", sym "u_b"), (sym "_#0", sym "u_a")] [] hrenL rfl
          obtain ⟨sesL, pesL, _, _, _, _, hses, hpes, _, _, _, hAesRel⟩ := hAesM
          have hses0 : toList? (mkCons (mkVar "u_b") mkNil) = some [mkVar "u_b"] := rfl
          have hpes0 : toList? (mkCons (mkVar "u_a") mkNil) = some [mkVar "u_a"] := rfl
          rw [hses0, Option.some.injEq] at hses
          rw [hpes0, Option.some.injEq] at hpes
          subst hses hpes
          cases hAesRel with
          | cons h1 _ =>
              rcases alphaExprDRel_var_inv h1 with ⟨hlk, _⟩ | ⟨_, _, hsd, _, _, _⟩
              · have hne : termEqB (sym "u_b") (sym "u_b") = true := termEqB_refl _
                simp only [renLookup, hne, ↓reduceIte, Option.some.injEq] at hlk
                exact absurd (TCalcSpec.Term.app.inj hlk).1 (by decide)
              · cases hsd

/-- **Negative Control (step-level rejection of `blank_binder_alias`):**
    No `MM0AdmitStep.specAxiom` transition can accept `blank_binder_alias.mm0`'s `cast`
    against `blank_binder_alias.mmu`'s `cast` in any reachable store recording
    `(thm-decl cast (tdecl ((a wff ()) (b wff ())) (a) b))`. -/
theorem negative_control_blank_binder_alias_step
    {rawSpecs : List RawSpecEntry} {store store' : TTerm → Prop}
    (hReach : MM0Reachable rawSpecs store)
    (hCastStored : store (.app "thm-decl" [sym "cast",
      .app "tdecl" [blankAliasProofBinders, mkCons (mkVar "u_a") mkNil, mkVar "u_b"]]))
    (hStep : MM0AdmitStep store
      (some (.axiomDecl (sym "cast")
        [.reg (sym "_#0") (sym "wff") [], .reg (sym "u_b") (sym "wff") []]
        [mkVar "u_b"] (mkVar "u_b"))) store') :
    False := by
  obtain ⟨env, hInv, hS, _⟩ := mm0Reachable_inv hReach
  cases hStep with
  | @specAxiom _ _ _ pbs phyps pconcl sbs ren shyps sconcl s1 s2 _ _
      _ _ _ _ hDecl _ hAb hAes _ hsRbs hshL =>
      obtain ⟨r1, hr1, hn1, htd1⟩ := (hS _).mp hCastStored
      obtain ⟨r2, hr2, hn2, htd2⟩ := (hS _).mp hDecl
      have hreq := hInv.thmRow_unique hr1 hr2 (hn1.trans hn2.symm); subst hreq
      rw [← htd1] at htd2
      simp only [TCalcSpec.Term.app.injEq, List.cons.injEq, and_true, true_and] at htd2
      rcases htd2 with ⟨hpbsEq, hphypsEq, _⟩
      have hsbsEq : sbs = blankAliasSpecBinders := by
        rw [ofRawCtx_of_toRawCtx? hsRbs]; rfl
      have hshypsEq : shyps = mkCons (mkVar "u_b") mkNil := by
        rw [ofList_of_toList? hshL]; rfl
      subst hsbsEq hshypsEq
      rw [hpbsEq] at hAb
      rw [hphypsEq] at hAes
      exact negative_control_blank_binder_alias hInv hS ren s1 hAb hAes

/-- **Semantic Non-Derivability Control for Honest `blank_binder_alias.mm0`:**
    Under the honest `.mm0` axioms (`proof_of_unit : unit` and `cast (_ b: wff): b > b`),
    `empty` is **NOT** derivable in `Mettapedia.Languages.MM0.Kernel.Derives` in the
    empty context (every derivable formula is `unit`). -/
theorem negative_control_honest_cast_no_empty :
    let sig : TermSignature := fun
      | 0 => some ⟨[], 0, ∅⟩ -- unit
      | 1 => some ⟨[], 0, ∅⟩ -- empty
      | _ => none
    let defs : Definition.Signature := fun _ => none
    let ax : TheoremSignature := fun
      | 0 => some ⟨[], [], .term 0⟩ -- proof_of_unit : unit
      | 1 => some ⟨[.regular 0 ∅, .regular 0 ∅], [.var 1], .var 1⟩ -- cast (_ b: wff) : b > b
      | _ => none
    ¬ Derives sig defs ax [] [] (.term 1) := by
  intro sig defs ax hDer
  have hConvEq : ∀ {l r : Preterm} {s : Nat}, Converts sig defs [] l r s → l = r := by
    intro l r s hcv
    induction hcv using Converts.rec
        (motive_2 := fun ls rs _ _ => ls = rs) with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | congruence _ _ ih => rw [ih]
    | unfold _ hUnf _ => cases hUnf with | intro _ hdef _ _ _ => cases hdef
    | nil => rfl
    | cons _ _ _ _ ih1 ih2 => rw [ih1, ih2]
  have hOnlyUnit : ∀ {e : Preterm}, Derives sig defs ax [] [] e → e = .term 0 := by
    intro e hd
    induction hd using Derives.rec
        (motive_2 := fun es _ => ∀ x ∈ es, x = .term 0) with
    | hypothesis hm => cases hm
    | @theoremApp idx decl args inst hlk hinst _ ih =>
        match idx with
        | 0 =>
            simp only [ax, Option.some.injEq] at hlk; subst hlk
            rcases inst with ⟨_, ic⟩
            have hc := hinst.conclusion
            cases hc; rfl
        | 1 =>
            simp only [ax, Option.some.injEq] at hlk; subst hlk
            rcases inst with ⟨ihs, ic⟩
            have hH := hinst.hypotheses
            cases hH with
            | @cons _ y _ _ hsub _ =>
                have heq := hinst.conclusion.deterministic hsub
                rw [heq]
                exact ih y List.mem_cons_self
        | _ + 2 => simp [ax] at hlk
    | conversion hcv _ ih =>
        rw [← hConvEq hcv]; exact ih
    | nil =>
        rename_i x hm; cases hm
    | cons _ _ ih1 ih2 =>
        rename_i x hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ih1
        · exact ih2 x hm'
  have := hOnlyUnit hDer
  cases this

/-- **Unpaired Contrast Control (`blank_binder_alias.mmu` alone):**
    Without `.mm0` pairing, the forged `.mmu` axiom `cast ((a wff ()) (b wff ())) (a) b`
    *does* derive `empty` (`.term 1`) from `proof_of_unit : unit` (`.term 0`) in
    `Kernel.Derives` — illustrating why `.mm0` specification pairing is essential. -/
theorem positive_control_blank_binder_alias_mmu_alone :
    let sig : TermSignature := fun
      | 0 => some ⟨[], 0, ∅⟩ -- unit
      | 1 => some ⟨[], 0, ∅⟩ -- empty
      | _ => none
    let defs : Definition.Signature := fun _ => none
    let forgedAx : TheoremSignature := fun
      | 0 => some ⟨[], [], .term 0⟩ -- proof_of_unit : unit
      | 1 => some ⟨[.regular 0 ∅, .regular 0 ∅], [.var 0], .var 1⟩ -- forged cast: a > b
      | _ => none
    Derives sig defs forgedAx [] [] (.term 1) := by
  intro sig defs forgedAx
  have hUnit : Derives sig defs forgedAx [] [] (.term 0) :=
    .theoremApp (index := 0) (declaration := ⟨[], [], .term 0⟩) (arguments := [])
      (instantiation := ⟨[], .term 0⟩) rfl
      ⟨⟨.nil, fun _ h => by simp [Substitution.entries] at h⟩, .nil, .term 0⟩ .nil
  have hTy0 : Preterm.HasType sig [] (.term 0) [] 0 :=
    Preterm.HasType.term (index := 0) (declaration := ⟨[], 0, ∅⟩) rfl
  have hTy1 : Preterm.HasType sig [] (.term 1) [] 0 :=
    Preterm.HasType.term (index := 1) (declaration := ⟨[], 0, ∅⟩) rfl
  refine .theoremApp (index := 1)
    (declaration := ⟨[.regular 0 ∅, .regular 0 ∅], [.var 0], .var 1⟩)
    (arguments := [.term 0, .term 1])
    (instantiation := ⟨[.term 0], .term 1⟩) rfl
    ⟨⟨.cons (.regular hTy0) (.cons (.regular hTy1) .nil), ?_⟩,
      .cons (.var rfl) .nil, .var rfl⟩
    (.cons hUnit .nil)
  intro entry hmem
  simp only [Substitution.entries, List.zip_cons_cons, List.zip_nil_right, List.zipIdx_cons,
    List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl <;> intro _ _ heq <;> cases heq

private theorem mem_mm0Rules_p2 {i : Nat} (hi : i < mm0RulesPart2.length) :
    mm0RulesPart2[i] ∈ mm0Rules :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem hi)))

private theorem mem_mm0Rules_p4 {i : Nat} (hi : i < mm0RulesPart4.length) :
    mm0RulesPart4[i] ∈ mm0Rules :=
  List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem hi))

private theorem mem_mm0Rules_p5 {i : Nat} (hi : i < mm0RulesPart5.length) :
    mm0RulesPart5[i] ∈ mm0Rules :=
  List.mem_append_right _ (List.getElem_mem hi)

private theorem sder_infer {store : TTerm → Prop} {r : PaperRule}
    (hr : r ∈ mm0Rules) (hne : r.name ≠ "spec/eof")
    (ps : List (ScopedPrem String TTerm)) {j : TTerm}
    (hi : InferInst store id r ⟨ps, j⟩)
    (hp : ∀ p ∈ ps, SPremDerivable (MM0Theory store) [] p) :
    SDerivable (MM0Theory store) [] j :=
  .rule (MM0Theory.inferRule hr hi (fun heq => absurd heq hne)) hp

/-- **Positive Control (`blank_binder_alias` honest pairing):**
    Pairing `axiom cast (_ b: wff): $ b $ > $ b $;` (`shyps = [Var "u_b"]`) with honest
    `(axiom cast ((a wff ()) (b wff ())) (b) b)` (`phyps = [Var "u_b"]`) succeeds in
    `alpha-binders` and `alpha-exprs-d` under `MM0Theory`. -/
theorem positive_control_honest_blank_binder (store : TTerm → Prop) :
    SDerivable (MM0Theory store) []
      (.app "alpha-exprs-d" [mkNil, mkNil, mkLPair blankAliasRen mkNil,
        mkCons (mkVar "u_b") mkNil, mkCons (mkVar "u_b") mkNil,
        mkLPair blankAliasRen mkNil]) := by
  have hRlk : SDerivable (MM0Theory store) []
      (.app "ren-lookup" [blankAliasRen, sym "u_b", sym "u_b"]) := by
    let vals : List TTerm := [sym "u_b", sym "u_b", mkCons (mkLPair (sym "_#0") (sym "u_a")) mkNil]
    refine sder_infer (r := mm0RulesPart5[34]) (mem_mm0Rules_p5 (by decide)) (by decide) []
      ⟨_, groundSol vals, 0, rfl, rfl,
        groundSol_wf (by decide) (by decide) (by decide), .nil, rfl⟩
      (fun _ hm => by cases hm)
  have hAed : SDerivable (MM0Theory store) []
      (.app "alpha-expr-d" [mkNil, mkNil, mkLPair blankAliasRen mkNil,
        mkVar "u_b", mkVar "u_b", mkLPair blankAliasRen mkNil]) := by
    let vals : List TTerm := [blankAliasRen, sym "u_b", sym "u_b", mkNil, mkNil, mkNil]
    refine sder_infer (r := mm0RulesPart4[18]) (mem_mm0Rules_p4 (by decide)) (by decide)
      [.req (.app "ren-lookup" [blankAliasRen, sym "u_b", sym "u_b"])]
      ⟨_, groundSol vals, 0, rfl, rfl,
        groundSol_wf (by decide) (by decide) (by decide), .cons .atom .nil, rfl⟩
      (fun p hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
        exact .req hRlk)
  have hNil : SDerivable (MM0Theory store) []
      (.app "alpha-exprs-d" [mkNil, mkNil, mkLPair blankAliasRen mkNil,
        mkNil, mkNil, mkLPair blankAliasRen mkNil]) := by
    let vals : List TTerm := [mkNil, mkNil, mkLPair blankAliasRen mkNil]
    refine sder_infer (r := mm0RulesPart4[21]) (mem_mm0Rules_p4 (by decide)) (by decide) []
      ⟨_, groundSol vals, 0, rfl, rfl,
        groundSol_wf (by decide) (by decide) (by decide), .nil, rfl⟩
      (fun _ hm => by cases hm)
  let vals : List TTerm := [mkNil, mkNil, mkLPair blankAliasRen mkNil,
    mkVar "u_b", mkVar "u_b", mkLPair blankAliasRen mkNil, mkNil, mkNil,
    mkLPair blankAliasRen mkNil]
  refine sder_infer (r := mm0RulesPart4[22]) (mem_mm0Rules_p4 (by decide)) (by decide)
    [.req (.app "alpha-expr-d" [mkNil, mkNil, mkLPair blankAliasRen mkNil,
       mkVar "u_b", mkVar "u_b", mkLPair blankAliasRen mkNil]),
     .req (.app "alpha-exprs-d" [mkNil, mkNil, mkLPair blankAliasRen mkNil,
       mkNil, mkNil, mkLPair blankAliasRen mkNil])]
    ⟨_, groundSol vals, 0, rfl, rfl,
      groundSol_wf (by decide) (by decide) (by decide), .cons .atom (.cons .atom .nil), rfl⟩
    (fun p hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact .req hAed
      · exact .req hNil)

/-! ### Additional Positive & Negative Controls -/

/-- **Positive Control (`PLet` HOAS hypothesis sharing):**
    Deriving `(PLet (PHyp h0) (h. (PHyp h)))` via `pf/let` (the rule with `(fresh $h ...)`)
    yields `Kernel.Derives` in any store containing the hypothesis `h0 : P`. -/
theorem positive_control_plet_hoas (store : TTerm → Prop) (g h0 p : TTerm)
    (hlc : locallyClosed 0 g = true ∧ locallyClosed 0 h0 = true ∧ locallyClosed 0 p = true)
    (hnm : noMeta g = true ∧ noMeta h0 = true ∧ noMeta p = true)
    (hnb : namesOf g = [] ∧ namesOf h0 = [] ∧ namesOf p = [])
    (hnorm : hoIsNormal g = true ∧ hoIsNormal h0 = true ∧ hoIsNormal p = true := by decide)
    (htxt : hoHasText g = false ∧ hoHasText h0 = false ∧ hoHasText p = false := by decide) :
    SDerivable (MM0Theory store) []
      (.app "proves" [g, .app "hbind" [h0, p, .app "hnil" []],
        .app "PLet" [.app "PHyp" [h0], .lam (.app "PHyp" [.bvar 0])], p]) := by
  let hctx := TCalcSpec.Term.app "hbind" [h0, p, .app "hnil" []]
  have mkHyp : ∀ (k : TTerm) (rest : TTerm),
      locallyClosed 0 k = true → noMeta k = true → hoIsNormal k = true → hoHasText k = false →
      locallyClosed 0 rest = true → noMeta rest = true → hoIsNormal rest = true → hoHasText rest = false →
      ∀ bnd, namesBelow bnd k → namesBelow bnd rest →
      SDerivable (MM0Theory store) []
        (.app "proves" [g, .app "hbind" [k, p, rest], .app "PHyp" [k], p]) := by
    intro k rest hlck hnmk hnok htk hlcr hnmr hnor htr bnd hbk hbr
    have hLook : SDerivable (MM0Theory store) []
        (.app "hyp-lookup" [.app "hbind" [k, p, rest], k, p]) := by
      let vs : List TTerm := [k, p, rest]
      refine sder_infer (r := mm0RulesPart5[10]) (mem_mm0Rules_p5 (by decide)) (by decide) []
        ⟨_, groundSol vs, bnd, rfl, rfl, fun i hi => by
          match i with
          | 0 => exact ⟨k, rfl, hlck, hnmk, hbk, hnok, htk⟩
          | 1 => exact ⟨p, rfl, hlc.2.2, hnm.2.2,
              namesBelow_mono (Nat.zero_le bnd) (namesBelow_zero_iff.mpr hnb.2.2), hnorm.2.2, htxt.2.2⟩
          | 2 => exact ⟨rest, rfl, hlcr, hnmr, hbr, hnor, htr⟩
          | _ + 3 => simp [PaperRule.nlocals, mm0RulesPart5] at hi; omega,
          .nil, rfl⟩
        (fun _ hm => by cases hm)
    let vs : List TTerm := [.app "hbind" [k, p, rest], k, p, g]
    refine sder_infer (r := mm0RulesPart2[16]) (mem_mm0Rules_p2 (by decide)) (by decide)
      [.req (.app "hyp-lookup" [.app "hbind" [k, p, rest], k, p])]
      ⟨_, groundSol vs, bnd, rfl, rfl, fun i hi => by
        match i with
        | 0 => exact ⟨.app "hbind" [k, p, rest], rfl,
            by simp [locallyClosed, locallyClosedList, hlck, hlc.2.2, hlcr],
            by simp [noMeta, noMetaList, hnmk, hnm.2.2, hnmr],
            (fun m hm => by
              simp only [namesOf, namesOfList, List.mem_append, List.append_nil] at hm
              rcases hm with h1 | h2 | h3
              · exact hbk m h1
              · rw [hnb.2.2] at h2; cases h2
              · exact hbr m h3),
            by simp [hoIsNormal, hoIsNormalList, hnok, hnorm.2.2, hnor],
            by simp [hoHasText, hoHasTextList, htk, htxt.2.2, htr]⟩
        | 1 => exact ⟨k, rfl, hlck, hnmk, hbk, hnok, htk⟩
        | 2 => exact ⟨p, rfl, hlc.2.2, hnm.2.2,
            namesBelow_mono (Nat.zero_le bnd) (namesBelow_zero_iff.mpr hnb.2.2), hnorm.2.2, htxt.2.2⟩
        | 3 => exact ⟨g, rfl, hlc.1, hnm.1,
            namesBelow_mono (Nat.zero_le bnd) (namesBelow_zero_iff.mpr hnb.1), hnorm.1, htxt.1⟩
        | _ + 4 => simp [PaperRule.nlocals, mm0RulesPart2] at hi; omega,
        .cons .atom .nil, rfl⟩
      (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq
        exact .req hLook)
  have hP1 := mkHyp h0 (.app "hnil" []) hlc.2.1 hnm.2.1 hnorm.2.1 htxt.2.1 rfl rfl rfl rfl 0
    (namesBelow_zero_iff.mpr hnb.2.1) (namesBelow_zero_iff.mpr rfl)
  let lamBody : TTerm := .lam (.app "PHyp" [.bvar 0])
  let vs : List TTerm := [g, hctx, .app "PHyp" [h0], p, .app "hnil" [], lamBody, p]
  have hWfVs : solWf vs.length 0 (groundSol vs) := by
    intro i hi
    match i with
    | 0 => exact ⟨g, rfl, hlc.1, hnm.1, namesBelow_zero_iff.mpr hnb.1, hnorm.1, htxt.1⟩
    | 1 => exact ⟨hctx, rfl,
        by simp [hctx, locallyClosed, locallyClosedList, hlc.2.1, hlc.2.2],
        by simp [hctx, noMeta, noMetaList, hnm.2.1, hnm.2.2],
        namesBelow_zero_iff.mpr (by simp [hctx, namesOf, namesOfList, hnb.2.1, hnb.2.2]),
        by simp [hctx, hoIsNormal, hoIsNormalList, hnorm.2.1, hnorm.2.2],
        by simp [hctx, hoHasText, hoHasTextList, htxt.2.1, htxt.2.2]⟩
    | 2 => exact ⟨.app "PHyp" [h0], rfl,
        by simp [locallyClosed, locallyClosedList, hlc.2.1],
        by simp [noMeta, noMetaList, hnm.2.1],
        namesBelow_zero_iff.mpr (by simp [namesOf, namesOfList, hnb.2.1]),
        by simp [hoIsNormal, hoIsNormalList, hnorm.2.1],
        by simp [hoHasText, hoHasTextList, htxt.2.1]⟩
    | 3 => exact ⟨p, rfl, hlc.2.2, hnm.2.2, namesBelow_zero_iff.mpr hnb.2.2, hnorm.2.2, htxt.2.2⟩
    | 4 => exact ⟨.app "hnil" [], rfl, rfl, rfl, namesBelow_zero_iff.mpr rfl, rfl, rfl⟩
    | 5 => exact ⟨lamBody, rfl, rfl, rfl, namesBelow_zero_iff.mpr rfl, rfl, rfl⟩
    | 6 => exact ⟨p, rfl, hlc.2.2, hnm.2.2, namesBelow_zero_iff.mpr hnb.2.2, hnorm.2.2, htxt.2.2⟩
    | _ + 7 => simp [vs] at hi; omega
  let ch : Nat → Fin 1 → ScopedPrem String TTerm := fun k _ =>
    .req (.app "proves" [g, .app "hbind" [freshAtom k, p, hctx], .app "PHyp" [freshAtom k], p])
  have hPrems : PremListInst store id mm0RulesPart2[17].isWild 0 (groundSol vs) mm0RulesPart2[17].prems
      (.req (.app "proves" [g, hctx, .app "PHyp" [h0], p]) ::
        List.ofFn (fun i : Fin 1 => .all fun k => ch k i)) := by
    have hA1 : PremInst store id mm0RulesPart2[17].isWild 0 (groundSol vs)
        (.atom "proves" [.loc 0, .loc 1, .loc 2, .loc 3])
        [.req (.app "proves" [g, hctx, .app "PHyp" [h0], p])] := by
      convert PremInst.atom using 2
      simp [hoSW, hoSWKey, hoLift, groundSol, vs]
    have hFr : PremInst store id mm0RulesPart2[17].isWild 0 (groundSol vs)
        (.fresh 4 [.atom "proves" [.loc 0, .app "hbind" [.loc 4, .loc 3, .loc 1],
          .app "@apply" [.loc 5, .loc 4], .loc 6]])
        (List.ofFn fun i : Fin 1 => .all fun k => ch k i) := by
      refine .fresh (children := ch) fun k _ => ?_
      have hAtom : PremInst store id mm0RulesPart2[17].isWild (k + 1) (updLoc (groundSol vs) 4 (freshAtom k))
          (.atom "proves" [.loc 0, .app "hbind" [.loc 4, .loc 3, .loc 1],
            .app "@apply" [.loc 5, .loc 4], .loc 6])
          [ch k ⟨0, by omega⟩] := by
        convert PremInst.atom using 2
        simp [ch, hoSW, hoSWList, hoSWKey, hoSWAppFrom, hoKeyOf, hoSWApply, hoPeel,
          hoSubst, hoSubstList, hoBetaMap, hoLift, updLoc, groundSol, vs, lamBody]
      exact .cons hAtom .nil
    simpa [mm0RulesPart2] using PremListInst.cons hA1 (.cons hFr .nil)
  have hConclEq :
      TCalcSpec.Term.app "proves" [g, hctx, .app "PLet" [.app "PHyp" [h0], lamBody], p] =
        hoSW (groundSol vs) 0 (.app "proves" [.loc 0, .loc 1,
          .app "PLet" [.loc 2, .lam (.app "@apply" [.loc 5, .bvar 0])], .loc 6]) := by
    simp [hoSW, hoSWList, hoSWKey, hoSWAppFrom, hoKeyOf, hoSWApply, hoLift, groundSol, vs, lamBody]
    rfl
  refine sder_infer (r := mm0RulesPart2[17]) (mem_mm0Rules_p2 (by decide)) (by decide)
    (.req (.app "proves" [g, hctx, .app "PHyp" [h0], p]) ::
      List.ofFn (fun i : Fin 1 => .all fun k => ch k i))
    ⟨_, groundSol vs, 0, rfl, rfl, hWfVs, hPrems, hConclEq⟩
    (fun q hq => by
      simp only [List.mem_cons, List.ofFn_succ, List.ofFn_zero, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact .req hP1
      · refine .all [] fun k _ => .req (mkHyp (freshAtom k) hctx rfl rfl rfl rfl
          (by simp [hctx, locallyClosed, locallyClosedList, hlc.2.1, hlc.2.2])
          (by simp [hctx, noMeta, noMetaList, hnm.2.1, hnm.2.2])
          (by simp [hctx, hoIsNormal, hoIsNormalList, hnorm.2.1, hnorm.2.2])
          (by simp [hctx, hoHasText, hoHasTextList, htxt.2.1, htxt.2.2])
          (k + 1)
          (fun m hm => by simp [namesOf_freshAtom] at hm; omega)
          (namesBelow_mono (Nat.zero_le _)
            (namesBelow_zero_iff.mpr (by simp [hctx, namesOf, namesOfList, hnb.2.1, hnb.2.2])))))

/-- **Positive Control (legitimate definition dummy reordering):**
    `alpha-expr-d` accepts `{.x .y}` paired with `(y x)` via injective renaming
    `x ↦ x, y ↦ y` (reordered declaration list). -/
theorem positive_control_dummy_reordering (store : TTerm → Prop) :
    let sdms := mkCons (mkBBound "d1" "set") (mkCons (mkBBound "d2" "set") mkNil)
    let pdms := mkCons (mkBBound "d2" "set") (mkCons (mkBBound "d1" "set") mkNil)
    let st1 := mkLPair (mkCons (mkLPair (sym "d1") (sym "d1")) mkNil) (mkCons (sym "d1") mkNil)
    SDerivable (MM0Theory store) []
      (.app "alpha-expr-d" [sdms, pdms, mkLPair mkNil mkNil, mkVar "d1", mkVar "d1", st1]) := by
  intro sdms pdms st1
  have hRab : SDerivable (MM0Theory store) [] (.app "ren-absent" [mkNil, sym "d1"]) := by
    refine sder_infer (r := mm0RulesPart5[38]) (mem_mm0Rules_p5 (by decide)) (by decide) []
      ⟨_, groundSol [sym "d1"], 0, rfl, rfl,
        groundSol_wf (by decide) (by decide) (by decide), .nil, rfl⟩
      (fun _ hm => by cases hm)
  have hDs1 : SDerivable (MM0Theory store) [] (.app "dum-sort" [sdms, sym "d1", sym "set"]) := by
    let vs : List TTerm := [sym "d1", sym "set", mkCons (mkBBound "d2" "set") mkNil]
    refine sder_infer (r := mm0RulesPart5[40]) (mem_mm0Rules_p5 (by decide)) (by decide) []
      ⟨_, groundSol vs, 0, rfl, rfl,
        groundSol_wf (by decide) (by decide) (by decide), .nil, rfl⟩
      (fun _ hm => by cases hm)
  have hDs2Inner : SDerivable (MM0Theory store) []
      (.app "dum-sort" [mkCons (mkBBound "d1" "set") mkNil, sym "d1", sym "set"]) := by
    let vs : List TTerm := [sym "d1", sym "set", mkNil]
    refine sder_infer (r := mm0RulesPart5[40]) (mem_mm0Rules_p5 (by decide)) (by decide) []
      ⟨_, groundSol vs, 0, rfl, rfl,
        groundSol_wf (by decide) (by decide) (by decide), .nil, rfl⟩
      (fun _ hm => by cases hm)
  have hDs2 : SDerivable (MM0Theory store) [] (.app "dum-sort" [pdms, sym "d1", sym "set"]) := by
    let vs : List TTerm := [sym "d1", sym "d2", mkCons (mkBBound "d1" "set") mkNil,
      sym "set", sym "set"]
    refine sder_infer (r := mm0RulesPart5[41]) (mem_mm0Rules_p5 (by decide)) (by decide)
      [.req (.app "dum-sort" [mkCons (mkBBound "d1" "set") mkNil, sym "d1", sym "set"])]
      ⟨_, groundSol vs, 0, rfl, rfl,
        groundSol_wf (by decide) (by decide) (by decide),
        .cons (.neq (by decide)) (.cons .atom .nil), rfl⟩
      (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq
        exact .req hDs2Inner)
  have hNin : SDerivable (MM0Theory store) [] (.app "not-in" [sym "d1", mkNil]) := by
    refine sder_infer (r := mm0RulesPart5[14]) (mem_mm0Rules_p5 (by decide)) (by decide) []
      ⟨_, groundSol [sym "d1"], 0, rfl, rfl,
        groundSol_wf (by decide) (by decide) (by decide), .nil, rfl⟩
      (fun _ hm => by cases hm)
  let vs : List TTerm := [mkNil, sym "d1", sdms, sym "set", pdms, sym "d1", mkNil]
  refine sder_infer (r := mm0RulesPart4[19]) (mem_mm0Rules_p4 (by decide)) (by decide)
    [.req (.app "ren-absent" [mkNil, sym "d1"]),
     .req (.app "dum-sort" [sdms, sym "d1", sym "set"]),
     .req (.app "dum-sort" [pdms, sym "d1", sym "set"]),
     .req (.app "not-in" [sym "d1", mkNil])]
    ⟨_, groundSol vs, 0, rfl, rfl,
      groundSol_wf (by decide) (by decide) (by decide),
      .cons .atom (.cons .atom (.cons .atom (.cons .atom .nil))), rfl⟩
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact .req hRab
      · exact .req hDs1
      · exact .req hDs2
      · exact .req hNin)

/-- **Negative Control (axiom-for-theorem kind swap rejected):**
    `mm0/spec-theorem` cannot consume a public `k-ax` entry on the chain. -/
theorem negative_control_axiom_for_theorem
    {env : MM0Env} {store store' : TTerm → Prop} {t : TTerm}
    {sbs : List RawBinder} {hyps : List TTerm} {concl : TTerm}
    (hInv : EnvInv env) (hS : StoreOk env store)
    (hInit : env.inited = true)
    (hNextAx : env.pubItems[env.specRaw.length]? = some ⟨.axiomDecl, t⟩)
    (hStep : MM0AdmitStep store (some (.theoremDecl t sbs hyps concl)) store') :
    False := by
  cases hStep with
  | specTheorem hAt hNotPast hLink hItem _ _ _ _ _ _ _ =>
      obtain ⟨_, hSpMem, _⟩ := (hS _).mp hAt
      have hSp : env.pubNodes[env.specRaw.length]? = some _ :=
        (mem_take_succ_not_take_iff hInv.pubNodesNd (by have := hInv.pubLen hInit; have := hInv.specLe; omega)).mp
          ⟨hSpMem, fun hm => hNotPast (.app "ok" []) ((hS _).mpr ⟨hInit, hm, rfl⟩)⟩
      obtain ⟨_, hSq⟩ := specLink_unique hInv hInit hSp ((hS _).mp hLink)
      have hIt : env.pubItems[env.specRaw.length]? = some ⟨.theoremDecl, t⟩ :=
        specItem_unique hInv hSq ((hS _).mp hItem)
      rw [hNextAx] at hIt; cases hIt

/-- **Negative Control (trailing unmatched public declaration rejected by `spec/eof`):**
    If `env.specRaw.length < env.pubItems.length`, `(spec-eof sp)` is **not** derivable. -/
theorem negative_control_trailing_public_decl
    {env : MM0Env} {store : TTerm → Prop} {sp : TTerm}
    (hInv : EnvInv env) (hS : StoreOk env store)
    (hLag : env.specRaw.length < env.pubItems.length)
    (hEof : SDerivable (MM0Theory store) [] (.app "spec-eof" [sp])) :
    False := by
  have hm := mm0Kernel_sound hInv hS hEof
  dsimp only [mm0Motive] at hm
  obtain ⟨_, hFull, _⟩ := hm
  omega

/-- **Negative Control (swapped declaration order rejected):**
    `mm0/spec-sort` for `s2` cannot fire when the next public item is `s1 ≠ s2`. -/
theorem negative_control_swapped_order
    {env : MM0Env} {store store' : TTerm → Prop} {s1 s2 p st pr f : TTerm}
    (hInv : EnvInv env) (hS : StoreOk env store)
    (hInit : env.inited = true) (hne : s1 ≠ s2)
    (hNext : env.pubItems[env.specRaw.length]? = some ⟨.sort, s1⟩)
    (hStep : MM0AdmitStep store (some (.sort s2 p st pr f)) store') :
    False := by
  cases hStep with
  | specSort hAt hNotPast hLink hItem _ _ _ _ =>
      obtain ⟨_, hSpMem, _⟩ := (hS _).mp hAt
      have hSp : env.pubNodes[env.specRaw.length]? = some _ :=
        (mem_take_succ_not_take_iff hInv.pubNodesNd (by have := hInv.pubLen hInit; have := hInv.specLe; omega)).mp
          ⟨hSpMem, fun hm => hNotPast (.app "ok" []) ((hS _).mpr ⟨hInit, hm, rfl⟩)⟩
      obtain ⟨_, hSq⟩ := specLink_unique hInv hInit hSp ((hS _).mp hLink)
      have hIt : env.pubItems[env.specRaw.length]? = some ⟨.sort, s2⟩ :=
        specItem_unique hInv hSq ((hS _).mp hItem)
      rw [hNext] at hIt
      cases hIt
      exact hne rfl

/-- **Negative Control (dummy collapse rejected):**
    Two distinct spec dummies `d1 ≠ d2` cannot both map to the same proof dummy `d` in
    `alpha-exprs-d` (blocked by `aed/dum`'s `not-in $pv $used`). -/
theorem negative_control_dummy_collapse
    {env : MM0Env} {store : TTerm → Prop} (stOut : TTerm)
    (hInv : EnvInv env) (hS : StoreOk env store)
    (hDer : SDerivable (MM0Theory store) []
      (.app "alpha-exprs-d" [
        mkCons (mkBBound "d1" "set") (mkCons (mkBBound "d2" "set") mkNil),
        mkCons (mkBBound "d" "set") mkNil,
        mkLPair mkNil mkNil,
        mkCons (mkVar "d1") (mkCons (mkVar "d2") mkNil),
        mkCons (mkVar "d") (mkCons (mkVar "d") mkNil),
        stOut])) :
    False := by
  have hm := mm0Kernel_sound hInv hS hDer
    [.bound (sym "d1") (sym "set"), .bound (sym "d2") (sym "set")]
    [.bound (sym "d") (sym "set")] mkNil mkNil
    rfl rfl rfl [] [] rfl rfl
  obtain ⟨sesL, pesL, _, _, _, _, hses, hpes, _, _, _, hrel⟩ := hm
  simp only [mkCons, mkNil, mkVar, sym, toList?, Option.map_some, Option.some.injEq] at hses hpes
  subst hses hpes
  cases hrel with
  | cons h1 hrest =>
      rcases alphaExprDRel_var_inv h1 with ⟨hlk, _⟩ | ⟨_, _, _, _, _, hstEq⟩
      · cases hlk
      · rw [hstEq] at hrest
        cases hrest with
        | cons h2 _ =>
            rcases alphaExprDRel_var_inv h2 with ⟨hlk, _⟩ | ⟨_, _, _, _, hnot, _⟩
            · cases hlk
            · exact hnot List.mem_cons_self

/-- **Negative Control (disjoint-variable aliasing rejected by `check-indep`):**
    Two distinct bound formals `x, y` cannot both be instantiated to the same target bound
    variable `z`. -/
theorem negative_control_dv_violation
    {env : MM0Env} {store : TTerm → Prop}
    (hInv : EnvInv env) (hS : StoreOk env store)
    (hDer : SDerivable (MM0Theory store) []
      (.app "check-indep" [
        mkCons (mkBBound "z" "set") mkNil,
        mkCons (.app "bpair" [mkBBound "x" "set", mkVar "z"])
          (mkCons (.app "bpair" [mkBBound "y" "set", mkVar "z"]) mkNil),
        mkCons (.app "bpair" [mkBBound "x" "set", mkVar "z"])
          (mkCons (.app "bpair" [mkBBound "y" "set", mkVar "z"]) mkNil)])) :
    False := by
  have hRel := mm0Kernel_sound hInv hS hDer [.bound (sym "z") (sym "set")]
    [(.bound (sym "x") (sym "set"), mkVar "z"), (.bound (sym "y") (sym "set"), mkVar "z")]
    [(.bound (sym "x") (sym "set"), mkVar "z"), (.bound (sym "y") (sym "set"), mkVar "z")]
    rfl rfl rfl
  obtain ⟨img, himg, hrow⟩ := hRel (.bound (sym "x") (sym "set")) (mkVar "z") List.mem_cons_self
  simp only [mkVar, TCalcSpec.Term.app.injEq, List.cons.injEq, and_true, true_and] at himg
  subst himg
  have habs := hrow (.bound (sym "y") (sym "set")) (mkVar "z")
    (List.mem_cons_of_mem _ List.mem_cons_self) (by decide)
  exact habs 0 (.var 0) rfl rfl (Preterm.HasVar.bound (sort := encTermNat (sym "set")) rfl)

/-- **Negative Control (non-provable sort rejected by `is-stmt`):**
    A variable of a non-provable sort (`prov = ff`) cannot derive `(is-stmt G (Var x))`. -/
theorem negative_control_nonprovable_stmt
    {env : MM0Env} {store : TTerm → Prop} {s : TTerm}
    (hInv : EnvInv env) (hS : StoreOk env store)
    (hSort : ∃ r ∈ env.sorts, r.name = s ∧ r.prov = sym "ff")
    (hDer : SDerivable (MM0Theory store) []
      (.app "is-stmt" [mkCons (.app "b-bound" [sym "x", s]) mkNil, mkVar "x"])) :
    False := by
  obtain ⟨r, hr, rfl, hprov⟩ := hSort
  obtain ⟨e', he', sort', info, hty, hsig, hpr⟩ :=
    mm0Kernel_sound hInv hS hDer [.bound (sym "x") r.name] rfl
  simp only [mkVar, toPreterm?, rawCtxNames, List.map_cons, List.map_nil, RawBinder.name,
    idxOf?, termEqB_refl, ↓reduceIte, Option.map_some, Option.some.injEq] at he'
  subst he'
  cases hty with
  | var hget =>
      simp only [toContext, toContextFrom, List.map_cons, List.map_nil,
        List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [toBinder, Binder.sort] at hsig
      rw [hInv.sortSig_of_mem hr] at hsig
      cases hsig
      have heq := (toSortInfo_provable_true_iff _ _ _ _).mp hpr
      rw [hprov] at heq
      exact absurd (TCalcSpec.Term.app.inj heq).1 (by decide)

/-- **Negative Control (strict sort rejected as bound variable by `wfc/bound` and dummy by
    `wfd/cons`):** -/
theorem negative_control_strict_bound_and_dummy
    {env : MM0Env} {store : TTerm → Prop} {s : TTerm}
    (hInv : EnvInv env) (hS : StoreOk env store)
    (hStrict : ∃ r ∈ env.sorts, r.name = s ∧ r.strict = sym "tt") :
    ¬ SDerivable (MM0Theory store) []
        (.app "wf-ctx" [mkNil, mkNil, mkCons (.app "b-bound" [sym "x", s]) mkNil]) ∧
    ¬ SDerivable (MM0Theory store) []
        (.app "wf-dummies" [mkNil, mkCons (.app "b-bound" [sym "d", s]) mkNil]) := by
  obtain ⟨r, hr, rfl, hst⟩ := hStrict
  constructor
  · intro hd
    obtain ⟨rbs, hrbs, hwf⟩ := mm0Kernel_sound hInv hS hd [] [] rfl rfl
    have h0 : toRawCtx? (mkCons (.app "b-bound" [sym "x", r.name]) mkNil) =
        some [.bound (sym "x") r.name] := rfl
    rw [h0, Option.some.injEq] at hrbs; subst hrbs
    obtain ⟨_, ⟨info, hsig, hns⟩, _⟩ := hwf
    rw [hInv.sortSig_of_mem hr] at hsig; cases hsig
    have heq := (toSortInfo_strict_false_iff _ _ _ _).mp hns
    rw [hst] at heq
    exact absurd (TCalcSpec.Term.app.inj heq).1 (by decide)
  · intro hd
    obtain ⟨dRbs, hdRbs, hwf⟩ := mm0Kernel_sound hInv hS hd [] rfl
    have h0 : toRawCtx? (mkCons (.app "b-bound" [sym "d", r.name]) mkNil) =
        some [.bound (sym "d") r.name] := rfl
    rw [h0, Option.some.injEq] at hdRbs; subst hdRbs
    obtain ⟨_, ⟨info, hsig, hns, _⟩, _⟩ := hwf
    rw [hInv.sortSig_of_mem hr] at hsig; cases hsig
    have heq := (toSortInfo_strict_false_iff _ _ _ _).mp hns
    rw [hst] at heq
    exact absurd (TCalcSpec.Term.app.inj heq).1 (by decide)

/-- **Negative Control (duplicate specification binder rejected in-kernel by `wf-ctx`):**
    From any reachable store, `mm0/spec-axiom` cannot admit a specification entry whose
    binder list contains a repeated name `x` (covering both duplicate named binders and
    un-disambiguated duplicate blank `_` binders). -/
theorem negative_control_duplicate_spec_binder
    {rawSpecs : List RawSpecEntry} {store store' : TTerm → Prop}
    {t x s1 s2 concl : TTerm} {hyps : List TTerm}
    (hReach : MM0Reachable rawSpecs store)
    (hStep : MM0AdmitStep store
      (some (.axiomDecl t [.reg x s1 [], .reg x s2 []] hyps concl)) store') :
    False := by
  have hNd := mm0Reachable_spec_bindersNodup (.stepSpec hReach hStep) _
    (List.mem_append_right _ List.mem_cons_self)
  simp [RawSpecEntry.bindersNodup, rawCtxNames, RawBinder.name] at hNd

/-- **Negative Control (shadowing, duplicate, or non-bound specification dummy rejected
    in-kernel by `wf-dummies`):**
    From any reachable store, `mm0/spec-def` rejects a dummy that shadows a parameter (`x`),
    two dummies sharing a name (`d`), and a non-bound (regular) dummy. -/
theorem negative_control_duplicate_spec_dummy
    {rawSpecs : List RawSpecEntry} {store : TTerm → Prop}
    {c x d s1 s2 rs body : TTerm} {rds : List TTerm}
    (hReach : MM0Reachable rawSpecs store) :
    (∀ store', ¬ MM0AdmitStep store
      (some (.defBody c [.bound x s1] rs rds [.bound x s2] body)) store') ∧
    (∀ store', ¬ MM0AdmitStep store
      (some (.defBody c [] rs rds [.bound d s1, .bound d s2] body)) store') ∧
    (∀ store', ¬ MM0AdmitStep store
      (some (.defBody c [] rs rds [.reg d s1 []] body)) store') := by
  refine ⟨?_, ?_, ?_⟩
  · intro store' hStep
    have hNd := mm0Reachable_spec_bindersNodup (.stepSpec hReach hStep) _
      (List.mem_append_right _ List.mem_cons_self)
    simp [RawSpecEntry.bindersNodup, rawCtxNames, RawBinder.name] at hNd
  · intro store' hStep
    have hNd := mm0Reachable_spec_bindersNodup (.stepSpec hReach hStep) _
      (List.mem_append_right _ List.mem_cons_self)
    simp [RawSpecEntry.bindersNodup, rawCtxNames, RawBinder.name] at hNd
  · intro store' hStep
    have hNd := mm0Reachable_spec_bindersNodup (.stepSpec hReach hStep) _
      (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨_, hBnd⟩ := hNd
    obtain ⟨_, _, hEq⟩ := hBnd (.reg d s1 []) List.mem_cons_self
    cases hEq

end Controls

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.MM0KernelSoundness
