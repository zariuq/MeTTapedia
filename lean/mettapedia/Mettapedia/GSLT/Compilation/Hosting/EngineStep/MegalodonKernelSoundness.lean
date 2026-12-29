module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
public meta import Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.MegalodonKernelHelpers
public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.MegalodonKernelConversion
public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.MegalodonKernelCompleteness

/-!
# Soundness and Consistency of `MegalodonKernel.tcalc`

Proves end-to-end semantic soundness and consistency of the declarative 85-rule
Megalodon (HOTG / Mathdata) kernel `Mettapedia/metta/gslt/module/MegalodonKernel.tcalc`
in the family form (`D` for `plain-tp`, `G` for `has-type`, `H` for `hyp-prop`),
targeting `Mettapedia.Languages.Megalodon.KernelModel` and
`Mettapedia.Languages.Megalodon.KernelSemanticSoundness` through the single
parameterized total translation (`toTp`, `toTm`, `toPf`) in `MegalodonKernelHelpers`.

1. **What is proved vs. what is checked (honest boundary):**
   * **Proved in the Lean kernel:** rule-count verification (`megalodonKernel_rule_counts`,
     zero axioms), context-indexed preservation of all 76 `PaperRule` entries (`69` `infer`
     rules constructively, `7` `admit` rules vacuously inside `megalodonKernel_rules_preserve`),
     including Part 1's head steps, weak heads, steps, reductions and conversion read through
     `MegalodonKernelConversion` (`HeadStep`, `WhnfHead`, `BetaEtaDeltaConv`), and the
     elimination rules that read a proposition at its weak head; derived conversion between
     propositions is `ConvLazy` (`megalodonKernel_conv_convLazy`), and conversely, under the
     sorted reading, `ConvLazy` between translated plain propositions is derived when the store
     holds a plain entry for every definition (`megalodonKernel_conv_iff_convLazy`, through
     `MegalodonKernelCompleteness`); explicit
     protected-fragment invariants (`tmProt` and `SourceScopeInvariant.Protected`),
     Part 4 beta-eta normal-form adequacy under universal-wildcard disequation
     (`megalodonKernel_nf_sound`), all 7 Part 6 `admit` transition steps (including
     acyclic `adm/realize` via Part 7a `no-reach`), all 9 Part 7b forward support rules
     (`megalodonKernel_support_sound`), the comparison derived from `MegalodonConversion.module`
     (`megalodonKernel_strategy_adequacy`), standard
     constructed-model soundness (`megalodonKernel_model_sound`), consistency
     (`megalodonKernel_not_provable_falsity`, `megalodonKernel_not_provable_falsity_unsorted`,
     `megalodonKernel_fullReachable_not_provable_falsity`), and all positive and negative
     controls below.
   * **Checked by build-time `#guard` evaluation (NOT a kernel theorem):**
     `megalodonKernelText` embeds `Mettapedia/metta/gslt/module/MegalodonKernel.tcalc`
     verbatim via `include_str`, and `megalodonKernelBody` takes its verbatim suffix
     starting at `(family D plain-tp)` (`117` parsed entries, skipping the comment and
     `(signature ...)` header because whole-file `TCalcSpec.Text.readFile` currently rejects
     nested binder field lists such as `:fields ((bind Tp))`). Elaboration-time `#guard`
     checks verify that `readFile megalodonKernelBody` matches `megalodonRules` (76
     `infer`/`admit` rules via `decodeRules`), `megalodonSupportForms` (9 Part 7b `transform`
     entries), `megalodonFamilyForms` (3 `family` declarations), and `megalodonModeForms`
     (14 modes, each declaring only its inputs and outputs). The build fails if the `.tcalc`
     file drifts, but `#guard` is evaluation, not a kernel proof term. We omit `native_decide`
     (`Lean.ofReduceBool`).
2. **Execution (honest boundary):**
   * The text declares no evaluation strategy: `whnf` and `conv` are judgments defined by the
     rules of Part 1, and the store holds no derived judgment (`StoreOk`). A runtime may decide
     conversion by a method these theorems license: derived `conv` between well-formed
     propositions is exactly `ConvLazy` (`megalodonKernel_conv_iff_convLazy`), and the comparison derived
     from the companion `MegalodonConversion.module` decides `ConvLazy` on propositions
     (`megalodonKernel_strategy_adequacy`, `authored_prop_conv_iff_convLazy`).
   * C code generated from an earlier version of this text, which declared `WeakHead` and
     `Lazily` strategies, is not verified by these theorems.
3. **Protected fragment:**
   * `tm/tapp`, `tm/tlam`, and `prop/tall` execute `(reset (G) ...)`, clearing term
     variables inside every polymorphic region (`TypeApp`, `TypeLam`, `TypeAll`), and
     `pf/tall-i` requires `(empty (G H))`. This matches `SourceScopeInvariant.Protected`
     and `RuleModuleLazyConv.tmProt` (stricter than stock `mathdata.ml:1142,1150`).
   * `pf/imp-i` checks `(has-type $P Prop)` rather than `(is-prop $P)`, rejecting
     prefix `TypeAll` hypotheses (`mathdata.ml:1233`). `Gpa` has no rule and is always
     refused.
4. **Sort and wildcard boundaries:**
   * `Base` is declared `(ctor Base 1 :sort Tp :fields (Idx) :abs)`, whereas `tp/base`
     has no explicit index-sort premise in the unsorted `RuleFileReader` model. Under
     `BasePolicy.sorted` (`BaseSortedInst`, requiring closed ground `Idx` at `tp/base`),
     distinct base-type indices map injectively via `encIdx` so arbitrary distinct
     carriers `I.Carrier i` in `KernelModel.EnvInterpretation` are sound. Under
     `BasePolicy.collapsed` (`Base _ ↦ .base .z`), raw unsorted `RuleFileReader.PaperTheory`
     is still proved unconditionally consistent (`megalodonKernel_not_provable_falsity_unsorted`).
   * `RuleFileReader.PremInst.neq` reads disequations directly through
     `TCalcSpec.HigherOrder.hoDiffers` with wildcard local slots (`$_f`, `$_b`, `$_A`) left
     unbound (Law 6 sound disequation, matching both compiled C11 and interpreted reference
     engines). `ptp/plain` and `prop/plain` do not rely on the disequation for soundness
     (neither `plain-tp` nor `has-type` derives `Forall` or `TypeAll`). Semantic soundness
     and `WellTypedEnv` do not depend on `is-nf`; for Part 4's syntactic normal-form check
     itself, `megalodonKernel_nf_sound` proves exact `TmNf m m` under `TermIsNf`.
-/

@[expose] public section

set_option autoImplicit false

universe w

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.MegalodonKernelSoundness

open TCalcSpec TCalcSpec.HigherOrder TCalcSpec.Text TCalcSpec.Theory
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.MegalodonKernelHelpers
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.MegalodonKernelConversion
open Mettapedia.Languages.Megalodon
open Mettapedia.Languages.Megalodon.RuleModuleBindings
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.RuleModuleHoleSoundness
open Mettapedia.Languages.Megalodon.TheoryAdmissionSoundness
open Mettapedia.Languages.Megalodon.KernelExactAdmission
open Mettapedia.Languages.Megalodon.KernelModel
open Mettapedia.Languages.Megalodon.KernelSemanticSoundness
open Mettapedia.Languages.Megalodon.PlainConversion

/-! ## Verbatim embedded `.tcalc` source and `#guard` alignment checks -/

/-- Verbatim text of `Mettapedia/metta/gslt/module/MegalodonKernel.tcalc`. -/
def megalodonKernelText : String :=
  include_str "../../../../../../../metta/gslt/module/MegalodonKernel.tcalc"

protected def sliceFrom (marker : String) (s : String) : String :=
  match s.splitOn marker with
  | _ :: rest => marker ++ String.intercalate marker rest
  | [] => ""

open Mettapedia.GSLT.Compilation.Hosting.EngineStep.MegalodonKernelSoundness (sliceFrom)

/-- Verbatim suffix starting at `(family D plain-tp)` (`17,523` chars, `97` parsed entries;
    omits only the preceding comments and `(signature ...)` block pending nested `:fields`
    support in `TCalcSpec.Text.readFile`). -/
def megalodonKernelBody : String :=
  sliceFrom "(family D plain-tp)" megalodonKernelText

protected abbrev a0 (f : String) : TTerm := .app f []
protected abbrev ap (f : String) (xs : List TTerm) : TTerm := .app f xs
protected abbrev l (i : Nat) : TTerm := .loc i
protected abbrev bv (i : Nat) : TTerm := .bvar i
protected abbrev pa (p : String) (xs : List TTerm) : PaperPrem := .atom p xs
protected abbrev pn (x y : TTerm) : PaperPrem := .neq x y
protected abbrev pab (g : TTerm) : PaperPrem := .absent g
protected abbrev pf (x : Nat) (bs : List PaperPrem) : PaperPrem := .fresh x bs
protected abbrev pw (f : String) (xs : List TTerm) (bs : List PaperPrem) : PaperPrem := .withAssump f xs bs
protected abbrev pr (fs : List String) (bs : List PaperPrem) : PaperPrem := .reset fs bs
protected abbrev pe (fs : List String) : PaperPrem := .empty fs
protected abbrev ri (nm : String) (ls : List String) (ps : List PaperPrem) (cs : List TTerm) : PaperRule :=
  ⟨.infer, nm, ls, ps, cs⟩
protected abbrev ra (nm : String) (ls : List String) (ps : List PaperPrem) (cs : List TTerm) : PaperRule :=
  ⟨.admit, nm, ls, ps, cs⟩

open Mettapedia.GSLT.Compilation.Hosting.EngineStep.MegalodonKernelSoundness (ap ri ra l pa pf pab bv a0 pn pr pw pe)

def megalodonRules : List PaperRule := [
  ri "head/beta" ["$A", "$b", "$u"] [] [ap "head-step" [ap "App" [ap "Lam" [l 0, .lam (ap "@apply" [l 1, bv 0])], l 2], ap "@apply" [l 1, l 2]]],
  ri "head/tbeta" ["$b", "$A"] [] [ap "head-step" [ap "TypeApp" [ap "TypeLam" [.lam (ap "@apply" [l 0, bv 0])], l 1], ap "@apply" [l 0, l 1]]],
  ri "head/unfold" ["$c", "$k", "$b"] [pa "entry" [ap "Named" [l 0], ap "body" [l 1, l 2]]] [ap "head-step" [ap "Named" [l 0], l 2]],
  ri "head/app" ["$f", "$g", "$u"] [pa "head-step" [l 0, l 1]] [ap "head-step" [ap "App" [l 0, l 2], ap "App" [l 1, l 2]]],
  ri "head/tapp" ["$f", "$g", "$A"] [pa "head-step" [l 0, l 1]] [ap "head-step" [ap "TypeApp" [l 0, l 2], ap "TypeApp" [l 1, l 2]]],
  ri "whnf/imp" ["$p", "$q"] [] [ap "whnf" [ap "Imp" [l 0, l 1], ap "Imp" [l 0, l 1]]],
  ri "whnf/all" ["$A", "$b"] [] [ap "whnf" [ap "All" [l 0, .lam (ap "@apply" [l 1, bv 0])], ap "All" [l 0, .lam (ap "@apply" [l 1, bv 0])]]],
  ri "whnf/tall" ["$b"] [] [ap "whnf" [ap "TypeAll" [.lam (ap "@apply" [l 0, bv 0])], ap "TypeAll" [.lam (ap "@apply" [l 0, bv 0])]]],
  ri "whnf/step" ["$m", "$n", "$v"] [pa "head-step" [l 0, l 1], pa "whnf" [l 1, l 2]] [ap "whnf" [l 0, l 2]],
  ri "step/head" ["$m", "$n"] [pa "head-step" [l 0, l 1]] [ap "step" [l 0, l 1]],
  ri "step/eta" ["$A", "$f"] [] [ap "step" [ap "Lam" [l 0, .lam (ap "App" [l 1, bv 0])], l 1]],
  ri "step/teta" ["$f"] [] [ap "step" [ap "TypeLam" [.lam (ap "TypeApp" [l 0, bv 0])], l 0]],
  ri "step/app-fn" ["$f", "$g", "$u"] [pa "step" [l 0, l 1]] [ap "step" [ap "App" [l 0, l 2], ap "App" [l 1, l 2]]],
  ri "step/app-arg" ["$u", "$v", "$f"] [pa "step" [l 0, l 1]] [ap "step" [ap "App" [l 2, l 0], ap "App" [l 2, l 1]]],
  ri "step/lam" ["", "$b", "$c", "$A"] [pf 0 [pa "step" [ap "@apply" [l 1, l 0], ap "@apply" [l 2, l 0]]]] [ap "step" [ap "Lam" [l 3, .lam (ap "@apply" [l 1, bv 0])], ap "Lam" [l 3, .lam (ap "@apply" [l 2, bv 0])]]],
  ri "step/imp-l" ["$p", "$r", "$q"] [pa "step" [l 0, l 1]] [ap "step" [ap "Imp" [l 0, l 2], ap "Imp" [l 1, l 2]]],
  ri "step/imp-r" ["$q", "$r", "$p"] [pa "step" [l 0, l 1]] [ap "step" [ap "Imp" [l 2, l 0], ap "Imp" [l 2, l 1]]],
  ri "step/all" ["", "$b", "$c", "$A"] [pf 0 [pa "step" [ap "@apply" [l 1, l 0], ap "@apply" [l 2, l 0]]]] [ap "step" [ap "All" [l 3, .lam (ap "@apply" [l 1, bv 0])], ap "All" [l 3, .lam (ap "@apply" [l 2, bv 0])]]],
  ri "step/tapp" ["$f", "$g", "$A"] [pa "step" [l 0, l 1]] [ap "step" [ap "TypeApp" [l 0, l 2], ap "TypeApp" [l 1, l 2]]],
  ri "step/tlam" ["", "$b", "$c"] [pf 0 [pa "step" [ap "@apply" [l 1, l 0], ap "@apply" [l 2, l 0]]]] [ap "step" [ap "TypeLam" [.lam (ap "@apply" [l 1, bv 0])], ap "TypeLam" [.lam (ap "@apply" [l 2, bv 0])]]],
  ri "step/tall" ["", "$b", "$c"] [pf 0 [pa "step" [ap "@apply" [l 1, l 0], ap "@apply" [l 2, l 0]]]] [ap "step" [ap "TypeAll" [.lam (ap "@apply" [l 1, bv 0])], ap "TypeAll" [.lam (ap "@apply" [l 2, bv 0])]]],
  ri "red/refl" ["$m"] [] [ap "reduces" [l 0, l 0]],
  ri "red/step" ["$m", "$n", "$v"] [pa "step" [l 0, l 1], pa "reduces" [l 1, l 2]] [ap "reduces" [l 0, l 2]],
  ri "conv/join" ["$a", "$c", "$b"] [pa "reduces" [l 0, l 1], pa "reduces" [l 2, l 1]] [ap "conv" [l 0, l 2]],
  ri "tp/prop" [] [] [ap "plain-tp" [a0 "Prop"]],
  ri "tp/base" ["$i"] [] [ap "plain-tp" [ap "Base" [l 0]]],
  ri "tp/arr" ["$A", "$B"] [pa "plain-tp" [l 0], pa "plain-tp" [l 1]] [ap "plain-tp" [ap "Arr" [l 0, l 1]]],
  ri "ptp/all" ["", "$A"] [pf 0 [pw "D" [l 0] [pa "poly-tp" [ap "@apply" [l 1, l 0]]]]] [ap "poly-tp" [ap "Forall" [.lam (ap "@apply" [l 1, bv 0])]]],
  ri "ptp/plain" ["$A", "$_b"] [pn (l 0) (ap "Forall" [l 1]), pa "plain-tp" [l 0]] [ap "poly-tp" [l 0]],
  ri "tm/prim" ["$i", "$A"] [pa "prim-type" [l 0, l 1]] [ap "has-type" [ap "Prim" [l 0], l 1]],
  ri "tm/const" ["$c", "$A"] [pa "term-type" [l 0, l 1]] [ap "has-type" [ap "Named" [l 0], l 1]],
  ri "tm/app" ["$f", "$A", "$B", "$u"] [pa "has-type" [l 0, ap "Arr" [l 1, l 2]], pa "has-type" [l 3, l 1]] [ap "has-type" [ap "App" [l 0, l 3], l 2]],
  ri "tm/lam" ["$A", "", "$b", "$B"] [pa "plain-tp" [l 0], pf 1 [pw "G" [l 1, l 0] [pa "has-type" [ap "@apply" [l 2, l 1], l 3]]]] [ap "has-type" [ap "Lam" [l 0, .lam (ap "@apply" [l 2, bv 0])], ap "Arr" [l 0, l 3]]],
  ri "tm/imp" ["$p", "$q"] [pa "has-type" [l 0, a0 "Prop"], pa "has-type" [l 1, a0 "Prop"]] [ap "has-type" [ap "Imp" [l 0, l 1], a0 "Prop"]],
  ri "tm/all" ["$A", "", "$b"] [pa "plain-tp" [l 0], pf 1 [pw "G" [l 1, l 0] [pa "has-type" [ap "@apply" [l 2, l 1], a0 "Prop"]]]] [ap "has-type" [ap "All" [l 0, .lam (ap "@apply" [l 2, bv 0])], a0 "Prop"]],
  ri "tm/tapp" ["$A", "$f", "$B"] [pa "plain-tp" [l 0], pr ["G"] [pa "has-type" [l 1, ap "Forall" [.lam (ap "@apply" [l 2, bv 0])]]]] [ap "has-type" [ap "TypeApp" [l 1, l 0], ap "@apply" [l 2, l 0]]],
  ri "tm/tlam" ["", "$b", "$B"] [pf 0 [pw "D" [l 0] [pr ["G"] [pa "has-type" [ap "@apply" [l 1, l 0], ap "@apply" [l 2, l 0]]]]]] [ap "has-type" [ap "TypeLam" [.lam (ap "@apply" [l 1, bv 0])], ap "Forall" [.lam (ap "@apply" [l 2, bv 0])]]],
  ri "prop/tall" ["", "$p"] [pf 0 [pw "D" [l 0] [pr ["G"] [pa "is-prop" [ap "@apply" [l 1, l 0]]]]]] [ap "is-prop" [ap "TypeAll" [.lam (ap "@apply" [l 1, bv 0])]]],
  ri "prop/plain" ["$p", "$_b"] [pn (l 0) (ap "TypeAll" [l 1]), pa "has-type" [l 0, a0 "Prop"]] [ap "is-prop" [l 0]],
  ri "nf/var" ["$x"] [] [ap "is-nf" [ap "fv" [l 0]]],
  ri "nf/prim" ["$i"] [] [ap "is-nf" [ap "Prim" [l 0]]],
  ri "nf/const" ["$c"] [] [ap "is-nf" [ap "Named" [l 0]]],
  ri "nf/app" ["$f", "$_A", "$_b", "$u"] [pn (l 0) (ap "Lam" [l 1, l 2]), pa "is-nf" [l 0], pa "is-nf" [l 3]] [ap "is-nf" [ap "App" [l 0, l 3]]],
  ri "nf/tapp" ["$f", "$_b", "$A"] [pn (l 0) (ap "TypeLam" [l 1]), pa "is-nf" [l 0]] [ap "is-nf" [ap "TypeApp" [l 0, l 2]]],
  ri "nf/imp" ["$p", "$q"] [pa "is-nf" [l 0], pa "is-nf" [l 1]] [ap "is-nf" [ap "Imp" [l 0, l 1]]],
  ri "nf/all" ["", "$b", "$A"] [pf 0 [pa "is-nf" [ap "@apply" [l 1, l 0]]]] [ap "is-nf" [ap "All" [l 2, .lam (ap "@apply" [l 1, bv 0])]]],
  ri "nf/tall" ["", "$b"] [pf 0 [pa "is-nf" [ap "@apply" [l 1, l 0]]]] [ap "is-nf" [ap "TypeAll" [.lam (ap "@apply" [l 1, bv 0])]]],
  ri "nf/lam" ["$b", "$_f", "", "$A"] [pn (.lam (ap "@apply" [l 0, bv 0])) (.lam (ap "App" [l 1, bv 0])), pf 2 [pa "is-nf" [ap "@apply" [l 0, l 2]]]] [ap "is-nf" [ap "Lam" [l 3, .lam (ap "@apply" [l 0, bv 0])]]],
  ri "nf/tlam" ["$b", "$_f", ""] [pn (.lam (ap "@apply" [l 0, bv 0])) (.lam (ap "TypeApp" [l 1, bv 0])), pf 2 [pa "is-nf" [ap "@apply" [l 0, l 2]]]] [ap "is-nf" [ap "TypeLam" [.lam (ap "@apply" [l 0, bv 0])]]],
  ri "pf/hyp" ["$h", "$P"] [pa "hyp-prop" [l 0, l 1]] [ap "proves" [ap "Hyp" [l 0], l 1]],
  ri "pf/known" ["$k", "$P"] [pa "known-prop" [l 0, l 1]] [ap "proves" [ap "Known" [l 0], l 1]],
  ri "pf/imp-e" ["$d", "$T", "$P", "$Q", "$e"] [pa "proves" [l 0, l 1], pr ["D", "G", "H"] [pa "whnf" [l 1, ap "Imp" [l 2, l 3]]], pa "checks-pf" [l 4, l 2]] [ap "proves" [ap "ProofApp" [l 0, l 4], l 3]],
  ri "pf/all-e" ["$d", "$T", "$A", "$P", "$u"] [pa "proves" [l 0, l 1], pr ["D", "G", "H"] [pa "whnf" [l 1, ap "All" [l 2, .lam (ap "@apply" [l 3, bv 0])]]], pa "has-type" [l 4, l 2]] [ap "proves" [ap "TermApp" [l 0, l 4], ap "@apply" [l 3, l 4]]],
  ri "pf/tall-e" ["$A", "$d", "$T", "$P"] [pa "plain-tp" [l 0], pa "proves" [l 1, l 2], pr ["D", "G", "H"] [pa "whnf" [l 2, ap "TypeAll" [.lam (ap "@apply" [l 3, bv 0])]]]] [ap "proves" [ap "PfTypeApp" [l 1, l 0], ap "@apply" [l 3, l 0]]],
  ri "pf/imp-i" ["$P", "", "$d", "$Q"] [pa "has-type" [l 0, a0 "Prop"], pf 1 [pw "H" [l 1, l 0] [pa "proves" [ap "@apply" [l 2, l 1], l 3]]]] [ap "proves" [ap "ProofLam" [l 0, .lam (ap "@apply" [l 2, bv 0])], ap "Imp" [l 0, l 3]]],
  ri "pf/all-i" ["$A", "", "$d", "$P"] [pa "plain-tp" [l 0], pf 1 [pw "G" [l 1, l 0] [pa "proves" [ap "@apply" [l 2, l 1], ap "@apply" [l 3, l 1]]]]] [ap "proves" [ap "TermLam" [l 0, .lam (ap "@apply" [l 2, bv 0])], ap "All" [l 0, .lam (ap "@apply" [l 3, bv 0])]]],
  ri "pf/tall-i" ["", "$d", "$P"] [pe ["G", "H"], pf 0 [pw "D" [l 0] [pa "proves" [ap "@apply" [l 1, l 0], ap "@apply" [l 2, l 0]]]]] [ap "proves" [ap "PfTypeLam" [.lam (ap "@apply" [l 1, bv 0])], ap "TypeAll" [.lam (ap "@apply" [l 2, bv 0])]]],
  ri "pf/conv" ["$d", "$P", "$Q"] [pa "proves" [l 0, l 1], pr ["D", "G", "H"] [pa "conv" [l 1, l 2]]] [ap "checks-pf" [l 0, l 2]],
  ra "adm/param" ["$k", "$next", "$c", "$A", "$_t"] [pa "take" [ap "adm-state" [l 0]], pa "read" [ap "adm-param" [l 0, l 1, l 2, l 3], ap "sel-param" [l 2, l 3]], pab (ap "term-type" [l 2, l 4]), pa "poly-tp" [l 3]] [ap "term-type" [l 2, l 3], ap "entry" [ap "Named" [l 2], a0 "none"], ap "admitted" [l 0, l 2], ap "adm-state" [l 1]],
  ra "adm/def" ["$k", "$next", "$c", "$A", "$b", "$_t"] [pa "take" [ap "adm-state" [l 0]], pa "read" [ap "adm-def" [l 0, l 1, l 2, l 3, l 4]], pab (ap "term-type" [l 2, l 5]), pa "poly-tp" [l 3], pa "is-nf" [l 4], pa "has-type" [l 4, l 3]] [ap "term-type" [l 2, l 3], ap "entry" [ap "Named" [l 2], ap "body" [l 0, l 4]], ap "admitted" [l 0, l 2], ap "adm-state" [l 1]],
  ra "adm/realize" ["$k", "$c", "$next", "$A", "$b"] [pa "take" [ap "adm-state" [l 0], ap "entry" [ap "Named" [l 1], a0 "none"]], pa "read" [ap "adm-realize" [l 0, l 2, l 1, l 3, l 4], ap "term-type" [l 1, l 3], ap "identity" [l 1, l 3, l 4]], pa "poly-tp" [l 3], pa "is-nf" [l 4], pa "has-type" [l 4, l 3], pa "no-reach" [l 1, l 4]] [ap "entry" [ap "Named" [l 1], ap "body" [l 0, l 4]], ap "admitted" [l 0, l 1], ap "adm-state" [l 2]],
  ra "adm/axiom" ["$k", "$next", "$kname", "$P", "$_p"] [pa "take" [ap "adm-state" [l 0]], pa "read" [ap "adm-axiom" [l 0, l 1, l 2, l 3], ap "sel-known" [l 2, l 3]], pab (ap "known-prop" [l 2, l 4]), pa "is-prop" [l 3]] [ap "known-prop" [l 2, l 3], ap "known-auth" [l 2, a0 "axiom"], ap "known-dep-ax" [l 2, l 2], ap "admitted" [l 0, l 2], ap "adm-state" [l 1]],
  ra "adm/hole" ["$k", "$next", "$kname", "$P", "$_p"] [pa "take" [ap "adm-state" [l 0]], pa "read" [ap "adm-hole" [l 0, l 1, l 2, l 3]], pab (ap "known-prop" [l 2, l 4]), pa "is-prop" [l 3]] [ap "known-prop" [l 2, l 3], ap "known-auth" [l 2, a0 "hole"], ap "known-dep-hole" [l 2, l 2], ap "admitted" [l 0, l 2], ap "adm-state" [l 1]],
  ra "adm/thm" ["$k", "$next", "$kname", "$P", "$d", "$_p"] [pa "take" [ap "adm-state" [l 0]], pa "read" [ap "adm-thm" [l 0, l 1, l 2, l 3, l 4]], pab (ap "known-prop" [l 2, l 5]), pa "is-prop" [l 3], pa "checks-pf" [l 4, l 3]] [ap "known-prop" [l 2, l 3], ap "known-auth" [l 2, a0 "thm"], ap "pf-collect" [l 2, l 4], ap "admitted" [l 0, l 2], ap "adm-state" [l 1]],
  ra "adm/conj" ["$k", "$next", "$P"] [pa "take" [ap "adm-state" [l 0]], pa "read" [ap "adm-conj" [l 0, l 1, l 2]], pa "is-prop" [l 2]] [ap "admitted" [l 0, a0 "conj"], ap "adm-state" [l 1]],
  ri "nr/var" ["$c", "$x"] [] [ap "no-reach" [l 0, ap "fv" [l 1]]],
  ri "nr/prim" ["$c", "$i"] [] [ap "no-reach" [l 0, ap "Prim" [l 1]]],
  ri "nr/param" ["$m", "$c"] [pa "entry" [ap "Named" [l 0], a0 "none"], pn (l 1) (l 0)] [ap "no-reach" [l 1, ap "Named" [l 0]]],
  ri "nr/def" ["$m", "$rk", "$b", "$c"] [pa "entry" [ap "Named" [l 0], ap "body" [l 1, l 2]], pn (l 3) (l 0), pa "no-reach" [l 3, l 2]] [ap "no-reach" [l 3, ap "Named" [l 0]]],
  ri "nr/app" ["$c", "$f", "$u"] [pa "no-reach" [l 0, l 1], pa "no-reach" [l 0, l 2]] [ap "no-reach" [l 0, ap "App" [l 1, l 2]]],
  ri "nr/imp" ["$c", "$p", "$q"] [pa "no-reach" [l 0, l 1], pa "no-reach" [l 0, l 2]] [ap "no-reach" [l 0, ap "Imp" [l 1, l 2]]],
  ri "nr/tapp" ["$c", "$f", "$A"] [pa "no-reach" [l 0, l 1]] [ap "no-reach" [l 0, ap "TypeApp" [l 1, l 2]]],
  ri "nr/lam" ["", "$c", "$b", "$A"] [pf 0 [pa "no-reach" [l 1, ap "@apply" [l 2, l 0]]]] [ap "no-reach" [l 1, ap "Lam" [l 3, .lam (ap "@apply" [l 2, bv 0])]]],
  ri "nr/all" ["", "$c", "$b", "$A"] [pf 0 [pa "no-reach" [l 1, ap "@apply" [l 2, l 0]]]] [ap "no-reach" [l 1, ap "All" [l 3, .lam (ap "@apply" [l 2, bv 0])]]],
  ri "nr/tlam" ["", "$c", "$b"] [pf 0 [pa "no-reach" [l 1, ap "@apply" [l 2, l 0]]]] [ap "no-reach" [l 1, ap "TypeLam" [.lam (ap "@apply" [l 2, bv 0])]]],
  ri "nr/tall" ["", "$c", "$b"] [pf 0 [pa "no-reach" [l 1, ap "@apply" [l 2, l 0]]]] [ap "no-reach" [l 1, ap "TypeAll" [.lam (ap "@apply" [l 2, bv 0])]]]
]

def megalodonSupportForms : List TTerm := [
  ap "transform" [a0 "use/known", ap "read" [ap "pf-collect" [a0 "$t", ap "Known" [a0 "$k"]]], ap "make" [ap "pf-uses" [a0 "$t", a0 "$k"]]],
  ap "transform" [a0 "use/tmap", ap "read" [ap "pf-collect" [a0 "$t", ap "TermApp" [a0 "$d", a0 "$u"]]], ap "make" [ap "pf-collect" [a0 "$t", a0 "$d"]]],
  ap "transform" [a0 "use/pfap", ap "read" [ap "pf-collect" [a0 "$t", ap "ProofApp" [a0 "$d", a0 "$e"]]], ap "make" [ap "pf-collect" [a0 "$t", a0 "$d"], ap "pf-collect" [a0 "$t", a0 "$e"]]],
  ap "transform" [a0 "use/tpap", ap "read" [ap "pf-collect" [a0 "$t", ap "PfTypeApp" [a0 "$d", a0 "$A"]]], ap "make" [ap "pf-collect" [a0 "$t", a0 "$d"]]],
  ap "transform" [a0 "use/plam", ap "read" [ap "pf-collect" [a0 "$t", ap "ProofLam" [a0 "$P", .lam (ap "$d" [bv 0])]]], ap "make" [ap "pf-collect" [a0 "$t", ap "$d" [ap "fv" [a0 "dep"]]]]],
  ap "transform" [a0 "use/mlam", ap "read" [ap "pf-collect" [a0 "$t", ap "TermLam" [a0 "$A", .lam (ap "$d" [bv 0])]]], ap "make" [ap "pf-collect" [a0 "$t", ap "$d" [ap "fv" [a0 "dep"]]]]],
  ap "transform" [a0 "use/tlam", ap "read" [ap "pf-collect" [a0 "$t", ap "PfTypeLam" [.lam (ap "$d" [bv 0])]]], ap "make" [ap "pf-collect" [a0 "$t", ap "$d" [ap "fv" [a0 "dep"]]]]],
  ap "transform" [a0 "dep/ax", ap "read" [ap "pf-uses" [a0 "$t", a0 "$k"], ap "known-dep-ax" [a0 "$k", a0 "$ax"]], ap "make" [ap "known-dep-ax" [a0 "$t", a0 "$ax"]]],
  ap "transform" [a0 "dep/hole", ap "read" [ap "pf-uses" [a0 "$t", a0 "$k"], ap "known-dep-hole" [a0 "$k", a0 "$h"]], ap "make" [ap "known-dep-hole" [a0 "$t", a0 "$h"]]]
]

def megalodonFamilyForms : List TTerm := [
  ap "family" [a0 "D", a0 "plain-tp"],
  ap "family" [a0 "G", a0 "has-type"],
  ap "family" [a0 "H", a0 "hyp-prop"]
]

def megalodonModeForms : List TTerm := [
  ap "mode" [a0 "hyp-prop", ap "in" [a0 "$h"], ap "out" [a0 "$P"]],
  ap "mode" [a0 "plain-tp", ap "in" [a0 "$A"]],
  ap "mode" [a0 "poly-tp", ap "in" [a0 "$A"]],
  ap "mode" [a0 "has-type", ap "in" [a0 "$m"], ap "out" [a0 "$A"]],
  ap "mode" [a0 "is-prop", ap "in" [a0 "$p"]],
  ap "mode" [a0 "is-nf", ap "in" [a0 "$m"]],
  ap "mode" [a0 "head-step", ap "in" [a0 "$m"], ap "out" [a0 "$n"]],
  ap "mode" [a0 "whnf", ap "in" [a0 "$m"], ap "out" [a0 "$v"]],
  ap "mode" [a0 "step", ap "in" [a0 "$m"], ap "out" [a0 "$n"]],
  ap "mode" [a0 "reduces", ap "in" [a0 "$m"], ap "out" [a0 "$n"]],
  ap "mode" [a0 "conv", ap "in" [a0 "$a", a0 "$b"]],
  ap "mode" [a0 "proves", ap "in" [a0 "$d"], ap "out" [a0 "$P"]],
  ap "mode" [a0 "checks-pf", ap "in" [a0 "$d", a0 "$P"]],
  ap "mode" [a0 "no-reach", ap "in" [a0 "$c", a0 "$m"]]
]

private def paperPremBeq : PaperPrem → PaperPrem → Bool
  | .atom p₁ a₁, .atom p₂ a₂ => p₁ == p₂ && TCalcSpec.Term.beqList a₁ a₂
  | .neq x₁ y₁, .neq x₂ y₂ => x₁ == x₂ && y₁ == y₂
  | .absent g₁, .absent g₂ => g₁ == g₂
  | .fresh x₁ b₁, .fresh x₂ b₂ => x₁ == x₂ && paperPremListBeq b₁ b₂
  | .each e₁ c₁ s₁ b₁, .each e₂ c₂ s₂ b₂ =>
      e₁ == e₂ && reprStr c₁ == reprStr c₂ && s₁ == s₂ && paperPremBeq b₁ b₂
  | .withAssump f₁ a₁ b₁, .withAssump f₂ a₂ b₂ =>
      f₁ == f₂ && TCalcSpec.Term.beqList a₁ a₂ && paperPremListBeq b₁ b₂
  | .reset f₁ b₁, .reset f₂ b₂ => f₁ == f₂ && paperPremListBeq b₁ b₂
  | .empty f₁, .empty f₂ => f₁ == f₂
  | _, _ => false
where
  paperPremListBeq : List PaperPrem → List PaperPrem → Bool
    | [], [] => true
    | p :: ps, q :: qs => paperPremBeq p q && paperPremListBeq ps qs
    | _, _ => false

private def paperRuleBeq (r₁ r₂ : PaperRule) : Bool :=
  r₁.kind == r₂.kind && r₁.name == r₂.name && r₁.localNames == r₂.localNames &&
    paperPremBeq.paperPremListBeq r₁.prems r₂.prems &&
    TCalcSpec.Term.beqList r₁.concls r₂.concls

private def paperRuleListBeq : List PaperRule → List PaperRule → Bool
  | [], [] => true
  | r₁ :: rs₁, r₂ :: rs₂ => paperRuleBeq r₁ r₂ && paperRuleListBeq rs₁ rs₂
  | _, _ => false

-- Build-time structural alignment checks against verbatim `megalodonKernelBody`
-- (117 entries, 85 authored rules = 69 infer + 7 admit + 9 forward support, 3 scoped families,
-- 14 judgment modes that declare only inputs and outputs; NOT kernel proofs).
#guard match readFile megalodonKernelBody with
  | .ok es =>
      let sups := es.filterMap fun
        | Entry.form t@(.app "transform" _) => some t
        | _ => none
      let fams := es.filterMap fun
        | Entry.form t@(.app "family" _) => some t
        | _ => none
      let modes := es.filterMap fun
        | Entry.form t@(.app "mode" _) => some t
        | _ => none
      match decodeRules (.spine "cons" "nil") es with
      | some rs =>
          es.length == 117 &&
          rs.length == 76 && paperRuleListBeq rs megalodonRules &&
          TCalcSpec.Term.beqList sups megalodonSupportForms &&
          TCalcSpec.Term.beqList fams megalodonFamilyForms &&
          TCalcSpec.Term.beqList modes megalodonModeForms
      | none => false
  | .error _ => false

/-- Kernel check (zero axioms): exact rule counts for all 85 authored rules of `MegalodonKernel.tcalc`
    (`69` `infer` + `7` `admit` + `9` Part 7b support = `85`), its 3 families and its 14 modes. -/
theorem megalodonKernel_rule_counts :
    megalodonRules.length = 76 ∧
    (megalodonRules.filter (·.kind == .infer)).length = 69 ∧
    (megalodonRules.filter (·.kind == .admit)).length = 7 ∧
    megalodonSupportForms.length = 9 ∧
    megalodonFamilyForms.length = 3 ∧
    megalodonModeForms.length = 14 ∧
    megalodonRules.length + megalodonSupportForms.length = 85 := by
  decide +kernel

/-- Scoped family head mapping matching `megalodonFamilyForms`:
    `D ↦ plain-tp`, `G ↦ has-type`, `H ↦ hyp-prop`. -/
def megalodonFamHead : String → String
  | "D" => "plain-tp"
  | "G" => "has-type"
  | "H" => "hyp-prop"
  | f   => f

/-! ## Part 1: Soundness of all 5 conversion rules (`Beta`, `TypeBeta`, `Eta`, `TypeEta`, `Unfold`) -/

/-- `Beta`: `(App (Lam A (x. (b x))) u) ~> (b u)` is sound in `BetaEtaDeltaConv` on every
    protected (`tmBindClosed`) body. -/
theorem conv_beta_sound {bp : BasePolicy} {tt : TermTrie} {ds gs : List Nat}
    {A body u : TTerm} {a : Tp} {b u' : Tm}
    (hlcB : locallyClosed 1 body = true) (hlcU : locallyClosed 0 u = true)
    (hbc : tmBindClosed b = true)
    (_hA : toTp bp [] ds A = some a)
    (hb : toTm bp [.tm] ds gs body = some b)
    (hu : toTm bp [] ds gs u = some u') :
    ∃ r, toTm bp [] ds gs (hoSubst (hoInstMap 0 u) body) = some r ∧
      r = tmInst 0 u' b ∧
      BetaEtaDeltaConv (defsOfTermTrie tt)
        (erase (.app (.lam a b) u')) (erase r) := by
  have hsub := toTm_subst_tm bp body [] ds gs u u' b rfl hbc hlcB hlcU hu hb
  simp only [countKind] at hsub
  refine ⟨tmInst 0 u' b, hsub, rfl, ?_⟩
  have he := erase_inst_of_bindClosed (d := 0) (n := u') hbc
  simpa [erase, he] using BetaEtaDeltaConv.beta (defs := defsOfTermTrie tt) (erase b) (erase u')

/-- `TypeBeta`: `(TypeApp (TypeLam (a. (b a))) A) ~> (b A)` is sound in `BetaEtaDeltaConv`
    and invariant in `KernelModel.toHolTmSem`. -/
theorem conv_typeBeta_sound {bp : BasePolicy} {tt : TermTrie} {ds gs : List Nat}
    {body A : TTerm} {b : Tm} {a : Tp}
    (hlcB : locallyClosed 1 body = true) (hlcA : locallyClosed 0 A = true)
    (hb : toTm bp [.tp] ds gs body = some b)
    (hA : toTp bp [] ds A = some a) :
    ∃ r, toTm bp [] ds gs (hoSubst (hoInstMap 0 A) body) = some r ∧
      r = tmTInst 0 a b ∧
      BetaEtaDeltaConv (defsOfTermTrie tt)
        (erase (.typeApp (.typeLam b) a)) (erase r) := by
  have hsub := toTm_subst_tp bp body [] ds gs A a b hlcB hlcA hA hb
  simp only [countKind] at hsub
  refine ⟨tmTInst 0 a b, hsub, rfl, ?_⟩
  simpa [erase, erase_tinst] using
    BetaEtaDeltaConv.tbeta (defs := defsOfTermTrie tt) (erase b) a

/-- `TypeBeta` exact denotational invariance in `KernelModel.toHolTmSem`. -/
theorem conv_typeBeta_model_eq {env : TermEnv} (henv : WellTypedEnv env)
    (θ α : Nat → Mettapedia.Logic.HOL.Ty UNat) {ts : TpList} (hctx : PlainCtx ts)
    {b : Tm} {a c : Tp} (ha : tpPlainShape a = true)
    (hbc : tmBindClosed (.typeApp (.typeLam b) a) = true)
    (hf : TmPlainInfer env ts (.typeLam b) (.all c))
    (hi : TmPlainInfer env ts (.typeApp (.typeLam b) a) (tpInst 0 a c))
    (hbc_t : tmBindClosed (tmTInst 0 a b) = true)
    (hi_t : TmPlainInfer env ts (tmTInst 0 a b) (tpInst 0 a c)) :
    toHolTmSem env henv θ α ts hctx (.typeApp (.typeLam b) a) (tpInst 0 a c) hbc hi =
      toHolTmSem env henv θ α ts hctx (tmTInst 0 a b) (tpInst 0 a c) hbc_t hi_t :=
  toHolTmSem_tbeta henv θ α hctx ha hbc hf hi hbc_t hi_t

/-- `Eta`: `(Lam A (x. (App f x))) = f` (with `x # f`, i.e., `f` closed at depth 0 lifted by 1)
    is sound in `BetaEtaDeltaConv`. -/
theorem conv_eta_sound {bp : BasePolicy} {tt : TermTrie} {ds gs : List Nat}
    {A f : TTerm} {a : Tp} {f' : Tm}
    (hlcF : locallyClosed 0 f = true)
    (hA : toTp bp [] ds A = some a)
    (hf : toTm bp [] ds gs f = some f') :
    toTm bp [] ds gs (.app "Lam" [A, .lam (.app "App" [f, .bvar 0])]) =
        some (.lam a (.app (tmShift 0 1 f') (.db .z))) ∧
      BetaEtaDeltaConv (defsOfTermTrie tt)
        (erase (.lam a (.app (tmShift 0 1 f') (.db .z)))) (erase f') := by
  have hlift := toTm_lift_bstack_tmOnly bp f [] [.tm] ds gs f' rfl hlcF hf
  simp only [List.nil_append, countKind, beq_self_eq_true, ↓reduceIte, Nat.add_zero] at hlift
  refine ⟨by simp [toTm, hA, hlift, lookupBVar, UNat.ofNat], ?_⟩
  simpa [erase, erase_shift] using BetaEtaDeltaConv.eta (defs := defsOfTermTrie tt) (erase f')

/-- `TypeEta`: `(TypeLam (a. (TypeApp f a))) = f` (with `a # f`) is sound in
    `BetaEtaDeltaConv` and invariant in `KernelModel.toHolTmSem`. -/
theorem conv_typeEta_sound {tt : TermTrie} {f' : Tm} :
    BetaEtaDeltaConv (defsOfTermTrie tt)
      (erase (.typeLam (.typeApp (tmTShift 0 1 f') (.var .z)))) (erase f') := by
  simpa [erase, erase_tshift] using BetaEtaDeltaConv.teta (defs := defsOfTermTrie tt) (erase f')

/-- `TypeEta` exact denotational invariance in `KernelModel.toHolTmSem`. -/
theorem conv_typeEta_model_eq {env : TermEnv} (henv : WellTypedEnv env)
    (θ α : Nat → Mettapedia.Logic.HOL.Ty UNat) {ts : TpList} (hctx : PlainCtx ts)
    {f r : Tm} {c : Tp} (hsh : tmTShift 0 1 r = f)
    (hbc : tmBindClosed (.typeLam (.typeApp f (.var .z))) = true)
    (hi : TmPlainInfer env ts (.typeLam (.typeApp f (.var .z))) (.all c))
    (hbc_r : tmBindClosed r = true) (hi_r : TmPlainInfer env ts r (.all c)) :
    toHolTmSem env henv θ α ts hctx (.typeLam (.typeApp f (.var .z))) (.all c) hbc hi =
      toHolTmSem env henv θ α ts hctx r (.all c) hbc_r hi_r :=
  toHolTmSem_teta henv θ α hctx hsh hbc hi hbc_r hi_r

/-- `Unfold`: `(Named c) ~> b` when `ttGetFn tt (encName c) = .defn a b` is sound in
    `BetaEtaDeltaConv`. -/
theorem conv_unfold_sound {tt : TermTrie} {c : TTerm} {a : Tp} {b : Tm}
    (hget : ttGetFn tt (encName c) = .defn a b) :
    BetaEtaDeltaConv (defsOfTermTrie tt) (erase (.named (encName c))) (erase b) :=
  BetaEtaDeltaConv.unfold (by simp [defsOfTermTrie, hget])

/-- `Unfold` exact denotational invariance in any `HenkinModel` satisfying `ModelSatisfiesDefs`. -/
theorem conv_unfold_model_eq {env : TermEnv} (henv : WellTypedEnv env)
    {M : Mettapedia.Logic.HOL.HenkinModel.{0, 0, w} UNat RawMegConst}
    (hM : ModelSatisfiesDefs env henv M)
    (θ α : Nat → Mettapedia.Logic.HOL.Ty UNat) {ts : TpList} (hctx : PlainCtx ts)
    {n : Name} {a : Tp} {b : Tm} (hget : ttGetFn env.tt n = .defn a b)
    (hi_n : TmPlainInfer env ts (.named n) a)
    (hbc_b : tmBindClosed b = true) (hi_b : TmPlainInfer env ts b a)
    (ρ : M.Valuation (toHolCtx θ ts)) :
    M.denote (toHolTmSem env henv θ α ts hctx (.named n) a rfl hi_n) ρ =
      M.denote (toHolTmSem env henv θ α ts hctx b a hbc_b hi_b) ρ :=
  denote_named_defn_eq henv hM θ α hctx hget hi_n hbc_b hi_b ρ

/-- `Beta` exact denotational invariance in any `HenkinModel` (via `tmNf_denote` / `nfApp_denote`). -/
theorem conv_beta_model_eq {env : TermEnv} (henv : WellTypedEnv env)
    (M : Mettapedia.Logic.HOL.HenkinModel.{0, 0, w} UNat RawMegConst)
    (θ α : Nat → Mettapedia.Logic.HOL.Ty UNat) {ts : TpList} (hctx : PlainCtx ts)
    {a c : Tp} {b u : Tm} (ha : tpPlainShape a = true)
    (hbc_b : tmBindClosed b = true) (hbc_u : tmBindClosed u = true)
    (hb : TmPlainInfer env (.cons a ts) b c) (hu : TmPlainInfer env ts u a)
    (hbc_r : tmBindClosed (tmInst 0 u b) = true)
    (hr : TmPlainInfer env ts (tmInst 0 u b) c)
    (ρ : M.Valuation (toHolCtx θ ts)) :
    M.denote (toHolTmSem env henv θ α ts hctx (.app (.lam a b) u) c
      (by simp [tmBindClosed, hbc_b, hbc_u]) (.app (.lam ha hb) hu)) ρ =
      M.denote (toHolTmSem env henv θ α ts hctx (tmInst 0 u b) c hbc_r hr) ρ := by
  rw [toHolTmSem_app henv θ α hctx (by simp [tmBindClosed, hbc_b, hbc_u])
        (by simpa [tmBindClosed] using hbc_b) hbc_u
        (.app (.lam ha hb) hu) (.lam ha hb) hu,
      toHolTmSem_lam henv θ α hctx ha hbc_b (.lam ha hb) hb]
  rw [toHolTmSem_tmInst0 henv θ α hctx ha u b c hbc_u hu hbc_b hb hbc_r hr]
  exact (Mettapedia.Logic.HOL.Soundness.denote_instantiate_term M _ _ ρ).symm

/-- `Eta` exact denotational invariance in any `HenkinModel` (reusing `nfEta_denote`). -/
theorem conv_eta_model_eq {env : TermEnv} (henv : WellTypedEnv env)
    (M : Mettapedia.Logic.HOL.HenkinModel.{0, 0, w} UNat RawMegConst)
    (θ α : Nat → Mettapedia.Logic.HOL.Ty UNat) {ts : TpList} (hctx : PlainCtx ts)
    {a c : Tp} {r : Tm} (ha : tpPlainShape a = true)
    (hbc_r : tmBindClosed r = true) (hi_r : TmPlainInfer env ts r (.arr a c))
    (hbc_sh : tmBindClosed (tmShift 0 1 r) = true)
    (hi_sh : TmPlainInfer env (.cons a ts) (tmShift 0 1 r) (.arr a c))
    (ρ : M.Valuation (toHolCtx θ ts)) :
    M.denote (toHolTmSem env henv θ α ts hctx (.lam a (.app (tmShift 0 1 r) (.db .z))) (.arr a c)
      (by simp [tmBindClosed, hbc_sh]) (.lam ha (.app hi_sh (.db rfl)))) ρ =
      M.denote (toHolTmSem env henv θ α ts hctx r (.arr a c) hbc_r hi_r) ρ := by
  rw [toHolTmSem_lam henv θ α hctx ha (by simp [tmBindClosed, hbc_sh])
        (.lam ha (.app hi_sh (.db rfl))) (.app hi_sh (.db rfl)),
      toHolTmSem_app henv θ α (plainCtx_cons ha hctx) (by simp [tmBindClosed, hbc_sh]) hbc_sh rfl
        (.app hi_sh (.db rfl)) hi_sh (.db rfl),
      toHolTmSem_tmShift01 henv θ α ha hctx r (.arr a c) hbc_r hi_r hbc_sh hi_sh]
  exact Mettapedia.Logic.HOL.EtaConversion.denote_of_etaStep M (.eta _) ρ

/-! ## Scoped context extraction and three-tier invariants (`D`, `G`, `H`) -/

/-- Generative type-variable names held in family `D`, most recently opened first. -/
def dVars : List (String × TTerm) → List Nat
  | [] => []
  | ("D", .app "plain-tp" [.app "fv" [.app "lv" [.name k]]]) :: rest => k :: dVars rest
  | _ :: rest => dVars rest

/-- Term-variable entries `(k, A)` held in family `G`, most recently opened first. -/
def gEntries : List (String × TTerm) → List (Nat × TTerm)
  | [] => []
  | ("G", .app "has-type" [.app "fv" [.app "lv" [.name k]], A]) :: rest => (k, A) :: gEntries rest
  | _ :: rest => gEntries rest

/-- Generative term-variable names in family `G`. -/
def gVars (Γ : List (String × TTerm)) : List Nat :=
  (gEntries Γ).map Prod.fst

/-- Hypothesis entries `(k, P)` held in family `H`, most recently opened first. -/
def hEntries : List (String × TTerm) → List (Nat × TTerm)
  | [] => []
  | ("H", .app "hyp-prop" [.app "fv" [.app "lv" [.name k]], P]) :: rest => (k, P) :: hEntries rest
  | _ :: rest => hEntries rest

/-- Generative hypothesis names in family `H`. -/
def hVars (Γ : List (String × TTerm)) : List Nat :=
  (hEntries Γ).map Prod.fst

/-- All generative names occurring anywhere inside `Γ`. -/
def ctxAllNames : List (String × TTerm) → List Nat
  | [] => []
  | e :: rest => namesOf e.2 ++ ctxAllNames rest

/-- Translate family `G`'s type annotations into a `TpList`. -/
def gTpList (bp : BasePolicy) (ds : List Nat) : List (Nat × TTerm) → Option TpList
  | [] => some .nil
  | (_, A) :: rest =>
      match toTp bp [] ds A, gTpList bp ds rest with
      | some a, some ts => some (.cons a ts)
      | _, _ => none

/-- Translate family `H`'s hypothesis propositions into a `TmList`. -/
def hTmList (bp : BasePolicy) (ds gs : List Nat) : List (Nat × TTerm) → Option TmList
  | [] => some .nil
  | (_, P) :: rest =>
      match toTm bp [] ds gs P, hTmList bp ds gs rest with
      | some p, some hs => some (.cons p hs)
      | _, _ => none

private theorem dVars_cons_cases (e : String × TTerm) (rest : List (String × TTerm)) :
    (∃ k, e = ("D", .app "plain-tp" [freshAtom k]) ∧ dVars (e :: rest) = k :: dVars rest) ∨
    (dVars (e :: rest) = dVars rest ∧ ∀ k, e ≠ ("D", .app "plain-tp" [freshAtom k])) := by
  by_cases h : ∃ k, e = ("D", .app "plain-tp" [freshAtom k])
  · obtain ⟨k, rfl⟩ := h; exact Or.inl ⟨k, rfl, rfl⟩
  · refine Or.inr ⟨?_, fun k hk => h ⟨k, hk⟩⟩
    rw [dVars.eq_def]
    split
    · rename_i heq; cases heq
    · rename_i _ k0 _ heq; cases heq; exact absurd ⟨k0, rfl⟩ h
    · rename_i _ _ _ _ heq; cases heq; rfl

private theorem gEntries_cons_cases (e : String × TTerm) (rest : List (String × TTerm)) :
    (∃ k A, e = ("G", .app "has-type" [freshAtom k, A]) ∧ gEntries (e :: rest) = (k, A) :: gEntries rest) ∨
    (gEntries (e :: rest) = gEntries rest ∧ ∀ k A, e ≠ ("G", .app "has-type" [freshAtom k, A])) := by
  by_cases h : ∃ k A, e = ("G", .app "has-type" [freshAtom k, A])
  · obtain ⟨k, A, rfl⟩ := h; exact Or.inl ⟨k, A, rfl, rfl⟩
  · refine Or.inr ⟨?_, fun k A hk => h ⟨k, A, hk⟩⟩
    rw [gEntries.eq_def]
    split
    · rename_i heq; cases heq
    · rename_i _ k0 A0 _ heq; cases heq; exact absurd ⟨k0, A0, rfl⟩ h
    · rename_i _ _ _ _ heq; cases heq; rfl

private theorem hEntries_cons_cases (e : String × TTerm) (rest : List (String × TTerm)) :
    (∃ k P, e = ("H", .app "hyp-prop" [freshAtom k, P]) ∧ hEntries (e :: rest) = (k, P) :: hEntries rest) ∨
    (hEntries (e :: rest) = hEntries rest ∧ ∀ k P, e ≠ ("H", .app "hyp-prop" [freshAtom k, P])) := by
  by_cases h : ∃ k P, e = ("H", .app "hyp-prop" [freshAtom k, P])
  · obtain ⟨k, P, rfl⟩ := h; exact Or.inl ⟨k, P, rfl, rfl⟩
  · refine Or.inr ⟨?_, fun k P hk => h ⟨k, P, hk⟩⟩
    rw [hEntries.eq_def]
    split
    · rename_i heq; cases heq
    · rename_i _ k0 P0 _ heq; cases heq; exact absurd ⟨k0, P0, rfl⟩ h
    · rename_i _ _ _ _ heq; cases heq; rfl

private theorem dVars_sub_ctxAllNames : ∀ (Γ : List (String × TTerm)) (k : Nat),
    k ∈ dVars Γ → k ∈ ctxAllNames Γ
  | [], _, h => by cases h
  | e :: rest, k, h => by
      rcases dVars_cons_cases e rest with ⟨k0, rfl, hd⟩ | ⟨hd, _⟩
      · rw [hd] at h
        rcases List.mem_cons.mp h with rfl | hr
        · exact List.mem_append_left _ (by simp [freshAtom, namesOf, namesOfList])
        · exact List.mem_append_right _ (dVars_sub_ctxAllNames rest k hr)
      · rw [hd] at h
        exact List.mem_append_right _ (dVars_sub_ctxAllNames rest k h)

private theorem gVars_sub_ctxAllNames : ∀ (Γ : List (String × TTerm)) (k : Nat),
    k ∈ gVars Γ → k ∈ ctxAllNames Γ
  | [], _, h => by cases h
  | e :: rest, k, h => by
      simp only [gVars] at h
      rcases gEntries_cons_cases e rest with ⟨k0, A, rfl, hg⟩ | ⟨hg, _⟩
      · rw [hg, List.map_cons] at h
        rcases List.mem_cons.mp h with rfl | hr
        · exact List.mem_append_left _ (by simp [freshAtom, namesOf, namesOfList])
        · exact List.mem_append_right _ (gVars_sub_ctxAllNames rest k hr)
      · rw [hg] at h
        exact List.mem_append_right _ (gVars_sub_ctxAllNames rest k h)

private theorem hVars_sub_ctxAllNames : ∀ (Γ : List (String × TTerm)) (k : Nat),
    k ∈ hVars Γ → k ∈ ctxAllNames Γ
  | [], _, h => by cases h
  | e :: rest, k, h => by
      simp only [hVars] at h
      rcases hEntries_cons_cases e rest with ⟨k0, P, rfl, hh⟩ | ⟨hh, _⟩
      · rw [hh, List.map_cons] at h
        rcases List.mem_cons.mp h with rfl | hr
        · exact List.mem_append_left _ (by simp [freshAtom, namesOf, namesOfList])
        · exact List.mem_append_right _ (hVars_sub_ctxAllNames rest k hr)
      · rw [hh] at h
        exact List.mem_append_right _ (hVars_sub_ctxAllNames rest k h)

private theorem hEntries_names_sub_ctxAllNames :
    ∀ (Γ : List (String × TTerm)) (x : Nat) (P : TTerm) (k : Nat),
      (x, P) ∈ hEntries Γ → k ∈ namesOf P → k ∈ ctxAllNames Γ
  | [], _, _, _, h, _ => by cases h
  | e :: rest, x, P, k, h, hk => by
      rcases hEntries_cons_cases e rest with ⟨k0, P0, rfl, hh⟩ | ⟨hh, _⟩
      · rw [hh] at h
        rcases List.mem_cons.mp h with heq | hr
        · cases heq; exact List.mem_append_left _ (by simp [namesOf, namesOfList, hk])
        · exact List.mem_append_right _ (hEntries_names_sub_ctxAllNames rest x P k hr hk)
      · rw [hh] at h
        exact List.mem_append_right _ (hEntries_names_sub_ctxAllNames rest x P k h hk)

private theorem resetFams_cons_in {fs : List String} {f : String} {j : TTerm}
    {rest : List (String × TTerm)} (h : f ∈ fs) :
    resetFams fs ((f, j) :: rest) = resetFams fs rest := by
  simp [resetFams, h]

private theorem resetFams_cons_not_in {fs : List String} {f : String} {j : TTerm}
    {rest : List (String × TTerm)} (h : f ∉ fs) :
    resetFams fs ((f, j) :: rest) = (f, j) :: resetFams fs rest := by
  simp [resetFams, h]

private theorem dVars_resetG : ∀ (Γ : List (String × TTerm)),
    dVars (resetFams ["G"] Γ) = dVars Γ
  | [] => rfl
  | (f, j) :: rest => by
      by_cases hf : f = "G"
      · subst hf
        rw [resetFams_cons_in (by simp)]
        rcases dVars_cons_cases ("G", j) rest with ⟨_, hk, _⟩ | ⟨hd, _⟩
        · simp at hk
        · rw [hd]; exact dVars_resetG rest
      · rw [resetFams_cons_not_in (by simp [hf])]
        rcases dVars_cons_cases (f, j) rest with ⟨k, heq, hd⟩ | ⟨hd, hne⟩
        · rw [heq] at hd ⊢; exact congrArg (k :: ·) (dVars_resetG rest)
        · rw [hd]
          rcases dVars_cons_cases (f, j) (resetFams ["G"] rest) with ⟨k, hk, _⟩ | ⟨hd2, _⟩
          · exact absurd hk (hne k)
          · rw [hd2]; exact dVars_resetG rest

private theorem gEntries_resetG : ∀ (Γ : List (String × TTerm)),
    gEntries (resetFams ["G"] Γ) = []
  | [] => rfl
  | (f, j) :: rest => by
      by_cases hf : f = "G"
      · subst hf; rw [resetFams_cons_in (by simp)]; exact gEntries_resetG rest
      · rw [resetFams_cons_not_in (by simp [hf])]
        rcases gEntries_cons_cases (f, j) (resetFams ["G"] rest) with ⟨k, A, hk, _⟩ | ⟨hg, _⟩
        · exact absurd (congrArg Prod.fst hk) hf
        · rw [hg]; exact gEntries_resetG rest

private theorem gEntries_of_emptyGH : ∀ {Γ : List (String × TTerm)},
    (∀ e ∈ Γ, e.1 ∉ ["G", "H"]) → gEntries Γ = []
  | [], _ => rfl
  | e :: rest, h => by
      have hf := h e List.mem_cons_self
      have hrest := gEntries_of_emptyGH (fun x hx => h x (List.mem_cons_of_mem _ hx))
      rcases gEntries_cons_cases e rest with ⟨_, _, rfl, _⟩ | ⟨hg, _⟩
      · exact absurd (by simp) hf
      · rw [hg]; exact hrest

private theorem hEntries_of_emptyGH : ∀ {Γ : List (String × TTerm)},
    (∀ e ∈ Γ, e.1 ∉ ["G", "H"]) → hEntries Γ = []
  | [], _ => rfl
  | e :: rest, h => by
      have hf := h e List.mem_cons_self
      have hrest := hEntries_of_emptyGH (fun x hx => h x (List.mem_cons_of_mem _ hx))
      rcases hEntries_cons_cases e rest with ⟨_, _, rfl, _⟩ | ⟨hh, _⟩
      · exact absurd (by simp) hf
      · rw [hh]; exact hrest

/-- Every assumption in `Γ` belongs to one of the three declared families `D`, `G`, `H`. -/
def OnlyDGH (Γ : List (String × TTerm)) : Prop :=
  ∀ e ∈ Γ, e.1 = "D" ∨ e.1 = "G" ∨ e.1 = "H"

/-- Well-formedness of type-variable family `D`. -/
structure CtxDOk (Γ : List (String × TTerm)) : Prop where
  only : OnlyDGH Γ
  d_shape : ∀ j, ("D", j) ∈ Γ → ∃ k, j = .app "plain-tp" [freshAtom k]
  g_shape : ∀ j, ("G", j) ∈ Γ → ∃ k A, j = .app "has-type" [freshAtom k, A]
  h_shape : ∀ j, ("H", j) ∈ Γ → ∃ k P, j = .app "hyp-prop" [freshAtom k, P]
  d_nodup : (dVars Γ).Nodup

/-- Well-formedness of families `D` and `G` (independent of `H`, so preserved by `reset (G)`
    even when enclosing `H` mentions cleared `G` variables). -/
structure CtxDGOk (bp : BasePolicy) (Γ : List (String × TTerm)) : Prop extends CtxDOk Γ where
  g_nodup : (gVars Γ).Nodup
  g_tps : ∃ ts, gTpList bp (dVars Γ) (gEntries Γ) = some ts ∧
    ∀ i a, tpsNthFn ts i = some a → TpPlain (UNat.ofNat (dVars Γ).length) a .t

/-- Full well-formedness of families `D`, `G`, and `H`. -/
structure CtxDGHOk (bp : BasePolicy) (env : TermEnv) (Γ : List (String × TTerm)) : Prop
    extends CtxDGOk bp Γ where
  h_nodup : (hVars Γ).Nodup
  h_tms : ∀ ts, gTpList bp (dVars Γ) (gEntries Γ) = some ts →
    ∃ hs, hTmList bp (dVars Γ) (gVars Γ) (hEntries Γ) = some hs ∧
      ∀ i p, tmsNthFn hs i = some p →
        tmProt p = true ∧ TmInferEnv env (UNat.ofNat (dVars Γ).length) ts p .prop

private theorem ctxDOk_nil : CtxDOk [] where
  only := fun _ h => by cases h
  d_shape := fun _ h => by cases h
  g_shape := fun _ h => by cases h
  h_shape := fun _ h => by cases h
  d_nodup := List.nodup_nil

private theorem ctxDGOk_nil (bp : BasePolicy) : CtxDGOk bp [] where
  toCtxDOk := ctxDOk_nil
  g_nodup := List.nodup_nil
  g_tps := ⟨.nil, rfl, fun _ _ h => by cases h⟩

private theorem ctxDGHOk_nil (bp : BasePolicy) (env : TermEnv) : CtxDGHOk bp env [] where
  toCtxDGOk := ctxDGOk_nil bp
  h_nodup := List.nodup_nil
  h_tms := fun ts hts => by cases hts; exact ⟨.nil, rfl, fun _ _ h => by cases h⟩

private theorem ctxDOk_cons_D {Γ : List (String × TTerm)} {k : Nat}
    (h : CtxDOk Γ) (hk : k ∉ dVars Γ) :
    CtxDOk (("D", .app "plain-tp" [freshAtom k]) :: Γ) where
  only := fun e he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inl rfl
    · exact h.only e he
  d_shape := fun j hj => by
    rcases List.mem_cons.mp hj with heq | hj
    · cases heq; exact ⟨k, rfl⟩
    · exact h.d_shape j hj
  g_shape := fun j hj => by
    rcases List.mem_cons.mp hj with heq | hj
    · simp at heq
    · exact h.g_shape j hj
  h_shape := fun j hj => by
    rcases List.mem_cons.mp hj with heq | hj
    · simp at heq
    · exact h.h_shape j hj
  d_nodup := List.nodup_cons.mpr ⟨hk, h.d_nodup⟩

private theorem ctxDGOk_resetG (bp : BasePolicy) {Γ : List (String × TTerm)} (h : CtxDOk Γ) :
    CtxDGOk bp (resetFams ["G"] Γ) where
  only := fun e he => h.only e (mem_resetFams.mp he).1
  d_shape := fun j hj => h.d_shape j (mem_resetFams.mp hj).1
  g_shape := fun j hj => h.g_shape j (mem_resetFams.mp hj).1
  h_shape := fun j hj => h.h_shape j (mem_resetFams.mp hj).1
  d_nodup := by rw [dVars_resetG]; exact h.d_nodup
  g_nodup := by simp [gVars, gEntries_resetG]
  g_tps := ⟨.nil, by simp [gEntries_resetG, gTpList], fun _ _ h => by cases h⟩

private theorem ctxDGOk_cons_G {bp : BasePolicy} {Γ : List (String × TTerm)} {k : Nat}
    {A : TTerm} {a : Tp}
    (h : CtxDGOk bp Γ) (hk : k ∉ gVars Γ)
    (hA : toTp bp [] (dVars Γ) A = some a)
    (hpl : TpPlain (UNat.ofNat (dVars Γ).length) a .t) :
    CtxDGOk bp (("G", .app "has-type" [freshAtom k, A]) :: Γ) where
  only := fun e he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inr (Or.inl rfl)
    · exact h.only e he
  d_shape := fun j hj => by
    rcases List.mem_cons.mp hj with heq | hj
    · simp at heq
    · exact h.d_shape j hj
  g_shape := fun j hj => by
    rcases List.mem_cons.mp hj with heq | hj
    · simp only [Prod.mk.injEq, true_and] at heq; exact ⟨k, A, heq⟩
    · exact h.g_shape j hj
  h_shape := fun j hj => by
    rcases List.mem_cons.mp hj with heq | hj
    · simp at heq
    · exact h.h_shape j hj
  d_nodup := h.d_nodup
  g_nodup := by
    change (k :: gVars Γ).Nodup
    exact List.nodup_cons.mpr ⟨hk, h.g_nodup⟩
  g_tps := by
    obtain ⟨ts, hts, hts_ok⟩ := h.g_tps
    refine ⟨TpList.cons a ts, ?_, fun i b hi => ?_⟩
    · change (match toTp bp [] (dVars Γ) A, gTpList bp (dVars Γ) (gEntries Γ) with
        | some a0, some ts0 => some (TpList.cons a0 ts0)
        | _, _ => none) = some (TpList.cons a ts)
      rw [hA, hts]
    · cases i with
      | zero => simp only [tpsNthFn, Option.some.injEq] at hi; subst hi; exact hpl
      | succ j => exact hts_ok j b hi

private theorem tmProt_shift (c k : Nat) (m : Tm) (h : tmProt m = true) :
    tmProt (tmShift c k m) = true := by
  induction m generalizing c with
  | db _ | named _ | prim _ => rfl
  | app f x ihf ihx =>
      simp only [tmShift, tmProt, Bool.and_eq_true] at h ⊢
      exact ⟨ihf c h.1, ihx c h.2⟩
  | imp p q ihp ihq =>
      simp only [tmShift, tmProt, Bool.and_eq_true] at h ⊢
      exact ⟨ihp c h.1, ihq c h.2⟩
  | lam _ b ih | all _ b ih =>
      simp only [tmShift, tmProt] at h ⊢; exact ih (c + 1) h
  | typeApp f _ _ =>
      simp only [tmShift, tmProt, Bool.and_eq_true, beq_iff_eq] at h ⊢
      rw [tmShift_fv_noop (c := c) (k := k) (m := f) (by omega)]; exact h
  | typeLam b _ =>
      simp only [tmShift, tmProt, Bool.and_eq_true, beq_iff_eq] at h ⊢
      rw [tmShift_fv_noop (c := c) (k := k) (m := b) (by omega)]; exact h
  | typeAll b _ =>
      simp only [tmShift, tmProt, Bool.and_eq_true, beq_iff_eq] at h ⊢
      rw [tmShift_fv_noop (c := c) (k := k) (m := b) (by omega)]; exact h

private theorem tmInferEnv_shift_cons {env : TermEnv} {d : UNat} {a : Tp} :
    ∀ {pre rest : TpList} {m : Tm} {ty : Tp},
      TmInferEnv env d (tpsAppendFn pre rest) m ty →
      TmInferEnv env d (tpsAppendFn pre (.cons a rest)) (tmShift (tpsLenFn pre) 1 m) ty := by
  intro pre rest m ty h
  generalize hts : tpsAppendFn pre rest = ts at h
  induction h generalizing pre rest a with
  | @db _ _ _ i ty0 hnth =>
      subst hts
      have hfn := tpsNth_iff.mp hnth
      simp only [tmShift]
      split
      · next hlt =>
          rw [tpsNth_append_lt hlt] at hfn
          exact .db (tpsNth_iff.mpr (by rw [tpsNth_append_lt hlt]; exact hfn))
      · next hge =>
          have hle : tpsLenFn pre ≤ i.toNat := by omega
          rw [tpsNth_append_ge hle] at hfn
          apply TmInferEnv.db
          apply tpsNth_iff.mpr
          rw [UNat.toNat_ofNat, tpsNth_append_ge (by omega)]
          have heq : 1 + i.toNat - tpsLenFn pre = (i.toNat - tpsLenFn pre) + 1 := by omega
          rw [heq]; exact hfn
  | prim hp => exact .prim hp
  | named hg hi => exact .named hg hi
  | app _ _ ihf ihx => exact .app (ihf hts) (ihx hts)
  | typeApp hp _ hinst ih => exact .typeApp hp (ih hts) hinst
  | @lam _ _ _ ty0 body b0 hp _ ih =>
      subst hts
      exact .lam hp (by simpa [tpsLenFn, tpsAppendFn, Nat.add_comm] using ih (pre := .cons ty0 pre) (rest := rest) (a := a) rfl)
  | @typeLam _ _ _ body ts2 b0 hsh _ ih =>
      subst hts
      rw [tpsShift1_iff.mp hsh, tpsShift1_append] at ih
      apply TmInferEnv.typeLam (tpsShift1_iff.mpr rfl)
      rw [tpsShift1_append]
      simpa [tpsLenFn_tshift, tpsShift1Fn, tpsTShiftFn] using
        ih (pre := tpsShift1Fn pre) (rest := tpsShift1Fn rest) (a := tpShift 0 1 a) rfl
  | imp _ _ ihp ihq => exact .imp (ihp hts) (ihq hts)
  | @all _ _ _ ty0 body hp _ ih =>
      subst hts
      exact .all hp (by simpa [tpsLenFn, tpsAppendFn, Nat.add_comm] using ih (pre := .cons ty0 pre) (rest := rest) (a := a) rfl)

private theorem tmsNth_shift1_eq : ∀ (hs : TmList) (i : Nat),
    tmsNthFn (tmsShift1Fn hs) i = (tmsNthFn hs i).map (tmShift 0 1)
  | .nil, _ => rfl
  | .cons _ _, 0 => rfl
  | .cons _ rest, i + 1 => tmsNth_shift1_eq rest i

private theorem hTmList_cons_g_shift (bp : BasePolicy) (ds gs : List Nat) (k : Nat) :
    ∀ (es : List (Nat × TTerm)) (hs : TmList),
      (∀ x P, (x, P) ∈ es → k ∉ namesOf P) →
      hTmList bp ds gs es = some hs →
      hTmList bp ds (k :: gs) es = some (tmsShift1Fn hs)
  | [], .nil, _, _ => rfl
  | [], .cons _ _, _, h => by cases h
  | (x, P) :: rest, hs, hk, h => by
      simp only [hTmList] at h ⊢
      cases hp : toTm bp [] ds gs P with
      | none => simp [hp] at h
      | some p' =>
          cases hr : hTmList bp ds gs rest with
          | none => simp [hp, hr] at h
          | some hs' =>
              simp only [hp, hr, Option.some.injEq] at h; subst h
              have hkp := hk x P List.mem_cons_self
              have hsh := toTm_cons_g_shift bp P [] ds gs k hkp
              simp only [countKind, hp, Option.map_some] at hsh
              rw [hsh, hTmList_cons_g_shift bp ds gs k rest hs'
                (fun y Q hm => hk y Q (List.mem_cons_of_mem _ hm)) hr]
              rfl

private theorem ctxDGHOk_cons_G {bp : BasePolicy} {env : TermEnv} {Γ : List (String × TTerm)}
    {k : Nat} {A : TTerm} {a : Tp}
    (h : CtxDGHOk bp env Γ) (hk : k ∉ ctxAllNames Γ)
    (hA : toTp bp [] (dVars Γ) A = some a)
    (hpl : TpPlain (UNat.ofNat (dVars Γ).length) a .t) :
    CtxDGHOk bp env (("G", .app "has-type" [freshAtom k, A]) :: Γ) where
  toCtxDGOk := ctxDGOk_cons_G h.toCtxDGOk (fun hm => hk (gVars_sub_ctxAllNames Γ k hm)) hA hpl
  h_nodup := h.h_nodup
  h_tms := fun ts' hts' => by
    obtain ⟨ts, hts, _⟩ := h.g_tps
    have hts'_eq : ts' = .cons a ts := by
      change (match toTp bp [] (dVars Γ) A, gTpList bp (dVars Γ) (gEntries Γ) with
        | some a0, some ts0 => some (.cons a0 ts0) | _, _ => none) = some ts' at hts'
      rw [hA, hts] at hts'; cases hts'; rfl
    subst hts'_eq
    obtain ⟨hs, hhs, hhs_ok⟩ := h.h_tms ts hts
    refine ⟨tmsShift1Fn hs, ?_, fun i p hi => ?_⟩
    · exact hTmList_cons_g_shift bp (dVars Γ) (gVars Γ) k (hEntries Γ) hs
        (fun x P hm hkp => hk (hEntries_names_sub_ctxAllNames Γ x P k hm hkp)) hhs
    · rw [tmsNth_shift1_eq] at hi
      cases h0 : tmsNthFn hs i with
      | none => rw [h0] at hi; cases hi
      | some p0 =>
          rw [h0] at hi; simp only [Option.map_some, Option.some.injEq] at hi; subst hi
          obtain ⟨hpr, hinf⟩ := hhs_ok i p0 h0
          exact ⟨tmProt_shift 0 1 p0 hpr,
            by simpa [dVars, tpsLenFn, tpsAppendFn] using
              tmInferEnv_shift_cons (a := a) (pre := .nil) (rest := ts) hinf⟩

private theorem ctxDGHOk_cons_H {bp : BasePolicy} {env : TermEnv} {Γ : List (String × TTerm)}
    {k : Nat} {P : TTerm} {p : Tm}
    (h : CtxDGHOk bp env Γ) (hk : k ∉ hVars Γ)
    (hP : toTm bp [] (dVars Γ) (gVars Γ) P = some p)
    (hprot : tmProt p = true)
    (hinf : ∀ ts, gTpList bp (dVars Γ) (gEntries Γ) = some ts →
      TmInferEnv env (UNat.ofNat (dVars Γ).length) ts p .prop) :
    CtxDGHOk bp env (("H", .app "hyp-prop" [freshAtom k, P]) :: Γ) where
  only := fun e he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inr (Or.inr rfl)
    · exact h.only e he
  d_shape := fun j hj => by
    rcases List.mem_cons.mp hj with heq | hj
    · simp at heq
    · exact h.d_shape j hj
  g_shape := fun j hj => by
    rcases List.mem_cons.mp hj with heq | hj
    · simp at heq
    · exact h.g_shape j hj
  h_shape := fun j hj => by
    rcases List.mem_cons.mp hj with heq | hj
    · simp only [Prod.mk.injEq, true_and] at heq; exact ⟨k, P, heq⟩
    · exact h.h_shape j hj
  d_nodup := h.d_nodup
  g_nodup := h.g_nodup
  g_tps := h.g_tps
  h_nodup := by change (k :: hVars Γ).Nodup; exact List.nodup_cons.mpr ⟨hk, h.h_nodup⟩
  h_tms := fun ts hts => by
    obtain ⟨hs, hhs, hhs_ok⟩ := h.h_tms ts hts
    refine ⟨TmList.cons p hs, ?_, fun i q hi => ?_⟩
    · change (match toTm bp [] (dVars Γ) (gVars Γ) P,
          hTmList bp (dVars Γ) (gVars Γ) (hEntries Γ) with
        | some p0, some hs0 => some (TmList.cons p0 hs0) | _, _ => none) = some (TmList.cons p hs)
      rw [hP, hhs]
    · cases i with
      | zero => simp only [tmsNthFn, Option.some.injEq] at hi; subst hi; exact ⟨hprot, hinf ts hts⟩
      | succ j => exact hhs_ok j q hi

private theorem ctxDGHOk_cons_D_emptyGH {bp : BasePolicy} {env : TermEnv}
    {Γ : List (String × TTerm)} {k : Nat}
    (h : CtxDOk Γ) (hk : k ∉ dVars Γ) (hem : ∀ e ∈ Γ, e.1 ∉ ["G", "H"]) :
    CtxDGHOk bp env (("D", .app "plain-tp" [freshAtom k]) :: Γ) where
  toCtxDOk := ctxDOk_cons_D h hk
  g_nodup := by simp [gVars, gEntries, gEntries_of_emptyGH hem]
  g_tps := ⟨.nil, by simp [gEntries, gEntries_of_emptyGH hem, gTpList], fun _ _ h0 => by cases h0⟩
  h_nodup := by simp [hVars, hEntries, hEntries_of_emptyGH hem]
  h_tms := fun ts hts => by
    have hge : gEntries (("D", .app "plain-tp" [freshAtom k]) :: Γ) = [] := by
      change gEntries Γ = []; exact gEntries_of_emptyGH hem
    rw [hge] at hts; cases hts
    have hhe : hEntries (("D", .app "plain-tp" [freshAtom k]) :: Γ) = [] := by
      change hEntries Γ = []; exact hEntries_of_emptyGH hem
    exact ⟨.nil, by rw [hhe]; rfl, fun _ _ h0 => by cases h0⟩

private theorem mem_dVars_of_mem {Γ : List (String × TTerm)} {k : Nat}
    (h : ("D", .app "plain-tp" [freshAtom k]) ∈ Γ) : k ∈ dVars Γ := by
  induction Γ with
  | nil => cases h
  | cons e rest ih =>
      rcases List.mem_cons.mp h with rfl | hr
      · exact List.mem_cons_self
      · rcases dVars_cons_cases e rest with ⟨_, _, hd⟩ | ⟨hd, _⟩
        · rw [hd]; exact List.mem_cons_of_mem _ (ih hr)
        · rw [hd]; exact ih hr

private theorem mem_gEntries_of_mem {Γ : List (String × TTerm)} {k : Nat} {A : TTerm}
    (h : ("G", .app "has-type" [freshAtom k, A]) ∈ Γ) : (k, A) ∈ gEntries Γ := by
  induction Γ with
  | nil => cases h
  | cons e rest ih =>
      rcases List.mem_cons.mp h with rfl | hr
      · exact List.mem_cons_self
      · rcases gEntries_cons_cases e rest with ⟨_, _, _, hg⟩ | ⟨hg, _⟩
        · rw [hg]; exact List.mem_cons_of_mem _ (ih hr)
        · rw [hg]; exact ih hr

private theorem mem_hEntries_of_mem {Γ : List (String × TTerm)} {k : Nat} {P : TTerm}
    (h : ("H", .app "hyp-prop" [freshAtom k, P]) ∈ Γ) : (k, P) ∈ hEntries Γ := by
  induction Γ with
  | nil => cases h
  | cons e rest ih =>
      rcases List.mem_cons.mp h with rfl | hr
      · exact List.mem_cons_self
      · rcases hEntries_cons_cases e rest with ⟨_, _, _, hh⟩ | ⟨hh, _⟩
        · rw [hh]; exact List.mem_cons_of_mem _ (ih hr)
        · rw [hh]; exact ih hr

private theorem idxOf?_of_mem {x : Nat} {xs : List Nat} (h : x ∈ xs) :
    ∃ p, idxOf? x xs = some p ∧ p < xs.length := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
      by_cases hy : y = x
      · subst hy; exact ⟨0, by simp [idxOf?], by simp⟩
      · rcases List.mem_cons.mp h with rfl | hr
        · exact absurd rfl hy
        · obtain ⟨q, hq, hlt⟩ := ih hr
          exact ⟨q + 1, by rw [idxOf?_cons_ne (Ne.symm hy), hq]; rfl, by simp; omega⟩

private theorem gTpList_lookup {bp : BasePolicy} {ds : List Nat} :
    ∀ {es : List (Nat × TTerm)} {ts : TpList} {k : Nat} {A : TTerm},
      (es.map Prod.fst).Nodup →
      gTpList bp ds es = some ts →
      (k, A) ∈ es →
      ∃ p a, idxOf? k (es.map Prod.fst) = some p ∧
        toTp bp [] ds A = some a ∧ tpsNthFn ts p = some a
  | [], _, _, _, _, _, hm => by cases hm
  | (x, B) :: rest, ts, k, A, hnd, hgt, hm => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [gTpList] at hgt
      cases hB : toTp bp [] ds B with
      | none => simp [hB] at hgt
      | some b =>
          cases hr : gTpList bp ds rest with
          | none => simp [hB, hr] at hgt
          | some ts' =>
              simp only [hB, hr, Option.some.injEq] at hgt; subst hgt
              rcases List.mem_cons.mp hm with heq | hmem
              · cases heq; exact ⟨0, b, by simp [idxOf?], hB, rfl⟩
              · have hne : k ≠ x := fun heq => by
                  subst heq; exact hnd.1 (List.mem_map.mpr ⟨(k, A), hmem, rfl⟩)
                obtain ⟨q, a, hi, hA, hnth⟩ := gTpList_lookup hnd.2 hr hmem
                exact ⟨q + 1, a, by simp [idxOf?_cons_ne hne, hi], hA, hnth⟩

private theorem hTmList_lookup {bp : BasePolicy} {ds gs : List Nat} :
    ∀ {es : List (Nat × TTerm)} {hs : TmList} {k : Nat} {P : TTerm},
      (es.map Prod.fst).Nodup →
      hTmList bp ds gs es = some hs →
      (k, P) ∈ es →
      ∃ p q, idxOf? k (es.map Prod.fst) = some p ∧
        toTm bp [] ds gs P = some q ∧ tmsNthFn hs p = some q
  | [], _, _, _, _, _, hm => by cases hm
  | (x, Q) :: rest, hs, k, P, hnd, hht, hm => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [hTmList] at hht
      cases hQ : toTm bp [] ds gs Q with
      | none => simp [hQ] at hht
      | some q0 =>
          cases hr : hTmList bp ds gs rest with
          | none => simp [hQ, hr] at hht
          | some hs' =>
              simp only [hQ, hr, Option.some.injEq] at hht; subst hht
              rcases List.mem_cons.mp hm with heq | hmem
              · cases heq; exact ⟨0, q0, by simp [idxOf?], hQ, rfl⟩
              · have hne : k ≠ x := fun heq => by
                  subst heq; exact hnd.1 (List.mem_map.mpr ⟨(k, P), hmem, rfl⟩)
                obtain ⟨q, p0, hi, hP, hnth⟩ := hTmList_lookup hnd.2 hr hmem
                exact ⟨q + 1, p0, by simp [idxOf?_cons_ne hne, hi], hP, hnth⟩

private theorem tmsBindClosed_of_all {hs : TmList}
    (h : ∀ i p, tmsNthFn hs i = some p → tmBindClosed p = true) :
    tmsBindClosed hs = true := by
  induction hs with
  | nil => rfl
  | cons p rest ih =>
      simp only [tmsBindClosed, Bool.and_eq_true]
      exact ⟨h 0 p rfl, ih (fun i q hi => h (i + 1) q hi)⟩

private theorem tmsGenProps_of_all {env : TermEnv} {ts : TpList} {hs : TmList}
    (h : ∀ i p, tmsNthFn hs i = some p → TmGenProp env ts p) :
    TmsGenProps env ts hs := by
  induction hs with
  | nil => trivial
  | cons p rest ih => exact ⟨h 0 p rfl, ih (fun i q hi => h (i + 1) q hi)⟩

private theorem tmsNormTT_exists_of_norm {env : TermEnv} (hnorm : NormalizingGenEnv env)
    {ts : TpList} :
    ∀ (hs : TmList), tmsBindClosed hs = true → TmsGenProps env ts hs →
      ∃ hs_nf, TmsNormTT env.tt hs hs_nf
  | .nil, _, _ => ⟨.nil, .nil⟩
  | .cons p rest, hbc, hgp => by
      simp only [tmsBindClosed, Bool.and_eq_true] at hbc
      obtain ⟨p_nf, hp⟩ := hnorm.norm_genProp ts p hbc.1 hgp.1
      obtain ⟨r_nf, hr⟩ := tmsNormTT_exists_of_norm hnorm rest hbc.2 hgp.2
      exact ⟨.cons p_nf r_nf, .cons hp hr⟩

/-! ## Store invariant, the theory, and the inductive motive `M` -/

/-- Every fact sealed in the theory `store` faithfully reflects `(env, kt)`; the store holds no
    derived judgment. -/
def StoreOk (bp : BasePolicy) (env : TermEnv) (kt : KnownTrieMeta) (store : TTerm → Prop) : Prop :=
  ∀ a, store a →
    match a with
    | .app f args =>
        match f with
        | "prim-type" =>
            match args with
            | [i, A] => isGroundIdx i = true ∧ ∃ a', toTp bp [] [] A = some a' ∧
                primsNthFn env.ps (encIdx i).toNat = .some a'
            | _ => False
        | "term-type" =>
            match args with
            | [c, A] => isGroundIdx c = true ∧ ∃ a', toTp bp [] [] A = some a' ∧
                InferNamed (ttGetFn env.tt (encName c)) a'
            | _ => False
        | "entry" =>
            match args with
            | [.app "Named" [c], .app "none" []] =>
                isGroundIdx c = true ∧ ∃ a', ttGetFn env.tt (encName c) = .param a'
            | [.app "Named" [c], .app "body" [_, b]] =>
                isGroundIdx c = true ∧ ∃ a' b', toTm bp [] [] [] b = some b' ∧
                  ttGetFn env.tt (encName c) = .defn a' b'
            | _ => False
        | "known-prop" =>
            match args with
            | [k, P] => isGroundIdx k = true ∧ ∃ p', toTm bp [] [] [] P = some p' ∧
                ktGetEntryFn kt (encName k) = .known p'
            | _ => False
        | "plain-tp" | "poly-tp" | "hyp-prop" | "has-type" | "is-prop" | "is-nf"
        | "head-step" | "whnf" | "step" | "reduces" | "conv"
        | "proves" | "checks-pf" | "no-reach" => False
        | _ => True
    | _ => True

/-- Signature sort requirement on `tp/base` corresponding to
    `(ctor Base 1 :sort Tp :fields (Idx) :abs)` (used only under `BasePolicy.sorted`). -/
def BaseSortedInst (inst : ScopedInst String TTerm) : Prop :=
  ∀ i, inst.concl = .app "plain-tp" [.app "Base" [i]] → isGroundIdx i = true

/-- Scoped inference relation of `MegalodonKernel.tcalc`: `RuleFileReader.PaperTheory` of its
    rules, with closed ground `Base` indices under `BasePolicy.sorted`. -/
inductive MegalodonTheory (bp : BasePolicy) (store : TTerm → Prop) :
    ScopedInst String TTerm → Prop where
  | rule {inst : ScopedInst String TTerm}
      (h : PaperTheory store megalodonFamHead megalodonRules inst)
      (hBase : bp = .sorted → BaseSortedInst inst) :
      MegalodonTheory bp store inst

private theorem resetFams_DGH_eq_nil : ∀ {Γ : List (String × TTerm)},
    OnlyDGH Γ → resetFams ["D", "G", "H"] Γ = []
  | [], _ => rfl
  | (f, j) :: rest, h => by
      have hf := h (f, j) List.mem_cons_self
      have hrest := resetFams_DGH_eq_nil (fun e he => h e (List.mem_cons_of_mem _ he))
      rcases hf with rfl | rfl | rfl <;> (rw [resetFams_cons_in (by simp)]; exact hrest)

private theorem ctxDOk_resetDGH {Γ : List (String × TTerm)} (h : CtxDOk Γ) :
    CtxDOk (resetFams ["D", "G", "H"] Γ) := by
  rw [resetFams_DGH_eq_nil h.only]; exact ctxDOk_nil

private theorem ctxDOk_mem_cases {Γ : List (String × TTerm)} {f : String} {j : TTerm}
    (hΓ : CtxDOk Γ) (hmem : (f, j) ∈ Γ) :
    (∃ k, f = "D" ∧ j = .app "plain-tp" [freshAtom k]) ∨
    (∃ k A, f = "G" ∧ j = .app "has-type" [freshAtom k, A]) ∨
    (∃ k P, f = "H" ∧ j = .app "hyp-prop" [freshAtom k, P]) := by
  rcases hΓ.only (f, j) hmem with hf | hf | hf <;> subst hf
  · obtain ⟨k, hj⟩ := hΓ.d_shape j hmem; exact Or.inl ⟨k, rfl, hj⟩
  · obtain ⟨k, A, hj⟩ := hΓ.g_shape j hmem; exact Or.inr (Or.inl ⟨k, A, rfl, hj⟩)
  · obtain ⟨k, P, hj⟩ := hΓ.h_shape j hmem; exact Or.inr (Or.inr ⟨k, P, rfl, hj⟩)

/-- Flattened context-indexed semantic motive covering every judgment of `MegalodonKernel.tcalc`. -/
def Motive (bp : BasePolicy) (env : TermEnv) (kt : KnownTrieMeta)
    (Γ : List (String × TTerm)) (j : TTerm) : Prop :=
  match j with
  | .app f args =>
      match f with
      | "plain-tp" =>
          match args with
          | [A] => CtxDOk Γ →
              ∃ a, toTp bp [] (dVars Γ) A = some a ∧
                TpPlain (UNat.ofNat (dVars Γ).length) a .t
          | _ => CtxDOk Γ → False
      | "poly-tp" =>
          match args with
          | [A] => CtxDOk Γ →
              ∃ a, toTp bp [] (dVars Γ) A = some a ∧
                TpPoly (UNat.ofNat (dVars Γ).length) a .t
          | _ => CtxDOk Γ → False
      | "prim-type" =>
          match args with
          | [i, A] => CtxDOk Γ →
              isGroundIdx i = true ∧ ∃ a', toTp bp [] [] A = some a' ∧
                primsNthFn env.ps (encIdx i).toNat = .some a'
          | _ => CtxDOk Γ → False
      | "term-type" =>
          match args with
          | [c, A] => CtxDOk Γ →
              isGroundIdx c = true ∧ ∃ a', toTp bp [] [] A = some a' ∧
                InferNamed (ttGetFn env.tt (encName c)) a'
          | _ => CtxDOk Γ → False
      | "entry" =>
          match args with
          | [.app "Named" [c], .app "none" []] => CtxDOk Γ →
              isGroundIdx c = true ∧ ∃ a', ttGetFn env.tt (encName c) = .param a'
          | [.app "Named" [c], .app "body" [_, b]] => CtxDOk Γ →
              isGroundIdx c = true ∧ ∃ a' b', toTm bp [] [] [] b = some b' ∧
                ttGetFn env.tt (encName c) = .defn a' b'
          | _ => CtxDOk Γ → False
      | "known-prop" =>
          match args with
          | [k, P] => CtxDOk Γ →
              isGroundIdx k = true ∧ ∃ p', toTm bp [] [] [] P = some p' ∧
                ktGetEntryFn kt (encName k) = .known p'
          | _ => CtxDOk Γ → False
      | "hyp-prop" =>
          match args with
          | [h, P] => CtxDGHOk bp env Γ →
              ∀ ts hs, gTpList bp (dVars Γ) (gEntries Γ) = some ts →
                hTmList bp (dVars Γ) (gVars Γ) (hEntries Γ) = some hs →
                ∃ k p q, h = freshAtom k ∧
                  idxOf? k (hVars Γ) = some p ∧
                  toTm bp [] (dVars Γ) (gVars Γ) P = some q ∧
                  tmsNthFn hs p = some q
          | _ => CtxDOk Γ → False
      | "has-type" =>
          match args with
          | [m, A] => CtxDGOk bp Γ →
              ∀ ts, gTpList bp (dVars Γ) (gEntries Γ) = some ts →
                ∃ m' a', toTm bp [] (dVars Γ) (gVars Γ) m = some m' ∧
                  toTp bp [] (dVars Γ) A = some a' ∧
                  tmProt m' = true ∧
                  TmInferEnv env (UNat.ofNat (dVars Γ).length) ts m' a'
          | _ => CtxDOk Γ → False
      | "is-prop" =>
          match args with
          | [p] => CtxDGOk bp Γ →
              ∀ ts, gTpList bp (dVars Γ) (gEntries Γ) = some ts →
                ∃ p', toTm bp [] (dVars Γ) (gVars Γ) p = some p' ∧
                  tmProt p' = true ∧
                  TmIsPropEnv env (UNat.ofNat (dVars Γ).length) ts p'
          | _ => CtxDOk Γ → False
      | "is-nf" =>
          match args with
          | [_] => True
          | _ => CtxDOk Γ → False
      | "head-step" =>
          match args with
          | [M, N] => CtxDOk Γ → HeadStepOk bp env.tt M N
          | _ => CtxDOk Γ → False
      | "whnf" =>
          match args with
          | [T, V] => CtxDOk Γ → WhnfOk bp env.tt T V
          | _ => CtxDOk Γ → False
      | "step" =>
          match args with
          | [M, N] => CtxDOk Γ → ReductOk bp env.tt M N
          | _ => CtxDOk Γ → False
      | "reduces" =>
          match args with
          | [M, N] => CtxDOk Γ → ReductOk bp env.tt M N
          | _ => CtxDOk Γ → False
      | "conv" =>
          match args with
          | [P, Q] => CtxDOk Γ → ConvOk bp env.tt P Q
          | _ => CtxDOk Γ → False
      | "proves" =>
          match args with
          | [d, P] => CtxDGHOk bp env Γ →
              ∀ ts hs, gTpList bp (dVars Γ) (gEntries Γ) = some ts →
                hTmList bp (dVars Γ) (gVars Γ) (hEntries Γ) = some hs →
                ∃ d' p', toPf bp [] (dVars Γ) (gVars Γ) (hVars Γ) d = some d' ∧
                  toTm bp [] (dVars Γ) (gVars Γ) P = some p' ∧
                  pfProt d' = true ∧
                  PfLazy env kt.erase (.ctx (UNat.ofNat (dVars Γ).length) ts hs) d' p'
          | _ => CtxDOk Γ → False
      | "checks-pf" =>
          match args with
          | [d, Q] => CtxDGHOk bp env Γ →
              ∀ ts hs q', gTpList bp (dVars Γ) (gEntries Γ) = some ts →
                hTmList bp (dVars Γ) (gVars Γ) (hEntries Γ) = some hs →
                toTm bp [] (dVars Γ) (gVars Γ) Q = some q' →
                tmBindClosed q' = true → TmGenProp env ts q' →
                ∃ d' p', toPf bp [] (dVars Γ) (gVars Γ) (hVars Γ) d = some d' ∧
                  pfProt d' = true ∧
                  PfLazy env kt.erase (.ctx (UNat.ofNat (dVars Γ).length) ts hs) d' p' ∧
                  ConvLazy env.tt p' q' .t
          | _ => CtxDOk Γ → False
      | "no-reach" =>
          match args with
          | [c, m] => CtxDOk Γ → ∀ ds gs m',
              toTm bp [] ds gs m = some m' → ¬ DefReachesTm env.tt (encName c) m'
          | _ => CtxDOk Γ → False
      | _ => True
  | _ => True

/-! ## Premise inversion helpers for `PremHoldsCtx` -/

private theorem inv_cons_ctx {store : TTerm → Prop} {famHead : String → String}
    {wild : Nat → Bool} {bound : Nat} {τ : HOSolution} {p : PaperPrem} {ps : List PaperPrem}
    {insts : List (ScopedPrem String TTerm)} {M : List (String × TTerm) → TTerm → Prop}
    {Γ : List (String × TTerm)}
    (h : PremListInst store famHead wild bound τ (p :: ps) insts)
    (hM : ∀ q ∈ insts, PremHoldsCtx M Γ q) :
    ∃ ip ips, PremInst store famHead wild bound τ p ip ∧
      PremListInst store famHead wild bound τ ps ips ∧
      (∀ q ∈ ip, PremHoldsCtx M Γ q) ∧ (∀ q ∈ ips, PremHoldsCtx M Γ q) := by
  cases h with
  | cons hp hps =>
      exact ⟨_, _, hp, hps,
        fun q hq => hM q (List.mem_append_left _ hq),
        fun q hq => hM q (List.mem_append_right _ hq)⟩

private theorem inv_atom_ctx {store : TTerm → Prop} {famHead : String → String}
    {wild : Nat → Bool} {bound : Nat} {τ : HOSolution} {pred : String} {args : List TTerm} {ps : List PaperPrem}
    {insts : List (ScopedPrem String TTerm)} {M : List (String × TTerm) → TTerm → Prop}
    {Γ : List (String × TTerm)}
    (h : PremListInst store famHead wild bound τ (.atom pred args :: ps) insts)
    (hM : ∀ q ∈ insts, PremHoldsCtx M Γ q) :
    M Γ (.app pred (args.map (hoSW τ 0))) ∧
      ∃ ips, PremListInst store famHead wild bound τ ps ips ∧ ∀ q ∈ ips, PremHoldsCtx M Γ q := by
  obtain ⟨ip, ips, hp, hps, hip, hips⟩ := inv_cons_ctx h hM
  cases hp
  exact ⟨hip _ List.mem_cons_self, ips, hps, hips⟩

private theorem inv_neq_ctx {store : TTerm → Prop} {famHead : String → String}
    {wild : Nat → Bool} {bound : Nat} {τ : HOSolution} {a b : TTerm} {ps : List PaperPrem}
    {insts : List (ScopedPrem String TTerm)} {M : List (String × TTerm) → TTerm → Prop}
    {Γ : List (String × TTerm)}
    (h : PremListInst store famHead wild bound τ (.neq a b :: ps) insts)
    (hM : ∀ q ∈ insts, PremHoldsCtx M Γ q) :
    hoDiffers 0 plainHOState []
      (hoSW (hoMaskWilds wild τ) 0 a) (hoSW (hoMaskWilds wild τ) 0 b) = true ∧
      ∃ ips, PremListInst store famHead wild bound τ ps ips ∧ ∀ q ∈ ips, PremHoldsCtx M Γ q := by
  obtain ⟨ip, ips, hp, hps, _, hips⟩ := inv_cons_ctx h hM
  cases hp with
  | neq hne => exact ⟨hne, ips, hps, hips⟩

private theorem inv_empty_ctx {store : TTerm → Prop} {famHead : String → String}
    {wild : Nat → Bool} {bound : Nat} {τ : HOSolution} {fs : List String} {ps : List PaperPrem}
    {insts : List (ScopedPrem String TTerm)} {M : List (String × TTerm) → TTerm → Prop}
    {Γ : List (String × TTerm)}
    (h : PremListInst store famHead wild bound τ (.empty fs :: ps) insts)
    (hM : ∀ q ∈ insts, PremHoldsCtx M Γ q) :
    (∀ e ∈ Γ, e.1 ∉ fs) ∧
      ∃ ips, PremListInst store famHead wild bound τ ps ips ∧ ∀ q ∈ ips, PremHoldsCtx M Γ q := by
  obtain ⟨ip, ips, hp, hps, hip, hips⟩ := inv_cons_ctx h hM
  cases hp
  exact ⟨hip _ List.mem_cons_self, ips, hps, hips⟩

private theorem inv_reset_atom_ctx {store : TTerm → Prop} {famHead : String → String}
    {wild : Nat → Bool} {bound : Nat} {τ : HOSolution} {fs : List String} {pred : String} {args : List TTerm}
    {ps : List PaperPrem} {insts : List (ScopedPrem String TTerm)}
    {M : List (String × TTerm) → TTerm → Prop} {Γ : List (String × TTerm)}
    (h : PremListInst store famHead wild bound τ (.reset fs [.atom pred args] :: ps) insts)
    (hM : ∀ q ∈ insts, PremHoldsCtx M Γ q) :
    M (resetFams fs Γ) (.app pred (args.map (hoSW τ 0))) ∧
      ∃ ips, PremListInst store famHead wild bound τ ps ips ∧ ∀ q ∈ ips, PremHoldsCtx M Γ q := by
  obtain ⟨ip, ips, hp, hps, hip, hips⟩ := inv_cons_ctx h hM
  cases hp with
  | reset hb =>
      cases hb with
      | cons ha hnil =>
          cases ha; cases hnil
          exact ⟨hip _ List.mem_cons_self, ips, hps, hips⟩

private theorem inv_fresh_atom_ctx {store : TTerm → Prop} {famHead : String → String}
    {wild : Nat → Bool} {bound x : Nat} {τ : HOSolution} {pred : String} {args : List TTerm}
    {ps : List PaperPrem} {insts : List (ScopedPrem String TTerm)}
    {M : List (String × TTerm) → TTerm → Prop} {Γ : List (String × TTerm)}
    (h : PremListInst store famHead wild bound τ (.fresh x [.atom pred args] :: ps) insts)
    (hM : ∀ q ∈ insts, PremHoldsCtx M Γ q) :
    ∃ L : List Nat, ∀ k, bound ≤ k → k ∉ L →
      M Γ (.app pred (args.map (hoSW (updLoc τ x (freshAtom k)) 0))) := by
  obtain ⟨ip, _, hp, _, hip, _⟩ := inv_cons_ctx h hM
  cases hp with
  | @fresh _ _ _ _ count children opened =>
      have h0 := opened bound (Nat.le_refl _)
      generalize hxs0 : List.ofFn (children bound) = xs0 at h0
      cases h0 with
      | cons ha hnil =>
          cases ha; cases hnil
          have hcnt : count = 1 := by
            have := congrArg List.length hxs0
            simpa using this
          subst hcnt
          have hall := hip (.all fun k => children k ⟨0, by omega⟩)
            (List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩)
          obtain ⟨L, hL⟩ := hall
          refine ⟨L, fun k hbk hkL => ?_⟩
          have hk := opened k hbk
          generalize hxsk : List.ofFn (children k) = xsk at hk
          cases hk with
          | cons hak hnilk =>
              cases hak; cases hnilk
              have hch : children k ⟨0, by omega⟩ =
                  .req (.app pred (args.map (hoSW (updLoc τ x (freshAtom k)) 0))) := by
                have := congrArg (fun xs => xs[0]?) hxsk
                simpa using this
              have := hL k hkL
              dsimp only at this; rwa [hch] at this

private theorem inv_fresh_with_atom_ctx {store : TTerm → Prop} {famHead : String → String}
    {wild : Nat → Bool} {bound x : Nat} {τ : HOSolution} {fam : String} {fargs : List TTerm}
    {pred : String} {args : List TTerm} {ps : List PaperPrem}
    {insts : List (ScopedPrem String TTerm)}
    {M : List (String × TTerm) → TTerm → Prop} {Γ : List (String × TTerm)}
    (h : PremListInst store famHead wild bound τ
        (.fresh x [.withAssump fam fargs [.atom pred args]] :: ps) insts)
    (hM : ∀ q ∈ insts, PremHoldsCtx M Γ q) :
    ∃ L : List Nat, ∀ k, bound ≤ k → k ∉ L →
      let τ' := updLoc τ x (freshAtom k)
      M ((fam, .app (famHead fam) (fargs.map (hoSW τ' 0))) :: Γ)
        (.app pred (args.map (hoSW τ' 0))) := by
  obtain ⟨ip, _, hp, _, hip, _⟩ := inv_cons_ctx h hM
  cases hp with
  | @fresh _ _ _ _ count children opened =>
      have h0 := opened bound (Nat.le_refl _)
      generalize hxs0 : List.ofFn (children bound) = xs0 at h0
      cases h0 with
      | cons hw hnil =>
          cases hw with
          | withAssump hb =>
              cases hb with
              | cons ha hnil2 =>
                  cases ha; cases hnil2; cases hnil
                  have hcnt : count = 1 := by
                    have := congrArg List.length hxs0
                    simpa using this
                  subst hcnt
                  have hall := hip (.all fun k => children k ⟨0, by omega⟩)
                    (List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩)
                  obtain ⟨L, hL⟩ := hall
                  refine ⟨L, fun k hbk hkL => ?_⟩
                  have hk := opened k hbk
                  generalize hxsk : List.ofFn (children k) = xsk at hk
                  cases hk with
                  | cons hwk hnilk =>
                      cases hwk with
                      | withAssump hbk2 =>
                          cases hbk2 with
                          | cons hak hnilk2 =>
                              cases hak; cases hnilk2; cases hnilk
                              have hch : children k ⟨0, by omega⟩ =
                                  .withAssump fam
                                    (.app (famHead fam) (fargs.map (hoSW (updLoc τ x (freshAtom k)) 0)))
                                    (.req (.app pred (args.map (hoSW (updLoc τ x (freshAtom k)) 0)))) := by
                                have := congrArg (fun xs => xs[0]?) hxsk
                                simpa using this
                              have := hL k hkL
                              dsimp only at this; rwa [hch] at this

private theorem inv_fresh_with_reset_atom_ctx {store : TTerm → Prop} {famHead : String → String}
    {wild : Nat → Bool} {bound x : Nat} {τ : HOSolution} {fam : String} {fargs : List TTerm}
    {fs : List String} {pred : String} {args : List TTerm} {ps : List PaperPrem}
    {insts : List (ScopedPrem String TTerm)}
    {M : List (String × TTerm) → TTerm → Prop} {Γ : List (String × TTerm)}
    (h : PremListInst store famHead wild bound τ
        (.fresh x [.withAssump fam fargs [.reset fs [.atom pred args]]] :: ps) insts)
    (hM : ∀ q ∈ insts, PremHoldsCtx M Γ q) :
    ∃ L : List Nat, ∀ k, bound ≤ k → k ∉ L →
      let τ' := updLoc τ x (freshAtom k)
      M (resetFams fs ((fam, .app (famHead fam) (fargs.map (hoSW τ' 0))) :: Γ))
        (.app pred (args.map (hoSW τ' 0))) := by
  obtain ⟨ip, _, hp, _, hip, _⟩ := inv_cons_ctx h hM
  cases hp with
  | @fresh _ _ _ _ count children opened =>
      have h0 := opened bound (Nat.le_refl _)
      generalize hxs0 : List.ofFn (children bound) = xs0 at h0
      cases h0 with
      | cons hw hnil =>
          cases hw with
          | withAssump hb =>
              cases hb with
              | cons hr hnil2 =>
                  cases hr with
                  | reset hrb =>
                      cases hrb with
                      | cons ha hnil3 =>
                          cases ha; cases hnil3; cases hnil2; cases hnil
                          have hcnt : count = 1 := by
                            have := congrArg List.length hxs0
                            simpa using this
                          subst hcnt
                          have hall := hip (.all fun k => children k ⟨0, by omega⟩)
                            (List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩)
                          obtain ⟨L, hL⟩ := hall
                          refine ⟨L, fun k hbk hkL => ?_⟩
                          have hk := opened k hbk
                          generalize hxsk : List.ofFn (children k) = xsk at hk
                          cases hk with
                          | cons hwk hnilk =>
                              cases hwk with
                              | withAssump hbk2 =>
                                  cases hbk2 with
                                  | cons hrk hnilk2 =>
                                      cases hrk with
                                      | reset hrbk =>
                                          cases hrbk with
                                          | cons hak hnilk3 =>
                                              cases hak; cases hnilk3; cases hnilk2; cases hnilk
                                              have hch : children k ⟨0, by omega⟩ =
                                                  .withAssump fam
                                                    (.app (famHead fam) (fargs.map (hoSW (updLoc τ x (freshAtom k)) 0)))
                                                    (.reset fs
                                                      (.req (.app pred (args.map (hoSW (updLoc τ x (freshAtom k)) 0))))) := by
                                                have := congrArg (fun xs => xs[0]?) hxsk
                                                simpa using this
                                              have := hL k hkL
                                              dsimp only at this; rwa [hch] at this

private theorem pfLazy_genProp_of_ctx {bp : BasePolicy} {env : TermEnv} {kt : KnownTrieMeta}
    (henv : WellTypedEnv env) (hkt : WellFormedKnowns env kt.erase) (hacyc : DefAcyclic env.tt)
    {Γ : List (String × TTerm)} (hΓ : CtxDGHOk bp env Γ)
    {ts : TpList} {hs : TmList}
    (hts : gTpList bp (dVars Γ) (gEntries Γ) = some ts)
    (hhs : hTmList bp (dVars Γ) (gVars Γ) (hEntries Γ) = some hs)
    {d' p' : _} (hd_prot : pfProt d' = true)
    (hlz : PfLazy env kt.erase (.ctx (UNat.ofNat (dVars Γ).length) ts hs) d' p') :
    tmBindClosed p' = true ∧ TmGenProp env ts p' := by
  obtain ⟨ts0, hts0, hts_ok⟩ := hΓ.g_tps
  rw [hts] at hts0; cases hts0
  have hplain : PlainCtx ts := fun i a hi => tpPlainShape_of_TpPlain (hts_ok i a hi)
  obtain ⟨hs0, hhs0, hhs_ok⟩ := hΓ.h_tms ts hts
  rw [hhs] at hhs0; cases hhs0
  have hbc : tmsBindClosed hs = true :=
    tmsBindClosed_of_all (fun i q hi => tmBindClosed_of_prot (hhs_ok i q hi).1)
  have hgp : TmsGenProps env ts hs :=
    tmsGenProps_of_all (fun i q hi => .ofInfer (tmPlainInfer_of_inferEnv (hhs_ok i q hi).2))
  have hnorm := normalizingGenEnv_of_defAcyclic henv hacyc
  obtain ⟨hs_nf, hnf⟩ := tmsNormTT_exists_of_norm hnorm hs hbc hgp
  have href := pfLazy_refines_pfRef_of_norm henv hkt hnorm hplain hbc hgp hnf hd_prot hlz
  exact ⟨href.1, href.2.1⟩

private theorem defReachesTm_mono_appL {tt : TermTrie} {c : Name} {f u : Tm}
    (h : ¬ DefReachesTm tt c f) (hu : ¬ DefReachesTm tt c u) :
    ¬ DefReachesTm tt c (.app f u) := by
  rintro ⟨k, hm, hr⟩
  simp only [tmMentions, Bool.or_eq_true] at hm
  exact hm.elim (fun hf => h ⟨k, hf, hr⟩) (fun hx => hu ⟨k, hx, hr⟩)

private theorem defReachesTm_mono_imp {tt : TermTrie} {c : Name} {p q : Tm}
    (hp : ¬ DefReachesTm tt c p) (hq : ¬ DefReachesTm tt c q) :
    ¬ DefReachesTm tt c (.imp p q) := by
  rintro ⟨k, hm, hr⟩
  simp only [tmMentions, Bool.or_eq_true] at hm
  exact hm.elim (fun h1 => hp ⟨k, h1, hr⟩) (fun h2 => hq ⟨k, h2, hr⟩)

private theorem hoSW_lam_apply1_nonlam {τ : HOSolution} {i : Nat} {v : TTerm}
    (hv : τ (.vLocal i) = some v) (hnl : ∀ b, v ≠ .lam b) :
    ∃ w, hoSW τ 0 (.lam (.app "@apply" [.loc i, .bvar 0])) = .lam (.app "@apply" [w, .bvar 0]) := by
  refine ⟨hoLift 1 v, ?_⟩
  cases v with
  | lam b => exact (hnl b rfl).elim
  | app _ _ | code _ | str _ | name _ | var _ | loc _ | fresh _ | bvar _ =>
      simp [hoSW, hoSWList, hoSWAppFrom, hoKeyOf, hoSWApply, hv, hoPeel]

/-! ## All 76 `PaperRule` cases (69 `infer` constructively + 7 `admit` vacuously) -/

/-- **Single-step preservation for all 76 `infer`/`admit` rules of `MegalodonKernel.tcalc`:**
    every `InferInst` of a rule in `megalodonRules` (69 `infer` rules covering computation and
    conversion, type formation, protected-fragment term/proposition typing, normal-form
    checking, proof checking, and realization acyclicity; plus 7 `admit` rules vacuously since
    `kind = .admit`) preserves `Motive bp env kt`. -/
theorem megalodonKernel_rules_preserve {bp : BasePolicy} {env : TermEnv} {kt : KnownTrieMeta}
    {store : TTerm → Prop}
    (henv : WellTypedEnv env) (hkt : WellFormedKnowns env kt.erase) (hacyc : DefAcyclic env.tt)
    (Γ : List (String × TTerm)) (r : PaperRule) (hr : r ∈ megalodonRules)
    (inst : ScopedInst String TTerm) (hi : InferInst store megalodonFamHead r inst)
    (hBase : bp = .sorted → BaseSortedInst inst)
    (hprems : ∀ p ∈ inst.prems, PremHoldsCtx (Motive bp env kt) Γ p) :
    Motive bp env kt Γ inst.concl := by
  obtain ⟨c, τ, bound, hkind, hconcls, hsol, hpli, hconcl⟩ := hi
  unfold BaseSortedInst at hBase
  rw [hconcl] at hBase ⊢
  simp only [megalodonRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  -- Part 1: Computation and conversion (24 rules)
  · -- head/beta
    cases hconcls
    obtain ⟨v0, hv0, _, _, _⟩ := hsol 0 (by decide)
    obtain ⟨v1, hv1, hlc1, _, _⟩ := hsol 1 (by decide)
    obtain ⟨v2, hv2, hlc2, _, _⟩ := hsol 2 (by decide)
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte, hoSW_loc_of_some hv0, hoSW_loc_of_some hv2]
    intro _
    rcases hoSW_lam_slot τ hv1 with ⟨B, rfl, slot⟩ | ⟨w, slot⟩
    · rw [slot, show hoSWAppFrom τ 0 "@apply" [.loc 1, .loc 2] (hoSWList τ 0 [.loc 1, .loc 2]) =
          hoSubst (hoInstMap 0 v2) B by
        change hoSW τ 0 (.app "@apply" [.loc 1, .loc 2]) = _
        rw [hoSW_beta1 hv1, hoSW_loc_of_some hv2]
        exact hoSubst_congr (fun j => (hoInstMap_zero v2 j).symm) B]
      exact headStepOk_beta env.tt hlc1 hlc2
    · rw [slot]
      intro ds gs m' hm _
      obtain ⟨l, u, hl, -, -⟩ := toTm_app_iff.mp hm
      obtain ⟨a, b, -, hb, -⟩ := toTm_lam_iff.mp hl
      rw [toTm_apply_none] at hb
      cases hb
  · -- head/tbeta
    cases hconcls
    obtain ⟨v0, hv0, hlc0, _, _⟩ := hsol 0 (by decide)
    obtain ⟨v1, hv1, hlc1, _, _⟩ := hsol 1 (by decide)
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte, hoSW_loc_of_some hv1]
    intro _
    rcases hoSW_lam_slot τ hv0 with ⟨B, rfl, slot⟩ | ⟨w, slot⟩
    · rw [slot, show hoSWAppFrom τ 0 "@apply" [.loc 0, .loc 1] (hoSWList τ 0 [.loc 0, .loc 1]) =
          hoSubst (hoInstMap 0 v1) B by
        change hoSW τ 0 (.app "@apply" [.loc 0, .loc 1]) = _
        rw [hoSW_beta1 hv0, hoSW_loc_of_some hv1]
        exact hoSubst_congr (fun j => (hoInstMap_zero v1 j).symm) B]
      exact headStepOk_tbeta env.tt hlc0 hlc1
    · rw [slot]
      intro ds gs m' hm _
      obtain ⟨l, a, hl, -, -⟩ := toTm_typeApp_iff.mp hm
      obtain ⟨b, hb, -⟩ := toTm_typeLam_iff.mp hl
      rw [toTm_apply_none] at hb
      cases hb
  · -- head/unfold
    cases hconcls
    obtain ⟨he, _⟩ := inv_atom_ctx hpli hprems
    obtain ⟨v0, hv0, _, _, _⟩ := hsol 0 (by decide)
    obtain ⟨v1, hv1, _, _, _⟩ := hsol 1 (by decide)
    obtain ⟨v2, hv2, _, _, _⟩ := hsol 2 (by decide)
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte, hoSW_loc_of_some hv0, hoSW_loc_of_some hv1, hoSW_loc_of_some hv2] at he ⊢
    intro hΓ
    obtain ⟨ground, a', b', hb, get⟩ := he hΓ
    exact headStepOk_unfold henv.closedProtDefs ground hb get
  · -- head/app
    cases hconcls
    obtain ⟨hs, _⟩ := inv_atom_ctx hpli hprems
    obtain ⟨v0, hv0, _, _, _⟩ := hsol 0 (by decide)
    obtain ⟨v1, hv1, _, _, _⟩ := hsol 1 (by decide)
    obtain ⟨v2, hv2, _, _, _⟩ := hsol 2 (by decide)
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte, hoSW_loc_of_some hv0, hoSW_loc_of_some hv1, hoSW_loc_of_some hv2] at hs ⊢
    exact fun hΓ => headStepOk_app v2 (hs hΓ)
  · -- head/tapp
    cases hconcls
    obtain ⟨hs, _⟩ := inv_atom_ctx hpli hprems
    obtain ⟨v0, hv0, _, _, _⟩ := hsol 0 (by decide)
    obtain ⟨v1, hv1, _, _, _⟩ := hsol 1 (by decide)
    obtain ⟨v2, hv2, _, _, _⟩ := hsol 2 (by decide)
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte, hoSW_loc_of_some hv0, hoSW_loc_of_some hv1, hoSW_loc_of_some hv2] at hs ⊢
    exact fun hΓ => headStepOk_tapp v2 (hs hΓ)
  · -- whnf/imp
    cases hconcls
    obtain ⟨v0, hv0, _, _, _⟩ := hsol 0 (by decide)
    obtain ⟨v1, hv1, _, _, _⟩ := hsol 1 (by decide)
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte, hoSW_loc_of_some hv0, hoSW_loc_of_some hv1]
    exact fun _ => whnfOk_imp env.tt v0 v1
  · -- whnf/all
    cases hconcls
    obtain ⟨v0, hv0, _, _, _⟩ := hsol 0 (by decide)
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte, hoSW_loc_of_some hv0]
    exact fun _ => whnfOk_all env.tt v0 _
  · -- whnf/tall
    cases hconcls
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte]
    exact fun _ => whnfOk_tall env.tt _
  · -- whnf/step
    cases hconcls
    obtain ⟨hs, _, hpli1, hm1⟩ := inv_atom_ctx hpli hprems
    obtain ⟨hw, _⟩ := inv_atom_ctx hpli1 hm1
    obtain ⟨v0, hv0, _, _, _⟩ := hsol 0 (by decide)
    obtain ⟨v1, hv1, _, _, _⟩ := hsol 1 (by decide)
    obtain ⟨v2, hv2, _, _, _⟩ := hsol 2 (by decide)
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte, hoSW_loc_of_some hv0, hoSW_loc_of_some hv1, hoSW_loc_of_some hv2] at hs hw ⊢
    exact fun hΓ => whnfOk_step (hs hΓ) (hw hΓ)
  · -- step/head
    cases hconcls
    obtain ⟨hs, _⟩ := inv_atom_ctx hpli hprems
    obtain ⟨v0, hv0, _, _, _⟩ := hsol 0 (by decide)
    obtain ⟨v1, hv1, _, _, _⟩ := hsol 1 (by decide)
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte, hoSW_loc_of_some hv0, hoSW_loc_of_some hv1] at hs ⊢
    exact fun hΓ => reductOk_of_headStepOk henv.closedProtDefs (hs hΓ)
  · -- step/eta
    cases hconcls
    obtain ⟨v0, hv0, _, _, _⟩ := hsol 0 (by decide)
    obtain ⟨v1, hv1, hlc1, _, _⟩ := hsol 1 (by decide)
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte, hoSW_loc_of_some hv0, hoSW_loc_of_some hv1,
      hoSW_lam_slot_bvar "App" hv1 hlc1 (by decide)]
    exact fun _ => reductOk_eta env.tt v0 hlc1
  · -- step/teta
    cases hconcls
    obtain ⟨v0, hv0, hlc0, _, _⟩ := hsol 0 (by decide)
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte, hoSW_loc_of_some hv0, hoSW_lam_slot_bvar "TypeApp" hv0 hlc0 (by decide)]
    exact fun _ => reductOk_teta env.tt hlc0
  · -- step/app-fn
    cases hconcls
    obtain ⟨hs, _⟩ := inv_atom_ctx hpli hprems
    obtain ⟨v0, hv0, _, _, _⟩ := hsol 0 (by decide)
    obtain ⟨v1, hv1, _, _, _⟩ := hsol 1 (by decide)
    obtain ⟨v2, hv2, _, _, _⟩ := hsol 2 (by decide)
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte, hoSW_loc_of_some hv0, hoSW_loc_of_some hv1, hoSW_loc_of_some hv2] at hs ⊢
    exact fun hΓ => reductOk_appFn v2 (hs hΓ)
  · -- step/app-arg
    cases hconcls
    obtain ⟨hs, _⟩ := inv_atom_ctx hpli hprems
    obtain ⟨v0, hv0, _, _, _⟩ := hsol 0 (by decide)
    obtain ⟨v1, hv1, _, _, _⟩ := hsol 1 (by decide)
    obtain ⟨v2, hv2, _, _, _⟩ := hsol 2 (by decide)
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte, hoSW_loc_of_some hv0, hoSW_loc_of_some hv1, hoSW_loc_of_some hv2] at hs ⊢
    exact fun hΓ => reductOk_appArg v2 (hs hΓ)
  · -- step/lam
    cases hconcls
    obtain ⟨L, hL⟩ := inv_fresh_atom_ctx hpli hprems
    obtain ⟨v1, hv1, hlc1, _, hnb1, _, _⟩ := hsol 1 (by decide)
    obtain ⟨v2, hv2, hlc2, _, hnb2, _, _⟩ := hsol 2 (by decide)
    obtain ⟨v3, hv3, _, _, _⟩ := hsol 3 (by decide)
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte, hoSW_loc_of_some hv3]
    intro hΓ
    exact reductOk_binder .tm (fun X => .app "Lam" [v3, X]) lam_read (reductOk_lam v3)
      hv1 hv2 (by decide) (by decide) hlc1 hlc2 hnb1 hnb2 (fun k hk hkL => by
        have h := hL k hk hkL
        simp only [List.map_cons, List.map_nil] at h
        exact h hΓ)
  · -- step/imp-l
    cases hconcls
    obtain ⟨hs, _⟩ := inv_atom_ctx hpli hprems
    obtain ⟨v0, hv0, _, _, _⟩ := hsol 0 (by decide)
    obtain ⟨v1, hv1, _, _, _⟩ := hsol 1 (by decide)
    obtain ⟨v2, hv2, _, _, _⟩ := hsol 2 (by decide)
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte, hoSW_loc_of_some hv0, hoSW_loc_of_some hv1, hoSW_loc_of_some hv2] at hs ⊢
    exact fun hΓ => reductOk_impL v2 (hs hΓ)
  · -- step/imp-r
    cases hconcls
    obtain ⟨hs, _⟩ := inv_atom_ctx hpli hprems
    obtain ⟨v0, hv0, _, _, _⟩ := hsol 0 (by decide)
    obtain ⟨v1, hv1, _, _, _⟩ := hsol 1 (by decide)
    obtain ⟨v2, hv2, _, _, _⟩ := hsol 2 (by decide)
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte, hoSW_loc_of_some hv0, hoSW_loc_of_some hv1, hoSW_loc_of_some hv2] at hs ⊢
    exact fun hΓ => reductOk_impR v2 (hs hΓ)
  · -- step/all
    cases hconcls
    obtain ⟨L, hL⟩ := inv_fresh_atom_ctx hpli hprems
    obtain ⟨v1, hv1, hlc1, _, hnb1, _, _⟩ := hsol 1 (by decide)
    obtain ⟨v2, hv2, hlc2, _, hnb2, _, _⟩ := hsol 2 (by decide)
    obtain ⟨v3, hv3, _, _, _⟩ := hsol 3 (by decide)
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte, hoSW_loc_of_some hv3]
    intro hΓ
    exact reductOk_binder .tm (fun X => .app "All" [v3, X]) all_read (reductOk_all v3)
      hv1 hv2 (by decide) (by decide) hlc1 hlc2 hnb1 hnb2 (fun k hk hkL => by
        have h := hL k hk hkL
        simp only [List.map_cons, List.map_nil] at h
        exact h hΓ)
  · -- step/tapp
    cases hconcls
    obtain ⟨hs, _⟩ := inv_atom_ctx hpli hprems
    obtain ⟨v0, hv0, _, _, _⟩ := hsol 0 (by decide)
    obtain ⟨v1, hv1, _, _, _⟩ := hsol 1 (by decide)
    obtain ⟨v2, hv2, _, _, _⟩ := hsol 2 (by decide)
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte, hoSW_loc_of_some hv0, hoSW_loc_of_some hv1, hoSW_loc_of_some hv2] at hs ⊢
    exact fun hΓ => reductOk_tapp v2 (hs hΓ)
  · -- step/tlam
    cases hconcls
    obtain ⟨L, hL⟩ := inv_fresh_atom_ctx hpli hprems
    obtain ⟨v1, hv1, hlc1, _, hnb1, _, _⟩ := hsol 1 (by decide)
    obtain ⟨v2, hv2, hlc2, _, hnb2, _, _⟩ := hsol 2 (by decide)
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte]
    intro hΓ
    exact reductOk_binder .tp (fun X => .app "TypeLam" [X]) typeLam_read reductOk_typeLam
      hv1 hv2 (by decide) (by decide) hlc1 hlc2 hnb1 hnb2 (fun k hk hkL => by
        have h := hL k hk hkL
        simp only [List.map_cons, List.map_nil] at h
        exact h hΓ)
  · -- step/tall
    cases hconcls
    obtain ⟨L, hL⟩ := inv_fresh_atom_ctx hpli hprems
    obtain ⟨v1, hv1, hlc1, _, hnb1, _, _⟩ := hsol 1 (by decide)
    obtain ⟨v2, hv2, hlc2, _, hnb2, _, _⟩ := hsol 2 (by decide)
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte]
    intro hΓ
    exact reductOk_binder .tp (fun X => .app "TypeAll" [X]) typeAll_read reductOk_typeAll
      hv1 hv2 (by decide) (by decide) hlc1 hlc2 hnb1 hnb2 (fun k hk hkL => by
        have h := hL k hk hkL
        simp only [List.map_cons, List.map_nil] at h
        exact h hΓ)
  · -- red/refl
    cases hconcls
    obtain ⟨v0, hv0, _, _, _⟩ := hsol 0 (by decide)
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte, hoSW_loc_of_some hv0]
    exact fun _ => reductOk_refl env.tt v0
  · -- red/step
    cases hconcls
    obtain ⟨hs, _, hpli1, hm1⟩ := inv_atom_ctx hpli hprems
    obtain ⟨hr, _⟩ := inv_atom_ctx hpli1 hm1
    obtain ⟨v0, hv0, _, _, _⟩ := hsol 0 (by decide)
    obtain ⟨v1, hv1, _, _, _⟩ := hsol 1 (by decide)
    obtain ⟨v2, hv2, _, _, _⟩ := hsol 2 (by decide)
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte, hoSW_loc_of_some hv0, hoSW_loc_of_some hv1, hoSW_loc_of_some hv2] at hs hr ⊢
    exact fun hΓ => reductOk_trans (hs hΓ) (hr hΓ)
  · -- conv/join
    cases hconcls
    obtain ⟨h1, _, hpli1, hm1⟩ := inv_atom_ctx hpli hprems
    obtain ⟨h2, _⟩ := inv_atom_ctx hpli1 hm1
    obtain ⟨v0, hv0, _, _, _⟩ := hsol 0 (by decide)
    obtain ⟨v1, hv1, _, _, _⟩ := hsol 1 (by decide)
    obtain ⟨v2, hv2, _, _, _⟩ := hsol 2 (by decide)
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte, hoSW_loc_of_some hv0, hoSW_loc_of_some hv1, hoSW_loc_of_some hv2] at h1 h2 ⊢
    exact fun hΓ => convOk_join (h1 hΓ) (h2 hΓ)
  -- Part 2: Type formation (5 rules)
  · -- tp/prop
    cases hconcls; intro _; exact ⟨.prop, by simp [hoSW_app_ite, toTp], tpPlain_iff.mpr rfl⟩
  · -- tp/base
    cases hconcls
    obtain ⟨v0, hv0, _, _, _⟩ := hsol 0 (by decide)
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons,
      List.map_nil, hoSW_loc_of_some hv0] at hBase ⊢
    intro _
    cases bp with
    | sorted =>
        have hg : isGroundIdx v0 = true := hBase rfl v0 rfl
        exact ⟨.base (encIdx v0), by simp [toTp, BasePolicy.baseOk, BasePolicy.baseIdx, hg],
          tpPlain_iff.mpr rfl⟩
    | collapsed =>
        exact ⟨.base .z, by simp [toTp, BasePolicy.baseOk, BasePolicy.baseIdx],
          tpPlain_iff.mpr rfl⟩
  · -- tp/arr
    cases hconcls
    obtain ⟨hA, _, hpli1, hm1⟩ := inv_atom_ctx hpli hprems
    obtain ⟨hB, _⟩ := inv_atom_ctx hpli1 hm1
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte] at hA hB ⊢
    intro hΓ
    obtain ⟨a, ha, hap⟩ := hA hΓ
    obtain ⟨b, hb, hbp⟩ := hB hΓ
    refine ⟨.arr a b, by simp [toTp, ha, hb], tpPlain_iff.mpr ?_⟩
    have ha' := tpPlain_iff.mp hap
    have hb' := tpPlain_iff.mp hbp
    simp only [tpPlain, UNat.toNat_ofNat] at ha' hb' ⊢
    have h1 : tpPlain (dVars Γ).length a = true := by
      cases hx : tpPlain (dVars Γ).length a <;> simp [hx, ofBool] at ha' ⊢
    have h2 : tpPlain (dVars Γ).length b = true := by
      cases hx : tpPlain (dVars Γ).length b <;> simp [hx, ofBool] at hb' ⊢
    simp only [h1, h2, Bool.and_self, ofBool]
  · -- ptp/all
    cases hconcls
    obtain ⟨L, hL⟩ := inv_fresh_with_atom_ctx hpli hprems
    obtain ⟨v1, hv1, hlc1, _, hnb1, _, _⟩ := hsol 1 (by decide)
    intro hΓ
    let k := freshAbove bound (L ++ ctxAllNames Γ)
    have hbk : bound ≤ k := le_freshAbove _ _
    have hna := not_mem_freshAbove bound (L ++ ctxAllNames Γ)
    have hkL : k ∉ L := fun hm => hna (List.mem_append_left _ hm)
    have hkΓ : k ∉ ctxAllNames Γ := fun hm => hna (List.mem_append_right _ hm)
    have hkd : k ∉ dVars Γ := fun hm => hkΓ (dVars_sub_ctxAllNames Γ k hm)
    have hbody := hL k hbk hkL
    simp only [megalodonFamHead, List.map_cons, List.map_nil, hoSW_loc_upd_eq] at hbody
    obtain ⟨a, ha, hap⟩ := hbody (ctxDOk_cons_D hΓ hkd)
    have hv1' : updLoc τ 0 (freshAtom k) (.vLocal 1) = some v1 := by
      rw [hoSW_loc_upd_ne (by decide)]; exact hv1
    obtain ⟨body, rfl, hsub⟩ := hoSW_apply1_lam_of_toTp hv1' ha
    rw [hsub, hoSW_loc_upd_eq] at ha
    have hkb : k ∉ namesOf body := not_mem_of_namesBelow hnb1 hbk
    have ho := toTp_open bp body .tp [] (dVars Γ) k hlc1 hkb hkd
    simp only [List.nil_append, beq_self_eq_true, ↓reduceIte] at ho
    have hbt : toTp bp [.tp] (dVars Γ) body = some a := ho.symm.trans ha
    have heta := hoSW_eta_lam hv1
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons,
      List.map_nil, heta]
    exact ⟨.all a, by simp [toTp, hbt],
      .all (by simpa [dVars, freshAtom, List.length_cons, UNat.ofNat] using hap)⟩
  · -- ptp/plain
    cases hconcls
    obtain ⟨_, _, hpli1, hm1⟩ := inv_neq_ctx hpli hprems
    obtain ⟨hA, _⟩ := inv_atom_ctx hpli1 hm1
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte] at hA ⊢
    intro hΓ
    obtain ⟨a, ha, hap⟩ := hA hΓ
    exact ⟨a, ha, tpPoly_of_tpPlain hap⟩
  -- Part 3: Term typing & propositions (10 rules)
  · -- tm/prim
    cases hconcls
    obtain ⟨hP, _⟩ := inv_atom_ctx hpli hprems
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte] at hP ⊢
    intro hΓ ts _
    obtain ⟨hgi, a', hA, hpr⟩ := hP hΓ.toCtxDOk
    have hAw : toTp bp [] (dVars Γ) (hoSW τ 0 (.loc 1)) = some a' := by
      simpa using toTp_weaken_append bp (hoSW τ 0 (.loc 1)) [] [] (dVars Γ) a' hA
    refine ⟨.prim (encIdx (hoSW τ 0 (.loc 0))), a', by simp [toTm, hgi], hAw, rfl, ?_⟩
    cases env with
    | mk ps tt => exact .prim (primsNth_iff.mpr hpr.symm)
  · -- tm/const
    cases hconcls
    obtain ⟨hC, _⟩ := inv_atom_ctx hpli hprems
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte] at hC ⊢
    intro hΓ ts _
    obtain ⟨hgc, a', hA, hinf⟩ := hC hΓ.toCtxDOk
    have hAw : toTp bp [] (dVars Γ) (hoSW τ 0 (.loc 1)) = some a' := by
      simpa using toTp_weaken_append bp (hoSW τ 0 (.loc 1)) [] [] (dVars Γ) a' hA
    refine ⟨.named (encName (hoSW τ 0 (.loc 0))), a', by simp [toTm, hgc], hAw, rfl, ?_⟩
    cases env with
    | mk ps tt => exact .named (ttGet_iff.mpr rfl) hinf
  · -- tm/app
    cases hconcls
    obtain ⟨hf, _, hpli1, hm1⟩ := inv_atom_ctx hpli hprems
    obtain ⟨hu, _⟩ := inv_atom_ctx hpli1 hm1
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte] at hf hu ⊢
    intro hΓ ts hts
    obtain ⟨f', ab', hft, habt, hfprot, hfinf⟩ := hf hΓ ts hts
    obtain ⟨u', a', hut, hat, huprot, huinf⟩ := hu hΓ ts hts
    simp only [toTp] at habt
    cases ha0 : toTp bp [] (dVars Γ) (hoSW τ 0 (.loc 1)) with
    | none => simp [ha0] at habt
    | some a0 =>
        cases hb0 : toTp bp [] (dVars Γ) (hoSW τ 0 (.loc 2)) with
        | none => simp [ha0, hb0] at habt
        | some b0 =>
            simp only [ha0, hb0, Option.some.injEq] at habt; subst habt
            rw [hat] at ha0; cases ha0
            exact ⟨.app f' u', b0, by simp [toTm, hft, hut], rfl,
              by simp [tmProt, hfprot, huprot], .app hfinf huinf⟩
  · -- tm/lam
    cases hconcls
    obtain ⟨hA, _, hpli1, hm1⟩ := inv_atom_ctx hpli hprems
    obtain ⟨L, hL⟩ := inv_fresh_with_atom_ctx hpli1 hm1
    obtain ⟨v0, hv0, _, _, _⟩ := hsol 0 (by decide)
    obtain ⟨v2, hv2, hlc2, _, hnb2, _, _⟩ := hsol 2 (by decide)
    obtain ⟨v3, hv3, _, _, _⟩ := hsol 3 (by decide)
    simp only [List.map_cons, List.map_nil, hoSW_loc_of_some hv0] at hA
    intro hΓ ts hts
    obtain ⟨a, ha, hap⟩ := hA hΓ.toCtxDOk
    let k := freshAbove bound (L ++ ctxAllNames Γ)
    have hbk : bound ≤ k := le_freshAbove _ _
    have hna := not_mem_freshAbove bound (L ++ ctxAllNames Γ)
    have hkL : k ∉ L := fun hm => hna (List.mem_append_left _ hm)
    have hkΓ : k ∉ ctxAllNames Γ := fun hm => hna (List.mem_append_right _ hm)
    have hkd : k ∉ dVars Γ := fun hm => hkΓ (dVars_sub_ctxAllNames Γ k hm)
    have hkg : k ∉ gVars Γ := fun hm => hkΓ (gVars_sub_ctxAllNames Γ k hm)
    have hbody := hL k hbk hkL
    have hv0' : updLoc τ 1 (freshAtom k) (.vLocal 0) = some v0 := by
      rw [hoSW_loc_upd_ne (by decide)]; exact hv0
    have hv2' : updLoc τ 1 (freshAtom k) (.vLocal 2) = some v2 := by
      rw [hoSW_loc_upd_ne (by decide)]; exact hv2
    have hv3' : updLoc τ 1 (freshAtom k) (.vLocal 3) = some v3 := by
      rw [hoSW_loc_upd_ne (by decide)]; exact hv3
    simp only [megalodonFamHead, List.map_cons, List.map_nil, hoSW_loc_upd_eq,
      hoSW_loc_of_some hv0', hoSW_loc_of_some hv3'] at hbody
    have hts' : gTpList bp (dVars Γ) (gEntries (("G", .app "has-type" [freshAtom k, v0]) :: Γ)) =
        some (.cons a ts) := by
      change (match toTp bp [] (dVars Γ) v0, gTpList bp (dVars Γ) (gEntries Γ) with
        | some a0, some ts0 => some (TpList.cons a0 ts0) | _, _ => none) = some (TpList.cons a ts)
      rw [ha, hts]
    obtain ⟨b', ty', hbt, htyt, hbprot, hbinf⟩ :=
      hbody (ctxDGOk_cons_G hΓ hkg ha hap) (.cons a ts) hts'
    obtain ⟨body, rfl, hsub⟩ := hoSW_apply1_lam_of_toTm hv2' hbt
    rw [hsub, hoSW_loc_upd_eq] at hbt
    have hkb : k ∉ namesOf body := not_mem_of_namesBelow hnb2 hbk
    have ho := toTm_open bp body .tm [] (dVars Γ) (gVars Γ) k hlc2 hkb hkd hkg
    simp only [List.nil_append, beq_self_eq_true, ↓reduceIte,
      show (BKind.tm == .tp) = false from rfl, Bool.false_eq_true] at ho
    have hbo : toTm bp [.tm] (dVars Γ) (gVars Γ) body = some b' := ho.symm.trans hbt
    have heta := hoSW_eta_lam hv2
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons,
      List.map_nil, hoSW_loc_of_some hv0, hoSW_loc_of_some hv3, heta]
    have htyt' : toTp bp [] (dVars Γ) v3 = some ty' := htyt
    exact ⟨.lam a b', .arr a ty', by simp [toTm, ha, hbo], by simp [toTp, ha, htyt'],
      hbprot, .lam hap (by simpa [dVars] using hbinf)⟩
  · -- tm/imp
    cases hconcls
    obtain ⟨hp, _, hpli1, hm1⟩ := inv_atom_ctx hpli hprems
    obtain ⟨hq, _⟩ := inv_atom_ctx hpli1 hm1
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte] at hp hq ⊢
    intro hΓ ts hts
    obtain ⟨p', tp', hpt, htpt, hpprot, hpinf⟩ := hp hΓ ts hts
    obtain ⟨q', tq', hqt, htqt, hqprot, hqinf⟩ := hq hΓ ts hts
    simp only [toTp, Option.some.injEq] at htpt htqt
    subst htpt; subst htqt
    exact ⟨.imp p' q', .prop, by simp [toTm, hpt, hqt], by simp [toTp],
      by simp [tmProt, hpprot, hqprot], .imp hpinf hqinf⟩
  · -- tm/all
    cases hconcls
    obtain ⟨hA, _, hpli1, hm1⟩ := inv_atom_ctx hpli hprems
    obtain ⟨L, hL⟩ := inv_fresh_with_atom_ctx hpli1 hm1
    obtain ⟨v0, hv0, _, _, _⟩ := hsol 0 (by decide)
    obtain ⟨v2, hv2, hlc2, _, hnb2, _, _⟩ := hsol 2 (by decide)
    simp only [List.map_cons, List.map_nil, hoSW_loc_of_some hv0] at hA
    intro hΓ ts hts
    obtain ⟨a, ha, hap⟩ := hA hΓ.toCtxDOk
    let k := freshAbove bound (L ++ ctxAllNames Γ)
    have hbk : bound ≤ k := le_freshAbove _ _
    have hna := not_mem_freshAbove bound (L ++ ctxAllNames Γ)
    have hkL : k ∉ L := fun hm => hna (List.mem_append_left _ hm)
    have hkΓ : k ∉ ctxAllNames Γ := fun hm => hna (List.mem_append_right _ hm)
    have hkd : k ∉ dVars Γ := fun hm => hkΓ (dVars_sub_ctxAllNames Γ k hm)
    have hkg : k ∉ gVars Γ := fun hm => hkΓ (gVars_sub_ctxAllNames Γ k hm)
    have hbody := hL k hbk hkL
    have hv0' : updLoc τ 1 (freshAtom k) (.vLocal 0) = some v0 := by
      rw [hoSW_loc_upd_ne (by decide)]; exact hv0
    have hv2' : updLoc τ 1 (freshAtom k) (.vLocal 2) = some v2 := by
      rw [hoSW_loc_upd_ne (by decide)]; exact hv2
    simp only [megalodonFamHead, List.map_cons, List.map_nil, hoSW_loc_upd_eq,
      hoSW_loc_of_some hv0', hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hbody
    have hts' : gTpList bp (dVars Γ) (gEntries (("G", .app "has-type" [freshAtom k, v0]) :: Γ)) =
        some (.cons a ts) := by
      change (match toTp bp [] (dVars Γ) v0, gTpList bp (dVars Γ) (gEntries Γ) with
        | some a0, some ts0 => some (TpList.cons a0 ts0) | _, _ => none) = some (TpList.cons a ts)
      rw [ha, hts]
    obtain ⟨b', ty', hbt, htyt, hbprot, hbinf⟩ :=
      hbody (ctxDGOk_cons_G hΓ hkg ha hap) (.cons a ts) hts'
    simp only [toTp, Option.some.injEq] at htyt; subst htyt
    change toTm bp [] (dVars _) (gVars _) (hoSW (updLoc τ 1 (freshAtom k)) 0 (.app "@apply" [.loc 2, .loc 1])) = some b' at hbt
    obtain ⟨body, rfl, hsub⟩ := hoSW_apply1_lam_of_toTm hv2' hbt
    rw [hsub, hoSW_loc_upd_eq] at hbt
    have hkb : k ∉ namesOf body := not_mem_of_namesBelow hnb2 hbk
    have ho := toTm_open bp body .tm [] (dVars Γ) (gVars Γ) k hlc2 hkb hkd hkg
    simp only [List.nil_append, beq_self_eq_true, ↓reduceIte,
      show (BKind.tm == .tp) = false from rfl, Bool.false_eq_true] at ho
    have hbo : toTm bp [.tm] (dVars Γ) (gVars Γ) body = some b' := ho.symm.trans hbt
    have heta := hoSW_eta_lam hv2
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons,
      List.map_nil, hoSW_loc_of_some hv0, heta]
    exact ⟨.all a b', .prop, by simp [toTm, ha, hbo], by simp [toTp], hbprot,
      .all hap (by simpa [dVars] using hbinf)⟩
  · -- tm/tapp (PROTECTED FRAGMENT: `reset (G)` forces `tmFv f' = 0`!)
    cases hconcls
    obtain ⟨hA, _, hpli1, hm1⟩ := inv_atom_ctx hpli hprems
    obtain ⟨hf, _⟩ := inv_reset_atom_ctx hpli1 hm1
    obtain ⟨v0, hv0, hlc0, _, _⟩ := hsol 0 (by decide)
    obtain ⟨v1, hv1, _, _, _⟩ := hsol 1 (by decide)
    obtain ⟨v2, hv2, hlc2, _, _⟩ := hsol 2 (by decide)
    simp only [List.map_cons, List.map_nil, hoSW_loc_of_some hv0, hoSW_loc_of_some hv1,
      hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hA hf
    intro hΓ ts _
    obtain ⟨a, ha, hap⟩ := hA hΓ.toCtxDOk
    have hΓr := ctxDGOk_resetG bp hΓ.toCtxDOk
    have htsr : gTpList bp (dVars (resetFams ["G"] Γ)) (gEntries (resetFams ["G"] Γ)) = some .nil := by
      simp [gEntries_resetG, gTpList]
    obtain ⟨f', allb, hft, hallb, hfprot, hfinf⟩ := hf hΓr .nil htsr
    simp only [dVars_resetG, gVars, gEntries_resetG, List.map_nil] at hft hallb hfinf
    have hfv0 : tmFv f' = 0 := by
      have := toTm_fv_le bp v1 [] (dVars Γ) [] f' hft
      simp [countKind] at this; omega
    have hftw : toTm bp [] (dVars Γ) (gVars Γ) v1 = some f' := by
      simpa using toTm_weaken_append_g bp v1 [] (dVars Γ) [] (gVars Γ) f' hft
    cases v2 with
    | lam Bbody =>
        have heta := hoSW_eta_lam hv2
        rw [heta] at hallb
        simp only [toTp, Option.map_eq_some_iff] at hallb
        obtain ⟨b', hb', rfl⟩ := hallb
        have hsub := toTp_subst_tp bp Bbody [] (dVars Γ) v0 a b' hlc2 hlc0 ha hb'
        simp only [countKind] at hsub
        have hbeta : hoSW τ 0 (.app "@apply" [.loc 2, .loc 0]) = hoSubst (hoInstMap 0 v0) Bbody := by
          rw [hoSW_beta1 hv2, hoSW_loc_of_some hv0]
          exact hoSubst_congr (fun j => (hoInstMap_zero v0 j).symm) Bbody
        simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons,
          List.map_nil, hoSW_loc_of_some hv0, hoSW_loc_of_some hv1]
        have happ_eq : hoSWAppFrom τ 0 "@apply" [.loc 2, .loc 0] (hoSWList τ 0 [.loc 2, .loc 0]) =
            hoSubst (hoInstMap 0 v0) Bbody := hbeta
        rw [happ_eq]
        exact ⟨.typeApp f' a, tpInst 0 a b', by simp [toTm, hftw, ha], hsub,
          by simp [tmProt, hfv0, hfprot],
          .typeApp hap (tmInferEnv_weaken_nil hfinf) (tpInst_iff.mpr rfl)⟩
    | app _ _ | code _ | str _ | name _ | var _ | loc _ | fresh _ | bvar _ =>
        obtain ⟨_, hne⟩ := hoSW_lam_apply1_nonlam hv2 (fun _ h => by cases h)
        rw [hne] at hallb
        simp [toTp] at hallb
  · -- tm/tlam (PROTECTED FRAGMENT: `reset (G)` forces `tmFv b' = 0`!)
    cases hconcls
    obtain ⟨L, hL⟩ := inv_fresh_with_reset_atom_ctx hpli hprems
    obtain ⟨v1, hv1, hlc1, _, hnb1, _, _⟩ := hsol 1 (by decide)
    obtain ⟨v2, hv2, hlc2, _, hnb2, _, _⟩ := hsol 2 (by decide)
    intro hΓ ts _
    let k := freshAbove bound (L ++ ctxAllNames Γ)
    have hbk : bound ≤ k := le_freshAbove _ _
    have hna := not_mem_freshAbove bound (L ++ ctxAllNames Γ)
    have hkL : k ∉ L := fun hm => hna (List.mem_append_left _ hm)
    have hkΓ : k ∉ ctxAllNames Γ := fun hm => hna (List.mem_append_right _ hm)
    have hkd : k ∉ dVars Γ := fun hm => hkΓ (dVars_sub_ctxAllNames Γ k hm)
    have hbody := hL k hbk hkL
    simp only [megalodonFamHead, List.map_cons, List.map_nil, hoSW_loc_upd_eq] at hbody
    have hΓ' := ctxDGOk_resetG bp (ctxDOk_cons_D hΓ.toCtxDOk hkd)
    have htsr : gTpList bp (dVars (resetFams ["G"] (("D", .app "plain-tp" [freshAtom k]) :: Γ)))
        (gEntries (resetFams ["G"] (("D", .app "plain-tp" [freshAtom k]) :: Γ))) = some .nil := by
      simp [gEntries_resetG, gTpList]
    obtain ⟨b', B', hbt, hBt, hbprot, hbinf⟩ := hbody hΓ' .nil htsr
    simp only [dVars_resetG, gVars, gEntries_resetG, List.map_nil] at hbt hBt hbinf
    have hdv : dVars (("D", .app "plain-tp" [freshAtom k]) :: Γ) = k :: dVars Γ := rfl
    rw [hdv] at hbt hBt hbinf
    have hv1' : updLoc τ 0 (freshAtom k) (.vLocal 1) = some v1 := by
      rw [hoSW_loc_upd_ne (by decide)]; exact hv1
    have hv2' : updLoc τ 0 (freshAtom k) (.vLocal 2) = some v2 := by
      rw [hoSW_loc_upd_ne (by decide)]; exact hv2
    obtain ⟨bbody, rfl, hsubb⟩ := hoSW_apply1_lam_of_toTm hv1' hbt
    obtain ⟨Bbody, rfl, hsubB⟩ := hoSW_apply1_lam_of_toTp hv2' hBt
    rw [hsubb, hoSW_loc_upd_eq] at hbt
    rw [hsubB, hoSW_loc_upd_eq] at hBt
    have hfv0 : tmFv b' = 0 := by
      have := toTm_fv_le bp _ [] (k :: dVars Γ) [] b' hbt
      simp [countKind] at this; omega
    have hkb : k ∉ namesOf bbody := not_mem_of_namesBelow hnb1 hbk
    have hkB : k ∉ namesOf Bbody := not_mem_of_namesBelow hnb2 hbk
    have hob := toTm_open bp bbody .tp [] (dVars Γ) [] k hlc1 hkb hkd (by simp)
    simp only [List.nil_append, beq_self_eq_true, ↓reduceIte,
      show (BKind.tp == .tm) = false from rfl, Bool.false_eq_true] at hob
    have hbo0 : toTm bp [.tp] (dVars Γ) [] bbody = some b' := hob.symm.trans hbt
    have hbo : toTm bp [.tp] (dVars Γ) (gVars Γ) bbody = some b' := by
      simpa using toTm_weaken_append_g bp bbody [.tp] (dVars Γ) [] (gVars Γ) b' hbo0
    have hoB := toTp_open bp Bbody .tp [] (dVars Γ) k hlc2 hkB hkd
    simp only [List.nil_append, beq_self_eq_true, ↓reduceIte] at hoB
    have hBo : toTp bp [.tp] (dVars Γ) Bbody = some B' := hoB.symm.trans hBt
    have hetab := hoSW_eta_lam hv1
    have hetaB := hoSW_eta_lam hv2
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons,
      List.map_nil, hetab, hetaB]
    exact ⟨.typeLam b', .all B', by simp [toTm, hbo], by simp [toTp, hBo],
      by simp [tmProt, hfv0, hbprot],
      .typeLam (tpsShift1_iff.mpr rfl)
        (tmInferEnv_weaken_nil (by simpa [List.length_cons, UNat.ofNat] using hbinf))⟩
  · -- prop/tall (PROTECTED FRAGMENT: `reset (G)` forces `tmFv p' = 0`!)
    cases hconcls
    obtain ⟨L, hL⟩ := inv_fresh_with_reset_atom_ctx hpli hprems
    obtain ⟨v1, hv1, hlc1, _, hnb1, _, _⟩ := hsol 1 (by decide)
    intro hΓ ts _
    let k := freshAbove bound (L ++ ctxAllNames Γ)
    have hbk : bound ≤ k := le_freshAbove _ _
    have hna := not_mem_freshAbove bound (L ++ ctxAllNames Γ)
    have hkL : k ∉ L := fun hm => hna (List.mem_append_left _ hm)
    have hkΓ : k ∉ ctxAllNames Γ := fun hm => hna (List.mem_append_right _ hm)
    have hkd : k ∉ dVars Γ := fun hm => hkΓ (dVars_sub_ctxAllNames Γ k hm)
    have hbody := hL k hbk hkL
    simp only [megalodonFamHead, List.map_cons, List.map_nil, hoSW_loc_upd_eq] at hbody
    have hΓ' := ctxDGOk_resetG bp (ctxDOk_cons_D hΓ.toCtxDOk hkd)
    have htsr : gTpList bp (dVars (resetFams ["G"] (("D", .app "plain-tp" [freshAtom k]) :: Γ)))
        (gEntries (resetFams ["G"] (("D", .app "plain-tp" [freshAtom k]) :: Γ))) = some .nil := by
      simp [gEntries_resetG, gTpList]
    obtain ⟨p', hpt, hpprot, hpinf⟩ := hbody hΓ' .nil htsr
    simp only [dVars_resetG, gVars, gEntries_resetG, List.map_nil] at hpt hpinf
    have hdv : dVars (("D", .app "plain-tp" [freshAtom k]) :: Γ) = k :: dVars Γ := rfl
    rw [hdv] at hpt hpinf
    have hv1' : updLoc τ 0 (freshAtom k) (.vLocal 1) = some v1 := by
      rw [hoSW_loc_upd_ne (by decide)]; exact hv1
    obtain ⟨pbody, rfl, hsubp⟩ := hoSW_apply1_lam_of_toTm hv1' hpt
    rw [hsubp, hoSW_loc_upd_eq] at hpt
    have hfv0 : tmFv p' = 0 := by
      have := toTm_fv_le bp _ [] (k :: dVars Γ) [] p' hpt
      simp [countKind] at this; omega
    have hkp : k ∉ namesOf pbody := not_mem_of_namesBelow hnb1 hbk
    have hop := toTm_open bp pbody .tp [] (dVars Γ) [] k hlc1 hkp hkd (by simp)
    simp only [List.nil_append, beq_self_eq_true, ↓reduceIte,
      show (BKind.tp == .tm) = false from rfl, Bool.false_eq_true] at hop
    have hpo : toTm bp [.tp] (dVars Γ) (gVars Γ) pbody = some p' := by
      simpa using toTm_weaken_append_g bp pbody [.tp] (dVars Γ) [] (gVars Γ) p' (hop.symm.trans hpt)
    have hetap := hoSW_eta_lam hv1
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons,
      List.map_nil, hetap]
    exact ⟨.typeAll p', by simp [toTm, hpo], by simp [tmProt, hfv0, hpprot],
      .typeAll (by simpa [List.length_cons, UNat.ofNat] using hpinf)⟩
  · -- prop/plain
    cases hconcls
    obtain ⟨_, _, hpli1, hm1⟩ := inv_neq_ctx hpli hprems
    obtain ⟨hp, _⟩ := inv_atom_ctx hpli1 hm1
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte] at hp ⊢
    intro hΓ ts hts
    obtain ⟨p', tp', hpt, htpt, hpprot, hpinf⟩ := hp hΓ ts hts
    simp only [toTp, Option.some.injEq] at htpt; subst htpt
    exact ⟨p', hpt, hpprot, tmIsPropEnv_of_tmInferEnv hpinf⟩
  -- Part 4: Beta-eta normal form (10 rules; syntactic normality proved separately in `megalodonKernel_nf_sound`)
  · cases hconcls; simp [hoSW_app_ite, Motive]
  · cases hconcls; simp [hoSW_app_ite, Motive]
  · cases hconcls; simp [hoSW_app_ite, Motive]
  · cases hconcls; simp [hoSW_app_ite, Motive]
  · cases hconcls; simp [hoSW_app_ite, Motive]
  · cases hconcls; simp [hoSW_app_ite, Motive]
  · cases hconcls; simp [hoSW_app_ite, Motive]
  · cases hconcls; simp [hoSW_app_ite, Motive]
  · cases hconcls; simp [hoSW_app_ite, Motive]
  · cases hconcls; simp [hoSW_app_ite, Motive]
  -- Part 5: Proof checking (9 rules)
  · -- pf/hyp
    cases hconcls
    obtain ⟨hh, _⟩ := inv_atom_ctx hpli hprems
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte] at hh ⊢
    intro hΓ ts hs hts hhs
    obtain ⟨k, p, q, hkeq, hidx, hqt, hnth⟩ := hh hΓ ts hs hts hhs
    rw [hkeq]
    exact ⟨.hyp (UNat.ofNat p), q, by simp [toPf, freshAtom, hidx, countKind], hqt, rfl,
      .hyp (tmsNth_iff.mpr (by simpa [UNat.toNat_ofNat] using hnth))⟩
  · -- pf/known
    cases hconcls
    obtain ⟨hk, _⟩ := inv_atom_ctx hpli hprems
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte] at hk ⊢
    intro hΓ ts hs _ _
    obtain ⟨hgk, p', hP, hget⟩ := hk hΓ.toCtxDOk
    have hPw : toTm bp [] (dVars Γ) (gVars Γ) (hoSW τ 0 (.loc 1)) = some p' := by
      have h1 : toTm bp [] (dVars Γ) [] (hoSW τ 0 (.loc 1)) = some p' := by
        simpa using toTm_weaken_append_d bp (hoSW τ 0 (.loc 1)) [] [] (dVars Γ) [] p' hP
      simpa using toTm_weaken_append_g bp (hoSW τ 0 (.loc 1)) [] (dVars Γ) [] (gVars Γ) p' h1
    exact ⟨.known (encName (hoSW τ 0 (.loc 0))), p', by simp [toPf, hgk], hPw, rfl,
      .known (ktGet_iff.mpr (by rw [← ktGetEntryFn_eq_erase]; exact hget.symm))⟩
  · -- pf/imp-e
    cases hconcls
    obtain ⟨hd, _, hpli1, hm1⟩ := inv_atom_ctx hpli hprems
    obtain ⟨hwh, _, hpli2, hm2⟩ := inv_reset_atom_ctx hpli1 hm1
    obtain ⟨he, _⟩ := inv_atom_ctx hpli2 hm2
    obtain ⟨v0, hv0, _, _, _⟩ := hsol 0 (by decide)
    obtain ⟨v1, hv1, _, _, _⟩ := hsol 1 (by decide)
    obtain ⟨v2, hv2, _, _, _⟩ := hsol 2 (by decide)
    obtain ⟨v3, hv3, _, _, _⟩ := hsol 3 (by decide)
    obtain ⟨v4, hv4, _, _, _⟩ := hsol 4 (by decide)
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte, hoSW_loc_of_some hv0, hoSW_loc_of_some hv1, hoSW_loc_of_some hv2,
      hoSW_loc_of_some hv3, hoSW_loc_of_some hv4] at hd hwh he ⊢
    intro hΓ ts hs hts hhs
    obtain ⟨d', t', hdt, htt, hdprot, hdlz⟩ := hd hΓ ts hs hts hhs
    have ⟨htbc, htgp⟩ := pfLazy_genProp_of_ctx henv hkt hacyc hΓ hts hhs hdprot hdlz
    obtain ⟨p', q', hpt, hqt, hwh_imp⟩ :=
      (hwh (ctxDOk_resetDGH hΓ.toCtxDOk) (dVars Γ) (gVars Γ) t' htt htbc).1 v2 v3 rfl
    have ⟨hbc_pq, hgp_pq⟩ := whnfHead_preserves_genProp henv hwh_imp htbc htgp
    simp only [whClassToTm, tmBindClosed, Bool.and_eq_true] at hbc_pq hgp_pq
    have hgp_p := (tmGenProp_inv_imp hgp_pq).1
    obtain ⟨e', pe', het, heprot, helz, hconv⟩ := he hΓ ts hs p' hts hhs hpt hbc_pq.1 hgp_p
    exact ⟨.proofApp d' e', q', by simp [toPf, hdt, het], hqt,
      by simp [pfProt, hdprot, heprot], .proofApp hdlz hwh_imp helz hconv⟩
  · -- pf/all-e
    cases hconcls
    obtain ⟨hd, _, hpli1, hm1⟩ := inv_atom_ctx hpli hprems
    obtain ⟨hwh, _, hpli2, hm2⟩ := inv_reset_atom_ctx hpli1 hm1
    obtain ⟨hu, _⟩ := inv_atom_ctx hpli2 hm2
    obtain ⟨v0, hv0, _, _, _⟩ := hsol 0 (by decide)
    obtain ⟨v1, hv1, _, _, _⟩ := hsol 1 (by decide)
    obtain ⟨v2, hv2, _, _, _⟩ := hsol 2 (by decide)
    obtain ⟨v3, hv3, hlc3, _, _⟩ := hsol 3 (by decide)
    obtain ⟨v4, hv4, hlc4, _, _⟩ := hsol 4 (by decide)
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte, hoSW_loc_of_some hv0, hoSW_loc_of_some hv1, hoSW_loc_of_some hv2,
      hoSW_loc_of_some hv4] at hd hwh hu ⊢
    intro hΓ ts hs hts hhs
    obtain ⟨d', t', hdt, htt, hdprot, hdlz⟩ := hd hΓ ts hs hts hhs
    obtain ⟨u', a', hut, hat, huprot, huinf⟩ := hu hΓ.toCtxDGOk ts hts
    have ⟨htbc, htgp⟩ := pfLazy_genProp_of_ctx henv hkt hacyc hΓ hts hhs hdprot hdlz
    have hall := (hwh (ctxDOk_resetDGH hΓ.toCtxDOk) (dVars Γ) (gVars Γ) t' htt htbc).2.1
    rcases hoSW_lam_slot τ hv3 with ⟨P, rfl, slot⟩ | ⟨w, slot⟩
    · rw [slot] at hall
      obtain ⟨a'', p', hat', hpt, hwh_all⟩ := hall v2 P rfl
      rw [hat] at hat'
      cases hat'
      have ⟨hbc_all, _⟩ := whnfHead_preserves_genProp henv hwh_all htbc htgp
      have hsub := toTm_subst_tm bp P [] (dVars Γ) (gVars Γ) v4 u' p' rfl hbc_all hlc3 hlc4 hut hpt
      simp only [countKind] at hsub
      have hbeta : hoSWAppFrom τ 0 "@apply" [.loc 3, .loc 4] (hoSWList τ 0 [.loc 3, .loc 4]) =
          hoSubst (hoInstMap 0 v4) P := by
        change hoSW τ 0 (.app "@apply" [.loc 3, .loc 4]) = _
        rw [hoSW_beta1 hv3, hoSW_loc_of_some hv4]
        exact hoSubst_congr (fun j => (hoInstMap_zero v4 j).symm) P
      rw [hbeta]
      exact ⟨.termApp d' u', tmInst 0 u' p', by simp [toPf, hdt, hut], hsub,
        by simp [pfProt, hdprot, huprot], .termApp hdlz hwh_all huinf (tmInst_iff.mpr rfl)⟩
    · rw [slot] at hall
      obtain ⟨_, p', _, hpt, _⟩ := hall v2 _ rfl
      rw [toTm_apply_none] at hpt
      cases hpt
  · -- pf/tall-e
    cases hconcls
    obtain ⟨hA, _, hpli1, hm1⟩ := inv_atom_ctx hpli hprems
    obtain ⟨hd, _, hpli2, hm2⟩ := inv_atom_ctx hpli1 hm1
    obtain ⟨hwh, _⟩ := inv_reset_atom_ctx hpli2 hm2
    obtain ⟨v0, hv0, hlc0, _, _⟩ := hsol 0 (by decide)
    obtain ⟨v1, hv1, _, _, _⟩ := hsol 1 (by decide)
    obtain ⟨v2, hv2, _, _, _⟩ := hsol 2 (by decide)
    obtain ⟨v3, hv3, hlc3, _, _⟩ := hsol 3 (by decide)
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte, hoSW_loc_of_some hv0, hoSW_loc_of_some hv1, hoSW_loc_of_some hv2] at hA hd hwh ⊢
    intro hΓ ts hs hts hhs
    obtain ⟨a, ha, hap⟩ := hA hΓ.toCtxDOk
    obtain ⟨d', t', hdt, htt, hdprot, hdlz⟩ := hd hΓ ts hs hts hhs
    have ⟨htbc, _⟩ := pfLazy_genProp_of_ctx henv hkt hacyc hΓ hts hhs hdprot hdlz
    have htall := (hwh (ctxDOk_resetDGH hΓ.toCtxDOk) (dVars Γ) (gVars Γ) t' htt htbc).2.2
    rcases hoSW_lam_slot τ hv3 with ⟨P, rfl, slot⟩ | ⟨w, slot⟩
    · rw [slot] at htall
      obtain ⟨p', hpt, hwh_tall⟩ := htall P rfl
      have hsub := toTm_subst_tp bp P [] (dVars Γ) (gVars Γ) v0 a p' hlc3 hlc0 ha hpt
      simp only [countKind] at hsub
      have hbeta : hoSWAppFrom τ 0 "@apply" [.loc 3, .loc 0] (hoSWList τ 0 [.loc 3, .loc 0]) =
          hoSubst (hoInstMap 0 v0) P := by
        change hoSW τ 0 (.app "@apply" [.loc 3, .loc 0]) = _
        rw [hoSW_beta1 hv3, hoSW_loc_of_some hv0]
        exact hoSubst_congr (fun j => (hoInstMap_zero v0 j).symm) P
      rw [hbeta]
      exact ⟨.typeApp d' a, tmTInst 0 a p', by simp [toPf, hdt, ha], hsub, hdprot,
        .typeApp hap hdlz hwh_tall (tmTInst_iff.mpr rfl)⟩
    · rw [slot] at htall
      obtain ⟨p', hpt, _⟩ := htall _ rfl
      rw [toTm_apply_none] at hpt
      cases hpt
  · -- pf/imp-i
    cases hconcls
    obtain ⟨hP, _, hpli1, hm1⟩ := inv_atom_ctx hpli hprems
    obtain ⟨L, hL⟩ := inv_fresh_with_atom_ctx hpli1 hm1
    obtain ⟨v0, hv0, _, _, _⟩ := hsol 0 (by decide)
    obtain ⟨v2, hv2, hlc2, _, hnb2, _, _⟩ := hsol 2 (by decide)
    obtain ⟨v3, hv3, _, _, _⟩ := hsol 3 (by decide)
    simp only [List.map_cons, List.map_nil, hoSW_loc_of_some hv0, hoSW_app_ite,
      String.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hP
    intro hΓ ts hs hts hhs
    obtain ⟨p', tp', hpt, htpt, hpprot, hpinf⟩ := hP hΓ.toCtxDGOk ts hts
    simp only [toTp, Option.some.injEq] at htpt; subst htpt
    let k := freshAbove bound (L ++ ctxAllNames Γ)
    have hbk : bound ≤ k := le_freshAbove _ _
    have hna := not_mem_freshAbove bound (L ++ ctxAllNames Γ)
    have hkL : k ∉ L := fun hm => hna (List.mem_append_left _ hm)
    have hkΓ : k ∉ ctxAllNames Γ := fun hm => hna (List.mem_append_right _ hm)
    have hkd : k ∉ dVars Γ := fun hm => hkΓ (dVars_sub_ctxAllNames Γ k hm)
    have hkg : k ∉ gVars Γ := fun hm => hkΓ (gVars_sub_ctxAllNames Γ k hm)
    have hkh : k ∉ hVars Γ := fun hm => hkΓ (hVars_sub_ctxAllNames Γ k hm)
    have hbody := hL k hbk hkL
    have hv0' : updLoc τ 1 (freshAtom k) (.vLocal 0) = some v0 := by
      rw [hoSW_loc_upd_ne (by decide)]; exact hv0
    have hv2' : updLoc τ 1 (freshAtom k) (.vLocal 2) = some v2 := by
      rw [hoSW_loc_upd_ne (by decide)]; exact hv2
    have hv3' : updLoc τ 1 (freshAtom k) (.vLocal 3) = some v3 := by
      rw [hoSW_loc_upd_ne (by decide)]; exact hv3
    simp only [megalodonFamHead, List.map_cons, List.map_nil, hoSW_loc_upd_eq,
      hoSW_loc_of_some hv0', hoSW_loc_of_some hv3'] at hbody
    have hpinf_all : ∀ ts0, gTpList bp (dVars Γ) (gEntries Γ) = some ts0 →
        TmInferEnv env (UNat.ofNat (dVars Γ).length) ts0 p' .prop := by
      intro ts0 hts0; rw [hts] at hts0; cases hts0; exact hpinf
    have hhs' : hTmList bp (dVars Γ) (gVars Γ)
        (hEntries (("H", .app "hyp-prop" [freshAtom k, v0]) :: Γ)) = some (.cons p' hs) := by
      change (match toTm bp [] (dVars Γ) (gVars Γ) v0,
          hTmList bp (dVars Γ) (gVars Γ) (hEntries Γ) with
        | some p0, some hs0 => some (TmList.cons p0 hs0) | _, _ => none) = some (TmList.cons p' hs)
      rw [hpt, hhs]
    obtain ⟨d', q', hdt, hqt, hdprot, hdlz⟩ :=
      hbody (ctxDGHOk_cons_H hΓ hkh hpt hpprot hpinf_all) ts (.cons p' hs) hts hhs'
    obtain ⟨dbody, rfl, hsubd⟩ := hoSW_apply1_lam_of_toPf hv2' hdt
    rw [hsubd, hoSW_loc_upd_eq] at hdt
    have hkd_b : k ∉ namesOf dbody := not_mem_of_namesBelow hnb2 hbk
    have hod := toPf_open bp dbody .pf [] (dVars Γ) (gVars Γ) (hVars Γ) k hlc2 hkd_b hkd hkg hkh
    simp only [List.nil_append, beq_self_eq_true, ↓reduceIte,
      show (BKind.pf == .tp) = false from rfl, show (BKind.pf == .tm) = false from rfl,
      Bool.false_eq_true] at hod
    have hdo : toPf bp [.pf] (dVars Γ) (gVars Γ) (hVars Γ) dbody = some d' := hod.symm.trans hdt
    have hetad := hoSW_eta_lam hv2
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons,
      List.map_nil, hoSW_loc_of_some hv0, hoSW_loc_of_some hv3, hetad]
    have hqt' : toTm bp [] (dVars Γ) (gVars Γ) v3 = some q' := hqt
    exact ⟨.proofLam p' d', .imp p' q', by simp [toPf, hpt, hdo],
      by simp [toTm, hpt, hqt'],
      by simp [pfProt, hpprot, hdprot],
      .proofLam hpinf (by simpa [dVars] using hdlz)⟩
  · -- pf/all-i
    cases hconcls
    obtain ⟨hA, _, hpli1, hm1⟩ := inv_atom_ctx hpli hprems
    obtain ⟨L, hL⟩ := inv_fresh_with_atom_ctx hpli1 hm1
    obtain ⟨v0, hv0, _, _, _⟩ := hsol 0 (by decide)
    obtain ⟨v2, hv2, hlc2, _, hnb2, _, _⟩ := hsol 2 (by decide)
    obtain ⟨v3, hv3, hlc3, _, hnb3, _, _⟩ := hsol 3 (by decide)
    simp only [List.map_cons, List.map_nil, hoSW_loc_of_some hv0] at hA
    intro hΓ ts hs hts hhs
    obtain ⟨a, ha, hap⟩ := hA hΓ.toCtxDOk
    let k := freshAbove bound (L ++ ctxAllNames Γ)
    have hbk : bound ≤ k := le_freshAbove _ _
    have hna := not_mem_freshAbove bound (L ++ ctxAllNames Γ)
    have hkL : k ∉ L := fun hm => hna (List.mem_append_left _ hm)
    have hkΓ : k ∉ ctxAllNames Γ := fun hm => hna (List.mem_append_right _ hm)
    have hkd : k ∉ dVars Γ := fun hm => hkΓ (dVars_sub_ctxAllNames Γ k hm)
    have hkg : k ∉ gVars Γ := fun hm => hkΓ (gVars_sub_ctxAllNames Γ k hm)
    have hkh : k ∉ hVars Γ := fun hm => hkΓ (hVars_sub_ctxAllNames Γ k hm)
    have hbody := hL k hbk hkL
    have hv0' : updLoc τ 1 (freshAtom k) (.vLocal 0) = some v0 := by
      rw [hoSW_loc_upd_ne (by decide)]; exact hv0
    have hv2' : updLoc τ 1 (freshAtom k) (.vLocal 2) = some v2 := by
      rw [hoSW_loc_upd_ne (by decide)]; exact hv2
    have hv3' : updLoc τ 1 (freshAtom k) (.vLocal 3) = some v3 := by
      rw [hoSW_loc_upd_ne (by decide)]; exact hv3
    simp only [megalodonFamHead, List.map_cons, List.map_nil, hoSW_loc_upd_eq,
      hoSW_loc_of_some hv0'] at hbody
    have hts' : gTpList bp (dVars Γ) (gEntries (("G", .app "has-type" [freshAtom k, v0]) :: Γ)) =
        some (.cons a ts) := by
      change (match toTp bp [] (dVars Γ) v0, gTpList bp (dVars Γ) (gEntries Γ) with
        | some a0, some ts0 => some (TpList.cons a0 ts0) | _, _ => none) = some (TpList.cons a ts)
      rw [ha, hts]
    have hhs' : hTmList bp (dVars Γ) (k :: gVars Γ) (hEntries Γ) = some (tmsShift1Fn hs) :=
      hTmList_cons_g_shift bp (dVars Γ) (gVars Γ) k (hEntries Γ) hs
        (fun x P hm hkp => hkΓ (hEntries_names_sub_ctxAllNames Γ x P k hm hkp)) hhs
    obtain ⟨d', p', hdt, hpt, hdprot, hdlz⟩ :=
      hbody (ctxDGHOk_cons_G hΓ hkΓ ha hap) (.cons a ts) (tmsShift1Fn hs) hts' hhs'
    obtain ⟨dbody, rfl, hsubd⟩ := hoSW_apply1_lam_of_toPf hv2' hdt
    obtain ⟨Pbody, rfl, hsubP⟩ := hoSW_apply1_lam_of_toTm hv3' hpt
    rw [hsubd, hoSW_loc_upd_eq] at hdt
    rw [hsubP, hoSW_loc_upd_eq] at hpt
    have hkd_b : k ∉ namesOf dbody := not_mem_of_namesBelow hnb2 hbk
    have hkP_b : k ∉ namesOf Pbody := not_mem_of_namesBelow hnb3 hbk
    have hod := toPf_open bp dbody .tm [] (dVars Γ) (gVars Γ) (hVars Γ) k hlc2 hkd_b hkd hkg hkh
    simp only [List.nil_append, beq_self_eq_true, ↓reduceIte,
      show (BKind.tm == .tp) = false from rfl, show (BKind.tm == .pf) = false from rfl,
      Bool.false_eq_true] at hod
    have hop := toTm_open bp Pbody .tm [] (dVars Γ) (gVars Γ) k hlc3 hkP_b hkd hkg
    simp only [List.nil_append, beq_self_eq_true, ↓reduceIte,
      show (BKind.tm == .tp) = false from rfl, Bool.false_eq_true] at hop
    have hdo : toPf bp [.tm] (dVars Γ) (gVars Γ) (hVars Γ) dbody = some d' := hod.symm.trans hdt
    have hpo : toTm bp [.tm] (dVars Γ) (gVars Γ) Pbody = some p' := hop.symm.trans hpt
    have hetad := hoSW_eta_lam hv2
    have hetaP := hoSW_eta_lam hv3
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons,
      List.map_nil, hoSW_loc_of_some hv0, hetad, hetaP]
    exact ⟨.termLam a d', .all a p', by simp [toPf, ha, hdo], by simp [toTm, ha, hpo],
      hdprot, .termLam hap (tmsShift1_iff.mpr rfl) hdlz⟩
  · -- pf/tall-i (PROTECTED FRAGMENT: `empty (G H)` forces `ts = .nil` and `hs = .nil`!)
    cases hconcls
    obtain ⟨hem, _, hpli1, hm1⟩ := inv_empty_ctx hpli hprems
    obtain ⟨L, hL⟩ := inv_fresh_with_atom_ctx hpli1 hm1
    obtain ⟨v1, hv1, hlc1, _, hnb1, _, _⟩ := hsol 1 (by decide)
    obtain ⟨v2, hv2, hlc2, _, hnb2, _, _⟩ := hsol 2 (by decide)
    intro hΓ ts hs hts hhs
    have hge := gEntries_of_emptyGH hem
    have hhe := hEntries_of_emptyGH hem
    have hgv : gVars Γ = [] := by simp [gVars, hge]
    have hhv : hVars Γ = [] := by simp [hVars, hhe]
    simp only [hge, gTpList, Option.some.injEq] at hts; subst hts
    simp only [hhe, hTmList, Option.some.injEq] at hhs; subst hhs
    let k := freshAbove bound (L ++ ctxAllNames Γ)
    have hbk : bound ≤ k := le_freshAbove _ _
    have hna := not_mem_freshAbove bound (L ++ ctxAllNames Γ)
    have hkL : k ∉ L := fun hm => hna (List.mem_append_left _ hm)
    have hkΓ : k ∉ ctxAllNames Γ := fun hm => hna (List.mem_append_right _ hm)
    have hkd : k ∉ dVars Γ := fun hm => hkΓ (dVars_sub_ctxAllNames Γ k hm)
    have hbody := hL k hbk hkL
    simp only [megalodonFamHead, List.map_cons, List.map_nil, hoSW_loc_upd_eq] at hbody
    have hΓ' := ctxDGHOk_cons_D_emptyGH (bp := bp) (env := env) hΓ.toCtxDOk hkd hem
    have hts' : gTpList bp (k :: dVars Γ) (gEntries (("D", .app "plain-tp" [freshAtom k]) :: Γ)) =
        some .nil := by simp [gEntries, hge, gTpList]
    have hhs' : hTmList bp (k :: dVars Γ) (gVars (("D", .app "plain-tp" [freshAtom k]) :: Γ))
        (hEntries (("D", .app "plain-tp" [freshAtom k]) :: Γ)) = some .nil := by
      simp [hEntries, hhe, hTmList]
    obtain ⟨d', p', hdt, hpt, hdprot, hdlz⟩ := hbody hΓ' .nil .nil hts' hhs'
    have hv1' : updLoc τ 0 (freshAtom k) (.vLocal 1) = some v1 := by
      rw [hoSW_loc_upd_ne (by decide)]; exact hv1
    have hv2' : updLoc τ 0 (freshAtom k) (.vLocal 2) = some v2 := by
      rw [hoSW_loc_upd_ne (by decide)]; exact hv2
    obtain ⟨dbody, rfl, hsubd⟩ := hoSW_apply1_lam_of_toPf hv1' hdt
    obtain ⟨Pbody, rfl, hsubP⟩ := hoSW_apply1_lam_of_toTm hv2' hpt
    rw [hsubd, hoSW_loc_upd_eq] at hdt
    rw [hsubP, hoSW_loc_upd_eq] at hpt
    have hkd_b : k ∉ namesOf dbody := not_mem_of_namesBelow hnb1 hbk
    have hkP_b : k ∉ namesOf Pbody := not_mem_of_namesBelow hnb2 hbk
    have hod := toPf_open bp dbody .tp [] (dVars Γ) [] [] k hlc1 hkd_b hkd (by simp) (by simp)
    simp only [List.nil_append, beq_self_eq_true, ↓reduceIte,
      show (BKind.tp == .tm) = false from rfl, show (BKind.tp == .pf) = false from rfl,
      Bool.false_eq_true] at hod
    have hop := toTm_open bp Pbody .tp [] (dVars Γ) [] k hlc2 hkP_b hkd (by simp)
    simp only [List.nil_append, beq_self_eq_true, ↓reduceIte,
      show (BKind.tp == .tm) = false from rfl, Bool.false_eq_true] at hop
    have hdv : dVars (("D", .app "plain-tp" [freshAtom k]) :: Γ) = k :: dVars Γ := rfl
    have hgv' : gVars (("D", .app "plain-tp" [freshAtom k]) :: Γ) = [] := by simp [gVars, gEntries, hge]
    have hhv' : hVars (("D", .app "plain-tp" [freshAtom k]) :: Γ) = [] := by simp [hVars, hEntries, hhe]
    rw [hdv, hgv', hhv'] at hdt
    rw [hdv, hgv'] at hpt
    have hdo : toPf bp [.tp] (dVars Γ) [] [] dbody = some d' := hod.symm.trans hdt
    have hpo : toTm bp [.tp] (dVars Γ) [] Pbody = some p' := hop.symm.trans hpt
    have hetad := hoSW_eta_lam hv1
    have hetaP := hoSW_eta_lam hv2
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons,
      List.map_nil, hetad, hetaP]
    exact ⟨.typeLam d', .typeAll p', by simp [toPf, hgv, hhv, hdo], by simp [toTm, hgv, hpo],
      hdprot, .typeLam (by simpa [hdv, List.length_cons, UNat.ofNat] using hdlz)⟩
  · -- pf/conv (`reset (D G H)` preserves `BetaEtaDeltaConv`!)
    cases hconcls
    obtain ⟨hd, _, hpli1, hm1⟩ := inv_atom_ctx hpli hprems
    obtain ⟨hcv, _⟩ := inv_reset_atom_ctx hpli1 hm1
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte] at hd hcv ⊢
    intro hΓ ts hs q' hts hhs hqt hqbc hqgp
    obtain ⟨d', p', hdt, hpt, hdprot, hdlz⟩ := hd hΓ ts hs hts hhs
    have ⟨hpbc, hpgp⟩ := pfLazy_genProp_of_ctx henv hkt hacyc hΓ hts hhs hdprot hdlz
    have hbed := hcv (ctxDOk_resetDGH hΓ.toCtxDOk) (dVars Γ) (gVars Γ) p' q' hpt hqt hpbc hqbc
    have hclz := (ConvLazyDefAcyclic.convLazy_iff_betaEtaDeltaConv_genProp_defAcyclic
      henv hacyc hpbc hqbc hpgp hqgp).mpr hbed
    exact ⟨d', p', hdt, hdprot, hdlz, hclz⟩
  -- Part 6: 7 `admit` rules (vacuous for `InferInst` since `r.kind = .admit`;
  -- proved constructively as explicit store/theory extension steps below)
  · cases hkind
  · cases hkind
  · cases hkind
  · cases hkind
  · cases hkind
  · cases hkind
  · cases hkind
  -- Part 7a: 11 realization acyclicity (`no-reach`) rules
  · -- nr/var
    cases hconcls
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons,
      List.map_nil]
    intro _ ds gs m' hm' ⟨k, hment, _⟩
    match hx : hoSW τ 0 (.loc 1) with
    | .app "lv" [.name n] =>
        rw [hx] at hm'; simp only [toTm, Option.map_eq_some_iff] at hm'
        obtain ⟨_, _, rfl⟩ := hm'; simp [tmMentions] at hment
    | .app "lv" [] | .app "lv" (_ :: _ :: _) | .app "lv" [.app _ _] | .app "lv" [.code _]
    | .app "lv" [.str _] | .app "lv" [.var _] | .app "lv" [.loc _] | .app "lv" [.fresh _]
    | .app "lv" [.bvar _] | .app "lv" [.lam _]
    | .code _ | .str _ | .name _ | .var _ | .loc _ | .fresh _ | .bvar _ | .lam _ =>
        rw [hx] at hm'; simp [toTm] at hm'
    | .app fn args =>
        rw [hx] at hm'
        by_cases hfn : fn = "lv"
        · subst hfn
          match args with
          | [.name n] =>
              simp only [toTm, Option.map_eq_some_iff] at hm'
              obtain ⟨_, _, rfl⟩ := hm'; simp [tmMentions] at hment
          | [] | _ :: _ :: _ | [.app _ _] | [.code _] | [.str _] | [.var _] | [.loc _]
          | [.fresh _] | [.bvar _] | [.lam _] => simp [toTm] at hm'
        · simp [toTm, hfn] at hm'
  · -- nr/prim
    cases hconcls
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons,
      List.map_nil]
    intro _ ds gs m' hm' ⟨k, hment, _⟩
    simp only [toTm] at hm'; split at hm' <;> cases hm'; simp [tmMentions] at hment
  · -- nr/param
    cases hconcls
    obtain ⟨hent, _, hpli1, hm1⟩ := inv_atom_ctx hpli hprems
    obtain ⟨hned, _⟩ := inv_neq_ctx hpli1 hm1
    have hne := hoDiffers_neq_loc_loc hsol (by decide) (by decide) (by decide) (by decide) hned
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte] at hent hne ⊢
    intro hΓ ds gs m' hm' ⟨k, hment, hpath⟩
    obtain ⟨hg, a', hparam⟩ := hent hΓ
    simp only [toTm, hg, ↓reduceIte, Option.some.injEq] at hm'
    subst hm'
    simp only [tmMentions, beq_iff_eq] at hment; subst hment
    generalize hsrc : encName (hoSW τ 0 (.loc 0)) = src at hpath
    cases hpath with
    | refl => exact hne (encName_inj hsrc.symm)
    | tail _ hstep =>
        obtain ⟨_, _, hdef, _⟩ := hstep
        rw [← hsrc, hparam] at hdef; cases hdef
  · -- nr/def
    cases hconcls
    obtain ⟨hent, _, hpli1, hm1⟩ := inv_atom_ctx hpli hprems
    obtain ⟨hned, _, hpli2, hm2⟩ := inv_neq_ctx hpli1 hm1
    have hne := hoDiffers_neq_loc_loc hsol (by decide) (by decide) (by decide) (by decide) hned
    obtain ⟨hnr, _⟩ := inv_atom_ctx hpli2 hm2
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte] at hent hne hnr ⊢
    intro hΓ ds gs m' hm' ⟨k, hment, hpath⟩
    obtain ⟨hg, a', b', hbt, hdef⟩ := hent hΓ
    simp only [toTm, hg, ↓reduceIte, Option.some.injEq] at hm'
    subst hm'
    simp only [tmMentions, beq_iff_eq] at hment; subst hment
    generalize hsrc : encName (hoSW τ 0 (.loc 0)) = src at hpath
    cases hpath with
    | refl => exact hne (encName_inj hsrc.symm)
    | @tail u _ hpath' hstep =>
        obtain ⟨a0, b0, hdef0, hmu⟩ := hstep
        rw [← hsrc, hdef] at hdef0; cases hdef0
        exact hnr hΓ [] [] b' hbt ⟨u, hmu, hpath'⟩
  · -- nr/app
    cases hconcls
    obtain ⟨hf, _, hpli1, hm1⟩ := inv_atom_ctx hpli hprems
    obtain ⟨hu, _⟩ := inv_atom_ctx hpli1 hm1
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte] at hf hu ⊢
    intro hΓ ds gs m' hm'
    simp only [toTm] at hm'
    cases h1 : toTm bp [] ds gs (hoSW τ 0 (.loc 1)) with
    | none => simp [h1] at hm'
    | some f' =>
        cases h2 : toTm bp [] ds gs (hoSW τ 0 (.loc 2)) with
        | none => simp [h1, h2] at hm'
        | some u' =>
            simp only [h1, h2, Option.some.injEq] at hm'; subst hm'
            exact defReachesTm_mono_appL (hf hΓ ds gs f' h1) (hu hΓ ds gs u' h2)
  · -- nr/imp
    cases hconcls
    obtain ⟨hp, _, hpli1, hm1⟩ := inv_atom_ctx hpli hprems
    obtain ⟨hq, _⟩ := inv_atom_ctx hpli1 hm1
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte] at hp hq ⊢
    intro hΓ ds gs m' hm'
    simp only [toTm] at hm'
    cases h1 : toTm bp [] ds gs (hoSW τ 0 (.loc 1)) with
    | none => simp [h1] at hm'
    | some p' =>
        cases h2 : toTm bp [] ds gs (hoSW τ 0 (.loc 2)) with
        | none => simp [h1, h2] at hm'
        | some q' =>
            simp only [h1, h2, Option.some.injEq] at hm'; subst hm'
            exact defReachesTm_mono_imp (hp hΓ ds gs p' h1) (hq hΓ ds gs q' h2)
  · -- nr/tapp
    cases hconcls
    obtain ⟨hf, _⟩ := inv_atom_ctx hpli hprems
    simp only [List.map_cons, List.map_nil, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true,
      ↓reduceIte] at hf ⊢
    intro hΓ ds gs m' hm' ⟨k, hment, hpath⟩
    simp only [toTm] at hm'
    cases h1 : toTm bp [] ds gs (hoSW τ 0 (.loc 1)) with
    | none => simp [h1] at hm'
    | some f' =>
        cases h2 : toTp bp [] ds (hoSW τ 0 (.loc 2)) with
        | none => simp [h1, h2] at hm'
        | some a' =>
            simp only [h1, h2, Option.some.injEq] at hm'; subst hm'
            exact hf hΓ ds gs f' h1 ⟨k, hment, hpath⟩
  · -- nr/lam
    cases hconcls
    obtain ⟨L, hL⟩ := inv_fresh_atom_ctx hpli hprems
    obtain ⟨v1, hv1, _, _, _⟩ := hsol 1 (by decide)
    obtain ⟨v2, hv2, hlc2, _, hnb2, _, _⟩ := hsol 2 (by decide)
    intro hΓ ds gs m' hm'
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons,
      List.map_nil, hoSW_loc_of_some hv1] at hm' ⊢
    cases v2 with
    | lam body =>
        rw [hoSW_eta_lam hv2] at hm'
        simp only [toTm] at hm'
        cases ha : toTp bp [] ds (hoSW τ 0 (.loc 3)) with
        | none => simp [ha] at hm'
        | some a' =>
            cases hb : toTm bp [.tm] ds gs body with
            | none => simp [ha, hb] at hm'
            | some b' =>
                simp only [ha, hb, Option.some.injEq] at hm'; subst hm'
                let k := freshAbove bound (L ++ ds ++ gs)
                have hbk : bound ≤ k := le_freshAbove _ _
                have hna := not_mem_freshAbove bound (L ++ ds ++ gs)
                have hkL : k ∉ L := fun hm => hna (List.mem_append_left _ (List.mem_append_left _ hm))
                have hkd : k ∉ ds := fun hm => hna (List.mem_append_left _ (List.mem_append_right _ hm))
                have hkg : k ∉ gs := fun hm => hna (List.mem_append_right _ hm)
                have hkb : k ∉ namesOf body := not_mem_of_namesBelow hnb2 hbk
                have ho := toTm_open bp body .tm [] ds gs k hlc2 hkb hkd hkg
                simp only [List.nil_append, beq_self_eq_true, ↓reduceIte,
                  show (BKind.tm == .tp) = false from rfl, Bool.false_eq_true] at ho
                have hv1' : updLoc τ 0 (freshAtom k) (.vLocal 1) = some v1 := by
                  rw [hoSW_loc_upd_ne (by decide)]; exact hv1
                have hv2' : updLoc τ 0 (freshAtom k) (.vLocal 2) = some (.lam body) := by
                  rw [hoSW_loc_upd_ne (by decide)]; exact hv2
                have hnr := hL k hbk hkL
                simp only [List.map_cons, List.map_nil, hoSW_loc_of_some hv1'] at hnr
                have hbeta : hoSW (updLoc τ 0 (freshAtom k)) 0 (.app "@apply" [.loc 2, .loc 0]) =
                    hoSubst (hoInstMap 0 (freshAtom k)) body := by
                  rw [hoSW_beta1 hv2', hoSW_loc_upd_eq]
                  exact hoSubst_congr (fun j => (hoInstMap_zero _ j).symm) body
                rw [hbeta] at hnr
                intro ⟨u, hment, hpath⟩
                exact hnr hΓ ds (k :: gs) b' (ho.trans hb) ⟨u, hment, hpath⟩
    | app _ _ | code _ | str _ | name _ | var _ | loc _ | fresh _ | bvar _ =>
        obtain ⟨_, hne⟩ := hoSW_lam_apply1_nonlam hv2 (fun _ h => by cases h)
        rw [hne] at hm'; simp only [toTm] at hm'
        cases toTp bp [] ds (hoSW τ 0 (.loc 3)) <;> simp [toTm] at hm'
  · -- nr/all
    cases hconcls
    obtain ⟨L, hL⟩ := inv_fresh_atom_ctx hpli hprems
    obtain ⟨v1, hv1, _, _, _⟩ := hsol 1 (by decide)
    obtain ⟨v2, hv2, hlc2, _, hnb2, _, _⟩ := hsol 2 (by decide)
    intro hΓ ds gs m' hm'
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons,
      List.map_nil, hoSW_loc_of_some hv1] at hm' ⊢
    cases v2 with
    | lam body =>
        rw [hoSW_eta_lam hv2] at hm'
        simp only [toTm] at hm'
        cases ha : toTp bp [] ds (hoSW τ 0 (.loc 3)) with
        | none => simp [ha] at hm'
        | some a' =>
            cases hb : toTm bp [.tm] ds gs body with
            | none => simp [ha, hb] at hm'
            | some b' =>
                simp only [ha, hb, Option.some.injEq] at hm'; subst hm'
                let k := freshAbove bound (L ++ ds ++ gs)
                have hbk : bound ≤ k := le_freshAbove _ _
                have hna := not_mem_freshAbove bound (L ++ ds ++ gs)
                have hkL : k ∉ L := fun hm => hna (List.mem_append_left _ (List.mem_append_left _ hm))
                have hkd : k ∉ ds := fun hm => hna (List.mem_append_left _ (List.mem_append_right _ hm))
                have hkg : k ∉ gs := fun hm => hna (List.mem_append_right _ hm)
                have hkb : k ∉ namesOf body := not_mem_of_namesBelow hnb2 hbk
                have ho := toTm_open bp body .tm [] ds gs k hlc2 hkb hkd hkg
                simp only [List.nil_append, beq_self_eq_true, ↓reduceIte,
                  show (BKind.tm == .tp) = false from rfl, Bool.false_eq_true] at ho
                have hv1' : updLoc τ 0 (freshAtom k) (.vLocal 1) = some v1 := by
                  rw [hoSW_loc_upd_ne (by decide)]; exact hv1
                have hv2' : updLoc τ 0 (freshAtom k) (.vLocal 2) = some (.lam body) := by
                  rw [hoSW_loc_upd_ne (by decide)]; exact hv2
                have hnr := hL k hbk hkL
                simp only [List.map_cons, List.map_nil, hoSW_loc_of_some hv1'] at hnr
                have hbeta : hoSW (updLoc τ 0 (freshAtom k)) 0 (.app "@apply" [.loc 2, .loc 0]) =
                    hoSubst (hoInstMap 0 (freshAtom k)) body := by
                  rw [hoSW_beta1 hv2', hoSW_loc_upd_eq]
                  exact hoSubst_congr (fun j => (hoInstMap_zero _ j).symm) body
                rw [hbeta] at hnr
                intro ⟨u, hment, hpath⟩
                exact hnr hΓ ds (k :: gs) b' (ho.trans hb) ⟨u, hment, hpath⟩
    | app _ _ | code _ | str _ | name _ | var _ | loc _ | fresh _ | bvar _ =>
        obtain ⟨_, hne⟩ := hoSW_lam_apply1_nonlam hv2 (fun _ h => by cases h)
        rw [hne] at hm'; simp only [toTm] at hm'
        cases toTp bp [] ds (hoSW τ 0 (.loc 3)) <;> simp [toTm] at hm'
  · -- nr/tlam
    cases hconcls
    obtain ⟨L, hL⟩ := inv_fresh_atom_ctx hpli hprems
    obtain ⟨v1, hv1, _, _, _⟩ := hsol 1 (by decide)
    obtain ⟨v2, hv2, hlc2, _, hnb2, _, _⟩ := hsol 2 (by decide)
    intro hΓ ds gs m' hm'
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons,
      List.map_nil, hoSW_loc_of_some hv1] at hm' ⊢
    cases v2 with
    | lam body =>
        rw [hoSW_eta_lam hv2] at hm'
        simp only [toTm, Option.map_eq_some_iff] at hm'
        obtain ⟨b', hb, rfl⟩ := hm'
        let k := freshAbove bound (L ++ ds ++ gs)
        have hbk : bound ≤ k := le_freshAbove _ _
        have hna := not_mem_freshAbove bound (L ++ ds ++ gs)
        have hkL : k ∉ L := fun hm => hna (List.mem_append_left _ (List.mem_append_left _ hm))
        have hkd : k ∉ ds := fun hm => hna (List.mem_append_left _ (List.mem_append_right _ hm))
        have hkg : k ∉ gs := fun hm => hna (List.mem_append_right _ hm)
        have hkb : k ∉ namesOf body := not_mem_of_namesBelow hnb2 hbk
        have ho := toTm_open bp body .tp [] ds gs k hlc2 hkb hkd hkg
        simp only [List.nil_append, beq_self_eq_true, ↓reduceIte,
          show (BKind.tp == .tm) = false from rfl, Bool.false_eq_true] at ho
        have hv1' : updLoc τ 0 (freshAtom k) (.vLocal 1) = some v1 := by
          rw [hoSW_loc_upd_ne (by decide)]; exact hv1
        have hv2' : updLoc τ 0 (freshAtom k) (.vLocal 2) = some (.lam body) := by
          rw [hoSW_loc_upd_ne (by decide)]; exact hv2
        have hnr := hL k hbk hkL
        simp only [List.map_cons, List.map_nil, hoSW_loc_of_some hv1'] at hnr
        have hbeta : hoSW (updLoc τ 0 (freshAtom k)) 0 (.app "@apply" [.loc 2, .loc 0]) =
            hoSubst (hoInstMap 0 (freshAtom k)) body := by
          rw [hoSW_beta1 hv2', hoSW_loc_upd_eq]
          exact hoSubst_congr (fun j => (hoInstMap_zero _ j).symm) body
        rw [hbeta] at hnr
        intro ⟨u, hment, hpath⟩
        exact hnr hΓ (k :: ds) gs b' (ho.trans hb) ⟨u, hment, hpath⟩
    | app _ _ | code _ | str _ | name _ | var _ | loc _ | fresh _ | bvar _ =>
        obtain ⟨_, hne⟩ := hoSW_lam_apply1_nonlam hv2 (fun _ h => by cases h)
        rw [hne] at hm'; simp [toTm] at hm'
  · -- nr/tall
    cases hconcls
    obtain ⟨L, hL⟩ := inv_fresh_atom_ctx hpli hprems
    obtain ⟨v1, hv1, _, _, _⟩ := hsol 1 (by decide)
    obtain ⟨v2, hv2, hlc2, _, hnb2, _, _⟩ := hsol 2 (by decide)
    intro hΓ ds gs m' hm'
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons,
      List.map_nil, hoSW_loc_of_some hv1] at hm' ⊢
    cases v2 with
    | lam body =>
        rw [hoSW_eta_lam hv2] at hm'
        simp only [toTm, Option.map_eq_some_iff] at hm'
        obtain ⟨b', hb, rfl⟩ := hm'
        let k := freshAbove bound (L ++ ds ++ gs)
        have hbk : bound ≤ k := le_freshAbove _ _
        have hna := not_mem_freshAbove bound (L ++ ds ++ gs)
        have hkL : k ∉ L := fun hm => hna (List.mem_append_left _ (List.mem_append_left _ hm))
        have hkd : k ∉ ds := fun hm => hna (List.mem_append_left _ (List.mem_append_right _ hm))
        have hkg : k ∉ gs := fun hm => hna (List.mem_append_right _ hm)
        have hkb : k ∉ namesOf body := not_mem_of_namesBelow hnb2 hbk
        have ho := toTm_open bp body .tp [] ds gs k hlc2 hkb hkd hkg
        simp only [List.nil_append, beq_self_eq_true, ↓reduceIte,
          show (BKind.tp == .tm) = false from rfl, Bool.false_eq_true] at ho
        have hv1' : updLoc τ 0 (freshAtom k) (.vLocal 1) = some v1 := by
          rw [hoSW_loc_upd_ne (by decide)]; exact hv1
        have hv2' : updLoc τ 0 (freshAtom k) (.vLocal 2) = some (.lam body) := by
          rw [hoSW_loc_upd_ne (by decide)]; exact hv2
        have hnr := hL k hbk hkL
        simp only [List.map_cons, List.map_nil, hoSW_loc_of_some hv1'] at hnr
        have hbeta : hoSW (updLoc τ 0 (freshAtom k)) 0 (.app "@apply" [.loc 2, .loc 0]) =
            hoSubst (hoInstMap 0 (freshAtom k)) body := by
          rw [hoSW_beta1 hv2', hoSW_loc_upd_eq]
          exact hoSubst_congr (fun j => (hoInstMap_zero _ j).symm) body
        rw [hbeta] at hnr
        intro ⟨u, hment, hpath⟩
        exact hnr hΓ (k :: ds) gs b' (ho.trans hb) ⟨u, hment, hpath⟩
    | app _ _ | code _ | str _ | name _ | var _ | loc _ | fresh _ | bvar _ =>
        obtain ⟨_, hne⟩ := hoSW_lam_apply1_nonlam hv2 (fun _ h => by cases h)
        rw [hne] at hm'; simp [toTm] at hm'

/-! ## Assumption and store base cases for `Motive` -/

private theorem motive_of_mem {bp : BasePolicy} {env : TermEnv} {kt : KnownTrieMeta}
    {Γ : List (String × TTerm)} {f : String} {j : TTerm} (hmem : (f, j) ∈ Γ) :
    Motive bp env kt Γ j := by
  have hcontra : ∀ (fn : String) (args : List TTerm), j = .app fn args →
      fn ≠ "plain-tp" → fn ≠ "has-type" → fn ≠ "hyp-prop" → CtxDOk Γ → False :=
    fun fn args hj h1 h2 h3 hΓ => by
      subst hj
      rcases ctxDOk_mem_cases hΓ hmem with ⟨_, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ <;>
        (simp only [TCalcSpec.Term.app.injEq] at he; first | exact h1 he.1 | exact h2 he.1 | exact h3 he.1)
  cases hj : j with
  | app fn args =>
      by_cases hD : fn = "plain-tp"
      · subst hD; subst hj
        cases args with
        | cons A rest =>
            cases rest with
            | nil =>
                intro hΓ
                rcases ctxDOk_mem_cases hΓ hmem with ⟨k, rfl, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩
                · simp only [TCalcSpec.Term.app.injEq, List.cons.injEq, and_true, true_and] at he
                  subst he
                  obtain ⟨p, hidx, hlt⟩ := idxOf?_of_mem (mem_dVars_of_mem hmem)
                  exact ⟨.var (UNat.ofNat p), by simp [toTp, freshAtom, hidx, countKind],
                    tpPlain_iff.mpr (by simp [tpPlain, UNat.toNat_ofNat, hlt, ofBool])⟩
                · simp at he
                · simp at he
            | cons _ _ =>
                intro hΓ
                rcases ctxDOk_mem_cases hΓ hmem with ⟨_, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ <;> simp at he
        | nil =>
            intro hΓ
            rcases ctxDOk_mem_cases hΓ hmem with ⟨_, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ <;> simp at he
      by_cases hG : fn = "has-type"
      · subst hG; subst hj
        match args with
        | [m, A] =>
            intro hΓ ts hts
            rcases ctxDOk_mem_cases hΓ.toCtxDOk hmem with ⟨_, _, he⟩ | ⟨k, A0, rfl, he⟩ | ⟨_, _, _, he⟩
            · simp at he
            · simp only [TCalcSpec.Term.app.injEq, List.cons.injEq, and_true, true_and] at he
              obtain ⟨rfl, rfl⟩ := he
              obtain ⟨p, a, hidx, hat, hnth⟩ :=
                gTpList_lookup hΓ.g_nodup hts (mem_gEntries_of_mem hmem)
              change idxOf? k (gVars Γ) = some p at hidx
              exact ⟨.db (UNat.ofNat p), a, by simp [toTm, freshAtom, hidx, countKind], hat, rfl,
                .db (tpsNth_iff.mpr (by simpa [UNat.toNat_ofNat] using hnth))⟩
            · simp at he
        | [] | [_] | _ :: _ :: _ :: _ =>
            intro hΓ
            rcases ctxDOk_mem_cases hΓ hmem with ⟨_, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ <;> simp at he
      by_cases hH : fn = "hyp-prop"
      · subst hH; subst hj
        match args with
        | [h, P] =>
            intro hΓ ts hs _ hhs
            rcases ctxDOk_mem_cases hΓ.toCtxDOk hmem with ⟨_, _, he⟩ | ⟨_, _, _, he⟩ | ⟨k, P0, rfl, he⟩
            · simp at he
            · simp at he
            · simp only [TCalcSpec.Term.app.injEq, List.cons.injEq, and_true, true_and] at he
              obtain ⟨rfl, rfl⟩ := he
              obtain ⟨p, q, hidx, hqt, hnth⟩ :=
                hTmList_lookup hΓ.h_nodup hhs (mem_hEntries_of_mem hmem)
              exact ⟨k, p, q, rfl, hidx, hqt, hnth⟩
        | [] | [_] | _ :: _ :: _ :: _ =>
            intro hΓ
            rcases ctxDOk_mem_cases hΓ hmem with ⟨_, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ <;> simp at he
      have hbad : CtxDOk Γ → False := hcontra fn args hj hD hG hH
      by_cases h1 : fn = "poly-tp"
      · subst h1; match args with | [_] | [] | _ :: _ :: _ => exact fun hΓ => (hbad hΓ).elim
      by_cases h2 : fn = "prim-type"
      · subst h2; match args with | [_, _] | [] | [_] | _ :: _ :: _ :: _ => exact fun hΓ => (hbad hΓ).elim
      by_cases h3 : fn = "term-type"
      · subst h3; match args with | [_, _] | [] | [_] | _ :: _ :: _ :: _ => exact fun hΓ => (hbad hΓ).elim
      by_cases h4 : fn = "entry"
      · subst h4
        simp only [Motive]
        split <;> exact fun hΓ => (hbad hΓ).elim
      by_cases h5 : fn = "known-prop"
      · subst h5; match args with | [_, _] | [] | [_] | _ :: _ :: _ :: _ => exact fun hΓ => (hbad hΓ).elim
      by_cases h6 : fn = "is-prop"
      · subst h6
        match args with
        | [_] => exact fun hΓ => (hbad hΓ.toCtxDOk).elim
        | [] | _ :: _ :: _ => exact fun hΓ => (hbad hΓ).elim
      by_cases h7 : fn = "is-nf"
      · subst h7
        match args with
        | [_] => trivial
        | [] | _ :: _ :: _ => exact fun hΓ => (hbad hΓ).elim
      by_cases h8 : fn = "whnf"
      · subst h8; match args with | [_, _] | [] | [_] | _ :: _ :: _ :: _ => exact fun hΓ => (hbad hΓ).elim
      by_cases h9 : fn = "conv"
      · subst h9; match args with | [_, _] | [] | [_] | _ :: _ :: _ :: _ => exact fun hΓ => (hbad hΓ).elim
      by_cases h9a : fn = "head-step"
      · subst h9a; match args with | [_, _] | [] | [_] | _ :: _ :: _ :: _ => exact fun hΓ => (hbad hΓ).elim
      by_cases h9b : fn = "step"
      · subst h9b; match args with | [_, _] | [] | [_] | _ :: _ :: _ :: _ => exact fun hΓ => (hbad hΓ).elim
      by_cases h9c : fn = "reduces"
      · subst h9c; match args with | [_, _] | [] | [_] | _ :: _ :: _ :: _ => exact fun hΓ => (hbad hΓ).elim
      by_cases h10 : fn = "proves"
      · subst h10
        match args with
        | [_, _] => exact fun hΓ => (hbad hΓ.toCtxDOk).elim
        | [] | [_] | _ :: _ :: _ :: _ => exact fun hΓ => (hbad hΓ).elim
      by_cases h11 : fn = "checks-pf"
      · subst h11
        match args with
        | [_, _] => exact fun hΓ => (hbad hΓ.toCtxDOk).elim
        | [] | [_] | _ :: _ :: _ :: _ => exact fun hΓ => (hbad hΓ).elim
      by_cases h12 : fn = "no-reach"
      · subst h12; match args with | [_, _] | [] | [_] | _ :: _ :: _ :: _ => exact fun hΓ => (hbad hΓ).elim
      simp only [Motive]
  | code _ | str _ | name _ | var _ | loc _ | fresh _ | bvar _ | lam _ => trivial

private theorem motive_of_store {bp : BasePolicy} {env : TermEnv} {kt : KnownTrieMeta}
    {store : TTerm → Prop} (hstore : StoreOk bp env kt store)
    {Γ : List (String × TTerm)} {a : TTerm} (hs : store a) :
    Motive bp env kt Γ a := by
  have h := hstore a hs
  cases a with
  | app fn args =>
      by_cases h1 : fn = "prim-type"
      · subst h1; match args with | [_, _] => exact fun _ => h | [] | [_] | _ :: _ :: _ :: _ => cases h
      by_cases h2 : fn = "term-type"
      · subst h2; match args with | [_, _] => exact fun _ => h | [] | [_] | _ :: _ :: _ :: _ => cases h
      by_cases h3 : fn = "entry"
      · subst h3
        simp only [Motive] at h ⊢
        split at h
        · exact fun _ => h
        · exact fun _ => h
        · cases h
      by_cases h4 : fn = "known-prop"
      · subst h4; match args with | [_, _] => exact fun _ => h | [] | [_] | _ :: _ :: _ :: _ => cases h
      by_cases h7 : fn = "plain-tp" ∨ fn = "poly-tp" ∨ fn = "hyp-prop" ∨ fn = "has-type" ∨
          fn = "is-prop" ∨ fn = "is-nf" ∨ fn = "head-step" ∨ fn = "whnf" ∨ fn = "step" ∨
          fn = "reduces" ∨ fn = "conv" ∨ fn = "proves" ∨ fn = "checks-pf" ∨ fn = "no-reach"
      · rcases h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl <;> cases h
      · simp only [Motive]; split <;> trivial
  | code _ | str _ | name _ | var _ | loc _ | fresh _ | bvar _ | lam _ => trivial

/-! ## Soundness of `MegalodonTheory` and plain `PaperTheory` -/

/-- **Main inductive soundness theorem:** every judgment derivable under
    `MegalodonTheory bp store` in any context `Γ` satisfies `Motive bp env kt Γ j`. -/
theorem megalodonKernel_theory_sound {bp : BasePolicy} {env : TermEnv} {kt : KnownTrieMeta}
    {store : TTerm → Prop}
    (henv : WellTypedEnv env) (hkt : WellFormedKnowns env kt.erase) (hacyc : DefAcyclic env.tt)
    (hstore : StoreOk bp env kt store)
    {Γ : List (String × TTerm)} {j : TTerm}
    (hd : SDerivable (MegalodonTheory bp store) Γ j) :
    Motive bp env kt Γ j := by
  refine sderivable_sound_ctx (M := Motive bp env kt) ?_ ?_ hd
  · intro Γ0 f j0 hmem
    exact motive_of_mem hmem
  · intro Γ0 inst hr hprems
    cases hr with
    | rule hp hBase =>
        cases hp with
        | storeFact hs => exact motive_of_store hstore hs
        | inferRule hrm hi =>
            exact megalodonKernel_rules_preserve henv hkt hacyc Γ0 _ hrm inst hi hBase hprems

private theorem sprem_of_premHolds {F A : Type} [DecidableEq F] {T : ScopedInst F A → Prop} :
    ∀ {Γ : List (F × A)} {p : ScopedPrem F A},
      PremHoldsCtx (SDerivable T) Γ p → SPremDerivable T Γ p
  | _, .req _, h => .req h
  | _, .withAssump _ _ _, h => .withAssump (sprem_of_premHolds h)
  | _, .reset _ _, h => .reset (sprem_of_premHolds h)
  | _, .empty _, h => .empty h
  | _, .all _, ⟨L, hL⟩ => .all L (fun k hk => sprem_of_premHolds (hL k hk))

private theorem sderivable_mono {F A : Type} [DecidableEq F] {T₁ T₂ : ScopedInst F A → Prop}
    (hsub : ∀ inst, T₁ inst → T₂ inst) {Γ : List (F × A)} {j : A}
    (hd : SDerivable T₁ Γ j) : SDerivable T₂ Γ j :=
  sderivable_sound_ctx (M := SDerivable T₂)
    (fun _ _ _ hmem => .assumption hmem)
    (fun _ inst hr hprems => .rule (hsub inst hr) (fun p hp => sprem_of_premHolds (hprems p hp)))
    hd

/-- Plain `PaperTheory` soundness under `BasePolicy.collapsed` (**zero `BaseSortedInst`**):
    every raw unsorted derivation satisfies `Motive .collapsed env kt Γ j`. -/
theorem megalodonKernel_sound_collapsed {env : TermEnv} {kt : KnownTrieMeta}
    {store : TTerm → Prop}
    (henv : WellTypedEnv env) (hkt : WellFormedKnowns env kt.erase) (hacyc : DefAcyclic env.tt)
    (hstore : StoreOk .collapsed env kt store)
    {Γ : List (String × TTerm)} {j : TTerm}
    (hd : SDerivable (PaperTheory store megalodonFamHead megalodonRules) Γ j) :
    Motive .collapsed env kt Γ j :=
  megalodonKernel_theory_sound henv hkt hacyc hstore
    (sderivable_mono (fun _ hr => .rule hr (fun h => by cases h)) hd)

/-- Plain `PaperTheory` soundness under `BasePolicy.sorted` (requiring closed ground `Idx`
    at `tp/base`, matching `(ctor Base 1 :sort Tp :fields (Idx) :abs)`). -/
theorem megalodonKernel_sound {env : TermEnv} {kt : KnownTrieMeta}
    {store : TTerm → Prop}
    (henv : WellTypedEnv env) (hkt : WellFormedKnowns env kt.erase) (hacyc : DefAcyclic env.tt)
    (hstore : StoreOk .sorted env kt store)
    {Γ : List (String × TTerm)} {j : TTerm}
    (hd : SDerivable
      (fun inst => PaperTheory store megalodonFamHead megalodonRules inst ∧ BaseSortedInst inst)
      Γ j) :
    Motive .sorted env kt Γ j :=
  megalodonKernel_theory_sound henv hkt hacyc hstore
    (sderivable_mono (fun _ ⟨hr, hb⟩ => .rule hr (fun _ => hb)) hd)

/-! ## Explicit protected-fragment theorems (`tmProt` and `SourceScopeInvariant.Protected`) -/

/-- Every typed term derived by `MegalodonKernel.tcalc` satisfies both the kernel's
    `tmProt` predicate and `SourceScopeInvariant.Protected` (because `tm/tapp` and
    `tm/tlam` execute `(reset (G) ...)`). -/
theorem megalodonKernel_hasType_protected {bp : BasePolicy} {env : TermEnv} {kt : KnownTrieMeta}
    {store : TTerm → Prop}
    (henv : WellTypedEnv env) (hkt : WellFormedKnowns env kt.erase) (hacyc : DefAcyclic env.tt)
    (hstore : StoreOk bp env kt store)
    {Γ : List (String × TTerm)} (hΓ : CtxDGOk bp Γ) {ts : TpList}
    (hts : gTpList bp (dVars Γ) (gEntries Γ) = some ts)
    {m A : TTerm}
    (hd : SDerivable (MegalodonTheory bp store) Γ (.app "has-type" [m, A])) :
    ∃ m' a', toTm bp [] (dVars Γ) (gVars Γ) m = some m' ∧
      toTp bp [] (dVars Γ) A = some a' ∧
      tmProt m' = true ∧
      SourceScopeInvariant.Protected (toMathdataTm m') ∧
      TmInferEnv env (UNat.ofNat (dVars Γ).length) ts m' a' := by
  obtain ⟨m', a', hm, ha, hprot, hinf⟩ :=
    megalodonKernel_theory_sound henv hkt hacyc hstore hd hΓ ts hts
  exact ⟨m', a', hm, ha, hprot, (tmProt_iff_sourceProtected m').mp hprot, hinf⟩

/-- Every well-formed proposition derived by `MegalodonKernel.tcalc` satisfies both `tmProt`
    and `SourceScopeInvariant.Protected` (because `prop/tall` executes `(reset (G) ...)`). -/
theorem megalodonKernel_isProp_protected {bp : BasePolicy} {env : TermEnv} {kt : KnownTrieMeta}
    {store : TTerm → Prop}
    (henv : WellTypedEnv env) (hkt : WellFormedKnowns env kt.erase) (hacyc : DefAcyclic env.tt)
    (hstore : StoreOk bp env kt store)
    {Γ : List (String × TTerm)} (hΓ : CtxDGOk bp Γ) {ts : TpList}
    (hts : gTpList bp (dVars Γ) (gEntries Γ) = some ts)
    {p : TTerm}
    (hd : SDerivable (MegalodonTheory bp store) Γ (.app "is-prop" [p])) :
    ∃ p', toTm bp [] (dVars Γ) (gVars Γ) p = some p' ∧
      tmProt p' = true ∧
      SourceScopeInvariant.Protected (toMathdataTm p') ∧
      TmIsPropEnv env (UNat.ofNat (dVars Γ).length) ts p' := by
  obtain ⟨p', hp, hprot, hisp⟩ :=
    megalodonKernel_theory_sound henv hkt hacyc hstore hd hΓ ts hts
  exact ⟨p', hp, hprot, (tmProt_iff_sourceProtected p').mp hprot, hisp⟩

/-- Every proof synthesized by `MegalodonKernel.tcalc` satisfies `pfProt` (because `pf/tall-i`
    requires `(empty (G H))` and `pf/imp-i` requires `(has-type $P Prop)`). -/
theorem megalodonKernel_proves_protected {bp : BasePolicy} {env : TermEnv} {kt : KnownTrieMeta}
    {store : TTerm → Prop}
    (henv : WellTypedEnv env) (hkt : WellFormedKnowns env kt.erase) (hacyc : DefAcyclic env.tt)
    (hstore : StoreOk bp env kt store)
    {Γ : List (String × TTerm)} (hΓ : CtxDGHOk bp env Γ) {ts : TpList} {hs : TmList}
    (hts : gTpList bp (dVars Γ) (gEntries Γ) = some ts)
    (hhs : hTmList bp (dVars Γ) (gVars Γ) (hEntries Γ) = some hs)
    {d P : TTerm}
    (hd : SDerivable (MegalodonTheory bp store) Γ (.app "proves" [d, P])) :
    ∃ d' p', toPf bp [] (dVars Γ) (gVars Γ) (hVars Γ) d = some d' ∧
      toTm bp [] (dVars Γ) (gVars Γ) P = some p' ∧
      pfProt d' = true ∧
      tmBindClosed p' = true ∧
      PfLazy env kt.erase (.ctx (UNat.ofNat (dVars Γ).length) ts hs) d' p' := by
  obtain ⟨d', p', hdt, hpt, hdprot, hdlz⟩ :=
    megalodonKernel_theory_sound henv hkt hacyc hstore hd hΓ ts hs hts hhs
  have ⟨hbc, _⟩ := pfLazy_genProp_of_ctx henv hkt hacyc hΓ hts hhs hdprot hdlz
  exact ⟨d', p', hdt, hpt, hdprot, hbc, hdlz⟩

/-! ## Part 4: Normal-form soundness under universal-wildcard disequation -/

/-- Exact soundness of the 10 Part 4 `nf/*` rules (`TermIsNf`, reading wildcard disequations
    `$_f`, `$_b`, `$_A` universally as specified in `MegalodonKernel.tcalc`): every accepted
    term translates under `BasePolicy.sorted` to a beta-eta normal form (`TmNf m m`). -/
theorem megalodonKernel_nf_sound {ds gs : List Nat} {t : TTerm} {m : Tm}
    (hnf : TermIsNf t) (hm : toTm .sorted [] ds gs t = some m) :
    TmNf m m :=
  termIsNf_to_tmNf hnf hm

/-! ## Part 6: Soundness of all 7 `admit` extension rules -/

/-- Theory state updated by the 7 Part 6 `admit` rules of `MegalodonKernel.tcalc`. -/
structure MegalodonState where
  env : TermEnv
  kt : KnownTrieMeta
  nseq : UNat
  data : TTerm → Prop

/-- The store of state `S`: its database. -/
def MegalodonState.store (S : MegalodonState) : TTerm → Prop :=
  S.data

/-- Initial database containing only valid `prim-type` facts for `ps` and the initial
    `adm-state initState` token. -/
def emptyDataStore (bp : BasePolicy) (ps : Prims) (initState : TTerm) : TTerm → Prop :=
  fun a =>
    a = .app "adm-state" [initState] ∨
    ∃ i A a', a = .app "prim-type" [i, A] ∧
      isGroundIdx i = true ∧ toTp bp [] [] A = some a' ∧
      primsNthFn ps (encIdx i).toNat = .some a'

/-- Initial empty Megalodon theory state with primitives `ps`. -/
def MegalodonState.empty (bp : BasePolicy) (ps : Prims) (initState : TTerm) : MegalodonState where
  env := ⟨ps, .nil⟩
  kt := .nil
  nseq := .z
  data := emptyDataStore bp ps initState

/-- Structural invariant preserved by every `MegalodonAdmitStep`. -/
def StateInv (bp : BasePolicy) (S : MegalodonState) : Prop :=
  WellTypedEnv S.env ∧ WellFormedKnowns S.env S.kt.erase ∧ DefAcyclic S.env.tt ∧
    StoreOk bp S.env S.kt S.data

theorem stateInv_empty (bp : BasePolicy) {ps : Prims} (hps : PrimsClosed ps) (initState : TTerm) :
    StateInv bp (MegalodonState.empty bp ps initState) := by
  refine ⟨?_, ?_, defAcyclic_nil, ?_⟩
  · exact
      { prims_closed := hps
        params_closed := fun _ _ h => by cases h
        defs_ok := fun _ _ _ h => by cases h }
  · intro _ _ h; cases h
  · intro a ha
    rcases ha with rfl | ⟨i, A, a', rfl, hgi, hA, hpr⟩
    · trivial
    · exact ⟨hgi, a', hA, hpr⟩

protected def removeFact (p : TTerm) (data : TTerm → Prop) : TTerm → Prop :=
  fun a => a ≠ p ∧ data a

open Mettapedia.GSLT.Compilation.Hosting.EngineStep.MegalodonKernelSoundness (removeFact)

protected def addFacts (added : List TTerm) (data : TTerm → Prop) : TTerm → Prop :=
  fun a => data a ∨ a ∈ added

open Mettapedia.GSLT.Compilation.Hosting.EngineStep.MegalodonKernelSoundness (addFacts)

/-- Exact single-step transition relation covering all 7 Part 6 `admit` rules of
    `MegalodonKernel.tcalc` (`adm/param`, `adm/def`, `adm/realize`, `adm/axiom`,
    `adm/hole`, `adm/thm`, `adm/conj`), removing consumed `take` facts and inserting
    the exact conclusion atoms declared in `megalodonRules`. -/
inductive MegalodonAdmitStep (bp : BasePolicy) : MegalodonState → MegalodonState → Prop
  | param {S : MegalodonState} {k next c A : TTerm} {a : Tp}
      (htake : S.data (.app "adm-state" [k]))
      (hgc : isGroundIdx c = true)
      (hfresh : ttGetFn S.env.tt (encName c) = .absent)
      (hpoly : SDerivable (MegalodonTheory bp (S.store)) [] (.app "poly-tp" [A]))
      (hA : toTp bp [] [] A = some a) :
      MegalodonAdmitStep bp S
        { env := { S.env with tt := ttPutFn S.env.tt (encName c) (.param a) S.nseq }
          kt := S.kt
          nseq := .s S.nseq
          data := addFacts
            [.app "term-type" [c, A],
             .app "entry" [.app "Named" [c], .app "none" []],
             .app "admitted" [k, c],
             .app "adm-state" [next]]
            (removeFact (.app "adm-state" [k]) S.data) }
  | def_ {S : MegalodonState} {k next c A b : TTerm} {a : Tp} {b' : Tm}
      (htake : S.data (.app "adm-state" [k]))
      (hgc : isGroundIdx c = true)
      (hfresh : ttGetFn S.env.tt (encName c) = .absent)
      (hpoly : SDerivable (MegalodonTheory bp (S.store)) [] (.app "poly-tp" [A]))
      (hnf : SDerivable (MegalodonTheory bp (S.store)) [] (.app "is-nf" [b]))
      (hty : SDerivable (MegalodonTheory bp (S.store)) [] (.app "has-type" [b, A]))
      (hA : toTp bp [] [] A = some a)
      (hb : toTm bp [] [] [] b = some b') :
      MegalodonAdmitStep bp S
        { env := { S.env with tt := ttPutFn S.env.tt (encName c) (.defn a b') S.nseq }
          kt := S.kt
          nseq := .s S.nseq
          data := addFacts
            [.app "term-type" [c, A],
             .app "entry" [.app "Named" [c], .app "body" [k, b]],
             .app "admitted" [k, c],
             .app "adm-state" [next]]
            (removeFact (.app "adm-state" [k]) S.data) }
  | realize {S : MegalodonState} {k next c A b : TTerm} {a : Tp} {b' : Tm}
      (htake1 : S.data (.app "adm-state" [k]))
      (htake2 : S.data (.app "entry" [.app "Named" [c], .app "none" []]))
      (hread : S.data (.app "term-type" [c, A]))
      (hpoly : SDerivable (MegalodonTheory bp (S.store)) [] (.app "poly-tp" [A]))
      (hnf : SDerivable (MegalodonTheory bp (S.store)) [] (.app "is-nf" [b]))
      (hty : SDerivable (MegalodonTheory bp (S.store)) [] (.app "has-type" [b, A]))
      (hnr : SDerivable (MegalodonTheory bp (S.store)) [] (.app "no-reach" [c, b]))
      (hA : toTp bp [] [] A = some a)
      (hb : toTm bp [] [] [] b = some b') :
      MegalodonAdmitStep bp S
        { env := { S.env with tt := ttPutFn S.env.tt (encName c) (.defn a b') S.nseq }
          kt := S.kt
          nseq := .s S.nseq
          data := addFacts
            [.app "entry" [.app "Named" [c], .app "body" [k, b]],
             .app "admitted" [k, c],
             .app "adm-state" [next]]
            (removeFact (.app "entry" [.app "Named" [c], .app "none" []])
              (removeFact (.app "adm-state" [k]) S.data)) }
  | axiom_ {S : MegalodonState} {k next kname P : TTerm} {p' : Tm}
      (htake : S.data (.app "adm-state" [k]))
      (hgk : isGroundIdx kname = true)
      (hfresh : ktGetEntryFn S.kt (encName kname) = .absent)
      (hprop : SDerivable (MegalodonTheory bp (S.store)) [] (.app "is-prop" [P]))
      (hP : toTm bp [] [] [] P = some p') :
      MegalodonAdmitStep bp S
        { env := S.env
          kt := ktPutMetaFn S.kt (encName kname) (.known p') .axiom_ ⟨nsSingleFn (encName kname), .nil⟩
          nseq := .s S.nseq
          data := addFacts
            [.app "known-prop" [kname, P],
             .app "known-auth" [kname, .app "axiom" []],
             .app "known-dep-ax" [kname, kname],
             .app "admitted" [k, kname],
             .app "adm-state" [next]]
            (removeFact (.app "adm-state" [k]) S.data) }
  | hole {S : MegalodonState} {k next kname P : TTerm} {p' : Tm}
      (htake : S.data (.app "adm-state" [k]))
      (hgk : isGroundIdx kname = true)
      (hfresh : ktGetEntryFn S.kt (encName kname) = .absent)
      (hprop : SDerivable (MegalodonTheory bp (S.store)) [] (.app "is-prop" [P]))
      (hP : toTm bp [] [] [] P = some p') :
      MegalodonAdmitStep bp S
        { env := S.env
          kt := ktPutMetaFn S.kt (encName kname) (.known p') .hole ⟨.nil, nsSingleFn (encName kname)⟩
          nseq := .s S.nseq
          data := addFacts
            [.app "known-prop" [kname, P],
             .app "known-auth" [kname, .app "hole" []],
             .app "known-dep-hole" [kname, kname],
             .app "admitted" [k, kname],
             .app "adm-state" [next]]
            (removeFact (.app "adm-state" [k]) S.data) }
  | thm {S : MegalodonState} {k next kname P d : TTerm} {p' : Tm}
      (htake : S.data (.app "adm-state" [k]))
      (hgk : isGroundIdx kname = true)
      (hfresh : ktGetEntryFn S.kt (encName kname) = .absent)
      (hprop : SDerivable (MegalodonTheory bp (S.store)) [] (.app "is-prop" [P]))
      (hchk : SDerivable (MegalodonTheory bp (S.store)) [] (.app "checks-pf" [d, P]))
      (hP : toTm bp [] [] [] P = some p') :
      MegalodonAdmitStep bp S
        { env := S.env
          kt := ktPutMetaFn S.kt (encName kname) (.known p') .thm depsEmpty
          nseq := .s S.nseq
          data := addFacts
            [.app "known-prop" [kname, P],
             .app "known-auth" [kname, .app "thm" []],
             .app "pf-collect" [kname, d],
             .app "admitted" [k, kname],
             .app "adm-state" [next]]
            (removeFact (.app "adm-state" [k]) S.data) }
  | conj {S : MegalodonState} {k next P : TTerm}
      (htake : S.data (.app "adm-state" [k]))
      (hprop : SDerivable (MegalodonTheory bp (S.store)) [] (.app "is-prop" [P])) :
      MegalodonAdmitStep bp S
        { env := S.env
          kt := S.kt
          nseq := .s S.nseq
          data := addFacts
            [.app "admitted" [k, .app "conj" []],
             .app "adm-state" [next]]
            (removeFact (.app "adm-state" [k]) S.data) }

/-- Multi-step reachability under all 7 Part 6 `admit` rules of `MegalodonKernel.tcalc`. -/
inductive MegalodonReachable (bp : BasePolicy) (ps : Prims) (initState : TTerm) :
    MegalodonState → Prop
  | empty : MegalodonReachable bp ps initState (MegalodonState.empty bp ps initState)
  | step {S₁ S₂ : MegalodonState} :
      MegalodonReachable bp ps initState S₁ →
      MegalodonAdmitStep bp S₁ S₂ →
      MegalodonReachable bp ps initState S₂

private theorem dataStoreOk_mono_tt {bp : BasePolicy} {ps : Prims} {tt₁ tt₂ : TermTrie}
    {kt : KnownTrieMeta} {data : TTerm → Prop}
    (hmono : ∀ n e, ttGetFn tt₁ n = e → e ≠ .absent → ttGetFn tt₂ n = e)
    (hdata : StoreOk bp ⟨ps, tt₁⟩ kt data) :
    StoreOk bp ⟨ps, tt₂⟩ kt data := by
  intro a ha
  have h := hdata a ha
  cases a with
  | app fn args =>
      dsimp only at h ⊢
      split at h <;> try exact h
      · -- term-type
        split at h
        · obtain ⟨hg, a', hA, hinf⟩ := h
          refine ⟨hg, a', hA, ?_⟩
          cases hget : ttGetFn tt₁ (encName _) with
          | absent => rw [hget] at hinf; cases hinf
          | param _ => rw [hmono _ _ hget (by simp)]; rwa [hget] at hinf
          | defn _ _ => rw [hmono _ _ hget (by simp)]; rwa [hget] at hinf
        · exact h
      · -- entry
        split at h
        · obtain ⟨hg, a', hp⟩ := h
          exact ⟨hg, a', hmono _ _ hp (by simp)⟩
        · obtain ⟨hg, a', b', hb, hd⟩ := h
          exact ⟨hg, a', b', hb, hmono _ _ hd (by simp)⟩
        · exact h
  | code _ | str _ | name _ | var _ | loc _ | fresh _ | bvar _ | lam _ => trivial

private theorem dataStoreOk_mono_kt {bp : BasePolicy} {env : TermEnv} {kt₁ kt₂ : KnownTrieMeta}
    {data : TTerm → Prop}
    (hmono : ∀ n p, ktGetEntryFn kt₁ n = .known p → ktGetEntryFn kt₂ n = .known p)
    (hdata : StoreOk bp env kt₁ data) :
    StoreOk bp env kt₂ data := by
  intro a ha
  have h := hdata a ha
  cases a with
  | app fn args =>
      dsimp only at h ⊢
      split at h <;> try exact h
      · split at h
        · obtain ⟨hg, p', hP, hk⟩ := h
          exact ⟨hg, p', hP, hmono _ _ hk⟩
        · exact h
  | code _ | str _ | name _ | var _ | loc _ | fresh _ | bvar _ | lam _ => trivial

/-- Every single Part 6 `admit` step (`adm/param`, `adm/def`, `adm/realize`, `adm/axiom`,
    `adm/hole`, `adm/thm`, `adm/conj`) preserves `WellTypedEnv`, `WellFormedKnowns`,
    `DefAcyclic`, and `StoreOk`. -/
theorem admitStep_preserves_inv {bp : BasePolicy} {S₁ S₂ : MegalodonState}
    (hstep : MegalodonAdmitStep bp S₁ S₂) (hinv : StateInv bp S₁) :
    StateInv bp S₂ := by
  obtain ⟨henv, hkt, hacyc, hdata⟩ := hinv
  have hstore := hdata
  cases hstep with
  | @param k next c A a _ hgc hfresh hpoly hA =>
      rcases S₁ with ⟨⟨ps, tt⟩, kt, nseq, data⟩
      obtain ⟨a0, hA0, hap0⟩ := megalodonKernel_theory_sound henv hkt hacyc hstore hpoly ctxDOk_nil
      dsimp only [dVars] at hA0; rw [hA] at hA0; cases hA0
      have hmono : ∀ n e, ttGetFn tt n = e → e ≠ .absent →
          ttGetFn (ttPutFn tt (encName c) (.param a) nseq) n = e := fun n e hg hne => by
        have hcn : encName c ≠ n := fun heq => by subst heq; rw [hfresh] at hg; exact hne hg.symm
        rw [ttGetFn_ttPutFn_ne tt hcn]; exact hg
      have ha_closed := tpPoly_zero_sound hap0
      refine ⟨?_, ?_, defAcyclic_admitParam hacyc hfresh, ?_⟩
      · exact
          { prims_closed := henv.prims_closed
            params_closed := fun n ty hg => by
              by_cases hn : n = encName c
              · subst hn; rw [ttGetFn_ttPutFn_eq] at hg; cases hg; exact ha_closed
              · rw [ttGetFn_ttPutFn_ne tt (Ne.symm hn)] at hg; exact henv.params_closed n ty hg
            defs_ok := fun n ty body hg => by
              by_cases hn : n = encName c
              · subst hn; rw [ttGetFn_ttPutFn_eq] at hg; cases hg
              · rw [ttGetFn_ttPutFn_ne tt (Ne.symm hn)] at hg
                obtain ⟨h1, h2, h3, h4, h5, h6⟩ := henv.defs_ok n ty body hg
                exact ⟨h1, h2, h3, h4, h5, tmInferEnv_mono_tt hmono h6⟩ }
      · intro n p hg; obtain ⟨h1, h2⟩ := hkt n p hg; exact ⟨h1, tmIsPropEnv_mono_tt hmono h2⟩
      · intro x hx
        rcases hx with ⟨_, hd⟩ | hmem
        · exact dataStoreOk_mono_tt hmono hdata x hd
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl
          · exact ⟨hgc, a, hA, by rw [ttGetFn_ttPutFn_eq]; exact .param⟩
          · exact ⟨hgc, a, ttGetFn_ttPutFn_eq _ _ _ _⟩
          · trivial
          · trivial
  | @def_ k next c A b a b' _ hgc hfresh hpoly _ hty hA hb =>
      rcases S₁ with ⟨⟨ps, tt⟩, kt, nseq, data⟩
      obtain ⟨a0, hA0, hap0⟩ := megalodonKernel_theory_sound henv hkt hacyc hstore hpoly ctxDOk_nil
      dsimp only [dVars] at hA0; rw [hA] at hA0; cases hA0
      obtain ⟨b0, a1, hb0, hA1, hbprot, hbinf⟩ :=
        megalodonKernel_theory_sound henv hkt hacyc hstore hty (ctxDGOk_nil bp) .nil rfl
      simp only [dVars, gVars, gEntries, List.map_nil] at hb0 hA1
      rw [hb] at hb0; cases hb0; rw [hA] at hA1; cases hA1
      have hmono : ∀ n e, ttGetFn tt n = e → e ≠ .absent →
          ttGetFn (ttPutFn tt (encName c) (.defn a b') nseq) n = e := fun n e hg hne => by
        have hcn : encName c ≠ n := fun heq => by subst heq; rw [hfresh] at hg; exact hne hg.symm
        rw [ttGetFn_ttPutFn_ne tt hcn]; exact hg
      have ha_closed := tpPoly_zero_sound hap0
      have hfv := tmInferEnv_fv_ftv hbinf
      have hfv0 : tmFv b' = 0 := by have := hfv.1; simp [tpsLenFn] at this; omega
      have hftv0 : tmFtv b' = 0 := by have := hfv.2; simp [dVars, UNat.toNat_z] at this; omega
      have hno : tmMentions (encName c) b' = false := tmInferEnv_no_absent hbinf hfresh
      refine ⟨?_, ?_, defAcyclic_admitDef henv hacyc hfresh hno, ?_⟩
      · exact
          { prims_closed := henv.prims_closed
            params_closed := fun n ty hg => by
              by_cases hn : n = encName c
              · subst hn; rw [ttGetFn_ttPutFn_eq] at hg; cases hg
              · rw [ttGetFn_ttPutFn_ne tt (Ne.symm hn)] at hg; exact henv.params_closed n ty hg
            defs_ok := fun n ty body hg => by
              by_cases hn : n = encName c
              · subst hn; rw [ttGetFn_ttPutFn_eq] at hg; cases hg
                exact ⟨ha_closed.1, ha_closed.2, hfv0, hftv0, hbprot, tmInferEnv_mono_tt hmono hbinf⟩
              · rw [ttGetFn_ttPutFn_ne tt (Ne.symm hn)] at hg
                obtain ⟨h1, h2, h3, h4, h5, h6⟩ := henv.defs_ok n ty body hg
                exact ⟨h1, h2, h3, h4, h5, tmInferEnv_mono_tt hmono h6⟩ }
      · intro n p hg; obtain ⟨h1, h2⟩ := hkt n p hg; exact ⟨h1, tmIsPropEnv_mono_tt hmono h2⟩
      · intro x hx
        rcases hx with ⟨_, hd⟩ | hmem
        · exact dataStoreOk_mono_tt hmono hdata x hd
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl
          · exact ⟨hgc, a, hA, by rw [ttGetFn_ttPutFn_eq]; exact .defn⟩
          · exact ⟨hgc, a, b', hb, ttGetFn_ttPutFn_eq _ _ _ _⟩
          · trivial
          · trivial
  | @realize k next c A b a b' _ htake2 hread hpoly _ hty hnr hA hb =>
      rcases S₁ with ⟨⟨ps, tt⟩, kt, nseq, data⟩
      have hent := hdata _ htake2
      obtain ⟨hgc, a_p, hparam_p⟩ := hent
      have htty := hdata _ hread
      obtain ⟨_, a_r, hA_r, hinf_r⟩ := htty
      rw [hA] at hA_r; cases hA_r
      rw [hparam_p] at hinf_r; cases hinf_r
      obtain ⟨a0, hA0, hap0⟩ := megalodonKernel_theory_sound henv hkt hacyc hstore hpoly ctxDOk_nil
      dsimp only [dVars] at hA0; rw [hA] at hA0; cases hA0
      obtain ⟨b0, a1, hb0, hA1, hbprot, hbinf⟩ :=
        megalodonKernel_theory_sound henv hkt hacyc hstore hty (ctxDGOk_nil bp) .nil rfl
      simp only [dVars, gVars, gEntries, List.map_nil] at hb0 hA1
      rw [hb] at hb0; cases hb0; rw [hA] at hA1; cases hA1
      have hnoReach : ¬ DefReachesTm tt (encName c) b' :=
        megalodonKernel_theory_sound henv hkt hacyc hstore hnr ctxDOk_nil [] [] b' hb
      have ha_closed := tpPoly_zero_sound hap0
      have hfv := tmInferEnv_fv_ftv hbinf
      have hfv0 : tmFv b' = 0 := by have := hfv.1; simp [tpsLenFn] at this; omega
      have hftv0 : tmFtv b' = 0 := by have := hfv.2; simp [dVars, UNat.toNat_z] at this; omega
      refine ⟨?_, ?_, defAcyclic_realize hacyc hnoReach, ?_⟩
      · exact
          { prims_closed := henv.prims_closed
            params_closed := fun n ty hg => by
              by_cases hn : n = encName c
              · subst hn; rw [ttGetFn_ttPutFn_eq] at hg; cases hg
              · rw [ttGetFn_ttPutFn_ne tt (Ne.symm hn)] at hg; exact henv.params_closed n ty hg
            defs_ok := fun n ty body hg => by
              by_cases hn : n = encName c
              · subst hn; rw [ttGetFn_ttPutFn_eq] at hg; cases hg
                exact ⟨ha_closed.1, ha_closed.2, hfv0, hftv0, hbprot, tmInferEnv_realize hparam_p hbinf⟩
              · rw [ttGetFn_ttPutFn_ne tt (Ne.symm hn)] at hg
                obtain ⟨h1, h2, h3, h4, h5, h6⟩ := henv.defs_ok n ty body hg
                exact ⟨h1, h2, h3, h4, h5, tmInferEnv_realize hparam_p h6⟩ }
      · intro n p hg; obtain ⟨h1, h2⟩ := hkt n p hg; exact ⟨h1, tmIsPropEnv_realize hparam_p h2⟩
      · intro x hx
        rcases hx with ⟨hne_ent, _, hd⟩ | hmem
        · have hx0 := hdata x hd
          cases x with
          | app fn args =>
              dsimp only at hx0 ⊢
              split at hx0 <;> try exact hx0
              · -- term-type: realized param keeps the exact same type `a`!
                match args with
                | [c0, A0] =>
                    obtain ⟨hgc0, a0', hA0', hinf0⟩ := hx0
                    refine ⟨hgc0, a0', hA0', ?_⟩
                    by_cases hc0 : encName c0 = encName c
                    · rw [hc0] at hinf0 ⊢
                      rw [hparam_p] at hinf0; cases hinf0
                      rw [ttGetFn_ttPutFn_eq]; exact .defn
                    · rw [ttGetFn_ttPutFn_ne tt (Ne.symm hc0)]; exact hinf0
                | [] | [_] | _ :: _ :: _ :: _ => cases hx0
              · -- entry: `entry (Named c) none` was consumed by `take`!
                by_cases hne1 : ∃ c0, args = [.app "Named" [c0], .app "none" []]
                · obtain ⟨c0, rfl⟩ := hne1
                  obtain ⟨hgc0, a0', hp0⟩ := hx0
                  have hc0 : encName c0 ≠ encName c := fun heq =>
                    hne_ent (by rw [encName_inj heq])
                  exact ⟨hgc0, a0', by rw [ttGetFn_ttPutFn_ne tt (Ne.symm hc0)]; exact hp0⟩
                · by_cases hne2 : ∃ c0 rk0 b0, args = [.app "Named" [c0], .app "body" [rk0, b0]]
                  · obtain ⟨c0, rk0, b0, rfl⟩ := hne2
                    obtain ⟨hgc0, a0', b0', hb0', hd0⟩ := hx0
                    have hc0 : encName c0 ≠ encName c := fun heq => by
                      rw [heq, hparam_p] at hd0; cases hd0
                    exact ⟨hgc0, a0', b0', hb0', by rw [ttGetFn_ttPutFn_ne tt (Ne.symm hc0)]; exact hd0⟩
                  · split at hx0
                    · exact absurd ⟨_, rfl⟩ hne1
                    · exact absurd ⟨_, _, _, rfl⟩ hne2
                    · cases hx0
          | code _ | str _ | name _ | var _ | loc _ | fresh _ | bvar _ | lam _ => trivial
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl
          · exact ⟨hgc, a, b', hb, ttGetFn_ttPutFn_eq _ _ _ _⟩
          · trivial
          · trivial
  | @axiom_ k next kname P p' _ hgk hfresh hprop hP =>
      obtain ⟨p0, hP0, hpprot, hpisp⟩ :=
        megalodonKernel_theory_sound henv hkt hacyc hstore hprop (ctxDGOk_nil bp) .nil rfl
      simp only [dVars, gVars, gEntries, List.map_nil] at hP0; rw [hP] at hP0; cases hP0
      have hmono : ∀ n q, ktGetEntryFn S₁.kt n = .known q →
          ktGetEntryFn (ktPutMetaFn S₁.kt (encName kname) (.known p') .axiom_
            ⟨nsSingleFn (encName kname), .nil⟩) n = .known q := fun n q hq => by
        have hne : encName kname ≠ n := fun heq => by subst heq; rw [hfresh] at hq; cases hq
        rw [ktGetEntryFn_ktPutMetaFn_ne _ hne]; exact hq
      refine ⟨henv, ?_, hacyc, ?_⟩
      · intro n q hq
        rw [← ktGetEntryFn_eq_erase] at hq
        by_cases hn : n = encName kname
        · subst hn; rw [ktGetEntryFn_ktPutMetaFn_eq] at hq; cases hq; exact ⟨hpprot, hpisp⟩
        · rw [ktGetEntryFn_ktPutMetaFn_ne _ (Ne.symm hn), ktGetEntryFn_eq_erase] at hq
          exact hkt n q hq
      · intro x hx
        rcases hx with ⟨_, hd⟩ | hmem
        · exact dataStoreOk_mono_kt hmono hdata x hd
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl
          · exact ⟨hgk, p', hP, ktGetEntryFn_ktPutMetaFn_eq _ _ _ _ _⟩
          · trivial
          · trivial
          · trivial
          · trivial
  | @hole k next kname P p' _ hgk hfresh hprop hP =>
      obtain ⟨p0, hP0, hpprot, hpisp⟩ :=
        megalodonKernel_theory_sound henv hkt hacyc hstore hprop (ctxDGOk_nil bp) .nil rfl
      simp only [dVars, gVars, gEntries, List.map_nil] at hP0; rw [hP] at hP0; cases hP0
      have hmono : ∀ n q, ktGetEntryFn S₁.kt n = .known q →
          ktGetEntryFn (ktPutMetaFn S₁.kt (encName kname) (.known p') .hole
            ⟨.nil, nsSingleFn (encName kname)⟩) n = .known q := fun n q hq => by
        have hne : encName kname ≠ n := fun heq => by subst heq; rw [hfresh] at hq; cases hq
        rw [ktGetEntryFn_ktPutMetaFn_ne _ hne]; exact hq
      refine ⟨henv, ?_, hacyc, ?_⟩
      · intro n q hq
        rw [← ktGetEntryFn_eq_erase] at hq
        by_cases hn : n = encName kname
        · subst hn; rw [ktGetEntryFn_ktPutMetaFn_eq] at hq; cases hq; exact ⟨hpprot, hpisp⟩
        · rw [ktGetEntryFn_ktPutMetaFn_ne _ (Ne.symm hn), ktGetEntryFn_eq_erase] at hq
          exact hkt n q hq
      · intro x hx
        rcases hx with ⟨_, hd⟩ | hmem
        · exact dataStoreOk_mono_kt hmono hdata x hd
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl
          · exact ⟨hgk, p', hP, ktGetEntryFn_ktPutMetaFn_eq _ _ _ _ _⟩
          · trivial
          · trivial
          · trivial
          · trivial
  | @thm k next kname P d p' _ hgk hfresh hprop _ hP =>
      obtain ⟨p0, hP0, hpprot, hpisp⟩ :=
        megalodonKernel_theory_sound henv hkt hacyc hstore hprop (ctxDGOk_nil bp) .nil rfl
      simp only [dVars, gVars, gEntries, List.map_nil] at hP0; rw [hP] at hP0; cases hP0
      have hmono : ∀ n q, ktGetEntryFn S₁.kt n = .known q →
          ktGetEntryFn (ktPutMetaFn S₁.kt (encName kname) (.known p') .thm depsEmpty) n =
            .known q := fun n q hq => by
        have hne : encName kname ≠ n := fun heq => by subst heq; rw [hfresh] at hq; cases hq
        rw [ktGetEntryFn_ktPutMetaFn_ne _ hne]; exact hq
      refine ⟨henv, ?_, hacyc, ?_⟩
      · intro n q hq
        rw [← ktGetEntryFn_eq_erase] at hq
        by_cases hn : n = encName kname
        · subst hn; rw [ktGetEntryFn_ktPutMetaFn_eq] at hq; cases hq; exact ⟨hpprot, hpisp⟩
        · rw [ktGetEntryFn_ktPutMetaFn_ne _ (Ne.symm hn), ktGetEntryFn_eq_erase] at hq
          exact hkt n q hq
      · intro x hx
        rcases hx with ⟨_, hd⟩ | hmem
        · exact dataStoreOk_mono_kt hmono hdata x hd
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl
          · exact ⟨hgk, p', hP, ktGetEntryFn_ktPutMetaFn_eq _ _ _ _ _⟩
          · trivial
          · trivial
          · trivial
          · trivial
  | @conj k next P _ _ =>
      refine ⟨henv, hkt, hacyc, fun x hx => ?_⟩
      rcases hx with ⟨_, hd⟩ | hmem
      · exact hdata x hd
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> trivial

/-- Every state reachable under the 7 `admit` rules satisfies `StateInv`. -/
theorem megalodonReachable_inv {bp : BasePolicy} {ps : Prims} {initState : TTerm}
    {S : MegalodonState} (hps : PrimsClosed ps)
    (hreach : MegalodonReachable bp ps initState S) :
    StateInv bp S := by
  induction hreach with
  | empty => exact stateInv_empty bp hps initState
  | step _ hstep ih => exact admitStep_preserves_inv hstep ih

/-- **Semantic reachability theorem:** in every reachable state `S` and every full-domain
    `HenkinModel.{0, 0, w}` satisfying `ModelSatisfiesDefs S.env henv M`, if all admitted
    axioms and open holes of `S.kt` hold in `M`, then every known entry in `S.kt` holds in `M`. -/
theorem megalodonReachable_knowns_sound {bp : BasePolicy} {ps : Prims} {initState : TTerm}
    {S : MegalodonState} (hps : PrimsClosed ps)
    (hreach : MegalodonReachable bp ps initState S) :
    ∀ (henv : WellTypedEnv S.env)
      (M : Mettapedia.Logic.HOL.HenkinModel.{0, 0, w} UNat RawMegConst),
      (∀ τ x, M.adm τ x) → ModelSatisfiesDefs S.env henv M →
      AxiomsAndOpenHolesHold S.env henv M S.kt →
      ∀ n, KnownEntryHolds S.env henv M S.kt n := by
  induction hreach with
  | empty =>
      intro _ _ _ _ _ _ _ _ _ he; simp [MegalodonState.empty, ktGetEntryFn] at he
  | @step S₁ S₂ hreach₁ hstep ih =>
      obtain ⟨henv₁, hkt₁, hacyc₁, hdata₁⟩ := megalodonReachable_inv hps hreach₁
      have hstore₁ := hdata₁
      intro henv₂ M hfull hM₂ haxh₂
      cases hstep with
      | @param _ _ c A a _ _ hfresh _ _ =>
          let te₂ : TermEnv := { S₁.env with tt := ttPutFn S₁.env.tt (encName c) (.param a) S₁.nseq }
          have hext : EnvExtends S₁.env te₂ :=
            { ps_eq := rfl
              named_preserved := fun n e₁ ty hg hi => by
                have hne : encName c ≠ n := fun heq => by subst heq; rw [hfresh] at hg; cases hg; cases hi
                exact ⟨e₁, by rw [ttGetFn_ttPutFn_ne _ hne]; exact hg, hi⟩ }
          have hdefs : ∀ n ty body, ttGetFn S₁.env.tt n = .defn ty body →
              ttGetFn te₂.tt n = .defn ty body := fun n ty body hg => by
            have hne : encName c ≠ n := fun heq => by subst heq; rw [hfresh] at hg; cases hg
            rw [ttGetFn_ttPutFn_ne _ hne]; exact hg
          have hmono : ∀ n e, ttGetFn S₁.env.tt n = e → e ≠ .absent → ttGetFn te₂.tt n = e :=
            fun n e hg hne => by
              have hcn : encName c ≠ n := fun heq => by subst heq; rw [hfresh] at hg; exact hne hg.symm
              rw [ttGetFn_ttPutFn_ne _ hcn]; exact hg
          have hM₁ := modelSatisfiesDefs_mono hext hdefs henv₁ henv₂ hM₂
          have haxh₁ : AxiomsAndOpenHolesHold S₁.env henv₁ M S₁.kt := fun n p d hpr hpp h =>
            (propHolds_envExtends hext henv₁ henv₂ M hpr hpp (tmIsPropEnv_mono_tt hmono hpp)).mpr
              (haxh₂ n p d hpr (tmIsPropEnv_mono_tt hmono hpp) h)
          intro n p hpr hpp he
          have hpp₁ := (hkt₁ n p (by rw [← ktGetEntryFn_eq_erase]; exact he)).2
          exact (propHolds_envExtends hext henv₁ henv₂ M hpr hpp₁ hpp).mp
            (ih henv₁ M hfull hM₁ haxh₁ n p hpr hpp₁ he)
      | @def_ _ _ c A b a b' _ _ hfresh _ _ _ _ _ =>
          let te₂ : TermEnv := { S₁.env with tt := ttPutFn S₁.env.tt (encName c) (.defn a b') S₁.nseq }
          have hext : EnvExtends S₁.env te₂ :=
            { ps_eq := rfl
              named_preserved := fun n e₁ ty hg hi => by
                have hne : encName c ≠ n := fun heq => by subst heq; rw [hfresh] at hg; cases hg; cases hi
                exact ⟨e₁, by rw [ttGetFn_ttPutFn_ne _ hne]; exact hg, hi⟩ }
          have hdefs : ∀ n ty body, ttGetFn S₁.env.tt n = .defn ty body →
              ttGetFn te₂.tt n = .defn ty body := fun n ty body hg => by
            have hne : encName c ≠ n := fun heq => by subst heq; rw [hfresh] at hg; cases hg
            rw [ttGetFn_ttPutFn_ne _ hne]; exact hg
          have hmono : ∀ n e, ttGetFn S₁.env.tt n = e → e ≠ .absent → ttGetFn te₂.tt n = e :=
            fun n e hg hne => by
              have hcn : encName c ≠ n := fun heq => by subst heq; rw [hfresh] at hg; exact hne hg.symm
              rw [ttGetFn_ttPutFn_ne _ hcn]; exact hg
          have hM₁ := modelSatisfiesDefs_mono hext hdefs henv₁ henv₂ hM₂
          have haxh₁ : AxiomsAndOpenHolesHold S₁.env henv₁ M S₁.kt := fun n p d hpr hpp h =>
            (propHolds_envExtends hext henv₁ henv₂ M hpr hpp (tmIsPropEnv_mono_tt hmono hpp)).mpr
              (haxh₂ n p d hpr (tmIsPropEnv_mono_tt hmono hpp) h)
          intro n p hpr hpp he
          have hpp₁ := (hkt₁ n p (by rw [← ktGetEntryFn_eq_erase]; exact he)).2
          exact (propHolds_envExtends hext henv₁ henv₂ M hpr hpp₁ hpp).mp
            (ih henv₁ M hfull hM₁ haxh₁ n p hpr hpp₁ he)
      | @realize _ _ c A b a b' _ htake2 hread _ _ _ _ hA _ =>
          obtain ⟨_, a_p, hparam_p⟩ := hdata₁ _ htake2
          obtain ⟨_, a_r, hA_r, hinf_r⟩ := hdata₁ _ hread
          rw [hA] at hA_r; cases hA_r; rw [hparam_p] at hinf_r; cases hinf_r
          let te₂ : TermEnv := { S₁.env with tt := ttPutFn S₁.env.tt (encName c) (.defn a b') S₁.nseq }
          have hext : EnvExtends S₁.env te₂ :=
            { ps_eq := rfl
              named_preserved := fun n e₁ ty hg hi => by
                by_cases hn : n = encName c
                · subst hn; rw [hparam_p] at hg; cases hg; cases hi
                  exact ⟨.defn a b', ttGetFn_ttPutFn_eq _ _ _ _, .defn⟩
                · exact ⟨e₁, by rw [ttGetFn_ttPutFn_ne _ (Ne.symm hn)]; exact hg, hi⟩ }
          have hdefs : ∀ n ty body, ttGetFn S₁.env.tt n = .defn ty body →
              ttGetFn te₂.tt n = .defn ty body := fun n ty body hg => by
            have hne : encName c ≠ n := fun heq => by subst heq; rw [hparam_p] at hg; cases hg
            rw [ttGetFn_ttPutFn_ne _ hne]; exact hg
          have hM₁ := modelSatisfiesDefs_mono hext hdefs henv₁ henv₂ hM₂
          have haxh₁ : AxiomsAndOpenHolesHold S₁.env henv₁ M S₁.kt := fun n p d hpr hpp h =>
            (propHolds_envExtends hext henv₁ henv₂ M hpr hpp (tmIsPropEnv_realize hparam_p hpp)).mpr
              (haxh₂ n p d hpr (tmIsPropEnv_realize hparam_p hpp) h)
          intro n p hpr hpp he
          have hpp₁ := (hkt₁ n p (by rw [← ktGetEntryFn_eq_erase]; exact he)).2
          exact (propHolds_envExtends hext henv₁ henv₂ M hpr hpp₁ hpp).mp
            (ih henv₁ M hfull hM₁ haxh₁ n p hpr hpp₁ he)
      | @axiom_ _ _ kname P p' _ _ hfresh _ _ =>
          have haxh₁ : AxiomsAndOpenHolesHold S₁.env henv₁ M S₁.kt := fun n q d hpr hpp h => by
            have hne : encName kname ≠ n := fun heq => by
              subst heq
              rcases h with h | h <;>
                (have := ktGetEntryFn_of_getMeta_entry h; rw [hfresh] at this; cases this)
            refine haxh₂ n q d hpr hpp ?_
            rcases h with h | h
            · exact Or.inl (by rw [ktGetMetaFn_ktPutMetaFn_ne _ hne]; exact h)
            · exact Or.inr (by rw [ktGetMetaFn_ktPutMetaFn_ne _ hne]; exact h)
          intro n q hpr hpp he
          by_cases hn : n = encName kname
          · subst hn
            rw [ktGetEntryFn_ktPutMetaFn_eq] at he; cases he
            exact haxh₂ _ _ _ hpr hpp (Or.inl (ktGetMetaFn_ktPutMetaFn_eq _ _ _ _ _))
          · rw [ktGetEntryFn_ktPutMetaFn_ne _ (Ne.symm hn)] at he
            exact ih henv₁ M hfull hM₂ haxh₁ n q hpr hpp he
      | @hole _ _ kname P p' _ _ hfresh _ _ =>
          have haxh₁ : AxiomsAndOpenHolesHold S₁.env henv₁ M S₁.kt := fun n q d hpr hpp h => by
            have hne : encName kname ≠ n := fun heq => by
              subst heq
              rcases h with h | h <;>
                (have := ktGetEntryFn_of_getMeta_entry h; rw [hfresh] at this; cases this)
            refine haxh₂ n q d hpr hpp ?_
            rcases h with h | h
            · exact Or.inl (by rw [ktGetMetaFn_ktPutMetaFn_ne _ hne]; exact h)
            · exact Or.inr (by rw [ktGetMetaFn_ktPutMetaFn_ne _ hne]; exact h)
          intro n q hpr hpp he
          by_cases hn : n = encName kname
          · subst hn
            rw [ktGetEntryFn_ktPutMetaFn_eq] at he; cases he
            exact haxh₂ _ _ _ hpr hpp (Or.inr (ktGetMetaFn_ktPutMetaFn_eq _ _ _ _ _))
          · rw [ktGetEntryFn_ktPutMetaFn_ne _ (Ne.symm hn)] at he
            exact ih henv₁ M hfull hM₂ haxh₁ n q hpr hpp he
      | @thm _ _ kname P d p' _ _ hfresh hprop hchk hP =>
          have haxh₁ : AxiomsAndOpenHolesHold S₁.env henv₁ M S₁.kt := fun n q dq hpr hpp h => by
            have hne : encName kname ≠ n := fun heq => by
              subst heq
              rcases h with h | h <;>
                (have := ktGetEntryFn_of_getMeta_entry h; rw [hfresh] at this; cases this)
            refine haxh₂ n q dq hpr hpp ?_
            rcases h with h | h
            · exact Or.inl (by rw [ktGetMetaFn_ktPutMetaFn_ne _ hne]; exact h)
            · exact Or.inr (by rw [ktGetMetaFn_ktPutMetaFn_ne _ hne]; exact h)
          have hall₁ := ih henv₁ M hfull hM₂ haxh₁
          intro n q hpr hpp he
          by_cases hn : n = encName kname
          · subst hn
            rw [ktGetEntryFn_ktPutMetaFn_eq] at he; cases he
            obtain ⟨p0, hP0, hpprot, hpisp⟩ :=
              megalodonKernel_theory_sound henv₁ hkt₁ hacyc₁ hstore₁ hprop (ctxDGOk_nil bp) .nil rfl
            simp only [dVars, gVars, gEntries, List.map_nil] at hP0; rw [hP] at hP0; cases hP0
            have hpbc := tmBindClosed_of_prot hpprot
            have hpgp := tmGenProp_of_isPropEnv hpisp
            obtain ⟨d', pinf, _, hdprot, hdlz, hconv⟩ :=
              megalodonKernel_theory_sound henv₁ hkt₁ hacyc₁ hstore₁ hchk
                (ctxDGHOk_nil bp S₁.env) .nil .nil p' rfl rfl hP hpbc hpgp
            have hlazy : ThmCheckLazy S₁.env S₁.kt.erase p' d' :=
              ⟨hpprot, hdprot, hpisp, pinf, hdlz, hconv⟩
            exact thmCheckLazy_sem_sound_used henv₁ hkt₁ hacyc₁ M hfull hM₂
              (fun m pm hmp hmpp _ hget => hall₁ m pm hmp hmpp (by rw [ktGetEntryFn_eq_erase]; exact hget))
              hlazy
          · rw [ktGetEntryFn_ktPutMetaFn_ne _ (Ne.symm hn)] at he
            exact hall₁ n q hpr hpp he
      | @conj _ _ _ _ _ =>
          exact ih henv₁ M hfull hM₂ haxh₂

/-- Direct refinement from `MegalodonKernel.tcalc`'s `adm/def` and `adm/realize` (when
    normal-form checking uses universal-wildcard `TermIsNf` under `BasePolicy.sorted`)
    into `KernelExactAdmission.FullAdmitStep`. -/
theorem admit_realize_to_fullAdmitStep {T : FullIdxThy} {store : TTerm → Prop}
    (henv : WellTypedEnv T.te) (hkt : WellFormedKnowns T.te T.kt.erase)
    (hacyc : DefAcyclic T.te.tt) (hstore : StoreOk .sorted T.te T.kt store)
    {c A b : TTerm} {a : Tp} {b' : Tm}
    (hparam : ttGetFn T.te.tt (encName c) = .param a)
    (hpoly : SDerivable (MegalodonTheory .sorted store) [] (.app "poly-tp" [A]))
    (hnf : TermIsNf b)
    (hty : SDerivable (MegalodonTheory .sorted store) [] (.app "has-type" [b, A]))
    (hnr : SDerivable (MegalodonTheory .sorted store) [] (.app "no-reach" [c, b]))
    (hA : toTp .sorted [] [] A = some a) (hb : toTm .sorted [] [] [] b = some b') :
    FullAdmitStep T
      { T with
        te := { T.te with tt := ttPutFn T.te.tt (encName c) (.defn a b') T.nseq }
        nseq := .s T.nseq } := by
  obtain ⟨a0, hA0, hap0⟩ := megalodonKernel_theory_sound henv hkt hacyc hstore hpoly ctxDOk_nil
  dsimp only [dVars] at hA0; rw [hA] at hA0; cases hA0
  obtain ⟨b0, a1, hb0, hA1, hbprot, hbinf⟩ :=
    megalodonKernel_theory_sound henv hkt hacyc hstore hty (ctxDGOk_nil .sorted) .nil rfl
  simp only [dVars, gVars, gEntries, List.map_nil] at hb0 hA1
  rw [hb] at hb0; cases hb0; rw [hA] at hA1; cases hA1
  have hnoReach : ¬ DefReachesTm T.te.tt (encName c) b' :=
    megalodonKernel_theory_sound henv hkt hacyc hstore hnr ctxDOk_nil [] [] b' hb
  exact .admitDefRealizeAcyclic
    (fun hf => by have := hf.2; rw [hparam] at this; cases this)
    hparam hap0 hbprot (termIsNf_to_tmNf hnf hb) hbinf hnoReach

theorem admit_def_to_fullAdmitStep {T : FullIdxThy} {store : TTerm → Prop}
    (henv : WellTypedEnv T.te) (hkt : WellFormedKnowns T.te T.kt.erase)
    (hacyc : DefAcyclic T.te.tt) (hstore : StoreOk .sorted T.te T.kt store)
    {c A b : TTerm} {a : Tp} {b' : Tm}
    (hfresh : FullFreshTerm T (encName c))
    (hpoly : SDerivable (MegalodonTheory .sorted store) [] (.app "poly-tp" [A]))
    (hnf : TermIsNf b)
    (hty : SDerivable (MegalodonTheory .sorted store) [] (.app "has-type" [b, A]))
    (hA : toTp .sorted [] [] A = some a) (hb : toTm .sorted [] [] [] b = some b') :
    FullAdmitStep T
      { T with
        te := { T.te with tt := ttPutFn T.te.tt (encName c) (.defn a b') T.nseq }
        nseq := .s T.nseq } := by
  obtain ⟨a0, hA0, hap0⟩ := megalodonKernel_theory_sound henv hkt hacyc hstore hpoly ctxDOk_nil
  dsimp only [dVars] at hA0; rw [hA] at hA0; cases hA0
  obtain ⟨b0, a1, hb0, hA1, hbprot, hbinf⟩ :=
    megalodonKernel_theory_sound henv hkt hacyc hstore hty (ctxDGOk_nil .sorted) .nil rfl
  simp only [dVars, gVars, gEntries, List.map_nil] at hb0 hA1
  rw [hb] at hb0; cases hb0; rw [hA] at hA1; cases hA1
  exact .admitDef hfresh hap0 hbprot (termIsNf_to_tmNf hnf hb) hbinf

/-! ## Part 7b: Soundness of the 9 forward support rules -/

/-- Every finite firing sequence of the 9 Part 7b forward support rules (`use/known`, `use/tmap`,
    `use/pfap`, `use/tpap`, `use/plam`, `use/mlam`, `use/tlam`, `dep/ax`, `dep/hole`) preserves
    `SupportSound`: every derived `known-dep-ax` / `known-dep-hole` is justified by a transitive
    chain of `Known` occurrences starting in admitted proofs. -/
theorem megalodonKernel_support_sound {edge : TTerm → TTerm → Prop}
    {isAx isHole : TTerm → Prop} {s₁ s₂ : SupportState}
    (hs : SupportSound edge isAx isHole s₁)
    (hsteps : Relation.ReflTransGen SupportStep s₁ s₂) :
    SupportSound edge isAx isHole s₂ :=
  supportClosure_sound hs hsteps

/-- When no axioms and no holes are seeded, no firing sequence of the 9 Part 7b support rules
    can derive any `known-dep-ax` or `known-dep-hole` fact. -/
theorem megalodonKernel_support_pure {edge : TTerm → TTerm → Prop}
    {s₁ s₂ : SupportState}
    (hs : SupportSound edge (fun _ => False) (fun _ => False) s₁)
    (hsteps : Relation.ReflTransGen SupportStep s₁ s₂) :
    (∀ t ax, ¬ s₂.knownDepAx t ax) ∧ (∀ t h, ¬ s₂.knownDepHole t h) :=
  supportClosure_no_axioms_holes hs hsteps

/-! ## Conversion: derived `conv` and the authored comparison -/

/-- **Derived conversion is `ConvLazy` on propositions**: a `conv` judgment derived from the kernel
    text relates the translations of two well-formed propositions in `ConvLazy`. -/
theorem megalodonKernel_conv_convLazy {bp : BasePolicy} {env : TermEnv} {kt : KnownTrieMeta}
    {store : TTerm → Prop}
    (henv : WellTypedEnv env) (hkt : WellFormedKnowns env kt.erase) (hacyc : DefAcyclic env.tt)
    (hstore : StoreOk bp env kt store)
    {Γ : List (String × TTerm)} (hΓ : CtxDOk Γ) {P Q : TTerm}
    (hd : SDerivable (MegalodonTheory bp store) Γ (.app "conv" [P, Q]))
    {ds gs : List Nat} {ts : TpList} {p' q' : Tm}
    (hp : toTm bp [] ds gs P = some p') (hq : toTm bp [] ds gs Q = some q')
    (bcp : tmBindClosed p' = true) (bcq : tmBindClosed q' = true)
    (gp : TmGenProp env ts p') (gq : TmGenProp env ts q') :
    ConvLazy env.tt p' q' .t :=
  (ConvLazyDefAcyclic.convLazy_iff_betaEtaDeltaConv_genProp_defAcyclic henv hacyc bcp bcq gp gq).mpr
    (megalodonKernel_theory_sound henv hkt hacyc hstore hd hΓ ds gs p' q' hp hq bcp bcq)

section Completeness

open Mettapedia.GSLT.Compilation.Hosting.EngineStep.MegalodonKernelCompleteness
open Mettapedia.Languages.Megalodon.JoinConversion (tmJoin_iff_convLazy)

private theorem mem_megalodonRules {r : PaperRule} (i : Nat) (h : megalodonRules[i]? = some r) :
    r ∈ megalodonRules :=
  List.mem_of_getElem? h

/-- A rule of the text whose conclusion is no `plain-tp` judgment is a rule of `MegalodonTheory`
    under either policy. -/
theorem hasRule_megalodonTheory {bp : BasePolicy} {store : TTerm → Prop} {r : PaperRule}
    (mem : r ∈ megalodonRules) {f : String} {args : List TTerm} (concls : r.concls = [.app f args])
    (notApply : f ≠ "@apply") (notTp : f ≠ "plain-tp") :
    HasRule (MegalodonTheory bp store) store megalodonFamHead r := by
  intro inst hi
  refine .rule (.inferRule mem hi) (fun _ i hconcl => ?_)
  obtain ⟨c, τ, bound, -, hcs, -, -, hc⟩ := hi
  rw [concls] at hcs
  obtain ⟨rfl, -⟩ := List.cons.inj hcs
  rw [hc, hoSW_app_ite] at hconcl
  simp [notApply, notTp] at hconcl

/-- **`MegalodonTheory` has the 24 computation rules of Part 1.** -/
theorem megalodonTheory_derives (bp : BasePolicy) (store : TTerm → Prop) :
    Derives (MegalodonTheory bp store) store megalodonFamHead where
  headBeta := hasRule_megalodonTheory (mem_megalodonRules 0 rfl) rfl (by decide) (by decide)
  headTbeta := hasRule_megalodonTheory (mem_megalodonRules 1 rfl) rfl (by decide) (by decide)
  headUnfold := hasRule_megalodonTheory (mem_megalodonRules 2 rfl) rfl (by decide) (by decide)
  headApp := hasRule_megalodonTheory (mem_megalodonRules 3 rfl) rfl (by decide) (by decide)
  headTapp := hasRule_megalodonTheory (mem_megalodonRules 4 rfl) rfl (by decide) (by decide)
  whnfImp := hasRule_megalodonTheory (mem_megalodonRules 5 rfl) rfl (by decide) (by decide)
  whnfAll := hasRule_megalodonTheory (mem_megalodonRules 6 rfl) rfl (by decide) (by decide)
  whnfTall := hasRule_megalodonTheory (mem_megalodonRules 7 rfl) rfl (by decide) (by decide)
  whnfStep := hasRule_megalodonTheory (mem_megalodonRules 8 rfl) rfl (by decide) (by decide)
  stepHead := hasRule_megalodonTheory (mem_megalodonRules 9 rfl) rfl (by decide) (by decide)
  stepEta := hasRule_megalodonTheory (mem_megalodonRules 10 rfl) rfl (by decide) (by decide)
  stepTeta := hasRule_megalodonTheory (mem_megalodonRules 11 rfl) rfl (by decide) (by decide)
  stepAppFn := hasRule_megalodonTheory (mem_megalodonRules 12 rfl) rfl (by decide) (by decide)
  stepAppArg := hasRule_megalodonTheory (mem_megalodonRules 13 rfl) rfl (by decide) (by decide)
  stepLam := hasRule_megalodonTheory (mem_megalodonRules 14 rfl) rfl (by decide) (by decide)
  stepImpL := hasRule_megalodonTheory (mem_megalodonRules 15 rfl) rfl (by decide) (by decide)
  stepImpR := hasRule_megalodonTheory (mem_megalodonRules 16 rfl) rfl (by decide) (by decide)
  stepAll := hasRule_megalodonTheory (mem_megalodonRules 17 rfl) rfl (by decide) (by decide)
  stepTapp := hasRule_megalodonTheory (mem_megalodonRules 18 rfl) rfl (by decide) (by decide)
  stepTlam := hasRule_megalodonTheory (mem_megalodonRules 19 rfl) rfl (by decide) (by decide)
  stepTall := hasRule_megalodonTheory (mem_megalodonRules 20 rfl) rfl (by decide) (by decide)
  redRefl := hasRule_megalodonTheory (mem_megalodonRules 21 rfl) rfl (by decide) (by decide)
  redStep := hasRule_megalodonTheory (mem_megalodonRules 22 rfl) rfl (by decide) (by decide)
  convJoin := hasRule_megalodonTheory (mem_megalodonRules 23 rfl) rfl (by decide) (by decide)

/-- **The store holds a plain entry for every definition of the trie**, with a body that translates
    to the definition. The admission steps `adm/def` and `adm/realize` add such an entry when the
    admission token and the body are plain. -/
def StoreHasDefs (tt : TermTrie) (store : TTerm → Prop) : Prop :=
  ∀ n a b, ttGetFn tt n = .defn a b → ∃ c k B, MegalodonKernelHelpers.encName c = n ∧
    toTm .sorted [] [] [] B = some b ∧
    locallyClosed 0 k = true ∧ Plain k ∧ Plain B ∧
    store (.app "entry" [.app "Named" [c], .app "body" [k, B]])

theorem megalodonTheory_derivesEntries {bp : BasePolicy} {tt : TermTrie} {store : TTerm → Prop}
    (h : StoreHasDefs tt store) : DerivesEntries (MegalodonTheory bp store) tt := by
  intro n a b get
  obtain ⟨c, k, B, hc, hB, lck, plaink, plainB, hs⟩ := h n a b get
  exact ⟨c, k, B, hc, hB, lck, plaink, plainB, fun _ =>
    SDerivable.rule (r := ⟨[], _⟩) (.rule (.storeFact hs) (fun _ _ hi => by simp at hi))
      (fun _ h => by cases h)⟩

/-- **Derived conversion is exactly `ConvLazy` on propositions.** Under the sorted reading, for two
    plain terms translating to well-formed propositions, and a store holding a plain entry for
    every definition, the kernel text derives `conv` between them exactly when their translations
    are `ConvLazy`. -/
theorem megalodonKernel_conv_iff_convLazy {env : TermEnv} {kt : KnownTrieMeta}
    {store : TTerm → Prop}
    (henv : WellTypedEnv env) (hkt : WellFormedKnowns env kt.erase) (hacyc : DefAcyclic env.tt)
    (hstore : StoreOk .sorted env kt store) (entries : StoreHasDefs env.tt store)
    {Γ : List (String × TTerm)} (hΓ : CtxDOk Γ) {P Q : TTerm} (plainP : Plain P) (plainQ : Plain Q)
    {ds gs : List Nat} {ts : TpList} (hts : PlainCtx ts) {p' q' : Tm}
    (hp : toTm .sorted [] ds gs P = some p') (hq : toTm .sorted [] ds gs Q = some q')
    (bcp : tmBindClosed p' = true) (bcq : tmBindClosed q' = true)
    (gp : TmGenProp env ts p') (gq : TmGenProp env ts q') :
    SDerivable (MegalodonTheory .sorted store) Γ (.app "conv" [P, Q]) ↔
      ConvLazy env.tt p' q' .t :=
  ⟨fun hd => megalodonKernel_conv_convLazy henv hkt hacyc hstore hΓ hd hp hq bcp bcq gp gq,
   fun conv => derive_conv (megalodonTheory_derives .sorted store)
      (megalodonTheory_derivesEntries entries) henv.closedProtDefs
      ((tmJoin_iff_convLazy henv hacyc hts bcp bcq gp gq).mpr conv) hp hq bcp bcq plainP plainQ⟩

end Completeness

/-- **The comparison derived from `MegalodonConversion.module`** (`AuthoredConversion` +
    `EvaluationComparison`), which a runtime may use to decide `conv`:
    1. Three-way equivalence on propositions: `Decides ↔ ConvLazy ↔ BetaEtaDeltaConv`.
    2. Order-independent growing-store equivalence on propositions (`store_accepts_prop_iff`).
    3. Three-way equivalence on plain terms of common type.
    4. Soundness into `EvaluationComparison.Theory.Conv` (`Theory.accepted`).
    5. Bounded tier-0 proof certificate (`≤ 6 * n + 1` nodes) for every `n`-question yes. -/
theorem megalodonKernel_strategy_adequacy {env : TermEnv}
    (typed : WellTypedEnv env) (acyclic : DefAcyclic env.tt)
    (s : AuthoredTerms.Spelling) (w : AuthoredConversion.Places) :
    let S := AuthoredConversion.authored (AuthoredConversion.definitions s env.tt)
    (∀ {ts : TpList} {a b : Tm},
      tmBindClosed a = true → tmBindClosed b = true →
      TmGenProp env ts a → TmGenProp env ts b →
      (S.language.Decides (w.write s a) (w.write s b) true ↔ ConvLazy env.tt a b .t) ∧
      (S.language.Decides (w.write s a) (w.write s b) true ↔
        BetaEtaDeltaConv (defsOfTermTrie env.tt) (erase a) (erase b)) ∧
      (.answer (w.write s a) (w.write s b) true ∈
          Mettapedia.GSLT.Control.Comparison.store S.language (w.write s a) (w.write s b) ↔
        BetaEtaDeltaConv (defsOfTermTrie env.tt) (erase a) (erase b))) ∧
    (∀ {ts : TpList} {ty : Tp} {a b : Tm},
      tmBindClosed a = true → tmBindClosed b = true →
      TmPlainInfer env ts a ty → TmPlainInfer env ts b ty →
      (S.language.Decides (w.write s a) (w.write s b) true ↔ ConvLazy env.tt a b .t)) ∧
    (∀ {a b : Tm}, tmBindClosed a = true → tmBindClosed b = true →
      S.language.Decides (w.write s a) (w.write s b) true →
      S.Conv (w.write s a) (w.write s b)) ∧
    (∀ {a b : Tm} {n : Nat}, tmBindClosed a = true → tmBindClosed b = true →
      S.language.comparison.Gives n (.goto (.terms (w.write s a) (w.write s b))) true →
      ∃ (proof : List (Mettapedia.Logic.TierZero.Node
            (Mettapedia.Logic.TierZero.ComputedConversion.conversion
              (Mettapedia.Languages.Megalodon.ConversionEvidence.megalodonComp
                (defsOfTermTrie env.tt)))))
          (root : Mettapedia.Logic.TierZero.Kid),
        Mettapedia.Logic.TierZero.check [] proof root (erase a, erase b) = true ∧
          proof.length ≤ 6 * n + 1) := by
  intro S
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ts a b hca hcb hpa hpb
    exact ⟨authored_prop_conv_iff_convLazy typed acyclic s w hca hcb hpa hpb,
      AuthoredConversion.accepts_prop_iff
        (AuthoredConversion.authored_reads _) (AuthoredConversion.authored_atoms _)
        typed acyclic w hca hcb hpa hpb,
      AuthoredConversion.store_accepts_prop_iff
        (AuthoredConversion.authored_reads _) (AuthoredConversion.authored_atoms _)
        typed acyclic w hca hcb hpa hpb⟩
  · intro ts ty a b hca hcb hia hib
    exact authored_term_conv_iff_convLazy typed acyclic s w hca hcb hia hib
  · intro a b _ _ hacc
    exact Mettapedia.GSLT.Compilation.EvaluationComparison.Theory.accepted hacc
  · intro a b n hca hcb hg
    exact AuthoredConversion.accepted_proof
      (AuthoredConversion.authored_reads _) typed.closedProtDefs
      (AuthoredConversion.authored_atoms _) w hca hcb hg

/-! ## Headline semantic soundness and consistency (`KernelModel`) -/

/-- **Headline Theorem 1 (Model Soundness of `MegalodonKernel.tcalc`):**
    for every theory state `S` reachable via the 7 `admit` rules (with `PrimsClosed ps`),
    every `I : EnvInterpretation.{w} S.env`, and the constructed standard HOL model
    `M := buildModel henv hacyc I`, if all admitted axioms and open holes of `S.kt` hold
    in `M`, then every proposition `P` accepted by `is-prop` and `checks-pf` (including
    eliminations that read a proposition at its weak head) translates to a closed protected proposition holding in `M`. -/
theorem megalodonKernel_model_sound {bp : BasePolicy} {ps : Prims} {initState : TTerm}
    {S : MegalodonState} (hps : PrimsClosed ps)
    (hreach : MegalodonReachable bp ps initState S)
    (I : EnvInterpretation.{w} S.env)
    {d P : TTerm}
    (hprop : SDerivable (MegalodonTheory bp (S.store)) [] (.app "is-prop" [P]))
    (hchk : SDerivable (MegalodonTheory bp (S.store)) [] (.app "checks-pf" [d, P])) :
    let hinv := megalodonReachable_inv hps hreach
    let M := buildModel hinv.1 hinv.2.2.1 I
    AxiomsAndOpenHolesHold S.env hinv.1 M S.kt →
      ∃ p' hprot hpp,
        toTm bp [] [] [] P = some p' ∧
        PropHolds S.env hinv.1 M p' hprot hpp := by
  intro hinv M haxh
  have hstore := hinv.2.2.2
  have hfull := buildModel_fullDomains hinv.1 hinv.2.2.1 I
  have hdefs := buildModel_satisfiesDefs hinv.1 hinv.2.2.1 I
  have hall := megalodonReachable_knowns_sound hps hreach hinv.1 M hfull hdefs haxh
  obtain ⟨p', hP, hprot, hpp⟩ :=
    megalodonKernel_theory_sound hinv.1 hinv.2.1 hinv.2.2.1 hstore hprop (ctxDGOk_nil bp) .nil rfl
  obtain ⟨d', pinf, _, hdprot, hdlz, hconv⟩ :=
    megalodonKernel_theory_sound hinv.1 hinv.2.1 hinv.2.2.1 hstore hchk
      (ctxDGHOk_nil bp S.env) .nil .nil p' rfl rfl hP
      (tmBindClosed_of_prot hprot) (tmGenProp_of_isPropEnv hpp)
  have hlazy : ThmCheckLazy S.env S.kt.erase p' d' := ⟨hprot, hdprot, hpp, pinf, hdlz, hconv⟩
  refine ⟨p', hprot, hpp, hP, ?_⟩
  exact thmCheckLazy_sem_sound_used hinv.1 hinv.2.1 hinv.2.2.1 M hfull hdefs
    (fun n pn hpr hp _ hg => hall n pn hpr hp (by rw [ktGetEntryFn_eq_erase]; exact hg))
    hlazy

/-- **Headline Theorem 2 (Soundness of Every Admitted Known):**
    every known entry in a reachable `MegalodonState` holds in `buildModel henv hacyc I`
    whenever all admitted axioms and open holes hold in `M`. -/
theorem megalodonKernel_known_sound {bp : BasePolicy} {ps : Prims} {initState : TTerm}
    {S : MegalodonState} (hps : PrimsClosed ps)
    (hreach : MegalodonReachable bp ps initState S)
    (I : EnvInterpretation.{w} S.env) :
    let hinv := megalodonReachable_inv hps hreach
    let M := buildModel hinv.1 hinv.2.2.1 I
    AxiomsAndOpenHolesHold S.env hinv.1 M S.kt →
      ∀ n, KnownEntryHolds S.env hinv.1 M S.kt n := by
  intro hinv M haxh
  exact megalodonReachable_knowns_sound hps hreach hinv.1 M
    (buildModel_fullDomains hinv.1 hinv.2.2.1 I)
    (buildModel_satisfiesDefs hinv.1 hinv.2.2.1 I) haxh

/-- Canonical syntactic encoding of falsity `∀ p : Prop, p` in `MegalodonKernel.tcalc`. -/
def falseTerm : TTerm := .app "All" [.app "Prop" [], .lam (.bvar 0)]

theorem toTm_falseTerm (bp : BasePolicy) :
    toTm bp [] [] [] falseTerm = some falseStmt := by
  simp [falseTerm, falseStmt, toTm, toTp, lookupBVar, UNat.ofNat]

private theorem falseStmt_isProp (env : TermEnv) :
    TmIsPropEnv env .z .nil falseStmt :=
  .all (.all (tpPlain_iff.mpr rfl) (.db (tpsNth_iff.mpr rfl)))

/-- **Headline Theorem 3 (Consistency — counterpart of `kernel_not_provable_falsity`):**
    in every theory state `S` reachable under the 7 `admit` rules of `MegalodonKernel.tcalc`
    (with `PrimsClosed ps`) that contains no admitted axioms and no open holes, NO proof `d`
    passes `checks-pf d falseTerm` (including the eliminations that read a proposition at its weak head). -/
theorem megalodonKernel_not_provable_falsity {bp : BasePolicy} {ps : Prims} {initState : TTerm}
    {S : MegalodonState} (hps : PrimsClosed ps)
    (hreach : MegalodonReachable bp ps initState S)
    (hnone : NoAxiomsOrOpenHoles S.kt) :
    ¬ ∃ d : TTerm,
      SDerivable (MegalodonTheory bp (S.store)) [] (.app "checks-pf" [d, falseTerm]) := by
  rintro ⟨d, hchk⟩
  have hinv := megalodonReachable_inv hps hreach
  have hstore := hinv.2.2.2
  have hfull := buildModel_fullDomains hinv.1 hinv.2.2.1 (canonicalInterp S.env)
  have hdefs := buildModel_satisfiesDefs hinv.1 hinv.2.2.1 (canonicalInterp S.env)
  let M := buildModel hinv.1 hinv.2.2.1 (canonicalInterp S.env)
  have hall := megalodonReachable_knowns_sound hps hreach hinv.1 M hfull hdefs
    (axiomsAndOpenHolesHold_of_none hinv.1 M hnone)
  have hfp := falseStmt_isProp S.env
  obtain ⟨d', pinf, _, hdprot, hdlz, hconv⟩ :=
    megalodonKernel_theory_sound hinv.1 hinv.2.1 hinv.2.2.1 hstore hchk
      (ctxDGHOk_nil bp S.env) .nil .nil falseStmt rfl rfl (toTm_falseTerm bp)
      rfl (tmGenProp_of_isPropEnv hfp)
  have hlazy : ThmCheckLazy S.env S.kt.erase falseStmt d' := ⟨rfl, hdprot, hfp, pinf, hdlz, hconv⟩
  have hholds := thmCheckLazy_sem_sound_used hinv.1 hinv.2.1 hinv.2.2.1 M hfull hdefs
    (fun n pn hpr hp _ hg => hall n pn hpr hp (by rw [ktGetEntryFn_eq_erase]; exact hg))
    hlazy
  exact not_closedPropHolds_falseProp S.env hinv.1 M rfl (tmGenProp_of_isPropEnv hfp) hholds

/-- Consistency corollary for synthesis (`proves d falseTerm`). -/
theorem megalodonKernel_proves_not_falsity {bp : BasePolicy} {ps : Prims} {initState : TTerm}
    {S : MegalodonState} (hps : PrimsClosed ps)
    (hreach : MegalodonReachable bp ps initState S)
    (hnone : NoAxiomsOrOpenHoles S.kt) :
    ¬ ∃ d : TTerm,
      SDerivable (MegalodonTheory bp (S.store)) [] (.app "proves" [d, falseTerm]) := by
  rintro ⟨d, hpr⟩
  have hinv := megalodonReachable_inv hps hreach
  have hstore := hinv.2.2.2
  have hfull := buildModel_fullDomains hinv.1 hinv.2.2.1 (canonicalInterp S.env)
  have hdefs := buildModel_satisfiesDefs hinv.1 hinv.2.2.1 (canonicalInterp S.env)
  let M := buildModel hinv.1 hinv.2.2.1 (canonicalInterp S.env)
  have hall := megalodonReachable_knowns_sound hps hreach hinv.1 M hfull hdefs
    (axiomsAndOpenHolesHold_of_none hinv.1 M hnone)
  obtain ⟨d', p', _, hp, hdprot, hdlz⟩ :=
    megalodonKernel_theory_sound hinv.1 hinv.2.1 hinv.2.2.1 hstore hpr
      (ctxDGHOk_nil bp S.env) .nil .nil rfl rfl
  simp only [dVars, gVars, gEntries, List.map_nil] at hp
  rw [toTm_falseTerm] at hp; cases hp
  have hfp := falseStmt_isProp S.env
  have hlazy : ThmCheckLazy S.env S.kt.erase falseStmt d' :=
    ⟨rfl, hdprot, hfp, falseStmt, hdlz, .mk (tmEq_iff.mpr rfl) .eq⟩
  have hholds := thmCheckLazy_sem_sound_used hinv.1 hinv.2.1 hinv.2.2.1 M hfull hdefs
    (fun n pn hpr0 hp0 _ hg => hall n pn hpr0 hp0 (by rw [ktGetEntryFn_eq_erase]; exact hg))
    hlazy
  exact not_closedPropHolds_falseProp S.env hinv.1 M rfl (tmGenProp_of_isPropEnv hfp) hholds

/-- **Headline Theorem 4 (Unconditional Unsorted Consistency — ZERO `BaseSortedInst`):**
    even raw unsorted `RuleFileReader.PaperTheory` (with no index-sort restriction on `tp/base`,
    interpreted via `BasePolicy.collapsed`) cannot derive `checks-pf d falseTerm` or
    `proves d falseTerm` in any axiom-free, hole-free reachable state `S`. -/
theorem megalodonKernel_not_provable_falsity_unsorted {ps : Prims} {initState : TTerm}
    {S : MegalodonState} (hps : PrimsClosed ps)
    (hreach : MegalodonReachable .collapsed ps initState S)
    (hnone : NoAxiomsOrOpenHoles S.kt) :
    (¬ ∃ d : TTerm,
        SDerivable (PaperTheory S.store megalodonFamHead megalodonRules)
          [] (.app "checks-pf" [d, falseTerm])) ∧
    (¬ ∃ d : TTerm,
        SDerivable (PaperTheory S.store megalodonFamHead megalodonRules)
          [] (.app "proves" [d, falseTerm])) :=
  ⟨fun ⟨d, hd⟩ => megalodonKernel_not_provable_falsity hps hreach hnone
      ⟨d, sderivable_mono (fun _ hr => .rule hr (fun h => by cases h)) hd⟩,
   fun ⟨d, hd⟩ => megalodonKernel_proves_not_falsity hps hreach hnone
      ⟨d, sderivable_mono (fun _ hr => .rule hr (fun h => by cases h)) hd⟩⟩

/-- **Headline Theorem 5 (Direct Bridge to `KernelSemanticSoundness.kernel_not_provable_falsity`):**
    for any `FullReachableThy ps rs T` (including hole fills) with `NoAxiomsOrOpenHoles T.kt`
    and any `StoreOk bp T.te T.kt store`, neither `checks-pf d falseTerm` nor `proves d falseTerm`
    is derivable under `MegalodonTheory bp store`. -/
theorem megalodonKernel_fullReachable_not_provable_falsity {bp : BasePolicy}
    {ps : Prims} {rs : Names} {T : FullIdxThy} {store : TTerm → Prop}
    (hps : PrimsClosed ps) (hreach : FullReachableThy ps rs T)
    (hnone : NoAxiomsOrOpenHoles T.kt) (hstore : StoreOk bp T.te T.kt store) :
    (¬ ∃ d : TTerm, SDerivable (MegalodonTheory bp store) [] (.app "checks-pf" [d, falseTerm])) ∧
    (¬ ∃ d : TTerm, SDerivable (MegalodonTheory bp store) [] (.app "proves" [d, falseTerm])) := by
  have hinv := fullReachableThy_invariants hps hreach
  have hno := kernel_not_provable_falsity hps hreach hnone
  constructor
  · rintro ⟨d, hchk⟩
    have hfp := falseStmt_isProp T.te
    obtain ⟨d', pinf, _, hdprot, hdlz, hconv⟩ :=
      megalodonKernel_theory_sound hinv.1 hinv.2.1 hinv.2.2.1 hstore hchk
        (ctxDGHOk_nil bp T.te) .nil .nil falseStmt rfl rfl (toTm_falseTerm bp)
        rfl (tmGenProp_of_isPropEnv hfp)
    exact hno ⟨d', rfl, hdprot, hfp, pinf, hdlz, hconv⟩
  · rintro ⟨d, hpr⟩
    obtain ⟨d', p', _, hp, hdprot, hdlz⟩ :=
      megalodonKernel_theory_sound hinv.1 hinv.2.1 hinv.2.2.1 hstore hpr
        (ctxDGHOk_nil bp T.te) .nil .nil rfl rfl
    simp only [dVars, gVars, gEntries, List.map_nil] at hp
    rw [toTm_falseTerm] at hp; cases hp
    exact hno ⟨d', rfl, hdprot, falseStmt_isProp T.te, falseStmt, hdlz,
      .mk (tmEq_iff.mpr rfl) .eq⟩

/-! ## Positive and negative controls -/

protected def emptyStore (bp : BasePolicy) : TTerm → Prop :=
  (MegalodonState.empty bp .nil (.code 0)).store

open Mettapedia.GSLT.Compilation.Hosting.EngineStep.MegalodonKernelSoundness (emptyStore)

private theorem emptyStore_ok (bp : BasePolicy) :
    StoreOk bp ⟨.nil, .nil⟩ .nil (emptyStore bp) :=
  (stateInv_empty bp primsClosed_nil (.code 0)).2.2.2

private theorem emptyEnv_wt : WellTypedEnv ⟨.nil, .nil⟩ :=
  (stateInv_empty .sorted primsClosed_nil (.code 0)).1

private theorem emptyKt_wf : WellFormedKnowns ⟨.nil, .nil⟩ KnownTrieMeta.nil.erase :=
  (stateInv_empty .sorted primsClosed_nil (.code 0)).2.1

private theorem fresh1_inst {store : TTerm → Prop} {famHead : String → String}
    {wild : Nat → Bool} {bound x : Nat} {τ : HOSolution} {body : List PaperPrem}
    {child : Nat → ScopedPrem String TTerm}
    (h : ∀ k, bound ≤ k →
      PremListInst store famHead wild (k + 1) (updLoc τ x (freshAtom k)) body [child k]) :
    PremInst store famHead wild bound τ (.fresh x body) [.all child] := by
  change PremInst store famHead wild bound τ (.fresh x body)
    (List.ofFn (fun _ : Fin 1 => ScopedPrem.all child))
  exact .fresh (count := 1) (children := fun k _ => child k) h

private theorem namesBelow_freshAtom {bound k : Nat} (h : k < bound) :
    namesBelow bound (freshAtom k) := by
  intro n hn
  simp only [freshAtom, namesOf, namesOfList, List.append_nil, List.mem_singleton] at hn
  omega

private theorem infer_tp_prop {bp : BasePolicy} {store : TTerm → Prop} {Γ : List (String × TTerm)} :
    SDerivable (MegalodonTheory bp store) Γ (.app "plain-tp" [.app "Prop" []]) := by
  let rProp := ri "tp/prop" [] [] [ap "plain-tp" [a0 "Prop"]]
  have hinst : InferInst store megalodonFamHead rProp ⟨[], .app "plain-tp" [.app "Prop" []]⟩ :=
    ⟨.app "plain-tp" [.app "Prop" []], fun _ => none, 0, rfl, rfl,
      (fun _ hi => by cases hi), .nil, rfl⟩
  refine SDerivable.rule (MegalodonTheory.rule
    (PaperTheory.inferRule (by simp [rProp, megalodonRules]) hinst)
    (fun _ _ h => by simp at h)) (fun _ hp => by cases hp)

private theorem positive_control_prop_id_ctx (bp : BasePolicy) (Γ : List (String × TTerm)) :
    SDerivable (MegalodonTheory bp (emptyStore bp)) Γ
      (.app "proves"
        [.app "TermLam" [.app "Prop" [], .lam (.app "ProofLam" [.bvar 0, .lam (.app "Hyp" [.bvar 0])])],
         .app "All" [.app "Prop" [], .lam (.app "Imp" [.bvar 0, .bvar 0])]]) := by
  let rAllI := ri "pf/all-i" ["$A", "", "$d", "$P"]
    [pa "plain-tp" [l 0], pf 1 [pw "G" [l 1, l 0] [pa "proves" [ap "@apply" [l 2, l 1], ap "@apply" [l 3, l 1]]]]]
    [ap "proves" [ap "TermLam" [l 0, .lam (ap "@apply" [l 2, bv 0])], ap "All" [l 0, .lam (ap "@apply" [l 3, bv 0])]]]
  let τ : HOSolution := fun
    | .vLocal 0 => some (.app "Prop" [])
    | .vLocal 1 => some (.app "Prop" [])
    | .vLocal 2 => some (.lam (.app "ProofLam" [.bvar 0, .lam (.app "Hyp" [.bvar 0])]))
    | .vLocal 3 => some (.lam (.app "Imp" [.bvar 0, .bvar 0]))
    | _ => none
  have hinst : InferInst (emptyStore bp) megalodonFamHead rAllI
      ⟨[.req (.app "plain-tp" [.app "Prop" []]),
        .all (fun k =>
          .withAssump "G" (.app "has-type" [freshAtom k, .app "Prop" []])
            (.req (.app "proves"
              [.app "ProofLam" [freshAtom k, .lam (.app "Hyp" [.bvar 0])],
               .app "Imp" [freshAtom k, freshAtom k]])))],
       .app "proves"
         [.app "TermLam" [.app "Prop" [], .lam (.app "ProofLam" [.bvar 0, .lam (.app "Hyp" [.bvar 0])])],
          .app "All" [.app "Prop" [], .lam (.app "Imp" [.bvar 0, .bvar 0])]]⟩ := by
    refine ⟨_, τ, 0, rfl, rfl, fun i hi => ?_, ?_, rfl⟩
    · match i with
      | 0 => exact ⟨_, rfl, rfl, rfl, (fun _ h => by cases h), rfl, rfl⟩
      | 1 => exact ⟨_, rfl, rfl, rfl, (fun _ h => by cases h), rfl, rfl⟩
      | 2 => exact ⟨_, rfl, rfl, rfl, (fun _ h => by cases h), rfl, rfl⟩
      | 3 => exact ⟨_, rfl, rfl, rfl, (fun _ h => by cases h), rfl, rfl⟩
    · refine .cons .atom (.cons (fresh1_inst (fun k _ => ?_)) .nil)
      exact .cons (.withAssump (.cons .atom .nil)) .nil
  refine SDerivable.rule (MegalodonTheory.rule
    (PaperTheory.inferRule (by simp [rAllI, megalodonRules]) hinst)
    (fun _ _ h => by simp at h)) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact .req infer_tp_prop
  · refine .all [] (fun k _ => .withAssump (.req ?_))
    let rImpI := ri "pf/imp-i" ["$P", "", "$d", "$Q"]
      [pa "has-type" [l 0, a0 "Prop"], pf 1 [pw "H" [l 1, l 0] [pa "proves" [ap "@apply" [l 2, l 1], l 3]]]]
      [ap "proves" [ap "ProofLam" [l 0, .lam (ap "@apply" [l 2, bv 0])], ap "Imp" [l 0, l 3]]]
    let σ : HOSolution := fun
      | .vLocal 0 => some (freshAtom k)
      | .vLocal 1 => some (freshAtom k)
      | .vLocal 2 => some (.lam (.app "Hyp" [.bvar 0]))
      | .vLocal 3 => some (freshAtom k)
      | _ => none
    have hinst2 : InferInst (emptyStore bp) megalodonFamHead rImpI
        ⟨[.req (.app "has-type" [freshAtom k, .app "Prop" []]),
          .all (fun j =>
            .withAssump "H" (.app "hyp-prop" [freshAtom j, freshAtom k])
              (.req (.app "proves" [.app "Hyp" [freshAtom j], freshAtom k])))],
         .app "proves"
           [.app "ProofLam" [freshAtom k, .lam (.app "Hyp" [.bvar 0])],
            .app "Imp" [freshAtom k, freshAtom k]]⟩ := by
      refine ⟨_, σ, k + 1, rfl, rfl, fun i hi => ?_, ?_, rfl⟩
      · match i with
        | 0 => exact ⟨freshAtom k, rfl, rfl, rfl, namesBelow_freshAtom (by omega), rfl, rfl⟩
        | 1 => exact ⟨freshAtom k, rfl, rfl, rfl, namesBelow_freshAtom (by omega), rfl, rfl⟩
        | 2 => exact ⟨_, rfl, rfl, rfl, (fun _ h => by cases h), rfl, rfl⟩
        | 3 => exact ⟨freshAtom k, rfl, rfl, rfl, namesBelow_freshAtom (by omega), rfl, rfl⟩
      · refine .cons .atom (.cons (fresh1_inst (fun j _ => ?_)) .nil)
        exact .cons (.withAssump (.cons .atom .nil)) .nil
    refine SDerivable.rule (MegalodonTheory.rule
      (PaperTheory.inferRule (by simp [rImpI, megalodonRules]) hinst2)
      (fun _ _ h => by simp at h)) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .req (.assumption List.mem_cons_self)
    · refine .all [] (fun j _ => .withAssump (.req ?_))
      let rHyp := ri "pf/hyp" ["$h", "$P"] [pa "hyp-prop" [l 0, l 1]] [ap "proves" [ap "Hyp" [l 0], l 1]]
      let ρ : HOSolution := fun
        | .vLocal 0 => some (freshAtom j)
        | .vLocal 1 => some (freshAtom k)
        | _ => none
      have hinst3 : InferInst (emptyStore bp) megalodonFamHead rHyp
          ⟨[.req (.app "hyp-prop" [freshAtom j, freshAtom k])],
           .app "proves" [.app "Hyp" [freshAtom j], freshAtom k]⟩ := by
        refine ⟨_, ρ, max k j + 1, rfl, rfl, fun i hi => ?_, .cons .atom .nil, rfl⟩
        match i with
        | 0 => exact ⟨freshAtom j, rfl, rfl, rfl, namesBelow_freshAtom (by omega), rfl, rfl⟩
        | 1 => exact ⟨freshAtom k, rfl, rfl, rfl, namesBelow_freshAtom (by omega), rfl, rfl⟩
      exact SDerivable.rule (MegalodonTheory.rule
        (PaperTheory.inferRule (by simp [rHyp, megalodonRules]) hinst3)
        (fun _ _ h => by simp at h)) (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
          exact .req (.assumption List.mem_cons_self))

/-- **Positive control 1:** `∀ P : Prop, P → P` is provable in the empty theory using
    `tp/prop`, `pf/all-i`, `pf/imp-i`, and `pf/hyp`. -/
theorem positive_control_prop_id (bp : BasePolicy) :
    SDerivable (MegalodonTheory bp (emptyStore bp)) []
      (.app "proves"
        [.app "TermLam" [.app "Prop" [], .lam (.app "ProofLam" [.bvar 0, .lam (.app "Hyp" [.bvar 0])])],
         .app "All" [.app "Prop" [], .lam (.app "Imp" [.bvar 0, .bvar 0])]]) :=
  positive_control_prop_id_ctx bp []

/-- **Positive control 2:** polymorphic identity `Λ a. λ x : a. x : ∀ a. a → a` is well-typed
    in the empty theory (`tm/tlam` with `reset (G)`, `tm/lam`, `D`/`G` assumptions). -/
theorem positive_control_poly_id (bp : BasePolicy) :
    SDerivable (MegalodonTheory bp (emptyStore bp)) []
      (.app "has-type"
        [.app "TypeLam" [.lam (.app "Lam" [.bvar 0, .lam (.bvar 0)])],
         .app "Forall" [.lam (.app "Arr" [.bvar 0, .bvar 0])]]) := by
  let rTLam := ri "tm/tlam" ["", "$b", "$B"]
    [pf 0 [pw "D" [l 0] [pr ["G"] [pa "has-type" [ap "@apply" [l 1, l 0], ap "@apply" [l 2, l 0]]]]]]
    [ap "has-type" [ap "TypeLam" [.lam (ap "@apply" [l 1, bv 0])], ap "Forall" [.lam (ap "@apply" [l 2, bv 0])]]]
  let τ : HOSolution := fun
    | .vLocal 0 => some (.app "Prop" [])
    | .vLocal 1 => some (.lam (.app "Lam" [.bvar 0, .lam (.bvar 0)]))
    | .vLocal 2 => some (.lam (.app "Arr" [.bvar 0, .bvar 0]))
    | _ => none
  have hinst : InferInst (emptyStore bp) megalodonFamHead rTLam
      ⟨[.all (fun k =>
          .withAssump "D" (.app "plain-tp" [freshAtom k])
            (.reset ["G"] (.req (.app "has-type"
              [.app "Lam" [freshAtom k, .lam (.bvar 0)],
               .app "Arr" [freshAtom k, freshAtom k]]))))],
       .app "has-type"
         [.app "TypeLam" [.lam (.app "Lam" [.bvar 0, .lam (.bvar 0)])],
          .app "Forall" [.lam (.app "Arr" [.bvar 0, .bvar 0])]]⟩ := by
    refine ⟨_, τ, 0, rfl, rfl, fun i hi => ?_, ?_, rfl⟩
    · match i with
      | 0 => exact ⟨_, rfl, rfl, rfl, (fun _ h => by cases h), rfl, rfl⟩
      | 1 => exact ⟨_, rfl, rfl, rfl, (fun _ h => by cases h), rfl, rfl⟩
      | 2 => exact ⟨_, rfl, rfl, rfl, (fun _ h => by cases h), rfl, rfl⟩
    · refine .cons (fresh1_inst (fun k _ => ?_)) .nil
      exact .cons (.withAssump (.cons (.reset (.cons .atom .nil)) .nil)) .nil
  refine SDerivable.rule (MegalodonTheory.rule
    (PaperTheory.inferRule (by simp [rTLam, megalodonRules]) hinst)
    (fun _ _ h => by simp at h)) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
  refine .all [] (fun k _ => .withAssump (.reset (.req ?_)))
  let rLam := ri "tm/lam" ["$A", "", "$b", "$B"]
    [pa "plain-tp" [l 0], pf 1 [pw "G" [l 1, l 0] [pa "has-type" [ap "@apply" [l 2, l 1], l 3]]]]
    [ap "has-type" [ap "Lam" [l 0, .lam (ap "@apply" [l 2, bv 0])], ap "Arr" [l 0, l 3]]]
  let σ : HOSolution := fun
    | .vLocal 0 => some (freshAtom k)
    | .vLocal 1 => some (freshAtom k)
    | .vLocal 2 => some (.lam (.bvar 0))
    | .vLocal 3 => some (freshAtom k)
    | _ => none
  have hinst2 : InferInst (emptyStore bp) megalodonFamHead rLam
      ⟨[.req (.app "plain-tp" [freshAtom k]),
        .all (fun j =>
          .withAssump "G" (.app "has-type" [freshAtom j, freshAtom k])
            (.req (.app "has-type" [freshAtom j, freshAtom k])))],
       .app "has-type"
         [.app "Lam" [freshAtom k, .lam (.bvar 0)],
          .app "Arr" [freshAtom k, freshAtom k]]⟩ := by
    refine ⟨_, σ, k + 1, rfl, rfl, fun i hi => ?_, ?_, rfl⟩
    · match i with
      | 0 => exact ⟨freshAtom k, rfl, rfl, rfl, namesBelow_freshAtom (by omega), rfl, rfl⟩
      | 1 => exact ⟨freshAtom k, rfl, rfl, rfl, namesBelow_freshAtom (by omega), rfl, rfl⟩
      | 2 => exact ⟨_, rfl, rfl, rfl, (fun _ h => by cases h), rfl, rfl⟩
      | 3 => exact ⟨freshAtom k, rfl, rfl, rfl, namesBelow_freshAtom (by omega), rfl, rfl⟩
    · refine .cons .atom (.cons (fresh1_inst (fun j _ => ?_)) .nil)
      exact .cons (.withAssump (.cons .atom .nil)) .nil
  refine SDerivable.rule (MegalodonTheory.rule
    (PaperTheory.inferRule (by simp [rLam, megalodonRules]) hinst2)
    (fun _ _ h => by simp at h)) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact .req (.assumption (f := "D") (by simp [resetFams]))
  · exact .all [] (fun j _ => .withAssump (.req (.assumption List.mem_cons_self)))

/-- **Positive control 3:** polymorphic theorem `∀ a. ∀ P : Prop, P → P` is provable in the
    empty context using `pf/tall-i` (`empty (G H)`). -/
theorem positive_control_tall_id (bp : BasePolicy) :
    SDerivable (MegalodonTheory bp (emptyStore bp)) []
      (.app "proves"
        [.app "PfTypeLam" [.lam (.app "TermLam" [.app "Prop" [],
            .lam (.app "ProofLam" [.bvar 0, .lam (.app "Hyp" [.bvar 0])])])],
         .app "TypeAll" [.lam (.app "All" [.app "Prop" [],
            .lam (.app "Imp" [.bvar 0, .bvar 0])])]]) := by
  let rTAllI := ri "pf/tall-i" ["", "$d", "$P"]
    [pe ["G", "H"], pf 0 [pw "D" [l 0] [pa "proves" [ap "@apply" [l 1, l 0], ap "@apply" [l 2, l 0]]]]]
    [ap "proves" [ap "PfTypeLam" [.lam (ap "@apply" [l 1, bv 0])], ap "TypeAll" [.lam (ap "@apply" [l 2, bv 0])]]]
  let d0 : TTerm := .app "TermLam" [.app "Prop" [],
    .lam (.app "ProofLam" [.bvar 0, .lam (.app "Hyp" [.bvar 0])])]
  let p0 : TTerm := .app "All" [.app "Prop" [], .lam (.app "Imp" [.bvar 0, .bvar 0])]
  let τ : HOSolution := fun
    | .vLocal 0 => some (.app "Prop" [])
    | .vLocal 1 => some (.lam d0)
    | .vLocal 2 => some (.lam p0)
    | _ => none
  have hinst : InferInst (emptyStore bp) megalodonFamHead rTAllI
      ⟨[.empty ["G", "H"],
        .all (fun k =>
          .withAssump "D" (.app "plain-tp" [freshAtom k])
            (.req (.app "proves" [d0, p0])))],
       .app "proves" [.app "PfTypeLam" [.lam d0], .app "TypeAll" [.lam p0]]⟩ := by
    refine ⟨_, τ, 0, rfl, rfl, fun i hi => ?_, ?_, rfl⟩
    · match i with
      | 0 => exact ⟨_, rfl, rfl, rfl, (fun _ h => by cases h), rfl, rfl⟩
      | 1 => exact ⟨_, rfl, rfl, rfl, (fun _ h => by cases h), rfl, rfl⟩
      | 2 => exact ⟨_, rfl, rfl, rfl, (fun _ h => by cases h), rfl, rfl⟩
    · refine .cons .empty (.cons (fresh1_inst (fun k _ => ?_)) .nil)
      exact .cons (.withAssump (.cons .atom .nil)) .nil
  refine SDerivable.rule (MegalodonTheory.rule
    (PaperTheory.inferRule (by simp [rTAllI, megalodonRules]) hinst)
    (fun _ _ h => by simp at h)) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact .empty (fun _ h => by cases h)
  · exact .all [] (fun k _ => .withAssump (.req
      (positive_control_prop_id_ctx bp [("D", .app "plain-tp" [freshAtom k])])))

/-- **Negative control 1:** falsity `∀ p : Prop, p` is unprovable in the empty theory. -/
theorem negative_control_false_unprovable (bp : BasePolicy) :
    ¬ ∃ d : TTerm,
      SDerivable (MegalodonTheory bp (emptyStore bp)) [] (.app "checks-pf" [d, falseTerm]) :=
  megalodonKernel_not_provable_falsity primsClosed_nil .empty
    (fun _ _ _ => ⟨by simp [MegalodonState.empty, ktGetMetaFn],
                   by simp [MegalodonState.empty, ktGetMetaFn]⟩)

/-- **Negative control 2 (protected fragment — `tm/tlam` resets `G`):** a term variable `x : Prop`
    in family `G` cannot occur inside `TypeLam (a. x)`. -/
theorem negative_control_protected_tlam (bp : BasePolicy) :
    ¬ ∃ A : TTerm,
      SDerivable (MegalodonTheory bp (emptyStore bp))
        [("G", .app "has-type" [freshAtom 0, .app "Prop" []])]
        (.app "has-type" [.app "TypeLam" [.lam (freshAtom 0)], A]) := by
  rintro ⟨A, hd⟩
  have hΓ : CtxDGOk bp [("G", .app "has-type" [freshAtom 0, .app "Prop" []])] :=
    ctxDGOk_cons_G (a := .prop) (ctxDGOk_nil bp) (by simp [gVars, gEntries]) (by simp [toTp])
      (tpPlain_iff.mpr rfl)
  have hts : gTpList bp (dVars [("G", .app "has-type" [freshAtom 0, .app "Prop" []])])
      (gEntries [("G", .app "has-type" [freshAtom 0, .app "Prop" []])]) =
      some (.cons .prop .nil) := by
    change (match toTp bp [] [] (.app "Prop" []), gTpList bp [] [] with
      | some a0, some ts0 => some (TpList.cons a0 ts0)
      | _, _ => none) = some (TpList.cons .prop .nil)
    simp [toTp, gTpList]
  obtain ⟨m', _, hm, _, hprot, _⟩ :=
    megalodonKernel_theory_sound emptyEnv_wt emptyKt_wf defAcyclic_nil (emptyStore_ok bp)
      hd hΓ (.cons .prop .nil) hts
  simp [toTm, freshAtom, dVars, gVars, gEntries, idxOf?, countKind] at hm
  subst hm
  simp [tmProt, tmFv] at hprot

/-- **Negative control 3 (protected fragment — `tm/tapp` resets `G`):** a term variable
    `x : Prop` in family `G` cannot be instantiated at `TypeApp x Prop`. -/
theorem negative_control_protected_tapp (bp : BasePolicy) :
    ¬ ∃ A : TTerm,
      SDerivable (MegalodonTheory bp (emptyStore bp))
        [("G", .app "has-type" [freshAtom 0, .app "Prop" []])]
        (.app "has-type" [.app "TypeApp" [freshAtom 0, .app "Prop" []], A]) := by
  rintro ⟨A, hd⟩
  have hΓ : CtxDGOk bp [("G", .app "has-type" [freshAtom 0, .app "Prop" []])] :=
    ctxDGOk_cons_G (a := .prop) (ctxDGOk_nil bp) (by simp [gVars, gEntries]) (by simp [toTp])
      (tpPlain_iff.mpr rfl)
  have hts : gTpList bp (dVars [("G", .app "has-type" [freshAtom 0, .app "Prop" []])])
      (gEntries [("G", .app "has-type" [freshAtom 0, .app "Prop" []])]) =
      some (.cons .prop .nil) := by
    change (match toTp bp [] [] (.app "Prop" []), gTpList bp [] [] with
      | some a0, some ts0 => some (TpList.cons a0 ts0)
      | _, _ => none) = some (TpList.cons .prop .nil)
    simp [toTp, gTpList]
  obtain ⟨m', _, hm, _, hprot, _⟩ :=
    megalodonKernel_theory_sound emptyEnv_wt emptyKt_wf defAcyclic_nil (emptyStore_ok bp)
      hd hΓ (.cons .prop .nil) hts
  simp [toTm, toTp, freshAtom, dVars, gVars, gEntries, idxOf?, countKind] at hm
  subst hm
  simp [tmProt, tmFv] at hprot

/-- **Negative control 4 (protected fragment — `pf/tall-i` requires empty `G`):** `PfTypeLam`
    is rejected whenever family `G` is nonempty. -/
theorem negative_control_tall_i_nonempty_G (bp : BasePolicy) (body : TTerm) :
    ¬ ∃ P : TTerm,
      SDerivable (MegalodonTheory bp (emptyStore bp))
        [("G", .app "has-type" [freshAtom 0, .app "Prop" []])]
        (.app "proves" [.app "PfTypeLam" [.lam body], P]) := by
  rintro ⟨P, hd⟩
  have hΓ : CtxDGHOk bp ⟨.nil, .nil⟩ [("G", .app "has-type" [freshAtom 0, .app "Prop" []])] :=
    ctxDGHOk_cons_G (a := .prop) (ctxDGHOk_nil bp ⟨.nil, .nil⟩) (by simp [ctxAllNames])
      (by simp [toTp]) (tpPlain_iff.mpr rfl)
  have hts : gTpList bp (dVars [("G", .app "has-type" [freshAtom 0, .app "Prop" []])])
      (gEntries [("G", .app "has-type" [freshAtom 0, .app "Prop" []])]) =
      some (.cons .prop .nil) := by
    change (match toTp bp [] [] (.app "Prop" []), gTpList bp [] [] with
      | some a0, some ts0 => some (TpList.cons a0 ts0)
      | _, _ => none) = some (TpList.cons .prop .nil)
    simp [toTp, gTpList]
  obtain ⟨d', _, hd', _, _, hdlz⟩ :=
    megalodonKernel_theory_sound emptyEnv_wt emptyKt_wf defAcyclic_nil (emptyStore_ok bp)
      hd hΓ (.cons .prop .nil) .nil hts rfl
  simp only [toPf, Option.map_eq_some_iff] at hd'
  obtain ⟨_, _, rfl⟩ := hd'
  cases hdlz

/-- **Negative control 5 (protected fragment — `pf/tall-i` requires empty `H`):** `PfTypeLam`
    is rejected whenever family `H` is nonempty. -/
theorem negative_control_tall_i_nonempty_H (bp : BasePolicy) (body : TTerm) :
    ¬ ∃ P : TTerm,
      SDerivable (MegalodonTheory bp (emptyStore bp))
        [("H", .app "hyp-prop" [freshAtom 0, falseTerm])]
        (.app "proves" [.app "PfTypeLam" [.lam body], P]) := by
  rintro ⟨P, hd⟩
  have hΓ : CtxDGHOk bp ⟨.nil, .nil⟩ [("H", .app "hyp-prop" [freshAtom 0, falseTerm])] :=
    ctxDGHOk_cons_H (ctxDGHOk_nil bp ⟨.nil, .nil⟩) (by simp [hVars, hEntries])
      (toTm_falseTerm bp) rfl (fun ts hts => by
        cases hts; exact .all (tpPlain_iff.mpr rfl) (.db (tpsNth_iff.mpr rfl)))
  have hhs : hTmList bp (dVars [("H", .app "hyp-prop" [freshAtom 0, falseTerm])])
      (gVars [("H", .app "hyp-prop" [freshAtom 0, falseTerm])])
      (hEntries [("H", .app "hyp-prop" [freshAtom 0, falseTerm])]) =
      some (.cons falseStmt .nil) := by
    change (match toTm bp [] [] [] falseTerm, hTmList bp [] [] [] with
      | some p0, some hs0 => some (TmList.cons p0 hs0)
      | _, _ => none) = some (TmList.cons falseStmt .nil)
    rw [toTm_falseTerm]; rfl
  obtain ⟨d', _, hd', _, _, hdlz⟩ :=
    megalodonKernel_theory_sound emptyEnv_wt emptyKt_wf defAcyclic_nil (emptyStore_ok bp)
      hd hΓ .nil (.cons falseStmt .nil) rfl hhs
  simp only [toPf, Option.map_eq_some_iff] at hd'
  obtain ⟨_, _, rfl⟩ := hd'
  cases hdlz

/-- **Negative control 6 (`pf/imp-i` rejects `TypeAll` hypotheses):** a `ProofLam` binding
    a polymorphic `TypeAll` proposition is rejected (`has-type $P Prop`, not `is-prop $P`). -/
theorem negative_control_imp_i_rejects_typeAll (bp : BasePolicy) (body : TTerm) :
    ¬ ∃ Q : TTerm,
      SDerivable (MegalodonTheory bp (emptyStore bp)) []
        (.app "proves" [.app "ProofLam" [.app "TypeAll" [.lam falseTerm], .lam body], Q]) := by
  rintro ⟨Q, hd⟩
  obtain ⟨d', _, hd', _, _, hdlz⟩ :=
    megalodonKernel_theory_sound emptyEnv_wt emptyKt_wf defAcyclic_nil (emptyStore_ok bp)
      hd (ctxDGHOk_nil bp ⟨.nil, .nil⟩) .nil .nil rfl rfl
  have hta : toTm bp [] [] [] (.app "TypeAll" [.lam falseTerm]) = some (.typeAll falseStmt) := by
    simp [toTm, falseTerm, falseStmt, toTp, lookupBVar, UNat.ofNat]
  simp only [dVars, gVars, gEntries, hVars, hEntries, List.map_nil, toPf, hta] at hd'
  cases h : toPf bp [.pf] [] [] [] body with
  | none => simp [h] at hd'
  | some b' =>
      simp only [h, Option.some.injEq] at hd'; subst hd'
      cases hdlz with
      | proofLam hinf _ => cases hinf

/-- **Negative control 7 (`Gpa` absent):** `Gpa` has no proof rule and is always refused. -/
theorem negative_control_gpa_refused (bp : BasePolicy) (args : List TTerm) :
    ¬ ∃ P : TTerm,
      SDerivable (MegalodonTheory bp (emptyStore bp)) []
        (.app "proves" [.app "Gpa" args, P]) := by
  rintro ⟨P, hd⟩
  obtain ⟨d', _, hd', _, _, _⟩ :=
    megalodonKernel_theory_sound emptyEnv_wt emptyKt_wf defAcyclic_nil (emptyStore_ok bp)
      hd (ctxDGHOk_nil bp ⟨.nil, .nil⟩) .nil .nil rfl rfl
  simp [toPf] at hd'

/-- **Negative control 8 (Part 4 eta-redex rejected):** `TermIsNf` rejects `λ x : Prop. Prim 0 x`. -/
theorem negative_control_nf_lam_eta_redex :
    ¬ TermIsNf (.app "Lam" [.app "Prop" [], .lam (.app "App" [.app "Prim" [.code 0], .bvar 0])]) := by
  intro h
  generalize ht : TCalcSpec.Term.app "Lam"
      [.app "Prop" [], .lam (.app "App" [.app "Prim" [.code 0], .bvar 0])] = t at h
  cases h with
  | lam hneq _ _ =>
      simp only [TCalcSpec.Term.app.injEq, List.cons.injEq, TCalcSpec.Term.lam.injEq,
        true_and, and_true] at ht
      obtain ⟨_, rfl⟩ := ht
      exact hneq (.app "Prim" [.code 0]) rfl rfl
  | var | prim | const | app _ _ _ | tapp _ _ | imp _ _ | all _ _ | tall _ _ | tlam _ _ _ =>
      simp at ht

section ConversionControls

open Mettapedia.GSLT.Compilation.Hosting.EngineStep.MegalodonKernelCompleteness (derive_conv)
open Mettapedia.Languages.Megalodon.JoinConversion (TmStep TmReduces tmJoin_iff_convLazy)

/-- `∀ p : Prop, (λ q : Prop. q) p`: a beta-redex under a binder. -/
def betaUnderAll : TTerm :=
  .app "All" [.app "Prop" [], .lam (.app "App" [.app "Lam" [.app "Prop" [], .lam (.bvar 0)], .bvar 0])]

/-- **Positive control 4 (conversion):** `∀ p : Prop, (λ q : Prop. q) p` converts to `∀ p : Prop, p`
    in every store and context; the redex under the binder is contracted at a fresh atom. -/
theorem positive_control_conv_beta_under_binder (store : TTerm → Prop)
    (Γ : List (String × TTerm)) :
    SDerivable (MegalodonTheory .sorted store) Γ (.app "conv" [betaUnderAll, falseTerm]) := by
  have hP : toTm .sorted [] [] [] betaUnderAll =
      some (.all .prop (.app (.lam .prop (.db .z)) (.db .z))) := by
    simp [betaUnderAll, toTm, toTp, lookupBVar, UNat.ofNat]
  have step : TmStep .nil (.all .prop (.app (.lam .prop (.db .z)) (.db .z))) falseStmt :=
    .all (.head (.beta (tmInst_iff.mpr rfl)))
  exact derive_conv (tt := .nil) (megalodonTheory_derives .sorted store)
    (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    ⟨falseStmt, .single step, .refl⟩ hP (toTm_falseTerm .sorted) rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

private theorem falseStmt_normal {tt : TermTrie} (n : Tm) : ¬ TmStep tt falseStmt n := by
  intro st
  unfold falseStmt at st
  cases st with
  | head h => cases h
  | all h =>
      cases h with
      | head h => cases h

private theorem reduces_normal {tt : TermTrie} {m c : Tm} (normal : ∀ n, ¬ TmStep tt m n)
    (red : TmReduces tt m c) : c = m := by
  rcases Relation.ReflTransGen.cases_head red with rfl | ⟨n, st, -⟩
  · rfl
  · exact absurd st (normal n)

/-- **Negative control 9 (conversion):** `∀ p : Prop, p` and `(∀ p : Prop, p) → ∀ p : Prop, p` are
    distinct normal forms, so no well-formed store derives `conv` between them. -/
theorem negative_control_conv_distinct_normal {env : TermEnv} {kt : KnownTrieMeta}
    {store : TTerm → Prop}
    (henv : WellTypedEnv env) (hkt : WellFormedKnowns env kt.erase) (hacyc : DefAcyclic env.tt)
    (hstore : StoreOk .sorted env kt store) :
    ¬ SDerivable (MegalodonTheory .sorted store) []
      (.app "conv" [falseTerm, .app "Imp" [falseTerm, falseTerm]]) := by
  intro hd
  have gF : TmGenProp env .nil falseStmt := tmGenProp_of_isPropEnv (falseStmt_isProp env)
  have hImp : toTm .sorted [] [] [] (.app "Imp" [falseTerm, falseTerm]) =
      some (.imp falseStmt falseStmt) :=
    toTm_imp_iff.mpr ⟨_, _, toTm_falseTerm .sorted, toTm_falseTerm .sorted, rfl⟩
  have conv := megalodonKernel_conv_convLazy henv hkt hacyc hstore ctxDOk_nil hd
    (toTm_falseTerm .sorted) hImp rfl rfl gF (.imp gF gF)
  obtain ⟨c, red1, red2⟩ :=
    (tmJoin_iff_convLazy henv hacyc plainCtx_nil rfl rfl gF (.imp gF gF)).mpr conv
  have e1 := reduces_normal falseStmt_normal red1
  have e2 := reduces_normal (fun n st => by
    cases st with
    | head h => cases h
    | impL h => exact falseStmt_normal _ h
    | impR h => exact falseStmt_normal _ h) red2
  rw [e1] at e2
  cases e2

end ConversionControls

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.MegalodonKernelSoundness
