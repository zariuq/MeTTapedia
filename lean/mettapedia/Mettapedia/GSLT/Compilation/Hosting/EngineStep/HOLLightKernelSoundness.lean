module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
public meta import Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.HOLLightKernelHelpers
public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Soundness
public import Mettapedia.Logic.TierZero.Adequacy.HOLLightLocatedAdequacy
public import Mettapedia.Languages.HOLLight.PrimitiveTransport
public import Mettapedia.Languages.HOLLight.KernelAtlas
public import Mettapedia.Languages.OpenTheory.ExtensionalHOLInterpretation

/-!
# Soundness and Consistency of `HOLLightKernel.tcalc`

Proves end-to-end soundness of `holLightRules`, a 120-rule `List PaperRule` written in Lean
representing the declarative HOL Light kernel `Mettapedia/metta/gslt/module/HOLLightKernel.tcalc`
(`113` `infer` rules, including all `91` Part 5 premise helpers, plus `7` explicit Part 3 `admit`
extension rules), under `RuleFileReader`'s `TCalcSpec.Theory.SDerivable` semantics.

1. **What is proved vs. what is checked (honest boundary):**
   * **Proved in the Lean kernel:** all inductive soundness, `LogicalFramework` simulation,
     OpenTheory / HOL Light primitive-rule transport, CMR reachability, Part 4 export, extensional
     Henkin model, standard full-domain model, Part 3 extension, consistency, and control theorems
     below are kernel-verified theorems about `holLightRules` (whose rule counts `120 = 113 + 7`
     are proved in the kernel by `holLightRules_counts`).
   * **Checked by build-time `#guard` evaluation (NOT a kernel theorem):** `holLightKernelText`
     embeds `Mettapedia/metta/gslt/module/HOLLightKernel.tcalc` verbatim via `include_str`, and
     `holLightKernelBody` takes its verbatim suffix starting at `(notation bool` (`28,088` chars,
     `190` entries: all 3 notations, all 120 rules, and Part 6 unchanged; skipping the `6,571`-char
     header because whole-file `readFile holLightKernelText` currently rejects the single unary
     binder field `:fields ((bind Sch))` inside `(signature ...)` at line 114, pending the switch
     to `:fields (fields (bind Sch))`). That `TCalcSpec.Text.readFile holLightKernelBody` decodes
     via `RuleFileReader.decodeRules (.spine "cons" "nil")` to `holLightRules` is checked by
     Lean's elaboration-time `#guard` (`paperRuleListBeq` covering every field and constructor).
     The build fails if the `.tcalc` file drifts, but `#guard` is evaluation, not a kernel proof.
     We deliberately omit `native_decide` (`Lean.ofReduceBool`).
2. **Fuel tokenizer (`tokensFuel_eq_tokensIn`, `readFileFuel_eq_readFile`):** replaces
   `TCalcSpec.Text.tokensIn`'s well-founded recursion by structural recursion. On literal token
   lists, `parseForms`, `readEntries`, and `decodeRules` reduce by kernel `rfl`, while passing an
   unreduced `tokensFuel` term directly to `parseForms` currently blows up under call-by-name
   kernel reduction even on `"(a (b c))"`. Once `TCalcSpec.Text`'s reader is kernel-reducible,
   `holLightRules` can be defined directly from `readFile` and connected by `rfl`.
3. **Full Part 5 helper verification (all 91 rules, zero unproved helper axioms):** every helper
   predicate (`is-name`, `is-nat`, `mem`, `notin`, `distinct`, `subset-of`, `singleton-of`,
   `set-add`, `union-of`, `remove-of`, `len`, `map-tyvar`, `lookup`, `is-subst`, `is-abstract`,
   `is-ty-subst`, `is-ty-subst-l`, `is-ty-subst-tm`, `sch-subst`, `mk-sch`, `inst-scheme`, `nfv`,
   `absent-from`, `closed`, `tyin-*`, `tyocc-*`, `all-tyocc-*`, `ty-list`, `image-of`,
   `ty-image-of`) receives its exact semantic invariant inside the single `paper_sound` motive `M`.
4. **Total encoding translation & 1-to-1 `HOLPres.holRules` simulation:** via `toLFCore`
   (`HOLLightKernelHelpers`), every one of the 19 base rules maps directly to a `Rule.instance` of
   the corresponding rule in `HOLPres.holRules` (and `hol/ty.op` / `hol/tm.const` map to
   `OwnerEnv ds` signature declarations), producing an explicit
   `LogicalFramework.Derivable (presOf (OwnerEnv ds) ⟨0, []⟩)` proof. Note that `HOLLightKernel.tcalc`
   omits an explicit string atom-kind guard in `name/g`, `name/q`, and `hol/tm.var`; the total
   injective tag function `encTag` handles arbitrary closed name terms unconditionally without
   losing injectivity or soundness.
5. **Part 3 extension boundary (`StoreOk` & `admit_*` theorems):** OpenTheory's 7 Part 3 `admit`
   rules (`hol/new-type`, `hol/new-constant`, `hol/new-axiom` with finite distinct boolean
   hypotheses, `hol/new-basic-def`, idempotent `hol/new-basic-def-same`, `hol/new-basic-tydef`,
   and idempotent `hol/new-basic-tydef-same`) are stated as explicit separate store/signature
   transition steps.
6. **Downstream endpoints:**
   * `holLightKernel_derives_opentheory` via `HOLOpenTheory.Soundness.owner_derivation_sound`
   * `holLightKernel_derives_holLight` via `PrimitiveTransport.derives_source`
   * `holLightKernel_reaches_validatedHolCalculus` via
     `HOLLightLocatedAdequacy.validated_reaches_iff_derives`
   * `holLightKernel_export_sound` for Part 4 `hol/export-thm`
   * `holLightKernel_extensional_models` via `ExtensionalHOLInterpretation.derives_models`
   * `holLightKernel_standard_model` via `KernelAtlas.StandardMeaning`
   * `holLightKernel_consistent` via `ExtensionalHOLInterpretation.falsity_not_derivable`
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.HOLLightKernelSoundness

open TCalcSpec.HigherOrder TCalcSpec.Text TCalcSpec.Theory
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.HOLLightKernelHelpers
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources
open Mettapedia.Logic.TierZero
open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Logic.TierZero.Adequacy.HOL
open Mettapedia.Logic.TierZero.Adequacy.HOL.ArticleCore
open Mettapedia.Logic.TierZero.Adequacy.HOL.DeclaredFormation
open Mettapedia.Languages.OpenTheory

/-! ## Structurally recursive fuel reader (`readFileFuel_eq_readFile`, zero `native_decide`) -/

/-- Structurally recursive fuel wrapper reusing `TCalcSpec.Text.tokensFuel`. -/
theorem tokensFuel_eq_tokensIn (file : Bool) :
    ∀ (fuel : Nat) (cs : List Char), cs.length < fuel →
      TCalcSpec.Text.tokensFuel file fuel cs = tokensIn file cs :=
  fun _ _ h => (TCalcSpec.Text.tokensIn_eq_fuel h).symm

/-- Structurally recursive equivalent of `TCalcSpec.Text.readFile`. -/
def readFileFuel (s : String) : Except FileError (List Entry) :=
  let cs := s.toList
  let toks := TCalcSpec.Text.tokensFuel true (cs.length + 1) cs
  match parseForms (toks.length + 1) toks with
  | some sxs => readEntries [] sxs
  | none => .error .text

theorem readFileFuel_eq_readFile (s : String) : readFileFuel s = readFile s := by
  rfl

/-! ## Verbatim `HOLLightKernel.tcalc` text and its 120 decoded `PaperRule`s -/

/-- Exact verbatim text of `Mettapedia/metta/gslt/module/HOLLightKernel.tcalc`. -/
def holLightKernelText : String :=
  include_str "../../../../../../../metta/gslt/module/HOLLightKernel.tcalc"

/-- Verbatim suffix of `holLightKernelText` beginning at `(notation bool` (immediately after the
    `(signature ...)` block; contains all 3 notations, all 120 rules, and Part 6 unchanged). -/
def holLightKernelBody : String :=
  let marker := "(notation bool"
  match holLightKernelText.splitOn marker with
  | _ :: rest => marker ++ String.intercalate marker rest
  | [] => ""

protected abbrev a0 (s : String) : TTerm := .app s []
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.HOLLightKernelSoundness (a0)
protected abbrev ap (s : String) (xs : List TTerm) : TTerm := .app s xs
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.HOLLightKernelSoundness (ap)
protected abbrev l (i : Nat) : TTerm := .loc i
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.HOLLightKernelSoundness (l)
protected abbrev bv (i : Nat) : TTerm := .bvar i
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.HOLLightKernelSoundness (bv)
protected abbrev pa (p : String) (xs : List TTerm) : PaperPrem := .atom p xs
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.HOLLightKernelSoundness (pa)
protected abbrev pn (x y : TTerm) : PaperPrem := .neq x y
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.HOLLightKernelSoundness (pn)
protected abbrev pf (x : Nat) (bs : List PaperPrem) : PaperPrem := .fresh x bs
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.HOLLightKernelSoundness (pf)
protected abbrev pe (e : Nat) (c : TTerm) (b : PaperPrem) : PaperPrem :=
  .each e (.spine "cons" "nil") c b
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.HOLLightKernelSoundness (pe)
protected abbrev ri (name : String) (locals : List String) (prems : List PaperPrem)
    (concls : List TTerm) : PaperRule := ⟨.infer, name, locals, prems, concls⟩
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.HOLLightKernelSoundness (ri)
protected abbrev ra (name : String) (locals : List String) (prems : List PaperPrem)
    (concls : List TTerm) : PaperRule := ⟨.admit, name, locals, prems, concls⟩
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.HOLLightKernelSoundness (ra)

/-- All 120 decoded `PaperRule`s of `HOLLightKernel.tcalc` (`113` `infer` + `7` `admit`), in file
    order, matching `decodeRules (.spine "cons" "nil")` applied to `readFile holLightKernelBody`. -/
def holLightRules : List PaperRule := [
  ri "hol/ty.var" ["$n"] [pa "is-name" [l 0]] [ap "ty" [ap "tyvar" [l 0]]],
  ri "hol/ty.bool" [] [] [ap "ty" [ap "tyapp" [ap "g" [.str "bool"], a0 "nil"]]],
  ri "hol/ty.fun" ["$A", "$B"] [pa "ty" [l 0], pa "ty" [l 1]] [ap "ty" [ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 0, ap "cons" [l 1, a0 "nil"]]]]],
  ri "hol/ty.op" ["$op", "$k", "$args"] [pa "tyop-arity" [l 0, l 1], pa "ty-list" [l 2, l 1]] [ap "ty" [ap "tyapp" [l 0, l 2]]],
  ri "hol/tm.var" ["$A", "$n"] [pa "ty" [l 0]] [ap "tm" [ap "var" [ap "g" [l 1], l 0], l 0]],
  ri "hol/const.=" ["$A"] [pa "ty" [l 0]] [ap "tm" [ap "const" [ap "g" [.str "="], ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 0, ap "cons" [ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 0, ap "cons" [ap "tyapp" [ap "g" [.str "bool"], a0 "nil"], a0 "nil"]]], a0 "nil"]]]], ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 0, ap "cons" [ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 0, ap "cons" [ap "tyapp" [ap "g" [.str "bool"], a0 "nil"], a0 "nil"]]], a0 "nil"]]]]],
  ri "hol/tm.const" ["$c", "$sch", "$T", "$ts"] [pa "const-scheme" [l 0, l 1], pa "ty" [l 2], pa "inst-scheme" [l 1, l 3, l 2]] [ap "tm" [ap "const" [l 0, l 2], l 2]],
  ri "hol/tm.comb" ["$f", "$A", "$B", "$x"] [pa "tm" [l 0, ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 1, ap "cons" [l 2, a0 "nil"]]]], pa "tm" [l 3, l 1]] [ap "tm" [ap "comb" [l 0, l 3], l 2]],
  ri "hol/tm.abs" ["$n", "$A", "$t", "$B", "$u"] [pa "tm" [ap "var" [ap "g" [l 0], l 1], l 1], pa "tm" [l 2, l 3], pa "is-abstract" [ap "var" [ap "g" [l 0], l 1], l 2, l 4]] [ap "tm" [ap "abs" [l 1, l 4], ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 1, ap "cons" [l 3, a0 "nil"]]]]],
  ri "hol/REFL" ["$t", "$A"] [pa "tm" [l 0, l 1]] [ap "thm" [a0 "nil", ap "comb" [ap "comb" [ap "const" [ap "g" [.str "="], ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 1, ap "cons" [ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 1, ap "cons" [ap "tyapp" [ap "g" [.str "bool"], a0 "nil"], a0 "nil"]]], a0 "nil"]]]], l 0], l 0]]],
  ri "hol/TRANS" ["$G", "$A", "$s", "$t", "$D", "$v", "$U"] [pa "thm" [l 0, ap "comb" [ap "comb" [ap "const" [ap "g" [.str "="], ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 1, ap "cons" [ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 1, ap "cons" [ap "tyapp" [ap "g" [.str "bool"], a0 "nil"], a0 "nil"]]], a0 "nil"]]]], l 2], l 3]], pa "thm" [l 4, ap "comb" [ap "comb" [ap "const" [ap "g" [.str "="], ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 1, ap "cons" [ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 1, ap "cons" [ap "tyapp" [ap "g" [.str "bool"], a0 "nil"], a0 "nil"]]], a0 "nil"]]]], l 3], l 5]], pa "union-of" [l 0, l 4, l 6]] [ap "thm" [l 6, ap "comb" [ap "comb" [ap "const" [ap "g" [.str "="], ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 1, ap "cons" [ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 1, ap "cons" [ap "tyapp" [ap "g" [.str "bool"], a0 "nil"], a0 "nil"]]], a0 "nil"]]]], l 2], l 5]]],
  ri "hol/MK_COMB" ["$G", "$A", "$B", "$f", "$f2", "$D", "$x", "$y", "$U"] [pa "thm" [l 0, ap "comb" [ap "comb" [ap "const" [ap "g" [.str "="], ap "tyapp" [ap "g" [.str "fun"], ap "cons" [ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 1, ap "cons" [l 2, a0 "nil"]]], ap "cons" [ap "tyapp" [ap "g" [.str "fun"], ap "cons" [ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 1, ap "cons" [l 2, a0 "nil"]]], ap "cons" [ap "tyapp" [ap "g" [.str "bool"], a0 "nil"], a0 "nil"]]], a0 "nil"]]]], l 3], l 4]], pa "thm" [l 5, ap "comb" [ap "comb" [ap "const" [ap "g" [.str "="], ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 1, ap "cons" [ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 1, ap "cons" [ap "tyapp" [ap "g" [.str "bool"], a0 "nil"], a0 "nil"]]], a0 "nil"]]]], l 6], l 7]], pa "union-of" [l 0, l 5, l 8]] [ap "thm" [l 8, ap "comb" [ap "comb" [ap "const" [ap "g" [.str "="], ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 2, ap "cons" [ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 2, ap "cons" [ap "tyapp" [ap "g" [.str "bool"], a0 "nil"], a0 "nil"]]], a0 "nil"]]]], ap "comb" [l 3, l 6]], ap "comb" [l 4, l 7]]]],
  ri "hol/ABS" ["$G", "$B", "$s", "$t", "$n", "$A", "$s2", "$t2"] [pa "thm" [l 0, ap "comb" [ap "comb" [ap "const" [ap "g" [.str "="], ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 1, ap "cons" [ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 1, ap "cons" [ap "tyapp" [ap "g" [.str "bool"], a0 "nil"], a0 "nil"]]], a0 "nil"]]]], l 2], l 3]], pa "tm" [ap "var" [ap "g" [l 4], l 5], l 5], pa "absent-from" [ap "var" [ap "g" [l 4], l 5], l 0], pa "is-abstract" [ap "var" [ap "g" [l 4], l 5], l 2, l 6], pa "is-abstract" [ap "var" [ap "g" [l 4], l 5], l 3, l 7]] [ap "thm" [l 0, ap "comb" [ap "comb" [ap "const" [ap "g" [.str "="], ap "tyapp" [ap "g" [.str "fun"], ap "cons" [ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 5, ap "cons" [l 1, a0 "nil"]]], ap "cons" [ap "tyapp" [ap "g" [.str "fun"], ap "cons" [ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 5, ap "cons" [l 1, a0 "nil"]]], ap "cons" [ap "tyapp" [ap "g" [.str "bool"], a0 "nil"], a0 "nil"]]], a0 "nil"]]]], ap "abs" [l 5, l 6]], ap "abs" [l 5, l 7]]]],
  ri "hol/BETA" ["$A", "$b", "$n", "$B"] [pa "tm" [ap "comb" [ap "abs" [l 0, .lam (ap "@apply" [l 1, bv 0])], ap "var" [ap "g" [l 2], l 0]], l 3]] [ap "thm" [a0 "nil", ap "comb" [ap "comb" [ap "const" [ap "g" [.str "="], ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 3, ap "cons" [ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 3, ap "cons" [ap "tyapp" [ap "g" [.str "bool"], a0 "nil"], a0 "nil"]]], a0 "nil"]]]], ap "comb" [ap "abs" [l 0, .lam (ap "@apply" [l 1, bv 0])], ap "var" [ap "g" [l 2], l 0]]], ap "@apply" [l 1, ap "var" [ap "g" [l 2], l 0]]]]],
  ri "hol/ASSUME" ["$p", "$S"] [pa "tm" [l 0, ap "tyapp" [ap "g" [.str "bool"], a0 "nil"]], pa "singleton-of" [l 0, l 1]] [ap "thm" [l 1, l 0]],
  ri "hol/EQ_MP" ["$G", "$p", "$q", "$D", "$U"] [pa "thm" [l 0, ap "comb" [ap "comb" [ap "const" [ap "g" [.str "="], ap "tyapp" [ap "g" [.str "fun"], ap "cons" [ap "tyapp" [ap "g" [.str "bool"], a0 "nil"], ap "cons" [ap "tyapp" [ap "g" [.str "fun"], ap "cons" [ap "tyapp" [ap "g" [.str "bool"], a0 "nil"], ap "cons" [ap "tyapp" [ap "g" [.str "bool"], a0 "nil"], a0 "nil"]]], a0 "nil"]]]], l 1], l 2]], pa "thm" [l 3, l 1], pa "union-of" [l 0, l 3, l 4]] [ap "thm" [l 4, l 2]],
  ri "hol/DEDUCT_ANTISYM_RULE" ["$G", "$p", "$D", "$q", "$G1", "$D1", "$U"] [pa "thm" [l 0, l 1], pa "thm" [l 2, l 3], pa "remove-of" [l 3, l 0, l 4], pa "remove-of" [l 1, l 2, l 5], pa "union-of" [l 4, l 5, l 6]] [ap "thm" [l 6, ap "comb" [ap "comb" [ap "const" [ap "g" [.str "="], ap "tyapp" [ap "g" [.str "fun"], ap "cons" [ap "tyapp" [ap "g" [.str "bool"], a0 "nil"], ap "cons" [ap "tyapp" [ap "g" [.str "fun"], ap "cons" [ap "tyapp" [ap "g" [.str "bool"], a0 "nil"], ap "cons" [ap "tyapp" [ap "g" [.str "bool"], a0 "nil"], a0 "nil"]]], a0 "nil"]]]], l 1], l 3]]],
  ri "hol/INST" ["$G", "$p", "$s", "", "$G2", "$p2"] [pa "thm" [l 0, l 1], pe 3 (l 2) (pa "inst-pair" [l 3]), pa "image-of" [l 2, l 0, l 4], pa "is-subst" [l 2, l 1, l 5]] [ap "thm" [l 4, l 5]],
  ri "hol/inst-pair" ["$n", "$A", "$u"] [pa "tm" [ap "var" [ap "g" [l 0], l 1], l 1], pa "tm" [l 2, l 1]] [ap "inst-pair" [ap "pair" [ap "var" [ap "g" [l 0], l 1], l 2]]],
  ri "hol/INST_TYPE" ["$G", "$p", "$s", "", "$G2", "$p2"] [pa "thm" [l 0, l 1], pe 3 (l 2) (pa "type-pair" [l 3]), pa "ty-image-of" [l 2, l 0, l 4], pa "is-ty-subst-tm" [l 2, l 1, l 5]] [ap "thm" [l 4, l 5]],
  ri "hol/type-pair" ["$a", "$tau"] [pa "ty" [ap "tyvar" [l 0]], pa "ty" [l 1]] [ap "type-pair" [ap "pair" [l 0, l 1]]],
  ra "hol/new-type" ["$op", "$k", "$_old"] [pa "is-name" [l 0], pa "is-nat" [l 1], pn (l 0) (ap "g" [.str "bool"]), pn (l 0) (ap "g" [.str "fun"]), .absent (ap "tyop-arity" [l 0, l 2])] [ap "tyop-arity" [l 0, l 1]],
  ra "hol/new-constant" ["$c", "$_old", "$T", "$vs", "$sch"] [pa "is-name" [l 0], pn (l 0) (ap "g" [.str "="]), .absent (ap "const-scheme" [l 0, l 1]), pa "ty" [l 2], pa "distinct" [l 3], pa "tyin-ty" [l 3, l 2], pa "all-tyocc-ty" [l 3, l 2], pa "mk-sch" [l 3, l 2, l 4]] [ap "const-scheme" [l 0, l 4]],
  ra "hol/new-axiom" ["$P", "$G", ""] [pa "tm" [l 0, ap "tyapp" [ap "g" [.str "bool"], a0 "nil"]], pe 2 (l 1) (pa "tm" [l 2, ap "tyapp" [ap "g" [.str "bool"], a0 "nil"]]), pa "distinct" [l 1]] [ap "thm" [l 1, l 0]],
  ra "hol/new-basic-def" ["$c", "$_old", "$rhs", "$T", "$vs", "$sch"] [pa "is-name" [l 0], pn (l 0) (ap "g" [.str "="]), .absent (ap "const-scheme" [l 0, l 1]), pa "tm" [l 2, l 3], pa "closed" [l 2], pa "distinct" [l 4], pa "tyin-tm" [l 4, l 2], pa "tyin-ty" [l 4, l 3], pa "all-tyocc-ty" [l 4, l 3], pa "mk-sch" [l 4, l 3, l 5]] [ap "const-scheme" [l 0, l 5], ap "def-const-rec" [l 0, ap "def-rec" [l 2, l 3]], ap "thm" [a0 "nil", ap "comb" [ap "comb" [ap "const" [ap "g" [.str "="], ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 3, ap "cons" [ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 3, ap "cons" [ap "tyapp" [ap "g" [.str "bool"], a0 "nil"], a0 "nil"]]], a0 "nil"]]]], ap "const" [l 0, l 3]], l 2]]],
  ra "hol/new-basic-def-same" ["$rhs", "$T", "$c"] [pa "tm" [l 0, l 1], pa "def-const-rec" [l 2, ap "def-rec" [l 0, l 1]]] [ap "thm" [a0 "nil", ap "comb" [ap "comb" [ap "const" [ap "g" [.str "="], ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 1, ap "cons" [ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 1, ap "cons" [ap "tyapp" [ap "g" [.str "bool"], a0 "nil"], a0 "nil"]]], a0 "nil"]]]], ap "const" [l 2, l 1]], l 0]]],
  ra "hol/new-basic-tydef" ["$op", "$abs", "$rep", "$_k", "$_sa", "$_sr", "$P", "$rty", "$x", "$vs", "$k", "$tyargs", "$abs-sch", "$rep-sch"] [pa "is-name" [l 0], pa "is-name" [l 1], pa "is-name" [l 2], pn (l 0) (ap "g" [.str "bool"]), pn (l 0) (ap "g" [.str "fun"]), pn (l 1) (ap "g" [.str "="]), pn (l 2) (ap "g" [.str "="]), pn (l 1) (l 2), .absent (ap "tyop-arity" [l 0, l 3]), .absent (ap "const-scheme" [l 1, l 4]), .absent (ap "const-scheme" [l 2, l 5]), pa "tm" [l 6, ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 7, ap "cons" [ap "tyapp" [ap "g" [.str "bool"], a0 "nil"], a0 "nil"]]]], pa "thm" [a0 "nil", ap "comb" [l 6, l 8]], pa "closed" [l 6], pa "distinct" [l 9], pa "len" [l 9, l 10], pa "map-tyvar" [l 9, l 11], pa "tyin-tm" [l 9, l 6], pa "all-tyocc-tm" [l 9, l 6], pa "mk-sch" [l 9, ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 7, ap "cons" [ap "tyapp" [l 0, l 11], a0 "nil"]]], l 12], pa "mk-sch" [l 9, ap "tyapp" [ap "g" [.str "fun"], ap "cons" [ap "tyapp" [l 0, l 11], ap "cons" [l 7, a0 "nil"]]], l 13]] [ap "tyop-arity" [l 0, l 10], ap "const-scheme" [l 1, l 12], ap "const-scheme" [l 2, l 13], ap "def-typeop-rec" [l 0, ap "td-rec" [l 1, l 2, l 9, l 6, l 7, ap "tyapp" [l 0, l 11]]], ap "thm" [a0 "nil", ap "comb" [ap "comb" [ap "const" [ap "g" [.str "="], ap "tyapp" [ap "g" [.str "fun"], ap "cons" [ap "tyapp" [l 0, l 11], ap "cons" [ap "tyapp" [ap "g" [.str "fun"], ap "cons" [ap "tyapp" [l 0, l 11], ap "cons" [ap "tyapp" [ap "g" [.str "bool"], a0 "nil"], a0 "nil"]]], a0 "nil"]]]], ap "comb" [ap "const" [l 1, ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 7, ap "cons" [ap "tyapp" [l 0, l 11], a0 "nil"]]]], ap "comb" [ap "const" [l 2, ap "tyapp" [ap "g" [.str "fun"], ap "cons" [ap "tyapp" [l 0, l 11], ap "cons" [l 7, a0 "nil"]]]], ap "var" [ap "g" [.str "a"], ap "tyapp" [l 0, l 11]]]]], ap "var" [ap "g" [.str "a"], ap "tyapp" [l 0, l 11]]]], ap "thm" [a0 "nil", ap "comb" [ap "comb" [ap "const" [ap "g" [.str "="], ap "tyapp" [ap "g" [.str "fun"], ap "cons" [ap "tyapp" [ap "g" [.str "bool"], a0 "nil"], ap "cons" [ap "tyapp" [ap "g" [.str "fun"], ap "cons" [ap "tyapp" [ap "g" [.str "bool"], a0 "nil"], ap "cons" [ap "tyapp" [ap "g" [.str "bool"], a0 "nil"], a0 "nil"]]], a0 "nil"]]]], ap "comb" [l 6, ap "var" [ap "g" [.str "r"], l 7]]], ap "comb" [ap "comb" [ap "const" [ap "g" [.str "="], ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 7, ap "cons" [ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 7, ap "cons" [ap "tyapp" [ap "g" [.str "bool"], a0 "nil"], a0 "nil"]]], a0 "nil"]]]], ap "comb" [ap "const" [l 2, ap "tyapp" [ap "g" [.str "fun"], ap "cons" [ap "tyapp" [l 0, l 11], ap "cons" [l 7, a0 "nil"]]]], ap "comb" [ap "const" [l 1, ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 7, ap "cons" [ap "tyapp" [l 0, l 11], a0 "nil"]]]], ap "var" [ap "g" [.str "r"], l 7]]]], ap "var" [ap "g" [.str "r"], l 7]]]]],
  ra "hol/new-basic-tydef-same" ["$P", "$rty", "$x", "$op", "$abs", "$rep", "$vs", "$aty"] [pa "tm" [l 0, ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 1, ap "cons" [ap "tyapp" [ap "g" [.str "bool"], a0 "nil"], a0 "nil"]]]], pa "thm" [a0 "nil", ap "comb" [l 0, l 2]], pa "def-typeop-rec" [l 3, ap "td-rec" [l 4, l 5, l 6, l 0, l 1, l 7]]] [ap "thm" [a0 "nil", ap "comb" [ap "comb" [ap "const" [ap "g" [.str "="], ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 7, ap "cons" [ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 7, ap "cons" [ap "tyapp" [ap "g" [.str "bool"], a0 "nil"], a0 "nil"]]], a0 "nil"]]]], ap "comb" [ap "const" [l 4, ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 1, ap "cons" [l 7, a0 "nil"]]]], ap "comb" [ap "const" [l 5, ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 7, ap "cons" [l 1, a0 "nil"]]]], ap "var" [ap "g" [.str "a"], l 7]]]], ap "var" [ap "g" [.str "a"], l 7]]], ap "thm" [a0 "nil", ap "comb" [ap "comb" [ap "const" [ap "g" [.str "="], ap "tyapp" [ap "g" [.str "fun"], ap "cons" [ap "tyapp" [ap "g" [.str "bool"], a0 "nil"], ap "cons" [ap "tyapp" [ap "g" [.str "fun"], ap "cons" [ap "tyapp" [ap "g" [.str "bool"], a0 "nil"], ap "cons" [ap "tyapp" [ap "g" [.str "bool"], a0 "nil"], a0 "nil"]]], a0 "nil"]]]], ap "comb" [l 0, ap "var" [ap "g" [.str "r"], l 1]]], ap "comb" [ap "comb" [ap "const" [ap "g" [.str "="], ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 1, ap "cons" [ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 1, ap "cons" [ap "tyapp" [ap "g" [.str "bool"], a0 "nil"], a0 "nil"]]], a0 "nil"]]]], ap "comb" [ap "const" [l 5, ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 7, ap "cons" [l 1, a0 "nil"]]]], ap "comb" [ap "const" [l 4, ap "tyapp" [ap "g" [.str "fun"], ap "cons" [l 1, ap "cons" [l 7, a0 "nil"]]]], ap "var" [ap "g" [.str "r"], l 1]]]], ap "var" [ap "g" [.str "r"], l 1]]]]],
  ri "hol/export-thm" ["$G", "$P", "$S", ""] [pa "thm" [l 0, l 1], pa "tm" [l 1, ap "tyapp" [ap "g" [.str "bool"], a0 "nil"]], pe 3 (l 2) (pa "tm" [l 3, ap "tyapp" [ap "g" [.str "bool"], a0 "nil"]]), pa "distinct" [l 2], pa "subset-of" [l 0, l 2], pa "subset-of" [l 2, l 0]] [ap "check-export" [l 0, l 2, l 1]],
  ri "name/g" ["$s"] [] [ap "is-name" [ap "g" [l 0]]],
  ri "name/q" ["$s"] [] [ap "is-name" [ap "q" [l 0]]],
  ri "nat/z" [] [] [ap "is-nat" [a0 "z"]],
  ri "nat/s" ["$k"] [pa "is-nat" [l 0]] [ap "is-nat" [ap "s" [l 0]]],
  ri "mem/hit" ["$x", "$r"] [] [ap "mem" [l 0, ap "cons" [l 0, l 1]]],
  ri "mem/tail" ["$x", "$y", "$r"] [pn (l 0) (l 1), pa "mem" [l 0, l 2]] [ap "mem" [l 0, ap "cons" [l 1, l 2]]],
  ri "notin/nil" ["$x"] [] [ap "notin" [l 0, a0 "nil"]],
  ri "notin/cons" ["$x", "$y", "$r"] [pn (l 0) (l 1), pa "notin" [l 0, l 2]] [ap "notin" [l 0, ap "cons" [l 1, l 2]]],
  ri "distinct/nil" [] [] [ap "distinct" [a0 "nil"]],
  ri "distinct/cons" ["$x", "$r"] [pa "notin" [l 0, l 1], pa "distinct" [l 1]] [ap "distinct" [ap "cons" [l 0, l 1]]],
  ri "subset/nil" ["$B"] [] [ap "subset-of" [a0 "nil", l 0]],
  ri "subset/cons" ["$x", "$B", "$r"] [pa "mem" [l 0, l 1], pa "subset-of" [l 2, l 1]] [ap "subset-of" [ap "cons" [l 0, l 2], l 1]],
  ri "singleton/def" ["$x"] [] [ap "singleton-of" [l 0, ap "cons" [l 0, a0 "nil"]]],
  ri "set-add/in" ["$x", "$S"] [pa "mem" [l 0, l 1]] [ap "set-add" [l 0, l 1, l 1]],
  ri "set-add/out" ["$x", "$S"] [pa "notin" [l 0, l 1]] [ap "set-add" [l 0, l 1, ap "cons" [l 0, l 1]]],
  ri "union/nil" ["$B"] [] [ap "union-of" [a0 "nil", l 0, l 0]],
  ri "union/cons" ["$r", "$B", "$U", "$x", "$R"] [pa "union-of" [l 0, l 1, l 2], pa "set-add" [l 3, l 2, l 4]] [ap "union-of" [ap "cons" [l 3, l 0], l 1, l 4]],
  ri "remove/nil" ["$x"] [] [ap "remove-of" [l 0, a0 "nil", a0 "nil"]],
  ri "remove/hit" ["$x", "$r", "$r2"] [pa "remove-of" [l 0, l 1, l 2]] [ap "remove-of" [l 0, ap "cons" [l 0, l 1], l 2]],
  ri "remove/miss" ["$x", "$y", "$r", "$r2"] [pn (l 0) (l 1), pa "remove-of" [l 0, l 2, l 3]] [ap "remove-of" [l 0, ap "cons" [l 1, l 2], ap "cons" [l 1, l 3]]],
  ri "len/nil" [] [] [ap "len" [a0 "nil", a0 "z"]],
  ri "len/cons" ["$r", "$k", "$x"] [pa "len" [l 0, l 1]] [ap "len" [ap "cons" [l 2, l 0], ap "s" [l 1]]],
  ri "map-tv/nil" [] [] [ap "map-tyvar" [a0 "nil", a0 "nil"]],
  ri "map-tv/cons" ["$r", "$ts", "$a"] [pa "map-tyvar" [l 0, l 1]] [ap "map-tyvar" [ap "cons" [l 2, l 0], ap "cons" [ap "tyvar" [l 2], l 1]]],
  ri "lookup/nil" ["$k"] [] [ap "lookup" [a0 "nil", l 0, a0 "miss"]],
  ri "lookup/hit" ["$k", "$v", "$r"] [] [ap "lookup" [ap "cons" [ap "pair" [l 0, l 1], l 2], l 0, ap "hit" [l 1]]],
  ri "lookup/miss" ["$k", "$j", "$r", "$res", "$v"] [pn (l 0) (l 1), pa "lookup" [l 2, l 0, l 3]] [ap "lookup" [ap "cons" [ap "pair" [l 1, l 4], l 2], l 0, l 3]],
  ri "subst/fv" ["$s", "$k"] [] [ap "is-subst" [l 0, ap "fv" [l 1], ap "fv" [l 1]]],
  ri "subst/const" ["$s", "$n", "$T"] [] [ap "is-subst" [l 0, ap "const" [l 1, l 2], ap "const" [l 1, l 2]]],
  ri "subst/var-hit" ["$s", "$n", "$T", "$u"] [pa "lookup" [l 0, ap "var" [l 1, l 2], ap "hit" [l 3]]] [ap "is-subst" [l 0, ap "var" [l 1, l 2], l 3]],
  ri "subst/var-miss" ["$s", "$n", "$T"] [pa "lookup" [l 0, ap "var" [l 1, l 2], a0 "miss"]] [ap "is-subst" [l 0, ap "var" [l 1, l 2], ap "var" [l 1, l 2]]],
  ri "subst/comb" ["$s", "$f", "$f2", "$x", "$x2"] [pa "is-subst" [l 0, l 1, l 2], pa "is-subst" [l 0, l 3, l 4]] [ap "is-subst" [l 0, ap "comb" [l 1, l 3], ap "comb" [l 2, l 4]]],
  ri "subst/abs" ["", "$s", "$b", "$b2", "$T"] [pf 0 [pa "is-subst" [l 1, ap "@apply" [l 2, l 0], ap "@apply" [l 3, l 0]]]] [ap "is-subst" [l 1, ap "abs" [l 4, .lam (ap "@apply" [l 2, bv 0])], ap "abs" [l 4, .lam (ap "@apply" [l 3, bv 0])]]],
  ri "abstract/def" ["", "$v", "$t", "$b"] [pf 0 [pa "is-subst" [ap "cons" [ap "pair" [l 1, l 0], a0 "nil"], l 2, ap "@apply" [l 3, l 0]]]] [ap "is-abstract" [l 1, l 2, .lam (ap "@apply" [l 3, bv 0])]],
  ri "tysub/fv" ["$s", "$k"] [] [ap "is-ty-subst" [l 0, ap "fv" [l 1], ap "fv" [l 1]]],
  ri "tysub/var-hit" ["$s", "$a", "$tau"] [pa "lookup" [l 0, l 1, ap "hit" [l 2]]] [ap "is-ty-subst" [l 0, ap "tyvar" [l 1], l 2]],
  ri "tysub/var-miss" ["$s", "$a"] [pa "lookup" [l 0, l 1, a0 "miss"]] [ap "is-ty-subst" [l 0, ap "tyvar" [l 1], ap "tyvar" [l 1]]],
  ri "tysub/app" ["$s", "$as", "$as2", "$op"] [pa "is-ty-subst-l" [l 0, l 1, l 2]] [ap "is-ty-subst" [l 0, ap "tyapp" [l 3, l 1], ap "tyapp" [l 3, l 2]]],
  ri "tysub-l/nil" ["$s"] [] [ap "is-ty-subst-l" [l 0, a0 "nil", a0 "nil"]],
  ri "tysub-l/cons" ["$s", "$t", "$t2", "$ts", "$ts2"] [pa "is-ty-subst" [l 0, l 1, l 2], pa "is-ty-subst-l" [l 0, l 3, l 4]] [ap "is-ty-subst-l" [l 0, ap "cons" [l 1, l 3], ap "cons" [l 2, l 4]]],
  ri "tysub-tm/fv" ["$s", "$k"] [] [ap "is-ty-subst-tm" [l 0, ap "fv" [l 1], ap "fv" [l 1]]],
  ri "tysub-tm/var" ["$s", "$T", "$T2", "$n"] [pa "is-ty-subst" [l 0, l 1, l 2]] [ap "is-ty-subst-tm" [l 0, ap "var" [l 3, l 1], ap "var" [l 3, l 2]]],
  ri "tysub-tm/const" ["$s", "$T", "$T2", "$n"] [pa "is-ty-subst" [l 0, l 1, l 2]] [ap "is-ty-subst-tm" [l 0, ap "const" [l 3, l 1], ap "const" [l 3, l 2]]],
  ri "tysub-tm/comb" ["$s", "$f", "$f2", "$x", "$x2"] [pa "is-ty-subst-tm" [l 0, l 1, l 2], pa "is-ty-subst-tm" [l 0, l 3, l 4]] [ap "is-ty-subst-tm" [l 0, ap "comb" [l 1, l 3], ap "comb" [l 2, l 4]]],
  ri "tysub-tm/abs" ["$s", "$T", "$T2", "", "$b", "$b2"] [pa "is-ty-subst" [l 0, l 1, l 2], pf 3 [pa "is-ty-subst-tm" [l 0, ap "@apply" [l 4, l 3], ap "@apply" [l 5, l 3]]]] [ap "is-ty-subst-tm" [l 0, ap "abs" [l 1, .lam (ap "@apply" [l 4, bv 0])], ap "abs" [l 2, .lam (ap "@apply" [l 5, bv 0])]]],
  ri "sch-sub/body" ["$s", "$T", "$T2"] [pa "is-ty-subst" [l 0, l 1, l 2]] [ap "sch-subst" [l 0, ap "sch-body" [l 1], ap "sch-body" [l 2]]],
  ri "sch-sub/lam" ["", "$s", "$b", "$b2"] [pf 0 [pa "sch-subst" [l 1, ap "@apply" [l 2, l 0], ap "@apply" [l 3, l 0]]]] [ap "sch-subst" [l 1, ap "sch-lam" [.lam (ap "@apply" [l 2, bv 0])], ap "sch-lam" [.lam (ap "@apply" [l 3, bv 0])]]],
  ri "mk-sch/nil" ["$T"] [] [ap "mk-sch" [a0 "nil", l 0, ap "sch-body" [l 0]]],
  ri "mk-sch/cons" ["$as", "$T", "$in", "", "$a", "$s"] [pa "mk-sch" [l 0, l 1, l 2], pf 3 [pa "sch-subst" [ap "cons" [ap "pair" [l 4, l 3], a0 "nil"], l 2, ap "@apply" [l 5, l 3]]]] [ap "mk-sch" [ap "cons" [l 4, l 0], l 1, ap "sch-lam" [.lam (ap "@apply" [l 5, bv 0])]]],
  ri "sch/step" ["$t", "$s", "$ts", "$out"] [pa "ty" [l 0], pa "inst-scheme" [ap "@apply" [l 1, l 0], l 2, l 3]] [ap "inst-scheme" [ap "sch-lam" [.lam (ap "@apply" [l 1, bv 0])], ap "cons" [l 0, l 2], l 3]],
  ri "sch/done" ["$T"] [] [ap "inst-scheme" [ap "sch-body" [l 0], a0 "nil", l 0]],
  ri "nfv/fv" ["$v", "$k"] [] [ap "nfv" [l 0, ap "fv" [l 1]]],
  ri "nfv/const" ["$v", "$n", "$T"] [] [ap "nfv" [l 0, ap "const" [l 1, l 2]]],
  ri "nfv/var" ["$v", "$n", "$T"] [pn (l 0) (ap "var" [l 1, l 2])] [ap "nfv" [l 0, ap "var" [l 1, l 2]]],
  ri "nfv/comb" ["$v", "$f", "$x"] [pa "nfv" [l 0, l 1], pa "nfv" [l 0, l 2]] [ap "nfv" [l 0, ap "comb" [l 1, l 2]]],
  ri "nfv/abs" ["", "$v", "$b", "$T"] [pf 0 [pa "nfv" [l 1, ap "@apply" [l 2, l 0]]]] [ap "nfv" [l 1, ap "abs" [l 3, .lam (ap "@apply" [l 2, bv 0])]]],
  ri "abs-from/nil" ["$v"] [] [ap "absent-from" [l 0, a0 "nil"]],
  ri "abs-from/cons" ["$v", "$h", "$hs"] [pa "nfv" [l 0, l 1], pa "absent-from" [l 0, l 2]] [ap "absent-from" [l 0, ap "cons" [l 1, l 2]]],
  ri "closed/fv" ["$k"] [] [ap "closed" [ap "fv" [l 0]]],
  ri "closed/const" ["$n", "$T"] [] [ap "closed" [ap "const" [l 0, l 1]]],
  ri "closed/comb" ["$f", "$x"] [pa "closed" [l 0], pa "closed" [l 1]] [ap "closed" [ap "comb" [l 0, l 1]]],
  ri "closed/abs" ["", "$b", "$T"] [pf 0 [pa "closed" [ap "@apply" [l 1, l 0]]]] [ap "closed" [ap "abs" [l 2, .lam (ap "@apply" [l 1, bv 0])]]],
  ri "tyin-ty/var" ["$a", "$al"] [pa "mem" [l 0, l 1]] [ap "tyin-ty" [l 1, ap "tyvar" [l 0]]],
  ri "tyin-ty/app" ["$al", "$as", "$op"] [pa "tyin-l" [l 0, l 1]] [ap "tyin-ty" [l 0, ap "tyapp" [l 2, l 1]]],
  ri "tyin-l/nil" ["$al"] [] [ap "tyin-l" [l 0, a0 "nil"]],
  ri "tyin-l/cons" ["$al", "$t", "$ts"] [pa "tyin-ty" [l 0, l 1], pa "tyin-l" [l 0, l 2]] [ap "tyin-l" [l 0, ap "cons" [l 1, l 2]]],
  ri "tyin-tm/fv" ["$al", "$k"] [] [ap "tyin-tm" [l 0, ap "fv" [l 1]]],
  ri "tyin-tm/var" ["$al", "$T", "$n"] [pa "tyin-ty" [l 0, l 1]] [ap "tyin-tm" [l 0, ap "var" [l 2, l 1]]],
  ri "tyin-tm/const" ["$al", "$T", "$n"] [pa "tyin-ty" [l 0, l 1]] [ap "tyin-tm" [l 0, ap "const" [l 2, l 1]]],
  ri "tyin-tm/comb" ["$al", "$f", "$x"] [pa "tyin-tm" [l 0, l 1], pa "tyin-tm" [l 0, l 2]] [ap "tyin-tm" [l 0, ap "comb" [l 1, l 2]]],
  ri "tyin-tm/abs" ["$al", "$T", "", "$b"] [pa "tyin-ty" [l 0, l 1], pf 2 [pa "tyin-tm" [l 0, ap "@apply" [l 3, l 2]]]] [ap "tyin-tm" [l 0, ap "abs" [l 1, .lam (ap "@apply" [l 3, bv 0])]]],
  ri "tyocc-ty/hit" ["$a"] [] [ap "tyocc-ty" [l 0, ap "tyvar" [l 0]]],
  ri "tyocc-ty/app" ["$a", "$as", "$op"] [pa "tyocc-l" [l 0, l 1]] [ap "tyocc-ty" [l 0, ap "tyapp" [l 2, l 1]]],
  ri "tyocc-l/hd" ["$a", "$t", "$ts"] [pa "tyocc-ty" [l 0, l 1]] [ap "tyocc-l" [l 0, ap "cons" [l 1, l 2]]],
  ri "tyocc-l/tl" ["$a", "$ts", "$t"] [pa "tyocc-l" [l 0, l 1]] [ap "tyocc-l" [l 0, ap "cons" [l 2, l 1]]],
  ri "all-tyty/nil" ["$T"] [] [ap "all-tyocc-ty" [a0 "nil", l 0]],
  ri "all-tyty/cons" ["$a", "$T", "$as"] [pa "tyocc-ty" [l 0, l 1], pa "all-tyocc-ty" [l 2, l 1]] [ap "all-tyocc-ty" [ap "cons" [l 0, l 2], l 1]],
  ri "tyocc-tm/var" ["$a", "$T", "$n"] [pa "tyocc-ty" [l 0, l 1]] [ap "tyocc-tm" [l 0, ap "var" [l 2, l 1]]],
  ri "tyocc-tm/const" ["$a", "$T", "$n"] [pa "tyocc-ty" [l 0, l 1]] [ap "tyocc-tm" [l 0, ap "const" [l 2, l 1]]],
  ri "tyocc-tm/c-l" ["$a", "$f", "$x"] [pa "tyocc-tm" [l 0, l 1]] [ap "tyocc-tm" [l 0, ap "comb" [l 1, l 2]]],
  ri "tyocc-tm/c-r" ["$a", "$x", "$f"] [pa "tyocc-tm" [l 0, l 1]] [ap "tyocc-tm" [l 0, ap "comb" [l 2, l 1]]],
  ri "tyocc-tm/a-ty" ["$a", "$T", "$b"] [pa "tyocc-ty" [l 0, l 1]] [ap "tyocc-tm" [l 0, ap "abs" [l 1, .lam (ap "@apply" [l 2, bv 0])]]],
  ri "tyocc-tm/a-b" ["", "$a", "$b", "$T"] [pf 0 [pa "tyocc-tm" [l 1, ap "@apply" [l 2, l 0]]]] [ap "tyocc-tm" [l 1, ap "abs" [l 3, .lam (ap "@apply" [l 2, bv 0])]]],
  ri "all-tytm/nil" ["$t"] [] [ap "all-tyocc-tm" [a0 "nil", l 0]],
  ri "all-tytm/cons" ["$a", "$t", "$as"] [pa "tyocc-tm" [l 0, l 1], pa "all-tyocc-tm" [l 2, l 1]] [ap "all-tyocc-tm" [ap "cons" [l 0, l 2], l 1]],
  ri "tylist/nil" [] [] [ap "ty-list" [a0 "nil", a0 "z"]],
  ri "tylist/cons" ["$t", "$ts", "$k"] [pa "ty" [l 0], pa "ty-list" [l 1, l 2]] [ap "ty-list" [ap "cons" [l 0, l 1], ap "s" [l 2]]],
  ri "image/nil" ["$s"] [] [ap "image-of" [l 0, a0 "nil", a0 "nil"]],
  ri "image/cons" ["$s", "$h", "$h2", "$r", "$r2", "$R"] [pa "is-subst" [l 0, l 1, l 2], pa "image-of" [l 0, l 3, l 4], pa "set-add" [l 2, l 4, l 5]] [ap "image-of" [l 0, ap "cons" [l 1, l 3], l 5]],
  ri "tyimg/nil" ["$s"] [] [ap "ty-image-of" [l 0, a0 "nil", a0 "nil"]],
  ri "tyimg/cons" ["$s", "$h", "$h2", "$r", "$r2", "$R"] [pa "is-ty-subst-tm" [l 0, l 1, l 2], pa "ty-image-of" [l 0, l 3, l 4], pa "set-add" [l 2, l 4, l 5]] [ap "ty-image-of" [l 0, ap "cons" [l 1, l 3], l 5]]
]

-- Executable structural-equality check against the verbatim `holLightKernelBody` (190 entries,
-- 120 rules, zero bytes rewritten). Whole-file `readFile holLightKernelText` awaits the single
-- `:fields (fields (bind Sch))` update in `signature` line 114.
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

#guard match readFile holLightKernelBody with
  | .ok es =>
      match decodeRules (.spine "cons" "nil") es with
      | some rs => rs.length == 120 && paperRuleListBeq rs holLightRules
      | none => false
  | .error _ => false

/-- Kernel check: `holLightRules` has 120 rules (`113` `infer`, `7` `admit`). -/
theorem holLightRules_counts :
    holLightRules.length = 120 ∧
      (holLightRules.filter (·.kind == .infer)).length = 113 ∧
      (holLightRules.filter (·.kind == .admit)).length = 7 := by
  decide +kernel

/-! ## `LogicalFramework` derivability over `OwnerEnv ds` and 1-to-1 `HOLPres.holRules` instances -/

/-- The canonical empty-frame HOL Light `LogicalFramework` derivability predicate with arbitrary
    authorized hypothesis atoms `grants` and finite cited data atoms `(given t)`. -/
def LFProvable (ds : List OwnerDecl) (grants : List Tm) (j : Tm) : Prop :=
  ∃ data : List Tm,
    Derivable (presOf (OwnerEnv ds) ⟨0, []⟩) (grants ++ data.map givenTm) j

theorem LFProvable.literal (ds : List OwnerDecl) (grants : List Tm) (t : Tm) :
    LFProvable ds grants (givenTm t) :=
  ⟨[t], .hyp (by simp)⟩

theorem LFProvable.grant {ds : List OwnerDecl} {grants : List Tm} {j : Tm} (hj : j ∈ grants) :
    LFProvable ds grants j :=
  ⟨[], .hyp (List.mem_append_left _ hj)⟩

private theorem derivable_mono {P : Presentation} {hs ks : List P.J} {j : P.J}
    (hsub : ∀ x ∈ hs, x ∈ ks) (d : Derivable P hs j) : Derivable P ks j := by
  induction d with
  | hyp h => exact .hyp (hsub _ h)
  | rule h _ ih => exact .rule h ih

theorem LFProvable.weaken_grants {ds : List OwnerDecl} {g₁ g₂ : List Tm} {j : Tm}
    (hsub : ∀ x ∈ g₁, x ∈ g₂) (h : LFProvable ds g₁ j) : LFProvable ds g₂ j := by
  obtain ⟨data, d⟩ := h
  refine ⟨data, derivable_mono (fun x hx => ?_) d⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact List.mem_append_left _ (hsub x hx)
  · exact List.mem_append_right _ hx

private theorem derivable_weaken_env {e₁ e₂ : Env String} {fr : Frame} {hs : List Tm}
    (hext : ∀ n r, e₁ n = some r → e₂ n = some r) :
    ∀ {j : Tm}, Derivable (presOf e₁ fr) hs j → Derivable (presOf e₂ fr) hs j
  | _, .hyp hm => .hyp hm
  | _, .rule (r := r) (a := a) hinst kids => by
      cases hr : e₁ r with
      | none => simp [presOf, hr] at hinst
      | some ru =>
          simp only [presOf, hr] at hinst
          exact Derivable.rule (P := presOf e₂ fr) (r := r) (a := a)
            (by simp [presOf, hext r ru hr, hinst])
            (fun p hp hs => derivable_weaken_env hext (kids p hp hs))

theorem LFProvable.weaken_decls {ds ds' : List OwnerDecl} {grants : List Tm} {j : Tm}
    (hext : ∀ n r, OwnerEnv ds n = some r → OwnerEnv ds' n = some r)
    (h : LFProvable ds grants j) : LFProvable ds' grants j :=
  let ⟨data, d⟩ := h
  ⟨data, derivable_weaken_env hext d⟩

theorem LFProvable.pool {ds : List OwnerDecl} {grants : List Tm} :
    ∀ js : List Tm, (∀ j ∈ js, LFProvable ds grants j) →
      ∃ data : List Tm, ∀ j ∈ js,
        Derivable (presOf (OwnerEnv ds) ⟨0, []⟩) (grants ++ data.map givenTm) j
  | [], _ => ⟨[], fun _ h => nomatch h⟩
  | j :: js, h => by
      obtain ⟨d₁, hd₁⟩ := h j List.mem_cons_self
      obtain ⟨d₂, hd₂⟩ := LFProvable.pool js (fun x hx => h x (List.mem_cons_of_mem _ hx))
      refine ⟨d₁ ++ d₂, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact derivable_mono (fun y hy => by
          simp only [List.map_append, List.mem_append] at hy ⊢; tauto) hd₁
      · exact derivable_mono (fun y hy => by
          simp only [List.map_append, List.mem_append] at hy ⊢; tauto) (hd₂ x hx)

theorem LFProvable.step {ds : List OwnerDecl} {grants : List Tm} {name : String} {ru : Rule}
    {args ps : List Tm} {j : Tm}
    (hlook : OwnerEnv ds name = some ru)
    (hinst : ru.instance ⟨0, []⟩ args = some (ps, j))
    (hkids : ∀ x ∈ ps, LFProvable ds grants x) :
    LFProvable ds grants j := by
  obtain ⟨data, ready⟩ := LFProvable.pool ps hkids
  exact ⟨data, .rule (r := name) (a := args) (by simpa only [presOf, hlook] using hinst)
    (fun x hx _ => ready x hx)⟩

section HolPresInstances

private theorem base_lookup_tyVar (ds : List OwnerDecl) :
    OwnerEnv ds "hol:ty.var" = some tyVarRule := owner_base rfl ds
private theorem base_lookup_tyBool (ds : List OwnerDecl) :
    OwnerEnv ds "hol:ty.bool" = some (newTypeRule "bool" 0) := owner_base rfl ds
private theorem base_lookup_tyFun (ds : List OwnerDecl) :
    OwnerEnv ds "hol:ty.fun" = some (newTypeRule "fun" 2) := owner_base rfl ds
private theorem base_lookup_tmVar (ds : List OwnerDecl) :
    OwnerEnv ds "hol:tm.var" = some tmVarRule := owner_base rfl ds
private theorem base_lookup_tmComb (ds : List OwnerDecl) :
    OwnerEnv ds "hol:tm.comb" = some tmCombRule := owner_base rfl ds
private theorem base_lookup_tmAbs (ds : List OwnerDecl) :
    OwnerEnv ds "hol:tm.abs" = some tmAbsRule := owner_base rfl ds
private theorem base_lookup_constEq (ds : List OwnerDecl) :
    OwnerEnv ds "hol:const.=" = some (newConstantRule "=" equalitySchema) := owner_base rfl ds
private theorem base_lookup_refl (ds : List OwnerDecl) :
    OwnerEnv ds "hol:REFL" = some reflRule := owner_base rfl ds
private theorem base_lookup_trans (ds : List OwnerDecl) :
    OwnerEnv ds "hol:TRANS" = some transRule := owner_base rfl ds
private theorem base_lookup_mkComb (ds : List OwnerDecl) :
    OwnerEnv ds "hol:MK_COMB" = some mkCombRule := owner_base rfl ds
private theorem base_lookup_abs (ds : List OwnerDecl) :
    OwnerEnv ds "hol:ABS" = some absRule := owner_base rfl ds
private theorem base_lookup_beta (ds : List OwnerDecl) :
    OwnerEnv ds "hol:BETA" = some betaRule := owner_base rfl ds
private theorem base_lookup_assume (ds : List OwnerDecl) :
    OwnerEnv ds "hol:ASSUME" = some assumeRule := owner_base rfl ds
private theorem base_lookup_eqMp (ds : List OwnerDecl) :
    OwnerEnv ds "hol:EQ_MP" = some eqMpRule := owner_base rfl ds
private theorem base_lookup_deduct (ds : List OwnerDecl) :
    OwnerEnv ds "hol:DEDUCT_ANTISYM_RULE" = some deductAntisymRule := owner_base rfl ds
private theorem base_lookup_inst (ds : List OwnerDecl) :
    OwnerEnv ds "hol:INST" = some instRule := owner_base rfl ds
private theorem base_lookup_instPair (ds : List OwnerDecl) :
    OwnerEnv ds "hol:inst-pair" = some instPairRule := owner_base rfl ds
private theorem base_lookup_instType (ds : List OwnerDecl) :
    OwnerEnv ds "hol:INST_TYPE" = some instTypeRule := owner_base rfl ds
private theorem base_lookup_typePair (ds : List OwnerDecl) :
    OwnerEnv ds "hol:type-pair" = some typePairRule := owner_base rfl ds

private theorem tyVar_inst (s : String) :
    tyVarRule.instance ⟨0, []⟩ [str s] =
      some ([givenTm (str s)], jd "hol.ty" [tyvarT s]) := by
  simp [tyVarRule, Rule.instance, Rule.kinds, Premise.kind, instKinds, instAll, substOf,
    givenPat, stringK, tyJ, tyvarP, pv, pex, pjd, psym, pflds, TreePat.inst, TreePatFields.inst,
    atomKindOk, isStrAtom, givenTm, jd, tyvarT, ex, flds, sym, str]

private theorem tmVar_inst (s : String) (a : Tm) :
    tmVarRule.instance ⟨0, []⟩ [str s, a] =
      some ([givenTm (str s), jd "hol.ty" [a]], jd "hol.tm" [varT s a, a]) := by
  simp [tmVarRule, Rule.instance, Rule.kinds, Premise.kind, instKinds, instAll, substOf,
    givenPat, stringK, tyJ, tmJ, varP, pv, pex, pjd, psym, pflds, TreePat.inst, TreePatFields.inst,
    atomKindOk, isStrAtom, givenTm, jd, varT, ex, flds, sym, str]

private theorem tmComb_inst (f x a b : Tm) :
    tmCombRule.instance ⟨0, []⟩ [f, x, a, b] =
      some ([jd "hol.tm" [f, funT a b], jd "hol.tm" [x, a]], jd "hol.tm" [combT f x, b]) := rfl

private theorem tmAbs_inst {s : String} {a t b u : Tm}
    (ha : abstractVal (varT s a) t = some u) :
    tmAbsRule.instance ⟨0, []⟩ [str s, a, t, b, u] =
      some ([jd "hol.tm" [varT s a, a], jd "hol.tm" [t, b]],
        jd "hol.tm" [bnd a u, funT a b]) := by
  simp only [varT, ex, flds, sym, str] at ha
  simp [tmAbsRule, Rule.instance, Rule.kinds, Premise.kind, instKinds, instAll, substOf,
    tmJ, varP, funP, tyappP, pbnd, pv, pex, pjd, psym, pstr, pflds, TreePat.inst,
    TreePatFields.inst, jd, varT, funT, tyappT, bnd, ex, flds, sym, str, ha]

private theorem abs_inst {g b s t a s₂ t₂ : Tm} {n : String}
    (habs : absentOk (varT n a) g = true)
    (hs : abstractVal (varT n a) s = some s₂)
    (ht : abstractVal (varT n a) t = some t₂) :
    absRule.instance ⟨0, []⟩ [g, b, s, t, str n, a, s₂, t₂] =
      some ([jd "hol.thm" [g, eqT b s t], jd "hol.tm" [varT n a, a]],
        jd "hol.thm" [g, eqT (funT a b) (bnd a s₂) (bnd a t₂)]) := by
  simp only [varT, ex, flds, sym, str] at habs hs ht
  simp [absRule, Rule.instance, Rule.kinds, Premise.kind, instKinds, instAll, substOf,
    thmJ, tmJ, varP, eqP, eqTyP, combP, constP, funP, tyappP, boolP, pbnd, pv, pex, pjd, psym,
    pstr, pflds, TreePat.inst, TreePatFields.inst, jd, varT, eqT, combT, constT, funT, tyappT,
    boolT, bnd, ex, flds, sym, str, habs, hs, ht]

private theorem beta_inst {a u b r : Tm} {n : String}
    (ho : openVal u (varT n a) = some r) :
    betaRule.instance ⟨0, []⟩ [a, u, str n, b, r] =
      some ([jd "hol.tm" [combT (bnd a u) (varT n a), b]],
        jd "hol.thm" [setT [], eqT b (combT (bnd a u) (varT n a)) r]) := by
  simp only [varT, ex, flds, sym, str] at ho
  simp [betaRule, Rule.instance, Rule.kinds, Premise.kind, instKinds, instAll, substOf,
    thmJ, tmJ, varP, eqP, eqTyP, combP, constP, funP, tyappP, boolP, pbnd, emptyP, setP, pv,
    pex, pjd, psym, pstr, pflds, TreePat.inst, TreePatFields.inst, jd, varT, eqT, combT, constT,
    funT, tyappT, boolT, bnd, setT, ex, flds, sym, str, ho]

private theorem instPair_inst (n : String) (a u : Tm) :
    instPairRule.instance ⟨0, []⟩ [str n, a, u] =
      some ([jd "hol.tm" [varT n a, a], jd "hol.tm" [u, a]],
        jd "hol.inst-pair" [ex [varT n a, u]]) := rfl

private theorem typePair_inst (n : String) (tau : Tm) :
    typePairRule.instance ⟨0, []⟩ [str n, tau] =
      some ([jd "hol.ty" [tyvarT n], jd "hol.ty" [tau]],
        jd "hol.type-pair" [ex [tyvarT n, tau]]) := rfl

private theorem mapM_some_eq {α β : Type} (f : α → β) :
    ∀ xs : List α, xs.mapM (fun x => (some (f x) : Option β)) = some (xs.map f)
  | [] => rfl
  | x :: xs => by rw [List.mapM_cons, mapM_some_eq f xs]; rfl

private theorem mapM_each_jd (tag : String) (σ : Subst Nat Tm) (es : List Tm) :
    es.mapM (fun e => (pjd tag [pv 5]).inst (updS σ 5 e)) =
      some (es.map fun e => jd tag [e]) := by
  have hfn : (fun e => (pjd tag [pv 5]).inst (updS σ 5 e)) = (fun e => some (jd tag [e])) := by
    funext e
    simp [pjd, pex, psym, pflds, pv, TreePat.inst, TreePatFields.inst, updS, jd, ex, sym, flds]
  rw [hfn, mapM_some_eq]

private theorem inst_inst {g p g₂ p₂ : Tm} {es : List Tm}
    (himg : imageOfOk g₂ (ex es) g = true)
    (hsub : substVal (ex es) p = some p₂) :
    instRule.instance ⟨0, []⟩ [g, p, ex es, g₂, p₂] =
      some (jd "hol.thm" [g, p] :: givenTm (ex es) ::
        (es.map (fun e => jd "hol.inst-pair" [e]) ++ [givenTm g₂]),
        jd "hol.thm" [g₂, p₂]) := by
  let σ := substOf [g, p, ex es, g₂, p₂]
  have hs0 : σ 0 = some g := rfl
  have hs1 : σ 1 = some p := rfl
  have hs2 : σ 2 = some (ex es) := rfl
  have hs3 : σ 3 = some g₂ := rfl
  have hs4 : σ 4 = some p₂ := rfl
  have heach : eachJudgments (ex es) 5 (pjd "hol.inst-pair" [pv 5]) σ =
      some (es.map fun e => jd "hol.inst-pair" [e]) := by
    simp only [eachJudgments, listElems_ex, Option.bind_some, mapM_each_jd]
  have hpv0 : (pv 0).inst σ = some g := rfl
  have hpv1 : (pv 1).inst σ = some p := rfl
  have hpv2 : (pv 2).inst σ = some (ex es) := rfl
  have hpv3 : (pv 3).inst σ = some g₂ := rfl
  have hpv4 : (pv 4).inst σ = some p₂ := rfl
  have h1 : (thmJ (pv 0) (pv 1)).inst σ = some (jd "hol.thm" [g, p]) := by
    simp [thmJ, pjd, pex, psym, pflds, pv, TreePat.inst, TreePatFields.inst, hs0, hs1, jd, ex, sym, flds]
  have h2 : (givenPat (pv 2)).inst σ = some (givenTm (ex es)) := by
    simp [givenPat, pjd, pex, psym, pflds, pv, TreePat.inst, TreePatFields.inst, hs2, givenTm, jd, ex, sym, flds]
  have h3 : (givenPat (pv 3)).inst σ = some (givenTm g₂) := by
    simp [givenPat, pjd, pex, psym, pflds, pv, TreePat.inst, TreePatFields.inst, hs3, givenTm, jd, ex, sym, flds]
  have h4 : (thmJ (pv 3) (pv 4)).inst σ = some (jd "hol.thm" [g₂, p₂]) := by
    simp [thmJ, pjd, pex, psym, pflds, pv, TreePat.inst, TreePatFields.inst, hs3, hs4, jd, ex, sym, flds]
  simp only [instRule, Rule.instance, Rule.kinds, List.length_cons, List.length_nil, ↓reduceIte,
    List.map_cons, List.map_nil, Premise.kind, instKinds, instAll, instPairJ,
    show substOf [g, p, ex es, g₂, p₂] = σ from rfl,
    h1, h2, h3, h4, hpv0, hpv1, hpv2, hpv3, hpv4, heach, himg, hsub,
    Option.bind_some]

private theorem instType_inst {g p g₂ p₂ : Tm} {es : List Tm}
    (himg : imageOfOk g₂ (ex es) g = true)
    (hsub : substVal (ex es) p = some p₂) :
    instTypeRule.instance ⟨0, []⟩ [g, p, ex es, g₂, p₂] =
      some (jd "hol.thm" [g, p] :: givenTm (ex es) ::
        (es.map (fun e => jd "hol.type-pair" [e]) ++ [givenTm g₂]),
        jd "hol.thm" [g₂, p₂]) := by
  let σ := substOf [g, p, ex es, g₂, p₂]
  have hs0 : σ 0 = some g := rfl
  have hs1 : σ 1 = some p := rfl
  have hs2 : σ 2 = some (ex es) := rfl
  have hs3 : σ 3 = some g₂ := rfl
  have hs4 : σ 4 = some p₂ := rfl
  have heach : eachJudgments (ex es) 5 (pjd "hol.type-pair" [pv 5]) σ =
      some (es.map fun e => jd "hol.type-pair" [e]) := by
    simp only [eachJudgments, listElems_ex, Option.bind_some, mapM_each_jd]
  have hpv0 : (pv 0).inst σ = some g := rfl
  have hpv1 : (pv 1).inst σ = some p := rfl
  have hpv2 : (pv 2).inst σ = some (ex es) := rfl
  have hpv3 : (pv 3).inst σ = some g₂ := rfl
  have hpv4 : (pv 4).inst σ = some p₂ := rfl
  have h1 : (thmJ (pv 0) (pv 1)).inst σ = some (jd "hol.thm" [g, p]) := by
    simp [thmJ, pjd, pex, psym, pflds, pv, TreePat.inst, TreePatFields.inst, hs0, hs1, jd, ex, sym, flds]
  have h2 : (givenPat (pv 2)).inst σ = some (givenTm (ex es)) := by
    simp [givenPat, pjd, pex, psym, pflds, pv, TreePat.inst, TreePatFields.inst, hs2, givenTm, jd, ex, sym, flds]
  have h3 : (givenPat (pv 3)).inst σ = some (givenTm g₂) := by
    simp [givenPat, pjd, pex, psym, pflds, pv, TreePat.inst, TreePatFields.inst, hs3, givenTm, jd, ex, sym, flds]
  have h4 : (thmJ (pv 3) (pv 4)).inst σ = some (jd "hol.thm" [g₂, p₂]) := by
    simp [thmJ, pjd, pex, psym, pflds, pv, TreePat.inst, TreePatFields.inst, hs3, hs4, jd, ex, sym, flds]
  simp only [instTypeRule, Rule.instance, Rule.kinds, List.length_cons, List.length_nil, ↓reduceIte,
    List.map_cons, List.map_nil, Premise.kind, instKinds, instAll, typePairJ,
    show substOf [g, p, ex es, g₂, p₂] = σ from rfl,
    h1, h2, h3, h4, hpv0, hpv1, hpv2, hpv3, hpv4, heach, himg, hsub,
    Option.bind_some]

end HolPresInstances

/-! ## Well-formed substitution predicates and the full soundness motive `M` -/

/-- Well-formedness of a decoded term substitution list (covers both `hol/INST` and
    `abstract/def`). -/
def TermSubstWf (ps : List (TTerm × TTerm)) : Prop :=
  ∀ p ∈ ps,
    (∃ vn vty, p.1 = .app "var" [vn, vty] ∧ locallyClosed 0 vn = true ∧ isHolTy vty = true) ∧
    isHolTm p.2 = true ∧ locallyClosed 0 p.2 = true

/-- Well-formedness of a decoded open type substitution list (covers both `hol/INST_TYPE` and
    `mk-sch/cons`). -/
def TySubstWf (ps : List (TTerm × TTerm)) : Prop :=
  ∀ p ∈ ps,
    locallyClosed 0 p.1 = true ∧ isOpenHolTy p.2 = true ∧ locallyClosed 0 p.2 = true

/-- Well-formedness of a decoded closed type substitution list (`hol/INST_TYPE`). -/
def ClosedTySubstWf (ps : List (TTerm × TTerm)) : Prop :=
  ∀ p ∈ ps, locallyClosed 0 p.1 = true ∧ isHolTy p.2 = true

theorem ClosedTySubstWf.toTySubstWf {ps : List (TTerm × TTerm)} (h : ClosedTySubstWf ps) :
    TySubstWf ps :=
  fun p hp => ⟨(h p hp).1, isHolTy_to_open (h p hp).2, (isHolTy_props (h p hp).2).1⟩

protected def lfTermPairs (ps : List (TTerm × TTerm)) : List (Tm × Tm) :=
  ps.map fun p => (toLFTm p.1, toLFTm p.2)
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.HOLLightKernelSoundness (lfTermPairs)

protected def lfTypePairs (ps : List (TTerm × TTerm)) : List (Tm × Tm) :=
  ps.map fun p => (tyvarT (encTag p.1), toLFTy p.2)
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.HOLLightKernelSoundness (lfTypePairs)

protected def pairSpine (ps : List (TTerm × TTerm)) : List TTerm :=
  ps.map fun p => .app "pair" [p.1, p.2]
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.HOLLightKernelSoundness (pairSpine)

protected def eqTTerm (a s t : TTerm) : TTerm :=
  .app "comb" [.app "comb" [.app "const" [.app "g" [.str "="],
    .app "tyapp" [.app "g" [.str "fun"], .app "cons" [a, .app "cons" [
      .app "tyapp" [.app "g" [.str "fun"], .app "cons" [a, .app "cons" [
        .app "tyapp" [.app "g" [.str "bool"], .app "nil" []], .app "nil" []]]],
      .app "nil" []]]]], s], t]
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.HOLLightKernelSoundness (eqTTerm)

/-- Complete semantic invariant `M ds grants : TTerm → Prop` covering all 5 core judgments,
    4 sealed store predicates, the Part 4 export check, and all 20+ Part 5 helper predicates
    with exact mathematical content (zero unproved helpers, zero placeholder `True` clauses). -/
def M (ds : List OwnerDecl) (grants : List Tm) : TTerm → Prop
  | .app f args =>
      match f with
      -- Part 1–2 core judgments
      | "ty" => match args with
          | [t] => isHolTy t = true ∧ LFProvable ds grants (jd "hol.ty" [toLFTy t])
          | _ => False
      | "tm" => match args with
          | [m, t] =>
              isHolTm m = true ∧ locallyClosed 0 m = true ∧ isHolTy t = true ∧
              LFProvable ds grants (jd "hol.tm" [toLFTm m, toLFTy t])
          | _ => False
      | "thm" => match args with
          | [g, p] =>
              (∃ gs, spineList? g = some gs ∧
                ∀ h ∈ gs, isHolTm h = true ∧ locallyClosed 0 h = true) ∧
              isHolTm p = true ∧ locallyClosed 0 p = true ∧
              LFProvable ds grants (jd "hol.thm" [toLFSet g, toLFTm p])
          | _ => False
      | "inst-pair" => match args with
          | [e] =>
              ∃ n a u, e = .app "pair" [.app "var" [.app "g" [n], a], u] ∧
                locallyClosed 0 n = true ∧ isHolTy a = true ∧
                isHolTm u = true ∧ locallyClosed 0 u = true ∧
                LFProvable ds grants (jd "hol.inst-pair" [toLFInstPair e])
          | _ => False
      | "type-pair" => match args with
          | [e] =>
              ∃ a tau, e = .app "pair" [a, tau] ∧
                locallyClosed 0 a = true ∧ isHolTy tau = true ∧
                LFProvable ds grants (jd "hol.type-pair" [toLFTypePair e])
          | _ => False
      -- Sealed signature & definition store predicates (Part 3 / Part 6)
      | "tyop-arity" => match args with
          | [op, k] =>
              ∃ ar : Nat, unaryNat? k = some ar ∧ locallyClosed 0 op = true ∧
                OwnerEnv ds ("hol:ty." ++ encTag op) = some (newTypeRule (encTag op) ar)
          | _ => False
      | "const-scheme" => match args with
          | [c, sch] =>
              locallyClosed 0 c = true ∧ isHolSch sch = true ∧ locallyClosed 0 sch = true ∧
              ∀ (ds' : List OwnerDecl) (grants' : List Tm),
                (∀ n r, OwnerEnv ds n = some r → OwnerEnv ds' n = some r) →
                (∀ x ∈ grants, x ∈ grants') →
                ∀ (ts out : TTerm) (l : List TTerm),
                  spineList? ts = some l →
                  (∀ a ∈ l, isHolTy a = true ∧ LFProvable ds' grants' (jd "hol.ty" [toLFTy a])) →
                  isHolTy out = true →
                  LFProvable ds' grants' (jd "hol.ty" [toLFTy out]) →
                  instLFSch (toLFSch sch) (l.map toLFTy) = some (toLFTy out) →
                  LFProvable ds' grants' (jd "hol.tm" [constT (encTag c) (toLFTy out), toLFTy out])
          | _ => False
      | "def-const-rec" => match args with
          | [c, .app "def-rec" [rhs, ty]] =>
              locallyClosed 0 c = true ∧ isHolTy ty = true ∧
              isHolTm rhs = true ∧ locallyClosed 0 rhs = true ∧
              LFProvable ds grants
                (jd "hol.thm" [setT [], eqT (toLFTy ty) (constT (encTag c) (toLFTy ty)) (toLFTm rhs)])
          | _ => False
      | "def-typeop-rec" => match args with
          | [op, .app "td-rec" [absN, repN, _, P, rty, aty]] =>
              locallyClosed 0 op = true ∧ locallyClosed 0 absN = true ∧ locallyClosed 0 repN = true ∧
              isHolTm P = true ∧ locallyClosed 0 P = true ∧ isHolTy rty = true ∧ isHolTy aty = true ∧
              LFProvable ds grants
                (jd "hol.thm" [setT [],
                  eqT (toLFTy aty)
                    (combT (constT (encTag absN) (funT (toLFTy rty) (toLFTy aty)))
                      (combT (constT (encTag repN) (funT (toLFTy aty) (toLFTy rty)))
                        (varT "a" (toLFTy aty))))
                    (varT "a" (toLFTy aty))]) ∧
              LFProvable ds grants
                (jd "hol.thm" [setT [],
                  eqT boolT
                    (combT (toLFTm P) (varT "r" (toLFTy rty)))
                    (eqT (toLFTy rty)
                      (combT (constT (encTag repN) (funT (toLFTy aty) (toLFTy rty)))
                        (combT (constT (encTag absN) (funT (toLFTy rty) (toLFTy aty)))
                          (varT "r" (toLFTy rty))))
                      (varT "r" (toLFTy rty)))])
          | _ => False
      -- Part 4 export verification
      | "check-export" => match args with
          | [g, s, p] =>
              (∃ gs ss, spineList? g = some gs ∧ spineList? s = some ss ∧ ss.Nodup ∧
                (∀ x, x ∈ gs ↔ x ∈ ss) ∧
                (∀ h ∈ ss, isHolTm h = true ∧ locallyClosed 0 h = true ∧
                  LFProvable ds grants (jd "hol.tm" [toLFTm h, boolT]))) ∧
              isHolTm p = true ∧ locallyClosed 0 p = true ∧
              LFProvable ds grants (jd "hol.tm" [toLFTm p, boolT]) ∧
              LFProvable ds grants (jd "hol.thm" [toLFSet g, toLFTm p])
          | _ => False
      -- Part 5a helpers: names, unary nats, lists, finite sets, association lookup
      | "is-name" => match args with
          | [n] => locallyClosed 0 n = true ∧ ∃ s, n = .app "g" [s] ∨ n = .app "q" [s]
          | _ => False
      | "is-nat" => match args with
          | [k] => ∃ m : Nat, unaryNat? k = some m
          | _ => False
      | "mem" => match args with
          | [x, xs] => ∀ l, spineList? xs = some l → x ∈ l
          | _ => False
      | "notin" => match args with
          | [x, xs] => ∃ l, spineList? xs = some l ∧ x ∉ l
          | _ => False
      | "distinct" => match args with
          | [xs] => ∃ l, spineList? xs = some l ∧ l.Nodup
          | _ => False
      | "subset-of" => match args with
          | [a, b] => ∃ la, spineList? a = some la ∧ ∀ lb, spineList? b = some lb → ∀ x ∈ la, x ∈ lb
          | _ => False
      | "singleton-of" => match args with
          | [x, s] => s = .app "cons" [x, .app "nil" []]
          | _ => False
      | "set-add" => match args with
          | [x, s, r] =>
              ∀ ls, spineList? s = some ls →
                ∃ lr, spineList? r = some lr ∧ ∀ m, m ∈ lr ↔ m = x ∨ m ∈ ls
          | _ => False
      | "union-of" => match args with
          | [a, b, u] =>
              ∃ la, spineList? a = some la ∧
                ∀ lb, spineList? b = some lb →
                  ∃ lu, spineList? u = some lu ∧ ∀ m, m ∈ lu ↔ m ∈ la ∨ m ∈ lb
          | _ => False
      | "remove-of" => match args with
          | [x, s, r] =>
              ∃ ls lr, spineList? s = some ls ∧ spineList? r = some lr ∧
                ∀ m, m ∈ lr ↔ m ∈ ls ∧ m ≠ x
          | _ => False
      | "len" => match args with
          | [xs, k] => ∃ l, spineList? xs = some l ∧ unaryNat? k = some l.length
          | _ => False
      | "map-tyvar" => match args with
          | [xs, ts] =>
              ∃ l, spineList? xs = some l ∧
                spineList? ts = some (l.map fun a => .app "tyvar" [a])
          | _ => False
      | "lookup" => match args with
          | [s, k, res] =>
              ∀ ps : List (TTerm × TTerm), spineList? s = some (pairSpine ps) →
                (res = .app "miss" [] ∧ (ps.find? fun p => decide (p.1 = k)) = none) ∨
                (∃ v, res = .app "hit" [v] ∧
                  (ps.find? fun p => decide (p.1 = k)).map Prod.snd = some v)
          | _ => False
      -- Part 5b helpers: capture-avoiding term substitution & abstraction
      | "is-subst" => match args with
          | [s, t, u] =>
              ∀ ps : List (TTerm × TTerm), TermSubstWf ps → spineList? s = some (pairSpine ps) →
                isHolTm t = true → locallyClosed 0 t = true →
                isHolTm u = true ∧ locallyClosed 0 u = true ∧
                (∀ m ∈ tmTagNames u, m ∈ tmTagNames t ∨ ∃ p ∈ ps, m ∈ tmTagNames p.2) ∧
                toLFTm u = substT (lfTermPairs ps) (toLFTm t)
          | _ => False
      | "is-abstract" => match args with
          | [v, t, u] =>
              ∀ vn vty, v = .app "var" [vn, vty] →
                locallyClosed 0 vn = true → isHolTy vty = true →
                isHolTm t = true → locallyClosed 0 t = true →
                ∃ b, u = .lam b ∧ isHolTm b = true ∧ locallyClosed 1 b = true ∧
                  toLFTm b = abstractT (toLFTm v) (toLFTm t)
          | _ => False
      -- Part 5c helpers: capture-avoiding type substitution & polymorphic schemes
      | "is-ty-subst" => match args with
          | [s, t, u] =>
              ∀ ps : List (TTerm × TTerm), TySubstWf ps → spineList? s = some (pairSpine ps) →
                isOpenHolTy t = true → locallyClosed 0 t = true →
                isOpenHolTy u = true ∧ locallyClosed 0 u = true ∧
                (isHolTy t = true → (∀ p ∈ ps, isHolTy p.2 = true) → isHolTy u = true) ∧
                (∀ m ∈ tyTagNames u, m ∈ tyTagNames t ∨ ∃ p ∈ ps, m ∈ tyTagNames p.2) ∧
                toLFTy u = substT (lfTypePairs ps) (toLFTy t)
          | _ => False
      | "is-ty-subst-l" => match args with
          | [s, ts, us] =>
              ∀ ps : List (TTerm × TTerm), TySubstWf ps → spineList? s = some (pairSpine ps) →
                isOpenHolTySpine ts = true → locallyClosed 0 ts = true →
                isOpenHolTySpine us = true ∧ locallyClosed 0 us = true ∧
                (isHolTySpine ts = true → (∀ p ∈ ps, isHolTy p.2 = true) → isHolTySpine us = true) ∧
                (∀ m ∈ tySpineTagNames us, m ∈ tySpineTagNames ts ∨ ∃ p ∈ ps, m ∈ tyTagNames p.2) ∧
                ∃ ks ks', toLFTySpine ts = some ks ∧ toLFTySpine us = some ks' ∧
                  ks' = ks.map (substT (lfTypePairs ps))
          | _ => False
      | "is-ty-subst-tm" => match args with
          | [s, t, u] =>
              ∀ ps : List (TTerm × TTerm), ClosedTySubstWf ps → spineList? s = some (pairSpine ps) →
                isHolTm t = true → locallyClosed 0 t = true →
                isHolTm u = true ∧ locallyClosed 0 u = true ∧
                (∀ m ∈ tmTagNames u, m ∈ tmTagNames t ∨ ∃ p ∈ ps, m ∈ tyTagNames p.2) ∧
                toLFTm u = substT (lfTypePairs ps) (toLFTm t)
          | _ => False
      | "sch-subst" => match args with
          | [s, sc, sc2] =>
              ∀ ps : List (TTerm × TTerm), TySubstWf ps → spineList? s = some (pairSpine ps) →
                isHolSch sc = true → locallyClosed 0 sc = true →
                isHolSch sc2 = true ∧ locallyClosed 0 sc2 = true ∧
                (∀ m ∈ schTagNames sc2, m ∈ schTagNames sc ∨ ∃ p ∈ ps, m ∈ tyTagNames p.2) ∧
                toLFSch sc2 = substT (lfTypePairs ps) (toLFSch sc)
          | _ => False
      | "mk-sch" => match args with
          | [vs, ty, sch] =>
              ∀ l, spineList? vs = some l → (∀ a ∈ l, locallyClosed 0 a = true) → isHolTy ty = true →
                isHolSch sch = true ∧ locallyClosed 0 sch = true ∧
                toLFSch sch = mkLFSch l (toLFTy ty)
          | _ => False
      | "inst-scheme" => match args with
          | [sch, ts, out] =>
              ∃ l, spineList? ts = some l ∧
                (∀ a ∈ l, isHolTy a = true ∧ LFProvable ds grants (jd "hol.ty" [toLFTy a])) ∧
                (isHolSch sch = true → locallyClosed 0 sch = true →
                  instLFSch (toLFSch sch) (l.map toLFTy) = some (toLFTy out))
          | _ => False
      -- Part 5d helpers: free-variable absence & closedness
      | "nfv" => match args with
          | [v, t] =>
              ∀ vn vty, v = .app "var" [vn, vty] →
                locallyClosed 0 vn = true → isHolTy vty = true →
                isHolTm t = true → locallyClosed 0 t = true →
                occursIn (toLFTm v) (toLFTm t) = false
          | _ => False
      | "absent-from" => match args with
          | [v, g] =>
              ∃ gs, spineList? g = some gs ∧
                ∀ vn vty, v = .app "var" [vn, vty] →
                  locallyClosed 0 vn = true → isHolTy vty = true →
                  (∀ h ∈ gs, isHolTm h = true ∧ locallyClosed 0 h = true) →
                  ∀ h ∈ gs, occursIn (toLFTm v) (toLFTm h) = false
          | _ => False
      | "closed" => match args with
          | [t] =>
              isHolTm t = true → locallyClosed 0 t = true →
              ∀ vn vty, Term.supportedAt 0 vty = true → occursIn (varT vn vty) (toLFTm t) = false
          | _ => False
      -- Part 5e helpers: type-variable containment & occurrence (`FTV`)
      | "tyin-ty" => match args with
          | [al, ty] =>
              ∀ l, spineList? al = some l → isHolTy ty = true →
                ∀ a, occursIn (tyvarT (encTag a)) (toLFTy ty) = true → a ∈ l
          | _ => False
      | "tyin-l" => match args with
          | [al, ts] =>
              ∀ l, spineList? al = some l → isHolTySpine ts = true →
                ∀ ks, toLFTySpine ts = some ks →
                  ∀ a, occursFields (tyvarT (encTag a)) 0 (flds ks) = true → a ∈ l
          | _ => False
      | "tyin-tm" => match args with
          | [al, t] =>
              ∀ l, spineList? al = some l → isHolTm t = true →
                ∀ a, occursIn (tyvarT (encTag a)) (toLFTm t) = true → a ∈ l
          | _ => False
      | "tyocc-ty" => match args with
          | [a, ty] => isHolTy ty = true → occursIn (tyvarT (encTag a)) (toLFTy ty) = true
          | _ => False
      | "tyocc-l" => match args with
          | [a, ts] =>
              isHolTySpine ts = true → ∀ ks, toLFTySpine ts = some ks →
                occursFields (tyvarT (encTag a)) 0 (flds ks) = true
          | _ => False
      | "all-tyocc-ty" => match args with
          | [as, ty] =>
              ∃ l, spineList? as = some l ∧
                (isHolTy ty = true → ∀ a ∈ l, occursIn (tyvarT (encTag a)) (toLFTy ty) = true)
          | _ => False
      | "tyocc-tm" => match args with
          | [a, t] => isHolTm t = true → occursIn (tyvarT (encTag a)) (toLFTm t) = true
          | _ => False
      | "all-tyocc-tm" => match args with
          | [as, t] =>
              ∃ l, spineList? as = some l ∧
                (isHolTm t = true → ∀ a ∈ l, occursIn (tyvarT (encTag a)) (toLFTm t) = true)
          | _ => False
      -- Part 5f helpers: arity-checked type lists & substitution images
      | "ty-list" => match args with
          | [ts, k] =>
              ∃ l, spineList? ts = some l ∧ unaryNat? k = some l.length ∧
                ∀ a ∈ l, isHolTy a = true ∧ LFProvable ds grants (jd "hol.ty" [toLFTy a])
          | _ => False
      | "image-of" => match args with
          | [s, g, g2] =>
              ∀ ps : List (TTerm × TTerm), TermSubstWf ps → spineList? s = some (pairSpine ps) →
                ∀ gs, spineList? g = some gs → (∀ h ∈ gs, isHolTm h = true ∧ locallyClosed 0 h = true) →
                ∃ gs2, spineList? g2 = some gs2 ∧
                  (∀ h ∈ gs2, isHolTm h = true ∧ locallyClosed 0 h = true) ∧
                  (∀ m, m ∈ gs2.map toLFTm ↔ m ∈ (gs.map toLFTm).map (substT (lfTermPairs ps)))
          | _ => False
      | "ty-image-of" => match args with
          | [s, g, g2] =>
              ∀ ps : List (TTerm × TTerm), ClosedTySubstWf ps → spineList? s = some (pairSpine ps) →
                ∀ gs, spineList? g = some gs → (∀ h ∈ gs, isHolTm h = true ∧ locallyClosed 0 h = true) →
                ∃ gs2, spineList? g2 = some gs2 ∧
                  (∀ h ∈ gs2, isHolTm h = true ∧ locallyClosed 0 h = true) ∧
                  (∀ m, m ∈ gs2.map toLFTm ↔ m ∈ (gs.map toLFTm).map (substT (lfTypePairs ps)))
          | _ => False
      | _ => False
  | _ => False

/-- A sealed monotone store is valid wrt `(ds, grants)` when every stored fact lies in the
    6 declared Part 6 store predicates and satisfies `M ds grants`. -/
def StoreOk (ds : List OwnerDecl) (grants : List Tm) (store : TTerm → Prop) : Prop :=
  ∀ a, store a → M ds grants a

/-- The empty store of the pure axiom-free initial HOL Light kernel satisfies `StoreOk`. -/
theorem storeOk_empty (ds : List OwnerDecl) (grants : List Tm) :
    StoreOk ds grants (fun _ => False) :=
  fun _ h => False.elim h

/-! ## Shared inversion and substitution-lookup bridge lemmas -/

private theorem hoSW_loc_eq {τ : HOSolution} {i : Nat} {v : TTerm}
    (h : τ (.vLocal i) = some v) : hoSW τ 0 (.loc i) = v := by
  simp [hoSW, hoSWKey, h, hoLift]

private theorem updLoc_self (τ : HOSolution) (x : Nat) (v : TTerm) :
    updLoc τ x v (.vLocal x) = some v := by
  simp [updLoc]

private theorem updLoc_other (τ : HOSolution) {x y : Nat} (h : y ≠ x) (v : TTerm) :
    updLoc τ x v (.vLocal y) = τ (.vLocal y) := by
  simp [updLoc, h]

private theorem hoSW_updLoc_other {τ : HOSolution} {x y : Nat} (h : y ≠ x) (v : TTerm) :
    hoSW (updLoc τ x v) 0 (.loc y) = hoSW τ 0 (.loc y) := by
  simp [hoSW, hoSWKey, updLoc_other τ h v]

private theorem hoSW_updLoc_self (τ : HOSolution) (x : Nat) (v : TTerm) :
    hoSW (updLoc τ x v) 0 (.loc x) = v := by
  simp [hoSW, hoSWKey, updLoc_self, hoLift]

private theorem hoSW_app_ne (τ : HOSolution) (f : String) (hf : f ≠ "@apply")
    (args : List TTerm) :
    hoSW τ 0 (.app f args) = .app f (args.map (hoSW τ 0)) := by
  simp [hoSW, hoSWAppFrom, hf, hoSWList_eq_map]

private theorem hoSW_str (τ : HOSolution) (s : String) : hoSW τ 0 (.str s) = .str s := rfl

private theorem hoSW_lam (τ : HOSolution) (b : TTerm) :
    hoSW τ 0 (.lam b) = .lam (hoSW τ 1 b) := rfl

private theorem hoSW_app_ite (τ : HOSolution) (f : String) (args : List TTerm) :
    hoSW τ 0 (.app f args) =
      if f == "@apply" then hoSWAppFrom τ 0 "@apply" args (hoSWList τ 0 args)
      else .app f (args.map (hoSW τ 0)) := by
  by_cases h : f = "@apply"
  · subst h; simp [hoSW]
  · simp [beq_false_of_ne h, hoSW_app_ne τ f h]

private theorem hoSWAppFrom_beta1 {τ : HOSolution} {i : Nat} {body arg : TTerm}
    (h : τ (.vLocal i) = some (.lam body)) :
    hoSWAppFrom τ 0 "@apply" [.loc i, arg] (hoSWList τ 0 [.loc i, arg]) =
      hoSubst (hoInstMap 0 (hoSW τ 0 arg)) body := by
  change hoSW τ 0 (.app "@apply" [.loc i, arg]) = _
  rw [hoSW_beta1 h, hoInstMap_zero]

private theorem inv_prem_cons {store : TTerm → Prop} {famHead : String → String}
    {wild : Nat → Bool} {bound : Nat} {τ : HOSolution} {p : PaperPrem} {ps : List PaperPrem}
    {insts : List (ScopedPrem String TTerm)} {P : TTerm → Prop}
    (h : PremListInst store famHead wild bound τ (p :: ps) insts)
    (hP : ∀ q ∈ insts, PremHolds P q) :
    ∃ ip ips, PremInst store famHead wild bound τ p ip ∧
      PremListInst store famHead wild bound τ ps ips ∧
      (∀ q ∈ ip, PremHolds P q) ∧ (∀ q ∈ ips, PremHolds P q) := by
  cases h with
  | cons hp hps =>
      exact ⟨_, _, hp, hps,
        fun q hq => hP q (List.mem_append_left _ hq),
        fun q hq => hP q (List.mem_append_right _ hq)⟩

private theorem inv_atom_cons {store : TTerm → Prop} {famHead : String → String}
    {wild : Nat → Bool} {bound : Nat} {τ : HOSolution} {pred : String} {args : List TTerm} {ps : List PaperPrem}
    {insts : List (ScopedPrem String TTerm)} {P : TTerm → Prop}
    (h : PremListInst store famHead wild bound τ (.atom pred args :: ps) insts)
    (hP : ∀ q ∈ insts, PremHolds P q) :
    P (.app pred (args.map (hoSW τ 0))) ∧
      ∃ ips, PremListInst store famHead wild bound τ ps ips ∧ ∀ q ∈ ips, PremHolds P q := by
  obtain ⟨ip, ips, hp, hps, hip, hips⟩ := inv_prem_cons h hP
  cases hp
  exact ⟨hip _ List.mem_cons_self, ips, hps, hips⟩

private theorem inv_neq_cons {store : TTerm → Prop} {famHead : String → String}
    {wild : Nat → Bool} {bound : Nat} {τ : HOSolution} {a b : TTerm} {ps : List PaperPrem}
    {insts : List (ScopedPrem String TTerm)} {P : TTerm → Prop}
    (h : PremListInst store famHead wild bound τ (.neq a b :: ps) insts)
    (hP : ∀ q ∈ insts, PremHolds P q) :
    hoDiffers 0 plainHOState []
      (hoSW (hoMaskWilds wild τ) 0 a) (hoSW (hoMaskWilds wild τ) 0 b) = true ∧
      ∃ ips, PremListInst store famHead wild bound τ ps ips ∧ ∀ q ∈ ips, PremHolds P q := by
  obtain ⟨ip, ips, hp, hps, _, hips⟩ := inv_prem_cons h hP
  cases hp with
  | neq hne => exact ⟨hne, ips, hps, hips⟩

private theorem inv_fresh_cons {store : TTerm → Prop} {famHead : String → String}
    {wild : Nat → Bool} {bound x : Nat} {τ : HOSolution} {pred : String} {args : List TTerm} {ps : List PaperPrem}
    {insts : List (ScopedPrem String TTerm)} {P : TTerm → Prop}
    (h : PremListInst store famHead wild bound τ (.fresh x [.atom pred args] :: ps) insts)
    (hP : ∀ q ∈ insts, PremHolds P q) :
    (∃ k, bound ≤ k ∧ P (.app pred (args.map (hoSW (updLoc τ x (freshAtom k)) 0)))) ∧
      ∃ ips, PremListInst store famHead wild bound τ ps ips ∧ ∀ q ∈ ips, PremHolds P q := by
  obtain ⟨ip, ips, hp, hps, hip, hips⟩ := inv_prem_cons h hP
  exact ⟨inv_fresh_atom hp hip, ips, hps, hips⟩

private theorem inv_each_cons {store : TTerm → Prop} {famHead : String → String}
    {wild : Nat → Bool} {bound e : Nat} {τ : HOSolution} {coll : TTerm} {pred : String} {args : List TTerm}
    {ps : List PaperPrem} {insts : List (ScopedPrem String TTerm)} {P : TTerm → Prop}
    (h : PremListInst store famHead wild bound τ
        (.each e (.spine "cons" "nil") coll (.atom pred args) :: ps) insts)
    (hP : ∀ q ∈ insts, PremHolds P q) :
    (∃ ms, spineList? (hoSW τ 0 coll) = some ms ∧
        ∀ m ∈ ms, P (.app pred (args.map (hoSW (updLoc τ e m) 0)))) ∧
      ∃ ips, PremListInst store famHead wild bound τ ps ips ∧ ∀ q ∈ ips, PremHolds P q := by
  obtain ⟨ip, ips, hp, hps, hip, hips⟩ := inv_prem_cons h hP
  obtain ⟨ms, hmem, hall⟩ := inv_each_atom hp hip
  rw [spineList?_eq_members] at hmem
  exact ⟨⟨ms, hmem, hall⟩, ips, hps, hips⟩

private theorem lfTermPairs_wf {ps : List (TTerm × TTerm)} (h : TermSubstWf ps) :
    ∀ p ∈ lfTermPairs ps,
      (∃ vn vty, p.1 = varT vn vty ∧ Term.supportedAt 0 vty = true ∧ fvsOf vty = []) ∧
      Term.supportedAt 0 p.1 = true ∧ Term.supportedAt 0 p.2 = true ∧ fvsOf p.1 = [] := by
  intro q hq
  simp only [lfTermPairs, List.mem_map] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  obtain ⟨⟨vn, vty, hp1, _, hvty⟩, hp2, hp2lc⟩ := h p hp
  obtain ⟨_, _, hsup, hfvs⟩ := isHolTy_props hvty
  have hk : toLFTm p.1 = varT (encTag vn) (toLFTy vty) := by rw [hp1]; rfl
  have hp2s : Term.supportedAt 0 (toLFTm p.2) = true := by
    rw [← toLFTm_lc_iff_supportedAt hp2 0]; exact hp2lc
  refine ⟨⟨encTag vn, toLFTy vty, hk, hsup, hfvs⟩,
    hk ▸ supportedAt_varT hsup, hp2s, hk ▸ fvsOf_varT hfvs⟩

mutual
private theorem toLFTy_lc_supportedAt : ∀ {t : TTerm}, isOpenHolTy t = true →
    locallyClosed 0 t = true → Term.supportedAt 0 (toLFTy t) = true
  | .bvar _, _, hlc => by simp [locallyClosed] at hlc
  | .app f args, ht, hlc => by
      cases args with
      | nil => simp [isOpenHolTy] at ht
      | cons a rest =>
          cases rest with
          | nil =>
              by_cases hf1 : f = "tyvar"
              · subst hf1; exact supportedAt_tyvarT (encTag a)
              · by_cases hf2 : f = "fv"
                · subst hf2
                  cases a with
                  | app g gargs =>
                      cases gargs with
                      | cons b grest =>
                          cases grest with
                          | nil =>
                              by_cases hg : g = "lv"
                              · subst hg; cases b <;> simp [isOpenHolTy, toLFTy, fvar, flds,
                                  Term.supportedAt, Term.Fields.supportedAt] at ht ⊢
                              · simp [isOpenHolTy, hg] at ht
                          | cons _ _ => simp [isOpenHolTy] at ht
                      | nil => simp [isOpenHolTy] at ht
                  | _ => simp [isOpenHolTy] at ht
                · simp [isOpenHolTy] at ht
          | cons b rest2 =>
              cases rest2 with
              | nil =>
                  by_cases hf : f = "tyapp"
                  · subst hf
                    simp only [isOpenHolTy, Bool.and_eq_true] at ht
                    simp only [locallyClosed, locallyClosedList, Bool.and_eq_true] at hlc
                    obtain ⟨ks, hks, hksup⟩ := toLFTySpine_lc_supportedAt ht.2 hlc.2.1
                    simp [toLFTy, hks, tyappT, ex, flds, sym, str, Term.supportedAt,
                      Term.Fields.supportedAt, hksup]
                  · simp [isOpenHolTy] at ht
              | cons _ _ => simp [isOpenHolTy] at ht
  | .code _, ht, _ | .str _, ht, _ | .name _, ht, _ | .var _, ht, _
  | .loc _, ht, _ | .fresh _, ht, _ | .lam _, ht, _ => by simp [isOpenHolTy] at ht
termination_by t => termDepth t
decreasing_by simp_all [termDepth, termDepthList]; omega

private theorem toLFTySpine_lc_supportedAt : ∀ {x : TTerm}, isOpenHolTySpine x = true →
    locallyClosed 0 x = true →
    ∃ ks, toLFTySpine x = some ks ∧ Term.Fields.supportedAt 0 (flds ks) = true
  | .app g gs, hxs, hxl => by
      cases gs with
      | nil =>
          by_cases hg : g = "nil"
          · subst hg; exact ⟨[], rfl, rfl⟩
          · simp [isOpenHolTySpine] at hxs
      | cons p pr =>
          cases pr with
          | nil => simp [isOpenHolTySpine] at hxs
          | cons q pr2 =>
              cases pr2 with
              | nil =>
                  by_cases hg : g = "cons"
                  · subst hg
                    simp only [isOpenHolTySpine, Bool.and_eq_true] at hxs
                    simp only [locallyClosed, locallyClosedList, Bool.and_eq_true] at hxl
                    have hps : Term.supportedAt 0 (toLFTy p) = true :=
                      toLFTy_lc_supportedAt hxs.1 hxl.1
                    obtain ⟨ks, hks, hksup⟩ := toLFTySpine_lc_supportedAt hxs.2 hxl.2.1
                    exact ⟨toLFTy p :: ks, by simp [toLFTySpine, hks],
                      by simp [flds, Term.Fields.supportedAt, hps, hksup]⟩
                  · simp [isOpenHolTySpine] at hxs
              | cons _ _ => simp [isOpenHolTySpine] at hxs
  | .bvar _, hxs, _ | .code _, hxs, _ | .str _, hxs, _ | .name _, hxs, _
  | .var _, hxs, _ | .loc _, hxs, _ | .fresh _, hxs, _ | .lam _, hxs, _ => by
      simp [isOpenHolTySpine] at hxs
termination_by x => termDepth x
decreasing_by all_goals (simp_all [termDepth, termDepthList]; omega)
end

private theorem lfTypePairs_wf {ps : List (TTerm × TTerm)} (h : TySubstWf ps) :
    ∀ p ∈ lfTypePairs ps,
      (∃ s, p.1 = tyvarT s) ∧
      Term.supportedAt 0 p.1 = true ∧ Term.supportedAt 0 p.2 = true ∧ fvsOf p.1 = [] := by
  intro q hq
  simp only [lfTypePairs, List.mem_map] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  obtain ⟨_, hp2, hp2lc⟩ := h p hp
  exact ⟨⟨encTag p.1, rfl⟩, supportedAt_tyvarT _, toLFTy_lc_supportedAt hp2 hp2lc, fvsOf_tyvarT _⟩

private theorem lookupAt_lfTermPairs {ps : List (TTerm × TTerm)} (h : TermSubstWf ps)
    (k : TTerm) :
    lookupAt (lfTermPairs ps) 0 (toLFTm k) =
      ((ps.find? fun p => decide (p.1 = k)).map fun p => toLFTm p.2) := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
      have hp := h p List.mem_cons_self
      have hw := lfTermPairs_wf h (toLFTm p.1, toLFTm p.2)
        (List.mem_map.mpr ⟨p, List.mem_cons_self, rfl⟩)
      have h1 : Term.lift 0 0 (toLFTm p.1) = toLFTm p.1 :=
        lift_of_closed (closed_of_supportedAt_zero hw.2.1) 0
      have h2 : Term.lift 0 0 (toLFTm p.2) = toLFTm p.2 :=
        lift_of_closed (closed_of_supportedAt_zero hw.2.2.1) 0
      simp only [lfTermPairs, List.map_cons, lookupAt, List.find?_cons, h1]
      by_cases he : p.1 = k
      · have he' : toLFTm p.1 = toLFTm k := congrArg toLFTm he
        rw [decide_eq_true he, decide_eq_true he']
        simp [h2]
      · have he' : toLFTm p.1 ≠ toLFTm k := fun x => he (toLFTm_inj x)
        rw [decide_eq_false he, decide_eq_false he']
        exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem lookupAt_lfTypePairs {ps : List (TTerm × TTerm)} (h : TySubstWf ps)
    (a : TTerm) :
    lookupAt (lfTypePairs ps) 0 (tyvarT (encTag a)) =
      ((ps.find? fun p => decide (p.1 = a)).map fun p => toLFTy p.2) := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
      have hw := lfTypePairs_wf h (tyvarT (encTag p.1), toLFTy p.2)
        (List.mem_map.mpr ⟨p, List.mem_cons_self, rfl⟩)
      have h1 : Term.lift 0 0 (tyvarT (encTag p.1)) = tyvarT (encTag p.1) :=
        lift_of_closed (closed_of_supportedAt_zero hw.2.1) 0
      have h2 : Term.lift 0 0 (toLFTy p.2) = toLFTy p.2 :=
        lift_of_closed (closed_of_supportedAt_zero hw.2.2.1) 0
      simp only [lfTypePairs, List.map_cons, lookupAt, List.find?_cons, h1]
      by_cases he : p.1 = a
      · have he' : tyvarT (encTag p.1) = tyvarT (encTag a) := by rw [he]
        rw [decide_eq_true he, decide_eq_true he']
        simp [h2]
      · have he' : tyvarT (encTag p.1) ≠ tyvarT (encTag a) := by
          intro x
          simp only [tyvarT, ex, flds, sym, str, Term.node.injEq, Fields.cons.injEq,
            Head.str.injEq, true_and, and_true] at x
          exact he (encTag_inj x)
        rw [decide_eq_false he, decide_eq_false he']
        exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem lookupAt_none_of_keys {s : List (Tm × Tm)} {t : Tm}
    (h : ∀ p ∈ s, Term.supportedAt 0 p.1 = true ∧ p.1 ≠ t) :
    lookupAt s 0 t = none := by
  induction s with
  | nil => rfl
  | cons p rest ih =>
      have hp := h p List.mem_cons_self
      have h1 : Term.lift 0 0 p.1 = p.1 := lift_of_closed (closed_of_supportedAt_zero hp.1) 0
      simp only [lookupAt, List.find?_cons, h1, decide_eq_false hp.2]
      exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem pairSpine_nil_iff {ps : List (TTerm × TTerm)} :
    pairSpine ps = [] ↔ ps = [] := by
  cases ps <;> simp [pairSpine]

private theorem pairSpine_cons_inv {ps : List (TTerm × TTerm)} {x : TTerm} {r : List TTerm}
    (h : pairSpine ps = x :: r) :
    ∃ k v rest, ps = (k, v) :: rest ∧ x = .app "pair" [k, v] ∧ r = pairSpine rest := by
  cases ps with
  | nil => simp [pairSpine] at h
  | cons p rest =>
      simp only [pairSpine, List.map_cons, List.cons.injEq] at h
      exact ⟨p.1, p.2, rest, rfl, h.1.symm, h.2.symm⟩

private theorem spine_pair_cons_inv {ps : List (TTerm × TTerm)} {k v r : TTerm}
    (h : spineList? (.app "cons" [.app "pair" [k, v], r]) = some (pairSpine ps)) :
    ∃ rest, ps = (k, v) :: rest ∧ spineList? r = some (pairSpine rest) := by
  simp only [spineList?, Option.map_eq_some_iff] at h
  obtain ⟨lr, hlr, heq⟩ := h
  obtain ⟨k', v', rest, rfl, hkv, hrest⟩ := pairSpine_cons_inv heq.symm
  simp only [TCalcSpec.Term.app.injEq, List.cons.injEq, true_and, and_true] at hkv
  obtain ⟨rfl, rfl⟩ := hkv
  exact ⟨rest, rfl, hrest ▸ hlr⟩

mutual
/-- `tyvarT s` occurs in `instantiateAt d (fvar k) t` iff it occurs in `t` at depth `d + 1`. -/
private theorem occursAt_tyvar_of_instantiateAt_fvar (s : String) (k : Nat) :
    ∀ (d : Nat) (t : Tm),
      occursAt (tyvarT s) d (Term.instantiateAt d (fvar k) t) = true →
      occursAt (tyvarT s) (d + 1) t = true
  | d, .idx i, h => by
      have hl : Term.lift 0 d (tyvarT s) = tyvarT s :=
        lift_of_closed (closed_of_supportedAt_zero (supportedAt_tyvarT s)) d
      simp only [Term.instantiateAt, lift_fvar] at h
      split at h
      · simp only [occursAt, hl] at h; simp [tyvarT, ex] at h
      · split at h
        · simp only [occursAt, hl, fvar] at h; simp [tyvarT, ex, flds, occursFields] at h
        · simp only [occursAt, hl] at h; simp [tyvarT, ex] at h
  | d, .node hd fs, h => by
      have hld : Term.lift 0 d (tyvarT s) = tyvarT s :=
        lift_of_closed (closed_of_supportedAt_zero (supportedAt_tyvarT s)) d
      have hld1 : Term.lift 0 (d + 1) (tyvarT s) = tyvarT s :=
        lift_of_closed (closed_of_supportedAt_zero (supportedAt_tyvarT s)) (d + 1)
      simp only [Term.instantiateAt, occursAt, hld, hld1, Bool.or_eq_true,
        decide_eq_true_eq] at h ⊢
      rcases h with heq | hfs
      · left
        have hfv : k ∉ fvsOf (tyvarT s) := by simp [fvsOf_tyvarT]
        have hsup : Term.supportedAt d (tyvarT s) = true := by
          rw [supportedAt_iff]
          intro i hi; exact absurd ((supportedAt_iff 0 _).mp (supportedAt_tyvarT s) i hi) (Nat.not_lt_zero _)
        cases hd with
        | expr =>
            cases fs with
            | cons e1 t1 rest1 =>
                cases rest1 with
                | cons e2 t2 rest2 =>
                    cases rest2 with
                    | nil =>
                        simp only [tyvarT, ex, flds, sym, str, Term.Fields.instantiateAt,
                          Term.node.injEq, Fields.cons.injEq, true_and, and_true] at heq
                        obtain ⟨rfl, ht1, rfl, ht2⟩ := heq
                        have h1 : t1 = sym "hol:tyvar" := by
                          cases t1 with
                          | idx j =>
                              simp only [Term.instantiateAt, lift_fvar] at ht1
                              split at ht1
                              · simp at ht1
                              · split at ht1 <;> simp [fvar] at ht1
                          | node h1 f1 =>
                              cases h1 <;> cases f1 <;> simp [Term.instantiateAt, Term.Fields.instantiateAt] at ht1
                              subst ht1; rfl
                        have h2 : t2 = str s := by
                          cases t2 with
                          | idx j =>
                              simp only [Term.instantiateAt, lift_fvar] at ht2
                              split at ht2
                              · simp at ht2
                              · split at ht2 <;> simp [fvar] at ht2
                          | node h2 f2 =>
                              cases h2 <;> cases f2 <;> simp [Term.instantiateAt, Term.Fields.instantiateAt] at ht2
                              subst ht2; rfl
                        simp [tyvarT, ex, flds, h1, h2]
                    | cons _ _ _ => simp [tyvarT, ex, flds, Term.Fields.instantiateAt] at heq
                | nil => simp [tyvarT, ex, flds, Term.Fields.instantiateAt] at heq
            | nil => simp [tyvarT, ex, flds, Term.Fields.instantiateAt] at heq
        | _ => simp [tyvarT, ex] at heq
      · right; exact occursFields_tyvar_of_instantiateAt_fvar s k d fs hfs

private theorem occursFields_tyvar_of_instantiateAt_fvar (s : String) (k : Nat) :
    ∀ (d : Nat) (fs : Fields Head),
      occursFields (tyvarT s) d (Term.Fields.instantiateAt d (fvar k) fs) = true →
      occursFields (tyvarT s) (d + 1) fs = true
  | _, .nil, h => by simp [Term.Fields.instantiateAt, occursFields] at h
  | d, .cons e t rest, h => by
      simp only [Term.Fields.instantiateAt, occursFields, Bool.or_eq_true,
        Nat.add_right_comm] at h ⊢
      exact h.imp (occursAt_tyvar_of_instantiateAt_fvar s k (d + e) t)
        (occursFields_tyvar_of_instantiateAt_fvar s k d rest)
end

/-! ## Helper soundness theorems for all 91 Part 5 rules -/

section RulePreservation

variable {ds : List OwnerDecl} {grants : List Tm}
  {store : TTerm → Prop} {famHead : String → String}

private theorem lift0_closed {t : Tm} (h : Term.supportedAt 0 t = true) :
    Term.lift 0 0 t = t :=
  lift_of_closed (closed_of_supportedAt_zero h) 0

private theorem substT_noop_sym_tm {ps : List (TTerm × TTerm)} (h : TermSubstWf ps) (s : String) :
    substT (lfTermPairs ps) (sym s) = sym s :=
  substT_noop_on_sym s fun p hp => by
    obtain ⟨⟨vn, vty, hk, _, _⟩, hsup, _, _⟩ := lfTermPairs_wf h p hp
    exact ⟨hsup, by rw [hk]; simp [varT, ex, sym]⟩

private theorem substT_noop_str_tm {ps : List (TTerm × TTerm)} (h : TermSubstWf ps) (s : String) :
    substT (lfTermPairs ps) (str s) = str s :=
  substT_noop_on_str s fun p hp => by
    obtain ⟨⟨vn, vty, hk, _, _⟩, hsup, _, _⟩ := lfTermPairs_wf h p hp
    exact ⟨hsup, by rw [hk]; simp [varT, ex, str]⟩

private theorem substT_noop_sym_ty {ps : List (TTerm × TTerm)} (h : TySubstWf ps) (s : String) :
    substT (lfTypePairs ps) (sym s) = sym s :=
  substT_noop_on_sym s fun p hp => by
    obtain ⟨⟨a, hk⟩, hsup, _, _⟩ := lfTypePairs_wf h p hp
    exact ⟨hsup, by rw [hk]; simp [tyvarT, ex, sym]⟩

private theorem substT_noop_str_ty {ps : List (TTerm × TTerm)} (h : TySubstWf ps) (s : String) :
    substT (lfTypePairs ps) (str s) = str s :=
  substT_noop_on_str s fun p hp => by
    obtain ⟨⟨a, hk⟩, hsup, _, _⟩ := lfTypePairs_wf h p hp
    exact ⟨hsup, by rw [hk]; simp [tyvarT, ex, str]⟩

private theorem substT_tm_const {ps : List (TTerm × TTerm)} (h : TermSubstWf ps)
    {c ty : TTerm} (hty : isHolTy ty = true) :
    substT (lfTermPairs ps) (constT (encTag c) (toLFTy ty)) = constT (encTag c) (toLFTy ty) := by
  have hnone : lookupAt (lfTermPairs ps) 0 (constT (encTag c) (toLFTy ty)) = none :=
    lookupAt_none_of_keys fun p hp => by
      obtain ⟨⟨vn, vty, hk, _, _⟩, hsup, _, _⟩ := lfTermPairs_wf h p hp
      exact ⟨hsup, by rw [hk]; simp [varT, constT, ex, flds, sym]⟩
  have htyn : substT (lfTermPairs ps) (toLFTy ty) = toLFTy ty :=
    substT_noop_on_ty (fun p hp => by
      obtain ⟨⟨vn, vty, hk, hs, _⟩, _, _, _⟩ := lfTermPairs_wf h p hp
      exact ⟨vn, vty, hk, hs⟩) hty
  change substAt (lfTermPairs ps) 0 (constT (encTag c) (toLFTy ty)) = _
  simp only [constT, ex, flds, substAt, show lookupAt (lfTermPairs ps) 0
      (.node .expr (.cons 0 (sym "hol:const") (.cons 0 (str (encTag c)) (.cons 0 (toLFTy ty) .nil)))) = none
      from hnone, substFields, Nat.add_zero]
  change Term.node .expr (.cons 0 (substT (lfTermPairs ps) (sym "hol:const"))
    (.cons 0 (substT (lfTermPairs ps) (str (encTag c)))
    (.cons 0 (substT (lfTermPairs ps) (toLFTy ty)) .nil))) = _
  rw [substT_noop_sym_tm h, substT_noop_str_tm h, htyn]

private theorem substT_tm_var_miss {ps : List (TTerm × TTerm)} (h : TermSubstWf ps)
    {n ty : TTerm} (hty : isHolTy ty = true)
    (hmiss : lookupAt (lfTermPairs ps) 0 (varT (encTag n) (toLFTy ty)) = none) :
    substT (lfTermPairs ps) (varT (encTag n) (toLFTy ty)) = varT (encTag n) (toLFTy ty) := by
  have htyn : substT (lfTermPairs ps) (toLFTy ty) = toLFTy ty :=
    substT_noop_on_ty (fun p hp => by
      obtain ⟨⟨vn, vty, hk, hs, _⟩, _, _, _⟩ := lfTermPairs_wf h p hp
      exact ⟨vn, vty, hk, hs⟩) hty
  change substAt (lfTermPairs ps) 0 (varT (encTag n) (toLFTy ty)) = _
  simp only [varT, ex, flds, substAt, show lookupAt (lfTermPairs ps) 0
      (.node .expr (.cons 0 (sym "hol:var") (.cons 0 (str (encTag n)) (.cons 0 (toLFTy ty) .nil)))) = none
      from hmiss, substFields, Nat.add_zero]
  change Term.node .expr (.cons 0 (substT (lfTermPairs ps) (sym "hol:var"))
    (.cons 0 (substT (lfTermPairs ps) (str (encTag n)))
    (.cons 0 (substT (lfTermPairs ps) (toLFTy ty)) .nil))) = _
  rw [substT_noop_sym_tm h, substT_noop_str_tm h, htyn]

private theorem substT_tm_comb {ps : List (TTerm × TTerm)} (h : TermSubstWf ps) (f x : Tm) :
    substT (lfTermPairs ps) (combT f x) =
      combT (substT (lfTermPairs ps) f) (substT (lfTermPairs ps) x) := by
  have hnone : lookupAt (lfTermPairs ps) 0 (combT f x) = none :=
    lookupAt_none_of_keys fun p hp => by
      obtain ⟨⟨vn, vty, hk, _, _⟩, hsup, _, _⟩ := lfTermPairs_wf h p hp
      exact ⟨hsup, by rw [hk]; simp [varT, combT, ex, flds, sym]⟩
  change substAt (lfTermPairs ps) 0 (combT f x) = _
  simp only [combT, ex, flds, substAt, show lookupAt (lfTermPairs ps) 0
      (.node .expr (.cons 0 (sym "hol:comb") (.cons 0 f (.cons 0 x .nil)))) = none from hnone,
    substFields, Nat.add_zero]
  change Term.node .expr (.cons 0 (substT (lfTermPairs ps) (sym "hol:comb"))
    (.cons 0 (substT (lfTermPairs ps) f) (.cons 0 (substT (lfTermPairs ps) x) .nil))) = _
  rw [substT_noop_sym_tm h]

private theorem substT_tm_bnd {ps : List (TTerm × TTerm)} (h : TermSubstWf ps)
    {ty : TTerm} (hty : isHolTy ty = true) (b : Tm) :
    substT (lfTermPairs ps) (bnd (toLFTy ty) b) =
      bnd (toLFTy ty) (substAt (lfTermPairs ps) 1 b) := by
  have hnone : lookupAt (lfTermPairs ps) 0 (bnd (toLFTy ty) b) = none :=
    lookupAt_none_of_keys fun p hp => by
      obtain ⟨⟨vn, vty, hk, _, _⟩, hsup, _, _⟩ := lfTermPairs_wf h p hp
      exact ⟨hsup, by rw [hk]; simp [varT, bnd, ex]⟩
  have htyn : substT (lfTermPairs ps) (toLFTy ty) = toLFTy ty :=
    substT_noop_on_ty (fun p hp => by
      obtain ⟨⟨vn, vty, hk, hs, _⟩, _, _, _⟩ := lfTermPairs_wf h p hp
      exact ⟨vn, vty, hk, hs⟩) hty
  change substAt (lfTermPairs ps) 0 (bnd (toLFTy ty) b) = _
  simp only [bnd, substAt, show lookupAt (lfTermPairs ps) 0
      (.node .bind (.cons 0 (toLFTy ty) (.cons 1 b .nil))) = none from hnone,
    substFields, Nat.add_zero, Nat.zero_add]
  change bnd (substT (lfTermPairs ps) (toLFTy ty)) (substAt (lfTermPairs ps) 1 b) = _
  rw [htyn]; rfl

private theorem substT_ty_tyvar_miss {ps : List (TTerm × TTerm)} (h : TySubstWf ps) (s : String)
    (hmiss : lookupAt (lfTypePairs ps) 0 (tyvarT s) = none) :
    substT (lfTypePairs ps) (tyvarT s) = tyvarT s := by
  change substAt (lfTypePairs ps) 0 (tyvarT s) = _
  simp only [tyvarT, ex, flds, substAt, show lookupAt (lfTypePairs ps) 0
      (.node .expr (.cons 0 (sym "hol:tyvar") (.cons 0 (str s) .nil))) = none from hmiss,
    substFields, Nat.add_zero]
  change Term.node .expr (.cons 0 (substT (lfTypePairs ps) (sym "hol:tyvar"))
    (.cons 0 (substT (lfTypePairs ps) (str s)) .nil)) = _
  rw [substT_noop_sym_ty h, substT_noop_str_ty h]

private theorem substT_ty_tyapp {ps : List (TTerm × TTerm)} (h : TySubstWf ps)
    (op : String) (ks : List Tm) :
    substT (lfTypePairs ps) (tyappT op ks) = tyappT op (ks.map (substT (lfTypePairs ps))) := by
  have hnone : lookupAt (lfTypePairs ps) 0 (tyappT op ks) = none :=
    lookupAt_none_of_keys fun p hp => by
      obtain ⟨⟨a, hk⟩, hsup, _, _⟩ := lfTypePairs_wf h p hp
      exact ⟨hsup, by rw [hk]; simp [tyvarT, tyappT, ex, flds, sym]⟩
  change substAt (lfTypePairs ps) 0 (tyappT op ks) = _
  simp only [tyappT, ex, flds, substAt, show lookupAt (lfTypePairs ps) 0
      (.node .expr (.cons 0 (sym "hol:tyapp") (.cons 0 (str op) (flds ks)))) = none from hnone,
    substFields, Nat.add_zero, substFields_flds_map]
  change Term.node .expr (.cons 0 (substT (lfTypePairs ps) (sym "hol:tyapp"))
    (.cons 0 (substT (lfTypePairs ps) (str op)) (flds (ks.map (substT (lfTypePairs ps)))))) = _
  rw [substT_noop_sym_ty h, substT_noop_str_ty h]

private theorem substT_ty_var {ps : List (TTerm × TTerm)} (h : TySubstWf ps)
    (n : String) (ty : Tm) :
    substT (lfTypePairs ps) (varT n ty) = varT n (substT (lfTypePairs ps) ty) := by
  have hnone : lookupAt (lfTypePairs ps) 0 (varT n ty) = none :=
    lookupAt_none_of_keys fun p hp => by
      obtain ⟨⟨a, hk⟩, hsup, _, _⟩ := lfTypePairs_wf h p hp
      exact ⟨hsup, by rw [hk]; simp [tyvarT, varT, ex, flds, sym]⟩
  change substAt (lfTypePairs ps) 0 (varT n ty) = _
  simp only [varT, ex, flds, substAt, show lookupAt (lfTypePairs ps) 0
      (.node .expr (.cons 0 (sym "hol:var") (.cons 0 (str n) (.cons 0 ty .nil)))) = none from hnone,
    substFields, Nat.add_zero]
  change Term.node .expr (.cons 0 (substT (lfTypePairs ps) (sym "hol:var"))
    (.cons 0 (substT (lfTypePairs ps) (str n)) (.cons 0 (substT (lfTypePairs ps) ty) .nil))) = _
  rw [substT_noop_sym_ty h, substT_noop_str_ty h]

private theorem substT_ty_const {ps : List (TTerm × TTerm)} (h : TySubstWf ps)
    (n : String) (ty : Tm) :
    substT (lfTypePairs ps) (constT n ty) = constT n (substT (lfTypePairs ps) ty) := by
  have hnone : lookupAt (lfTypePairs ps) 0 (constT n ty) = none :=
    lookupAt_none_of_keys fun p hp => by
      obtain ⟨⟨a, hk⟩, hsup, _, _⟩ := lfTypePairs_wf h p hp
      exact ⟨hsup, by rw [hk]; simp [tyvarT, constT, ex, flds, sym]⟩
  change substAt (lfTypePairs ps) 0 (constT n ty) = _
  simp only [constT, ex, flds, substAt, show lookupAt (lfTypePairs ps) 0
      (.node .expr (.cons 0 (sym "hol:const") (.cons 0 (str n) (.cons 0 ty .nil)))) = none from hnone,
    substFields, Nat.add_zero]
  change Term.node .expr (.cons 0 (substT (lfTypePairs ps) (sym "hol:const"))
    (.cons 0 (substT (lfTypePairs ps) (str n)) (.cons 0 (substT (lfTypePairs ps) ty) .nil))) = _
  rw [substT_noop_sym_ty h, substT_noop_str_ty h]

private theorem substT_ty_comb {ps : List (TTerm × TTerm)} (h : TySubstWf ps) (f x : Tm) :
    substT (lfTypePairs ps) (combT f x) =
      combT (substT (lfTypePairs ps) f) (substT (lfTypePairs ps) x) := by
  have hnone : lookupAt (lfTypePairs ps) 0 (combT f x) = none :=
    lookupAt_none_of_keys fun p hp => by
      obtain ⟨⟨a, hk⟩, hsup, _, _⟩ := lfTypePairs_wf h p hp
      exact ⟨hsup, by rw [hk]; simp [tyvarT, combT, ex, flds, sym]⟩
  change substAt (lfTypePairs ps) 0 (combT f x) = _
  simp only [combT, ex, flds, substAt, show lookupAt (lfTypePairs ps) 0
      (.node .expr (.cons 0 (sym "hol:comb") (.cons 0 f (.cons 0 x .nil)))) = none from hnone,
    substFields, Nat.add_zero]
  change Term.node .expr (.cons 0 (substT (lfTypePairs ps) (sym "hol:comb"))
    (.cons 0 (substT (lfTypePairs ps) f) (.cons 0 (substT (lfTypePairs ps) x) .nil))) = _
  rw [substT_noop_sym_ty h]

private theorem substT_ty_bnd {ps : List (TTerm × TTerm)} (h : TySubstWf ps) (ty b : Tm) :
    substT (lfTypePairs ps) (bnd ty b) =
      bnd (substT (lfTypePairs ps) ty) (substAt (lfTypePairs ps) 1 b) := by
  have hnone : lookupAt (lfTypePairs ps) 0 (bnd ty b) = none :=
    lookupAt_none_of_keys fun p hp => by
      obtain ⟨⟨a, hk⟩, hsup, _, _⟩ := lfTypePairs_wf h p hp
      exact ⟨hsup, by rw [hk]; simp [tyvarT, bnd, ex]⟩
  change substAt (lfTypePairs ps) 0 (bnd ty b) = _
  simp only [bnd, substAt, show lookupAt (lfTypePairs ps) 0
      (.node .bind (.cons 0 ty (.cons 1 b .nil))) = none from hnone,
    substFields, Nat.add_zero, Nat.zero_add]; rfl

private theorem substT_ty_schBody {ps : List (TTerm × TTerm)} (h : TySubstWf ps) (ty : Tm) :
    substT (lfTypePairs ps) (ex [sym "hl:sch-body", ty]) =
      ex [sym "hl:sch-body", substT (lfTypePairs ps) ty] := by
  have hnone : lookupAt (lfTypePairs ps) 0 (ex [sym "hl:sch-body", ty]) = none :=
    lookupAt_none_of_keys fun p hp => by
      obtain ⟨⟨a, hk⟩, hsup, _, _⟩ := lfTypePairs_wf h p hp
      exact ⟨hsup, by rw [hk]; simp [tyvarT, ex, flds, sym]⟩
  change substAt (lfTypePairs ps) 0 (ex [sym "hl:sch-body", ty]) = _
  simp only [ex, flds, substAt, show lookupAt (lfTypePairs ps) 0
      (.node .expr (.cons 0 (sym "hl:sch-body") (.cons 0 ty .nil))) = none from hnone,
    substFields, Nat.add_zero]
  change Term.node .expr (.cons 0 (substT (lfTypePairs ps) (sym "hl:sch-body"))
    (.cons 0 (substT (lfTypePairs ps) ty) .nil)) = _
  rw [substT_noop_sym_ty h]

private theorem isHolTm_eqTTerm {a s t : TTerm} (ha : isHolTy a = true)
    (hs : isHolTm s = true) (ht : isHolTm t = true) :
    isHolTm (eqTTerm a s t) = true := by
  simp [eqTTerm, isHolTm, isHolTy, isHolTySpine, locallyClosed, locallyClosedList, ha, hs, ht]

private theorem lc_eqTTerm {a s t : TTerm} (ha : isHolTy a = true)
    (hs : locallyClosed 0 s = true) (ht : locallyClosed 0 t = true) :
    locallyClosed 0 (eqTTerm a s t) = true := by
  have hal := (isHolTy_props ha).1
  simp [eqTTerm, locallyClosed, locallyClosedList, hal, hs, ht]

private theorem isHolTy_fun_of {a b : TTerm} (ha : isHolTy a = true) (hb : isHolTy b = true) :
    isHolTy (.app "tyapp" [.app "g" [.str "fun"], .app "cons" [a, .app "cons" [b, .app "nil" []]]]) = true := by
  simp [isHolTy, isHolTySpine, locallyClosed, locallyClosedList, ha, hb]

private theorem isHolTy_eq_ty {a : TTerm} (ha : isHolTy a = true) :
    isHolTy (.app "tyapp" [.app "g" [.str "fun"], .app "cons" [a, .app "cons" [
      .app "tyapp" [.app "g" [.str "fun"], .app "cons" [a, .app "cons" [
        .app "tyapp" [.app "g" [.str "bool"], .app "nil" []], .app "nil" []]]],
      .app "nil" []]]]) = true :=
  isHolTy_fun_of ha (isHolTy_fun_of ha rfl)

private theorem inv_isHolTm_eqTTerm {a s t : TTerm}
    (h : isHolTm (eqTTerm a s t) = true) (hlc : locallyClosed 0 (eqTTerm a s t) = true) :
    isHolTy a = true ∧ isHolTm s = true ∧ isHolTm t = true ∧
      locallyClosed 0 s = true ∧ locallyClosed 0 t = true := by
  simp only [eqTTerm, isHolTm, isHolTy, isHolTySpine, Bool.and_eq_true] at h
  simp only [eqTTerm, locallyClosed, locallyClosedList, Bool.and_eq_true] at hlc
  exact ⟨h.1.1.2.2.1, h.1.2, h.2, hlc.1.2.1, hlc.2.1⟩

private theorem toLFSet_of_spine {g : TTerm} {gs : List TTerm} (h : spineList? g = some gs) :
    toLFSet g = setT (gs.map toLFTm) := by
  simp [toLFSet, h]

private theorem inv_solWf_loc {n bound i : Nat} {τ : HOSolution} (hwf : solWf n bound τ)
    (hi : i < n) :
    locallyClosed 0 (hoSW τ 0 (.loc i)) = true ∧ namesBelow bound (hoSW τ 0 (.loc i)) := by
  obtain ⟨v, hv, hlc, _, hnb, _, _⟩ := hwf i hi
  rw [hoSW_loc_eq hv]
  exact ⟨hlc, hnb⟩

private theorem inst_pair_list_extract {ms : List TTerm}
    (hall : ∀ m ∈ ms, M ds grants (.app "inst-pair" [m])) :
    ∃ ps : List (TTerm × TTerm),
      ms = pairSpine ps ∧ TermSubstWf ps ∧
      ∀ p ∈ ps, LFProvable ds grants (jd "hol.inst-pair" [ex [toLFTm p.1, toLFTm p.2]]) := by
  induction ms with
  | nil => exact ⟨[], rfl, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | cons m rest ih =>
      obtain ⟨n, a, u, rfl, hnlc, ha, hu, hulc, hlf⟩ := hall m List.mem_cons_self
      obtain ⟨ps, hps, hwf, hrest⟩ := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      refine ⟨(.app "var" [.app "g" [n], a], u) :: ps, by simp [pairSpine, hps], ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨⟨.app "g" [n], a, rfl, by simp [locallyClosed, locallyClosedList, hnlc], ha⟩,
            hu, hulc⟩
        · exact hwf p hp
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · simpa [toLFInstPair] using hlf
        · exact hrest p hp

private theorem type_pair_list_extract {ms : List TTerm}
    (hall : ∀ m ∈ ms, M ds grants (.app "type-pair" [m])) :
    ∃ ps : List (TTerm × TTerm),
      ms = pairSpine ps ∧ ClosedTySubstWf ps ∧
      ∀ p ∈ ps, LFProvable ds grants (jd "hol.type-pair" [ex [tyvarT (encTag p.1), toLFTy p.2]]) := by
  induction ms with
  | nil => exact ⟨[], rfl, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | cons m rest ih =>
      obtain ⟨a, tau, rfl, halc, htau, hlf⟩ := hall m List.mem_cons_self
      obtain ⟨ps, hps, hwf, hrest⟩ := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      refine ⟨(a, tau) :: ps, by simp [pairSpine, hps], ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨halc, htau⟩
        · exact hwf p hp
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · simpa [toLFTypePair] using hlf
        · exact hrest p hp

set_option maxHeartbeats 2000000 in
/-- **Core step soundness: every single rule of the 120-rule `HOLLightKernel.tcalc` preserves `M`.**
    The 113 `infer` rules (Parts 1, 2, 4, and all 91 Part 5 helpers) are each verified directly;
    the 7 Part 3 `admit` rules satisfy `r.kind = .admit ≠ .infer` and are handled separately as
    explicit store/signature extension steps below. -/
theorem holLightKernel_rules_preserve :
    ∀ r ∈ holLightRules, ∀ inst, InferInst store famHead r inst →
      (∀ p ∈ inst.prems, PremHolds (M ds grants) p) → M ds grants inst.concl := by
  intro r hr inst ⟨c, τ, bound, hkind, hconcls, hwf, hprems, hconcl⟩ hM
  simp only [holLightRules, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl| -- Part 1 (9 rules)
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl| -- Part 2 (12 rules)
    rfl|rfl|rfl|rfl|rfl|rfl|rfl| -- Part 3 (7 admit rules)
    rfl| -- Part 4 (1 rule)
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl| -- Part 5a first 14
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl| -- Part 5a next 13
    rfl|rfl|rfl|rfl|rfl|rfl|rfl| -- Part 5b (7 rules)
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl| -- Part 5c (17 rules)
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl| -- Part 5d (11 rules)
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl| -- Part 5e first 12
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl| -- Part 5e next 11
    rfl|rfl|rfl|rfl|rfl|rfl -- Part 5f (6 rules)
  -- === Part 1: Initial signature & type/term formation (9 rules) ===
  · -- 1. hol/ty.var
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨⟨hnlc, _⟩, _⟩ := inv_atom_cons hprems hM
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M, isHolTy, toLFTy]
    exact ⟨hnlc, LFProvable.step (base_lookup_tyVar ds) (tyVar_inst _) fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; exact LFProvable.literal ..⟩
  · -- 2. hol/ty.bool
    injection hconcls with hc; subst hc; rw [hconcl]
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, hoSW_str, List.map_cons, List.map_nil, M, toLFTy_bool]
    exact ⟨rfl, LFProvable.step (base_lookup_tyBool ds)
      (typeOperator_instance ⟨0, []⟩ "bool" []) (fun _ h => nomatch h)⟩
  · -- 3. hol/ty.fun
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨⟨hA, hAp⟩, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨⟨hB, hBp⟩, _⟩ := inv_atom_cons h1 hM1
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, hoSW_str, List.map_cons, List.map_nil, M, toLFTy_fun]
    refine ⟨isHolTy_fun_of hA hB,
      LFProvable.step (base_lookup_tyFun ds)
        (typeOperator_instance ⟨0, []⟩ "fun" [toLFTy (hoSW τ 0 (l 0)), toLFTy (hoSW τ 0 (l 1))])
        fun x hx => ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  · -- 4. hol/ty.op
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨⟨ar, har, hoplc, hlook⟩, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨⟨as, hsp, hlen, hall⟩, _⟩ := inv_atom_cons h1 hM1
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil] at har hlen hsp hlook hoplc hall ⊢
    have hkeq : ar = as.length := Option.some.inj (har.symm.trans hlen)
    subst hkeq
    simp only [M, isHolTy, Bool.and_eq_true, toLFTy_tyapp_of_spine hsp]
    refine ⟨⟨hoplc, isHolTySpine_of_spineList hsp (fun a ha => (hall a ha).1)⟩,
      LFProvable.step hlook
        (by simpa [List.length_map] using
          typeOperator_instance ⟨0, []⟩ (encTag (hoSW τ 0 (l 0))) (as.map toLFTy))
        fun x hx => ?_⟩
    simp only [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact (hall y hy).2
  · -- 5. hol/tm.var
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨⟨hA, hAp⟩, _⟩ := inv_atom_cons hprems hM
    have hnlc := (inv_solWf_loc hwf (by decide : 1 < 2)).1
    have hAlc := (isHolTy_props hA).1
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M, isHolTm,
      locallyClosed, locallyClosedList, hnlc, hA, hAlc, Bool.and_self, toLFTm_var]
    refine ⟨trivial, trivial, trivial,
      LFProvable.step (base_lookup_tmVar ds) (tmVar_inst _ _) fun x hx => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact LFProvable.literal ..
    · exact hAp
  · -- 6. hol/const.=
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨⟨hA, hAp⟩, _⟩ := inv_atom_cons hprems hM
    have hAlc := (isHolTy_props hA).1
    have hEqTy := isHolTy_eq_ty hA
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, hoSW_str, List.map_cons, List.map_nil, M]
    refine ⟨by simp [isHolTm, locallyClosed, locallyClosedList, hEqTy],
      by simp [locallyClosed, locallyClosedList, hAlc], hEqTy, ?_⟩
    exact LFProvable.step (base_lookup_constEq ds)
      (equality_instance ⟨0, []⟩ (toLFTy (hoSW τ 0 (l 0)))) fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; exact hAp
  · -- 7. hol/tm.const
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨⟨hclc, hsch, hschlc, hinst⟩, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨⟨hT, hTp⟩, _, h2, hM2⟩ := inv_atom_cons h1 hM1
    obtain ⟨⟨ts, htsp, htsall, hsc⟩, _⟩ := inv_atom_cons h2 hM2
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil] at *
    have hTlc := (isHolTy_props hT).1
    simp only [M, isHolTm, locallyClosed, locallyClosedList, hclc, hT, hTlc, Bool.and_self,
      toLFTm_const]
    exact ⟨trivial, trivial, trivial,
      hinst ds grants (fun _ _ h => h) (fun _ h => h) _ _ ts htsp htsall hT hTp (hsc hsch hschlc)⟩
  · -- 8. hol/tm.comb
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨⟨hf, hflc, hfun, hfp⟩, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨⟨hx, hxlc, hA, hxp⟩, _⟩ := inv_atom_cons h1 hM1
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, hoSW_str, List.map_cons, List.map_nil] at *
    have hB : isHolTy (hoSW τ 0 (l 2)) = true := by
      simp only [isHolTy, isHolTySpine, Bool.and_eq_true] at hfun; exact hfun.2.2.1
    simp only [M, isHolTm, locallyClosed, locallyClosedList, hf, hx, hflc, hxlc, hB, Bool.and_self,
      toLFTm_comb]
    refine ⟨trivial, trivial, trivial,
      LFProvable.step (base_lookup_tmComb ds) (tmComb_inst _ _ (toLFTy (hoSW τ 0 (l 1))) _)
        fun y hy => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl | rfl
    · simpa [toLFTy_fun] using hfp
    · exact hxp
  · -- 9. hol/tm.abs
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨⟨hv, hvlc, hA, hvp⟩, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨⟨ht, htlc, hB, htp⟩, _, h2, hM2⟩ := inv_atom_cons h1 hM1
    obtain ⟨habs, _⟩ := inv_atom_cons h2 hM2
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil] at *
    have hgnlc : locallyClosed 0 (.app "g" [hoSW τ 0 (l 0)]) = true := by
      simp only [isHolTm, Bool.and_eq_true] at hv; exact hv.1
    obtain ⟨b, hub, hb, hblc, hbeq⟩ := habs _ _ rfl hgnlc hA ht htlc
    have hAlc := (isHolTy_props hA).1
    have htsup : Term.supportedAt 0 (toLFTm (hoSW τ 0 (l 2))) = true := by
      rw [← toLFTm_lc_iff_supportedAt ht 0]; exact htlc
    have hav : abstractVal (varT (encTag (.app "g" [hoSW τ 0 (l 0)])) (toLFTy (hoSW τ 0 (l 1))))
        (toLFTm (hoSW τ 0 (l 2))) = some (toLFTm b) := by
      simp [abstractVal, supportedAt_varT (isHolTy_props hA).2.2.1, htsup, hbeq]
    have hfun : isHolTy (.app "tyapp" [.app "g" [.str "fun"],
        .app "cons" [hoSW τ 0 (l 1), .app "cons" [hoSW τ 0 (l 3), .app "nil" []]]]) = true :=
      isHolTy_fun_of hA hB
    simp only [hub, M, isHolTm, locallyClosed, locallyClosedList, hA, hb, hAlc, hblc,
      hfun, hoSW_str, Bool.and_self, toLFTm_abs, toLFTy_fun]
    refine ⟨trivial, trivial, trivial,
      LFProvable.step (base_lookup_tmAbs ds) (tmAbs_inst hav) fun y hy => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl | rfl <;> simpa [toLFTm_var] using ‹_›
  -- === Part 2: Ten primitive inferences & pair rules (12 rules) ===
  · -- 10. hol/REFL
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨⟨ht, htlc, hA, htp⟩, _⟩ := inv_atom_cons hprems hM
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, hoSW_str, List.map_cons, List.map_nil] at *
    change M ds grants (.app "thm" [.app "nil" [], eqTTerm _ _ _])
    refine ⟨⟨[], rfl, fun _ h => nomatch h⟩,
      isHolTm_eqTTerm hA ht ht, lc_eqTTerm hA htlc htlc, ?_⟩
    rw [toLFSet_of_spine spineList?_nil, List.map_nil, show toLFTm (eqTTerm _ _ _) =
      eqT (toLFTy (hoSW τ 0 (l 1))) (toLFTm (hoSW τ 0 (l 0))) (toLFTm (hoSW τ 0 (l 0))) from rfl]
    exact LFProvable.step (base_lookup_refl ds) (refl_instance ⟨0, []⟩ _ _) fun y hy => by
      simp only [List.mem_singleton] at hy; subst hy; exact htp
  · -- 11. hol/TRANS
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨⟨⟨gs, hgsp, hgall⟩, heq1, heq1lc, hp1⟩, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨⟨⟨ds', hdsp, hdall⟩, heq2, heq2lc, hp2⟩, _, h2, hM2⟩ := inv_atom_cons h1 hM1
    obtain ⟨⟨la, hlasp, huni⟩, _⟩ := inv_atom_cons h2 hM2
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, hoSW_str, List.map_cons, List.map_nil] at *
    have hlags : la = gs := Option.some.inj (hlasp.symm.trans hgsp); subst la
    obtain ⟨us, husp, humem⟩ := huni ds' hdsp
    obtain ⟨hA, hs, _, hslc, _⟩ := inv_isHolTm_eqTTerm heq1 heq1lc
    obtain ⟨_, _, hv, _, hvlc⟩ := inv_isHolTm_eqTTerm heq2 heq2lc
    have huok : unionOfOk (setT (us.map toLFTm)) (setT (gs.map toLFTm)) (setT (ds'.map toLFTm)) = true :=
      unionOfOk_setT fun m => by
        simp only [List.mem_map, humem]
        constructor
        · rintro ⟨x, hx | hx, rfl⟩
          · exact Or.inl ⟨x, hx, rfl⟩
          · exact Or.inr ⟨x, hx, rfl⟩
        · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
          · exact ⟨x, Or.inl hx, rfl⟩
          · exact ⟨x, Or.inr hx, rfl⟩
    change M ds grants (.app "thm" [_, eqTTerm _ _ _])
    refine ⟨⟨us, husp, fun h hh => ((humem h).mp hh).elim (hgall h) (hdall h)⟩,
      isHolTm_eqTTerm hA hs hv, lc_eqTTerm hA hslc hvlc, ?_⟩
    rw [toLFSet_of_spine hgsp] at hp1
    rw [toLFSet_of_spine hdsp] at hp2
    rw [toLFSet_of_spine husp]
    exact LFProvable.step (base_lookup_trans ds)
      (by
        have hi := trans_instance ⟨0, []⟩ (setT (gs.map toLFTm))
          (toLFTy (hoSW τ 0 (l 1))) (toLFTm (hoSW τ 0 (l 2))) (toLFTm (hoSW τ 0 (l 3)))
          (setT (ds'.map toLFTm)) (toLFTm (hoSW τ 0 (l 5))) (setT (us.map toLFTm))
        rw [huok] at hi; exact hi) fun y hy => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
        rcases hy with rfl | rfl | rfl
        · exact hp1
        · exact hp2
        · exact LFProvable.literal ..
  · -- 12. hol/MK_COMB
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨⟨⟨gs, hgsp, hgall⟩, heq1, heq1lc, hp1⟩, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨⟨⟨ds', hdsp, hdall⟩, heq2, heq2lc, hp2⟩, _, h2, hM2⟩ := inv_atom_cons h1 hM1
    obtain ⟨⟨la, hlasp, huni⟩, _⟩ := inv_atom_cons h2 hM2
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, hoSW_str, List.map_cons, List.map_nil] at *
    have hlags : la = gs := Option.some.inj (hlasp.symm.trans hgsp); subst la
    obtain ⟨us, husp, humem⟩ := huni ds' hdsp
    obtain ⟨hfun, hf, hf2, hflc, hf2lc⟩ := inv_isHolTm_eqTTerm heq1 heq1lc
    obtain ⟨_, hx, hy, hxlc, hylc⟩ := inv_isHolTm_eqTTerm heq2 heq2lc
    have hB : isHolTy (hoSW τ 0 (l 2)) = true := by
      simp only [isHolTy, isHolTySpine, Bool.and_eq_true] at hfun; exact hfun.2.2.1
    have huok : unionOfOk (setT (us.map toLFTm)) (setT (gs.map toLFTm)) (setT (ds'.map toLFTm)) = true :=
      unionOfOk_setT fun m => by
        simp only [List.mem_map, humem]
        exact ⟨by rintro ⟨x, h, rfl⟩; exact h.imp (fun a => ⟨x, a, rfl⟩) (fun b => ⟨x, b, rfl⟩),
          by rintro (⟨x, a, rfl⟩ | ⟨x, b, rfl⟩); exact ⟨x, Or.inl a, rfl⟩; exact ⟨x, Or.inr b, rfl⟩⟩
    change M ds grants (.app "thm" [_, eqTTerm _ (.app "comb" _) (.app "comb" _)])
    refine ⟨⟨us, husp, fun h hh => ((humem h).mp hh).elim (hgall h) (hdall h)⟩,
      isHolTm_eqTTerm hB (by simp [isHolTm, hf, hx]) (by simp [isHolTm, hf2, hy]),
      lc_eqTTerm hB (by simp [locallyClosed, locallyClosedList, hflc, hxlc])
        (by simp [locallyClosed, locallyClosedList, hf2lc, hylc]), ?_⟩
    rw [toLFSet_of_spine hgsp] at hp1
    rw [toLFSet_of_spine hdsp] at hp2
    rw [toLFSet_of_spine husp]
    exact LFProvable.step (base_lookup_mkComb ds)
      (by
        have hi := app_instance ⟨0, []⟩ (setT (gs.map toLFTm))
          (toLFTy (hoSW τ 0 (l 1))) (toLFTy (hoSW τ 0 (l 2)))
          (toLFTm (hoSW τ 0 (l 3))) (toLFTm (hoSW τ 0 (l 4)))
          (setT (ds'.map toLFTm)) (toLFTm (hoSW τ 0 (l 6))) (toLFTm (hoSW τ 0 (l 7)))
          (setT (us.map toLFTm))
        rw [huok] at hi; exact hi) fun z hz => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact hp1
        · exact hp2
        · exact LFProvable.literal ..
  · -- 13. hol/ABS
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨⟨⟨gs, hgsp, hgall⟩, heq1, heq1lc, hp1⟩, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨⟨hv, _, hA, hvp⟩, _, h2, hM2⟩ := inv_atom_cons h1 hM1
    obtain ⟨⟨gs', hgsp', habs⟩, _, h3, hM3⟩ := inv_atom_cons h2 hM2
    obtain ⟨hsabs, _, h4, hM4⟩ := inv_atom_cons h3 hM3
    obtain ⟨htabs, _⟩ := inv_atom_cons h4 hM4
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, hoSW_str, List.map_cons, List.map_nil] at *
    have hgs'eq : gs' = gs := Option.some.inj (hgsp'.symm.trans hgsp); subst gs'
    obtain ⟨hB, hs, ht, hslc, htlc⟩ := inv_isHolTm_eqTTerm heq1 heq1lc
    have hgnlc : locallyClosed 0 (.app "g" [hoSW τ 0 (l 4)]) = true := by
      simp only [isHolTm, Bool.and_eq_true] at hv; exact hv.1
    obtain ⟨bs, hbs_eq, hbs, hbslc, hbs_lf⟩ := hsabs _ _ rfl hgnlc hA hs hslc
    obtain ⟨bt, hbt_eq, hbt, hbtlc, hbt_lf⟩ := htabs _ _ rfl hgnlc hA ht htlc
    have hAsup := (isHolTy_props hA).2.2.1
    have hAlc := (isHolTy_props hA).1
    have habs_ok : absentOk (varT (encTag (.app "g" [hoSW τ 0 (l 4)])) (toLFTy (hoSW τ 0 (l 5))))
        (setT (gs.map toLFTm)) = true :=
      absentOk_setT (supportedAt_varT hAsup)
        (by simp [varT, ex, sym]) (by simp [varT, setT, ex, flds, sym])
        fun m hm => by
          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
          exact habs _ _ rfl hgnlc hA hgall g hg
    have hsval : abstractVal (varT (encTag (.app "g" [hoSW τ 0 (l 4)])) (toLFTy (hoSW τ 0 (l 5))))
        (toLFTm (hoSW τ 0 (l 2))) = some (toLFTm bs) := by
      have hss : Term.supportedAt 0 (toLFTm (hoSW τ 0 (l 2))) = true := by
        rw [← toLFTm_lc_iff_supportedAt hs 0]; exact hslc
      simp [abstractVal, supportedAt_varT hAsup, hss, hbs_lf]
    have htval : abstractVal (varT (encTag (.app "g" [hoSW τ 0 (l 4)])) (toLFTy (hoSW τ 0 (l 5))))
        (toLFTm (hoSW τ 0 (l 3))) = some (toLFTm bt) := by
      have hts : Term.supportedAt 0 (toLFTm (hoSW τ 0 (l 3))) = true := by
        rw [← toLFTm_lc_iff_supportedAt ht 0]; exact htlc
      simp [abstractVal, supportedAt_varT hAsup, hts, hbt_lf]
    rw [hbs_eq, hbt_eq]
    change M ds grants (.app "thm" [_, eqTTerm _ (.app "abs" [_, .lam bs]) (.app "abs" [_, .lam bt])])
    refine ⟨⟨gs, hgsp, hgall⟩,
      isHolTm_eqTTerm (isHolTy_fun_of hA hB) (by simp [isHolTm, hA, hbs]) (by simp [isHolTm, hA, hbt]),
      lc_eqTTerm (isHolTy_fun_of hA hB)
        (by simp [locallyClosed, locallyClosedList, hAlc, hbslc])
        (by simp [locallyClosed, locallyClosedList, hAlc, hbtlc]), ?_⟩
    rw [toLFSet_of_spine hgsp] at hp1 ⊢
    exact LFProvable.step (base_lookup_abs ds) (abs_inst habs_ok hsval htval) fun z hz => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
      rcases hz with rfl | rfl
      · exact hp1
      · exact hvp
  · -- 14. hol/BETA
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨⟨hcm, hcmlc, hB, hcmp⟩, _⟩ := inv_atom_cons hprems hM
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, hoSW_str, hoSW_lam, List.map_cons, List.map_nil] at hcm hcmlc hB hcmp ⊢
    simp only [isHolTm, Bool.and_eq_true] at hcm
    obtain ⟨⟨hA, hb_raw⟩, hgnlc, _⟩ := hcm
    obtain ⟨body, hτb, hbeq⟩ := isLam_of_isHolTm_eta (τ := τ) (i := 1) rfl hb_raw
    rw [hbeq] at hb_raw
    have hbody_lc : locallyClosed 1 body = true := by
      rw [← hbeq]
      simp only [locallyClosed, locallyClosedList, Bool.and_eq_true] at hcmlc
      exact hcmlc.1.2.1
    have hgnlc' : locallyClosed 0 (hoSW τ 0 (l 2)) = true := by
      simpa [locallyClosed, locallyClosedList] using hgnlc
    have hvar_hol : isHolTm (.app "var" [.app "g" [hoSW τ 0 (l 2)], hoSW τ 0 (l 0)]) = true := by
      simp [isHolTm, hgnlc, hA]
    have hvar_lc : locallyClosed 0 (.app "var" [.app "g" [hoSW τ 0 (l 2)], hoSW τ 0 (l 0)]) = true := by
      simp [locallyClosed, locallyClosedList, hgnlc', (isHolTy_props hA).1]
    have heta : hoSW τ 0 (.lam (.app "@apply" [l 1, bv 0])) = .lam body := hoSW_eta_lam hτb
    have hbeta : hoSW τ 0 (.app "@apply" [l 1, .app "var" [.app "g" [l 2], l 0]]) =
        hoSubst (hoBetaMap 0 [.app "var" [.app "g" [hoSW τ 0 (l 2)], hoSW τ 0 (l 0)]]) body := by
      have := hoSW_beta1 (u := .app "var" [.app "g" [l 2], l 0]) hτb
      simpa [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte] using this
    have hr_hol : isHolTm (hoSubst (hoBetaMap 0 [.app "var" [.app "g" [hoSW τ 0 (l 2)], hoSW τ 0 (l 0)]]) body) = true := by
      rw [← hoInstMap_zero]; exact isHolTm_hoInstMap hvar_hol hvar_lc 0 body hb_raw
    have hr_lc : locallyClosed 0 (hoSubst (hoBetaMap 0 [.app "var" [.app "g" [hoSW τ 0 (l 2)], hoSW τ 0 (l 0)]]) body) = true := by
      rw [← hoInstMap_zero]; exact locallyClosed_hoInstMap hvar_lc 0 body hbody_lc
    have hopen : openVal (toLFTm body) (varT (encTag (.app "g" [hoSW τ 0 (l 2)])) (toLFTy (hoSW τ 0 (l 0)))) =
        some (toLFTm (hoSubst (hoBetaMap 0 [.app "var" [.app "g" [hoSW τ 0 (l 2)], hoSW τ 0 (l 0)]]) body)) := by
      have hbsup : Term.supportedAt 1 (toLFTm body) = true := by
        rw [← toLFTm_lc_iff_supportedAt hb_raw 1]; exact hbody_lc
      have hvsup : Term.supportedAt 0 (varT (encTag (.app "g" [hoSW τ 0 (l 2)])) (toLFTy (hoSW τ 0 (l 0)))) = true :=
        supportedAt_varT (isHolTy_props hA).2.2.1
      rw [toLFTm_open_beta hvar_hol hvar_lc hb_raw]
      simp [openVal, hbsup, hvsup]
    change M ds grants (.app "thm" [.app "nil" [],
      eqTTerm _ (.app "comb" [.app "abs" [_, hoSW τ 0 (.lam (.app "@apply" [l 1, bv 0]))], _])
        (hoSW τ 0 (.app "@apply" [l 1, .app "var" [.app "g" [l 2], l 0]]))])
    rw [heta, hbeta]
    refine ⟨⟨[], rfl, fun _ h => nomatch h⟩,
      isHolTm_eqTTerm hB (by simp [isHolTm, hA, hb_raw, hvar_hol]) hr_hol,
      lc_eqTTerm hB (by simp [locallyClosed, locallyClosedList, (isHolTy_props hA).1, hbody_lc, hgnlc']) hr_lc, ?_⟩
    rw [toLFSet_of_spine spineList?_nil, List.map_nil]
    have hcmp' : LFProvable ds grants (jd "hol.tm"
        [combT (bnd (toLFTy (hoSW τ 0 (l 0))) (toLFTm body))
          (varT (encTag (.app "g" [hoSW τ 0 (l 2)])) (toLFTy (hoSW τ 0 (l 0)))),
         toLFTy (hoSW τ 0 (l 3))]) := by
      simpa [heta, hbeq, toLFTm_comb, toLFTm_abs, toLFTm_var] using hcmp
    exact LFProvable.step (base_lookup_beta ds) (beta_inst hopen) fun z hz => by
      simp only [List.mem_singleton] at hz; subst hz; exact hcmp'
  · -- 15. hol/ASSUME
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨⟨hp, hplc, _, hpp⟩, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨hseq, _⟩ := inv_atom_cons h1 hM1
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, hoSW_str, List.map_cons, List.map_nil] at *
    rw [hseq]
    refine ⟨⟨[hoSW τ 0 (l 0)], rfl, fun h hh => by
        simp only [List.mem_singleton] at hh; subst hh; exact ⟨hp, hplc⟩⟩,
      hp, hplc, ?_⟩
    rw [toLFSet_of_spine (show spineList? (.app "cons" [hoSW τ 0 (l 0), .app "nil" []]) =
      some [hoSW τ 0 (l 0)] from rfl), List.map_singleton]
    exact LFProvable.step (base_lookup_assume ds)
      (by rw [assume_instance, singletonOfOk_setT_one]; rfl) fun z hz => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
        rcases hz with rfl | rfl
        · simpa [toLFTy_bool, typing] using hpp
        · exact LFProvable.literal ..
  · -- 16. hol/EQ_MP
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨⟨⟨gs, hgsp, hgall⟩, heq1, heq1lc, hp1⟩, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨⟨⟨ds', hdsp, hdall⟩, _, _, hp2⟩, _, h2, hM2⟩ := inv_atom_cons h1 hM1
    obtain ⟨⟨la, hlasp, huni⟩, _⟩ := inv_atom_cons h2 hM2
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, hoSW_str, List.map_cons, List.map_nil] at *
    have hlags : la = gs := Option.some.inj (hlasp.symm.trans hgsp); subst la
    obtain ⟨us, husp, humem⟩ := huni ds' hdsp
    obtain ⟨_, _, hq, _, hqlc⟩ := inv_isHolTm_eqTTerm heq1 heq1lc
    have huok : unionOfOk (setT (us.map toLFTm)) (setT (gs.map toLFTm)) (setT (ds'.map toLFTm)) = true :=
      unionOfOk_setT fun m => by
        simp only [List.mem_map, humem]
        exact ⟨by rintro ⟨x, h, rfl⟩; exact h.imp (fun a => ⟨x, a, rfl⟩) (fun b => ⟨x, b, rfl⟩),
          by rintro (⟨x, a, rfl⟩ | ⟨x, b, rfl⟩); exact ⟨x, Or.inl a, rfl⟩; exact ⟨x, Or.inr b, rfl⟩⟩
    refine ⟨⟨us, husp, fun h hh => ((humem h).mp hh).elim (hgall h) (hdall h)⟩, hq, hqlc, ?_⟩
    rw [toLFSet_of_spine hgsp] at hp1
    rw [toLFSet_of_spine hdsp] at hp2
    rw [toLFSet_of_spine husp]
    exact LFProvable.step (base_lookup_eqMp ds)
      (by
        have hi := eqMp_instance ⟨0, []⟩ (setT (gs.map toLFTm))
          (toLFTm (hoSW τ 0 (l 1))) (toLFTm (hoSW τ 0 (l 2)))
          (setT (ds'.map toLFTm)) (setT (us.map toLFTm))
        rw [huok] at hi; exact hi) fun z hz => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact hp1
        · exact hp2
        · exact LFProvable.literal ..
  · -- 17. hol/DEDUCT_ANTISYM_RULE
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨⟨⟨gs, hgsp, hgall⟩, hp, hplc, hpp⟩, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨⟨⟨ds', hdsp, hdall⟩, hq, hqlc, hqp⟩, _, h2, hM2⟩ := inv_atom_cons h1 hM1
    obtain ⟨⟨gs0, g1s, hgs0, hg1sp, hg1mem⟩, _, h3, hM3⟩ := inv_atom_cons h2 hM2
    obtain ⟨⟨ds0, d1s, hds0, hd1sp, hd1mem⟩, _, h4, hM4⟩ := inv_atom_cons h3 hM3
    obtain ⟨⟨la, hlasp, huni⟩, _⟩ := inv_atom_cons h4 hM4
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, hoSW_str, List.map_cons, List.map_nil] at *
    have hgs0eq : gs0 = gs := Option.some.inj (hgs0.symm.trans hgsp); subst gs0
    have hds0eq : ds0 = ds' := Option.some.inj (hds0.symm.trans hdsp); subst ds0
    have hlaeq : la = g1s := Option.some.inj (hlasp.symm.trans hg1sp); subst la
    obtain ⟨us, husp, humem⟩ := huni d1s hd1sp
    have hr1 : removeOfOk (setT (g1s.map toLFTm)) (toLFTm (hoSW τ 0 (l 3))) (setT (gs.map toLFTm)) = true :=
      removeOfOk_setT fun m => by
        simp only [List.mem_map, hg1mem]
        exact ⟨by rintro ⟨x, ⟨hx, hne⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, fun e => hne (toLFTm_inj e)⟩,
          by rintro ⟨⟨x, hx, rfl⟩, hne⟩; exact ⟨x, ⟨hx, fun e => hne (congrArg toLFTm e)⟩, rfl⟩⟩
    have hr2 : removeOfOk (setT (d1s.map toLFTm)) (toLFTm (hoSW τ 0 (l 1))) (setT (ds'.map toLFTm)) = true :=
      removeOfOk_setT fun m => by
        simp only [List.mem_map, hd1mem]
        exact ⟨by rintro ⟨x, ⟨hx, hne⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, fun e => hne (toLFTm_inj e)⟩,
          by rintro ⟨⟨x, hx, rfl⟩, hne⟩; exact ⟨x, ⟨hx, fun e => hne (congrArg toLFTm e)⟩, rfl⟩⟩
    have huok : unionOfOk (setT (us.map toLFTm)) (setT (g1s.map toLFTm)) (setT (d1s.map toLFTm)) = true :=
      unionOfOk_setT fun m => by
        simp only [List.mem_map, humem]
        exact ⟨by rintro ⟨x, h, rfl⟩; exact h.imp (fun a => ⟨x, a, rfl⟩) (fun b => ⟨x, b, rfl⟩),
          by rintro (⟨x, a, rfl⟩ | ⟨x, b, rfl⟩); exact ⟨x, Or.inl a, rfl⟩; exact ⟨x, Or.inr b, rfl⟩⟩
    change M ds grants (.app "thm" [_, eqTTerm _ _ _])
    refine ⟨⟨us, husp, fun h hh => ((humem h).mp hh).elim
        (fun a => hgall h ((hg1mem h).mp a).1) (fun b => hdall h ((hd1mem h).mp b).1)⟩,
      isHolTm_eqTTerm rfl hp hq, lc_eqTTerm rfl hplc hqlc, ?_⟩
    rw [toLFSet_of_spine hgsp] at hpp
    rw [toLFSet_of_spine hdsp] at hqp
    rw [toLFSet_of_spine husp]
    exact LFProvable.step (base_lookup_deduct ds)
      (by
        have hi := deduct_instance ⟨0, []⟩ (setT (gs.map toLFTm))
          (toLFTm (hoSW τ 0 (l 1))) (setT (ds'.map toLFTm)) (toLFTm (hoSW τ 0 (l 3)))
          (setT (g1s.map toLFTm)) (setT (d1s.map toLFTm)) (setT (us.map toLFTm))
        rw [hr1, hr2, huok] at hi; exact hi) fun z hz => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl
        · exact hpp
        · exact hqp
        · exact LFProvable.literal ..
        · exact LFProvable.literal ..
        · exact LFProvable.literal ..
  · -- 18. hol/INST
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨⟨⟨gs, hgsp, hgall⟩, hp, hplc, hpp⟩, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨⟨ms, hssp, hmall⟩, _, h2, hM2⟩ := inv_each_cons h1 hM1
    obtain ⟨himg, _, h3, hM3⟩ := inv_atom_cons h2 hM2
    obtain ⟨hsub, _⟩ := inv_atom_cons h3 hM3
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, hoSW_updLoc_self] at *
    obtain ⟨ps, rfl, hpswf, hpslf⟩ := inst_pair_list_extract hmall
    obtain ⟨gs2, hgs2sp, hgs2all, hgs2mem⟩ := himg ps hpswf hssp gs hgsp hgall
    obtain ⟨hp2, hp2lc, _, hp2eq⟩ := hsub ps hpswf hssp hp hplc
    have hcl : ∀ q ∈ lfTermPairs ps, Term.supportedAt 0 q.1 = true ∧ Term.supportedAt 0 q.2 = true :=
      fun q hq => ⟨(lfTermPairs_wf hpswf q hq).2.1, (lfTermPairs_wf hpswf q hq).2.2.1⟩
    have hgssup : ∀ m ∈ gs.map toLFTm, Term.supportedAt 0 m = true := fun m hm => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
      rw [← toLFTm_lc_iff_supportedAt (hgall g hg).1 0]; exact (hgall g hg).2
    have hpsup : Term.supportedAt 0 (toLFTm (hoSW τ 0 (l 1))) = true := by
      rw [← toLFTm_lc_iff_supportedAt hp 0]; exact hplc
    have himgok := imageOfOk_setT hcl hgssup hgs2mem
    have hsubval : substVal (ex ((lfTermPairs ps).map fun p => ex [p.1, p.2]))
        (toLFTm (hoSW τ 0 (l 1))) = some (toLFTm (hoSW τ 0 (l 5))) := by
      simp only [substVal, decodePairs_ex_pairs, pairsClosed, Bool.and_eq_true, List.all_eq_true,
        hpsup, and_true, hp2eq]
      rw [ite_eq_left hcl]
    refine ⟨⟨gs2, hgs2sp, hgs2all⟩, hp2, hp2lc, ?_⟩
    rw [toLFSet_of_spine hgsp] at hpp
    rw [toLFSet_of_spine hgs2sp]
    exact LFProvable.step (base_lookup_inst ds) (inst_inst himgok hsubval) fun z hz => by
      simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | ⟨e, ⟨q, hq, rfl⟩, rfl⟩ | rfl
      · exact hpp
      · exact LFProvable.literal ..
      · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hq
        exact hpslf p hp'
      · exact LFProvable.literal ..
  · -- 19. hol/inst-pair
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨⟨hv, _, hA, hvp⟩, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨⟨hu, hulc, _, hup⟩, _⟩ := inv_atom_cons h1 hM1
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil] at *
    have hnlc : locallyClosed 0 (hoSW τ 0 (l 0)) = true := by
      simp only [isHolTm, locallyClosed, locallyClosedList, Bool.and_eq_true] at hv; exact hv.1.1
    refine ⟨hoSW τ 0 (l 0), hoSW τ 0 (l 1), hoSW τ 0 (l 2), rfl, hnlc, hA, hu, hulc, ?_⟩
    simp only [toLFInstPair, toLFTm_var]
    exact LFProvable.step (base_lookup_instPair ds) (instPair_inst _ _ _) fun z hz => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
      rcases hz with rfl | rfl <;> assumption
  · -- 20. hol/INST_TYPE
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨⟨⟨gs, hgsp, hgall⟩, hp, hplc, hpp⟩, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨⟨ms, hssp, hmall⟩, _, h2, hM2⟩ := inv_each_cons h1 hM1
    obtain ⟨himg, _, h3, hM3⟩ := inv_atom_cons h2 hM2
    obtain ⟨hsub, _⟩ := inv_atom_cons h3 hM3
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, hoSW_updLoc_self] at *
    obtain ⟨ps, rfl, hpswf, hpslf⟩ := type_pair_list_extract hmall
    obtain ⟨gs2, hgs2sp, hgs2all, hgs2mem⟩ := himg ps hpswf hssp gs hgsp hgall
    obtain ⟨hp2, hp2lc, _, hp2eq⟩ := hsub ps hpswf hssp hp hplc
    have hcl : ∀ q ∈ lfTypePairs ps, Term.supportedAt 0 q.1 = true ∧ Term.supportedAt 0 q.2 = true :=
      fun q hq => ⟨(lfTypePairs_wf hpswf.toTySubstWf q hq).2.1,
        (lfTypePairs_wf hpswf.toTySubstWf q hq).2.2.1⟩
    have hgssup : ∀ m ∈ gs.map toLFTm, Term.supportedAt 0 m = true := fun m hm => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
      rw [← toLFTm_lc_iff_supportedAt (hgall g hg).1 0]; exact (hgall g hg).2
    have hpsup : Term.supportedAt 0 (toLFTm (hoSW τ 0 (l 1))) = true := by
      rw [← toLFTm_lc_iff_supportedAt hp 0]; exact hplc
    have himgok := imageOfOk_setT hcl hgssup hgs2mem
    have hsubval : substVal (ex ((lfTypePairs ps).map fun p => ex [p.1, p.2]))
        (toLFTm (hoSW τ 0 (l 1))) = some (toLFTm (hoSW τ 0 (l 5))) := by
      simp only [substVal, decodePairs_ex_pairs, pairsClosed, Bool.and_eq_true, List.all_eq_true,
        hpsup, and_true, hp2eq]
      rw [ite_eq_left hcl]
    refine ⟨⟨gs2, hgs2sp, hgs2all⟩, hp2, hp2lc, ?_⟩
    rw [toLFSet_of_spine hgsp] at hpp
    rw [toLFSet_of_spine hgs2sp]
    exact LFProvable.step (base_lookup_instType ds) (instType_inst himgok hsubval) fun z hz => by
      simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | ⟨e, ⟨q, hq, rfl⟩, rfl⟩ | rfl
      · exact hpp
      · exact LFProvable.literal ..
      · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hq
        exact hpslf p hp'
      · exact LFProvable.literal ..
  · -- 21. hol/type-pair
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨⟨ha, hap⟩, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨⟨htau, htaup⟩, _⟩ := inv_atom_cons h1 hM1
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil] at *
    have halc : locallyClosed 0 (hoSW τ 0 (l 0)) = true := by simpa [isHolTy] using ha
    refine ⟨hoSW τ 0 (l 0), hoSW τ 0 (l 1), rfl, halc, htau, ?_⟩
    simp only [toLFTypePair]
    exact LFProvable.step (base_lookup_typePair ds) (typePair_inst _ _) fun z hz => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
      rcases hz with rfl | rfl <;> assumption
  -- === Part 3: 7 `admit` rules (vacuous for `InferInst`, handled explicitly below) ===
  · cases hkind
  · cases hkind
  · cases hkind
  · cases hkind
  · cases hkind
  · cases hkind
  · cases hkind
  -- === Part 4: Export sequent verification (1 rule) ===
  · -- 29. hol/export-thm
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨⟨⟨gs, hgsp, _⟩, hp, hplc, hthp⟩, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨⟨_, _, _, hpbp⟩, _, h2, hM2⟩ := inv_atom_cons h1 hM1
    obtain ⟨⟨ss, hssp, hsall⟩, _, h3, hM3⟩ := inv_each_cons h2 hM2
    obtain ⟨⟨ss0, hss0, hnodup⟩, _, h4, hM4⟩ := inv_atom_cons h3 hM3
    obtain ⟨⟨gs0, hgs0, hsub1⟩, _, h5, hM5⟩ := inv_atom_cons h4 hM4
    obtain ⟨⟨ss1, hss1, hsub2⟩, _⟩ := inv_atom_cons h5 hM5
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, hoSW_str, List.map_cons, List.map_nil,
      hoSW_updLoc_self] at *
    have hss0eq : ss0 = ss := Option.some.inj (hss0.symm.trans hssp); subst ss0
    have hgs0eq : gs0 = gs := Option.some.inj (hgs0.symm.trans hgsp); subst gs0
    have hss1eq : ss1 = ss := Option.some.inj (hss1.symm.trans hssp); subst ss1
    refine ⟨⟨gs, ss, hgsp, hssp, hnodup,
        fun x => ⟨hsub1 ss hssp x, hsub2 gs hgsp x⟩,
        fun h hh => let ⟨a, b, _, c⟩ := hsall h hh; ⟨a, b, c⟩⟩,
      hp, hplc, hpbp, hthp⟩
  -- === Part 5a: Names, unary nats, lists, finite sets & lookup (27 rules) ===
  · -- 30. name/g
    injection hconcls with hc; subst hc; rw [hconcl]
    have hlc := (inv_solWf_loc hwf (by decide : 0 < 1)).1
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M]
    exact ⟨by simp [locallyClosed, locallyClosedList, hlc], hoSW τ 0 (l 0), Or.inl rfl⟩
  · -- 31. name/q
    injection hconcls with hc; subst hc; rw [hconcl]
    have hlc := (inv_solWf_loc hwf (by decide : 0 < 1)).1
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M]
    exact ⟨by simp [locallyClosed, locallyClosedList, hlc], hoSW τ 0 (l 0), Or.inr rfl⟩
  · -- 32. nat/z
    injection hconcls with hc; subst hc; rw [hconcl]
    exact ⟨0, rfl⟩
  · -- 33. nat/s
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨⟨m, hm⟩, _⟩ := inv_atom_cons hprems hM
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M, unaryNat?] at hm ⊢
    exact ⟨m + 1, by simp [hm]⟩
  · -- 34. mem/hit
    injection hconcls with hc; subst hc; rw [hconcl]
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M, spineList?,
      Option.map_eq_some_iff]
    rintro l ⟨_, _, rfl⟩; exact List.mem_cons_self
  · -- 35. mem/tail
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨_, _, h1, hM1⟩ := inv_neq_cons hprems hM
    obtain ⟨hm, _⟩ := inv_atom_cons h1 hM1
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M, spineList?,
      Option.map_eq_some_iff] at hm ⊢
    rintro l ⟨lr, hlr, rfl⟩; exact List.mem_cons_of_mem _ (hm lr hlr)
  · -- 36. notin/nil
    injection hconcls with hc; subst hc; rw [hconcl]
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M]
    exact ⟨[], rfl, by simp⟩
  · -- 37. notin/cons
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hned, _, h1, hM1⟩ := inv_neq_cons hprems hM
    have hne := hoDiffers_neq_loc_loc hwf (by decide) (by decide) (by decide) (by decide) hned
    obtain ⟨⟨lr, hlr, hni⟩, _⟩ := inv_atom_cons h1 hM1
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at hne hlr hni ⊢
    exact ⟨hoSW τ 0 (l 1) :: lr, by simp [hlr], by simp [hne, hni]⟩
  · -- 38. distinct/nil
    injection hconcls with hc; subst hc; rw [hconcl]
    exact ⟨[], rfl, List.nodup_nil⟩
  · -- 39. distinct/cons
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨⟨lr, hlr, hni⟩, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨⟨lr', hlr', hnd⟩, _⟩ := inv_atom_cons h1 hM1
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at *
    have heqlr : lr' = lr := Option.some.inj (hlr'.symm.trans hlr)
    rw [heqlr] at hnd
    exact ⟨hoSW τ 0 (l 0) :: lr, by simp [hlr], List.nodup_cons.mpr ⟨hni, hnd⟩⟩
  · -- 40. subset/nil
    injection hconcls with hc; subst hc; rw [hconcl]
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M]
    exact ⟨[], rfl, fun _ _ _ h => nomatch h⟩
  · -- 41. subset/cons
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hm, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨⟨lr, hlr, hsub⟩, _⟩ := inv_atom_cons h1 hM1
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at *
    refine ⟨hoSW τ 0 (l 0) :: lr, by simp [hlr], fun lb hlb x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hm lb hlb
    · exact hsub lb hlb x hx
  · -- 42. singleton/def
    injection hconcls with hc; subst hc; rw [hconcl]
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M]
  · -- 43. set-add/in
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hm, _⟩ := inv_atom_cons hprems hM
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at hm ⊢
    intro ls hls
    exact ⟨ls, hls, fun m => ⟨Or.inr, fun h => h.elim (fun e => e ▸ hm ls hls) id⟩⟩
  · -- 44. set-add/out
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨⟨ls', hls', _⟩, _⟩ := inv_atom_cons hprems hM
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at hls' ⊢
    intro ls hls
    exact ⟨hoSW τ 0 (l 0) :: ls, by simp [hls], fun _ => List.mem_cons⟩
  · -- 45. union/nil
    injection hconcls with hc; subst hc; rw [hconcl]
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M]
    exact ⟨[], rfl, fun lb hlb => ⟨lb, hlb, by simp⟩⟩
  · -- 46. union/cons
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨⟨lr, hlr, huni⟩, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨hadd, _⟩ := inv_atom_cons h1 hM1
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at *
    refine ⟨hoSW τ 0 (l 3) :: lr, by simp [hlr], fun lb hlb => ?_⟩
    obtain ⟨lu, hlu, humem⟩ := huni lb hlb
    obtain ⟨lres, hlres, hrmem⟩ := hadd lu hlu
    exact ⟨lres, hlres, fun m => by
      simp only [hrmem, humem, List.mem_cons, or_assoc]⟩
  · -- 47. remove/nil
    injection hconcls with hc; subst hc; rw [hconcl]
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M]
    exact ⟨[], [], rfl, rfl, by simp⟩
  · -- 48. remove/hit
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨⟨ls, lr, hls, hlr, hmem⟩, _⟩ := inv_atom_cons hprems hM
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at *
    refine ⟨hoSW τ 0 (l 0) :: ls, lr, by simp [hls], hlr, fun m => ?_⟩
    simp only [hmem, List.mem_cons]
    exact ⟨fun ⟨a, b⟩ => ⟨Or.inr a, b⟩, fun ⟨a, b⟩ => ⟨a.resolve_left b, b⟩⟩
  · -- 49. remove/miss
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hned, _, h1, hM1⟩ := inv_neq_cons hprems hM
    have hne := hoDiffers_neq_loc_loc hwf (by decide) (by decide) (by decide) (by decide) hned
    obtain ⟨⟨ls, lr, hls, hlr, hmem⟩, _⟩ := inv_atom_cons h1 hM1
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at *
    refine ⟨hoSW τ 0 (l 1) :: ls, hoSW τ 0 (l 1) :: lr, by simp [hls], by simp [hlr], fun m => ?_⟩
    simp only [List.mem_cons, hmem]
    exact ⟨fun h => h.elim (fun e => ⟨Or.inl e, e ▸ hne.symm⟩) (fun ⟨a, b⟩ => ⟨Or.inr a, b⟩),
      fun ⟨a, b⟩ => a.imp id (fun hm => ⟨hm, b⟩)⟩
  · -- 50. len/nil
    injection hconcls with hc; subst hc; rw [hconcl]
    exact ⟨[], rfl, rfl⟩
  · -- 51. len/cons
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨⟨lr, hlr, hlen⟩, _⟩ := inv_atom_cons hprems hM
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M, unaryNat?] at *
    exact ⟨hoSW τ 0 (l 2) :: lr, by simp [hlr], by simp [hlen]⟩
  · -- 52. map-tv/nil
    injection hconcls with hc; subst hc; rw [hconcl]
    exact ⟨[], rfl, rfl⟩
  · -- 53. map-tv/cons
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨⟨lr, hlr, hts⟩, _⟩ := inv_atom_cons hprems hM
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at *
    exact ⟨hoSW τ 0 (l 2) :: lr, by simp [hlr], by simp [hts]⟩
  · -- 54. lookup/nil
    injection hconcls with hc; subst hc; rw [hconcl]
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M]
    intro ps hps
    simp only [spineList?, Option.some.injEq] at hps
    have := pairSpine_nil_iff.mp hps.symm; subst this
    exact Or.inl ⟨by trivial, rfl⟩
  · -- 55. lookup/hit
    injection hconcls with hc; subst hc; rw [hconcl]
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M]
    intro ps hps
    obtain ⟨rest, rfl, _⟩ := spine_pair_cons_inv hps
    exact Or.inr ⟨hoSW τ 0 (l 1), rfl, by simp⟩
  · -- 56. lookup/miss
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hned, _, h1, hM1⟩ := inv_neq_cons hprems hM
    have hne := hoDiffers_neq_loc_loc hwf (by decide) (by decide) (by decide) (by decide) hned
    obtain ⟨hlook, _⟩ := inv_atom_cons h1 hM1
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at *
    intro ps hps
    obtain ⟨rest, rfl, hrest⟩ := spine_pair_cons_inv hps
    have hne' : hoSW τ 0 (l 1) ≠ hoSW τ 0 (l 0) := hne.symm
    simpa [List.find?_cons, decide_eq_false hne'] using hlook rest hrest
  -- === Part 5b: Capture-avoiding term substitution & abstraction (7 rules) ===
  · -- 57. subst/fv
    injection hconcls with hc; subst hc; rw [hconcl]
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M]
    intro ps hps _ ht htlc
    cases hkv : hoSW τ 0 (l 1) with
    | app g gargs =>
        rw [hkv] at ht htlc
        cases gargs with
        | cons b grest =>
            cases grest with
            | nil =>
                by_cases hg : g = "lv"
                · subst hg
                  cases b with
                  | name k =>
                      have hnone : lookupAt (lfTermPairs ps) 0 (fvar k) = none :=
                        lookupAt_fvar_none (fun p hp =>
                          ⟨(lfTermPairs_wf hps p hp).2.1, by simp [(lfTermPairs_wf hps p hp).2.2.2]⟩) 0
                      refine ⟨ht, htlc, fun _ hm => Or.inl hm, ?_⟩
                      change fvar k = substAt (lfTermPairs ps) 0 (fvar k)
                      change fvar k = match lookupAt (lfTermPairs ps) 0 (fvar k) with
                        | some v => v | none => fvar k
                      rw [hnone]
                  | _ => simp [isHolTm] at ht
                · simp [isHolTm, hg] at ht
            | cons _ _ => simp [isHolTm] at ht
        | nil => simp [isHolTm] at ht
    | _ => rw [hkv] at ht; simp [isHolTm] at ht
  · -- 58. subst/const
    injection hconcls with hc; subst hc; rw [hconcl]
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M]
    intro ps hps _ ht htlc
    have hty : isHolTy (hoSW τ 0 (l 2)) = true := by
      simp only [isHolTm, Bool.and_eq_true] at ht; exact ht.2
    exact ⟨ht, htlc, fun _ hm => Or.inl hm, (substT_tm_const hps hty).symm⟩
  · -- 59. subst/var-hit
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hlook, _⟩ := inv_atom_cons hprems hM
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at hlook ⊢
    intro ps hps hsp _ _
    rcases hlook ps hsp with ⟨habs, _⟩ | ⟨v, hveq, hfind⟩
    · simp at habs
    · simp only [TCalcSpec.Term.app.injEq, List.cons.injEq, true_and, and_true] at hveq
      subst hveq
      simp only [Option.map_eq_some_iff] at hfind
      obtain ⟨p, hpfind, hp2⟩ := hfind
      rw [← hp2]
      have hpmem := List.mem_of_find?_eq_some hpfind
      have hpwf := hps p hpmem
      have hlf := lookupAt_lfTermPairs hps (.app "var" [hoSW τ 0 (l 1), hoSW τ 0 (l 2)])
      rw [hpfind] at hlf
      refine ⟨hpwf.2.1, hpwf.2.2, fun m hm => Or.inr ⟨p, hpmem, hm⟩, ?_⟩
      change toLFTm p.2 = substAt (lfTermPairs ps) 0 (varT _ _)
      simp only [varT, ex, flds, substAt]
      rw [show lookupAt (lfTermPairs ps) 0 (.node .expr (.cons 0 (sym "hol:var")
        (.cons 0 (str (encTag (hoSW τ 0 (l 1)))) (.cons 0 (toLFTy (hoSW τ 0 (l 2))) .nil)))) =
        some (toLFTm p.2) from hlf]
  · -- 60. subst/var-miss
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hlook, _⟩ := inv_atom_cons hprems hM
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at hlook ⊢
    intro ps hps hsp ht htlc
    rcases hlook ps hsp with ⟨_, hnone⟩ | ⟨_, habs, _⟩
    · have hty : isHolTy (hoSW τ 0 (l 2)) = true := by
        simp only [isHolTm, Bool.and_eq_true] at ht; exact ht.2
      have hlf := lookupAt_lfTermPairs hps (.app "var" [hoSW τ 0 (l 1), hoSW τ 0 (l 2)])
      rw [hnone] at hlf
      exact ⟨ht, htlc, fun _ hm => Or.inl hm, (substT_tm_var_miss hps hty hlf).symm⟩
    · simp at habs
  · -- 61. subst/comb
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hf_ih, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨hx_ih, _⟩ := inv_atom_cons h1 hM1
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at *
    intro ps hps hsp ht htlc
    simp only [isHolTm, Bool.and_eq_true] at ht
    simp only [locallyClosed, locallyClosedList, Bool.and_eq_true] at htlc
    obtain ⟨hf2, hf2lc, hftag, hf2eq⟩ := hf_ih ps hps hsp ht.1 htlc.1
    obtain ⟨hx2, hx2lc, hxtag, hx2eq⟩ := hx_ih ps hps hsp ht.2 htlc.2.1
    refine ⟨by simp [isHolTm, hf2, hx2], by simp [locallyClosed, locallyClosedList, hf2lc, hx2lc],
      fun m hm => by
        simp only [tmTagNames, List.mem_append] at hm ⊢
        rcases hm with hm | hm
        · exact (hftag m hm).imp Or.inl id
        · exact (hxtag m hm).imp Or.inr id,
      by simp [toLFTm_comb, substT_tm_comb hps, hf2eq, hx2eq]⟩
  · -- 62. subst/abs
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨⟨k, hbk, hih⟩, _⟩ := inv_fresh_cons hprems hM
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
      hoSW_updLoc_other (by decide : 1 ≠ 0), M] at hih ⊢
    intro ps hps hsp ht htlc
    simp only [hoSW_lam, isHolTm, Bool.and_eq_true] at ht
    obtain ⟨hT, hb1_raw⟩ := ht
    obtain ⟨b₁, hτ1, hb1_eq⟩ := isLam_of_isHolTm_eta (τ := τ) (i := 2) rfl hb1_raw
    rw [hb1_eq] at hb1_raw
    have hb1_lc : locallyClosed 1 b₁ = true := by
      rw [← hb1_eq]
      simp only [hoSW_lam, locallyClosed, locallyClosedList, Bool.and_eq_true] at htlc
      exact htlc.2.1
    have hτ1' : updLoc τ 0 (freshAtom k) (.vLocal 2) = some (.lam b₁) := by
      rw [updLoc_other τ (by decide : 2 ≠ 0)]; exact hτ1
    have hopen1 := hoSWAppFrom_beta1 (arg := l 0) hτ1'
    rw [hoSW_updLoc_self] at hopen1
    rw [hopen1] at hih
    obtain ⟨hu_hol, hu_lc, hu_tag, hu_eq⟩ := hih ps hps hsp
      (isHolTm_hoInstMap rfl rfl 0 b₁ hb1_raw) (locallyClosed_hoInstMap rfl 0 b₁ hb1_lc)
    obtain ⟨b₂, hτ2'⟩ := isLam_of_isHolTm_apply hu_hol
    have hτ2 : τ (.vLocal 3) = some (.lam b₂) := by
      rwa [updLoc_other τ (by decide : 3 ≠ 0)] at hτ2'
    have hopen2 := hoSWAppFrom_beta1 (arg := l 0) hτ2'
    rw [hoSW_updLoc_self] at hopen2
    rw [hopen2] at hu_hol hu_lc hu_tag hu_eq
    -- Show `k` cannot appear in any tag name of `b₂[freshAtom k]`.
    have hnb_s := (inv_solWf_loc hwf (by decide : 1 < 5)).2
    have hnb_b1 : namesBelow bound (.lam b₁) := by
      obtain ⟨v, hv, _, _, hnb, _, _⟩ := hwf 2 (by decide : 2 < 5)
      rw [hτ1] at hv; cases Option.some.inj hv; exact hnb
    have hnb_b2 : namesBelow bound (.lam b₂) := by
      obtain ⟨v, hv, _, _, hnb, _, _⟩ := hwf 3 (by decide : 3 < 5)
      rw [hτ2] at hv; cases Option.some.inj hv; exact hnb
    have hk_not_tag : k ∉ tmTagNames (hoSubst (hoInstMap 0 (freshAtom k)) b₂) := by
      intro hkm
      rcases hu_tag k hkm with h1 | ⟨p, hp, h2⟩
      · rw [tmTagNames_open_fresh 0 b₁ hb1_raw] at h1
        have := hnb_b1 k (by simpa [namesOf] using tmTagNames_sub_namesOf h1); omega
      · have hs_eq := spineOf_of_spineList? hsp
        have hmem_pair : .app "pair" [p.1, p.2] ∈ pairSpine ps :=
          List.mem_map.mpr ⟨p, hp, rfl⟩
        have hsub_s : ∀ {xs : List TTerm} {x : TTerm}, x ∈ xs → ∀ m ∈ namesOf x, m ∈ namesOf (spineOf xs) := by
          intro xs
          induction xs with
          | nil => intro _ h; cases h
          | cons hd tl ih =>
              intro x hx m hm
              simp only [spineOf, namesOf, namesOfList, List.append_nil, List.mem_append]
              rcases List.mem_cons.mp hx with rfl | hx
              · exact Or.inl hm
              · exact Or.inr (ih hx m hm)
        have hkn : k ∈ namesOf (hoSW τ 0 (l 1)) := by
          rw [hs_eq]
          exact hsub_s hmem_pair k (by
            simp only [namesOf, namesOfList, List.append_nil, List.mem_append]
            exact Or.inr (tmTagNames_sub_namesOf h2))
        have := hnb_s k hkn; omega
    obtain ⟨hb2_hol, hb2_tag⟩ := isHolTm_of_open_fresh 0 b₂ hu_hol hk_not_tag
    have hb2_lc : locallyClosed 1 b₂ = true := locallyClosed_of_open_fresh 0 b₂ hu_lc
    have hkf1 : k ∉ fvsOf (toLFTm b₁) := fun hm => by
      have := hnb_b1 k (toLFTm_fvs_sub hb1_raw k hm); omega
    have hkf2 : k ∉ fvsOf (toLFTm b₂) := fun hm => by
      have := hnb_b2 k (toLFTm_fvs_sub hb2_hol k hm); omega
    have hkf_sub : k ∉ fvsOf (substAt (lfTermPairs ps) 1 (toLFTm b₁)) := by
      -- Prove via `eq_of_instantiateAt_fvar_fresh`? Wait: values `p.2` in `ps` also have `namesBelow bound`!
      have hkf_rec : ∀ (d : Nat) (t : Tm), k ∉ fvsOf t →
          (∀ q ∈ lfTermPairs ps, Term.supportedAt 0 q.2 = true ∧ k ∉ fvsOf q.2) →
          k ∉ fvsOf (substAt (lfTermPairs ps) d t) := by
        intro d t hkt hqv
        exact (Term.recOn
          (motive_1 := fun u => ∀ d, k ∉ fvsOf u → k ∉ fvsOf (substAt (lfTermPairs ps) d u))
          (motive_2 := fun fs => ∀ d, k ∉ fvsFields fs → k ∉ fvsFields (substFields (lfTermPairs ps) d fs))
          t
          (fun i d' _ => by
            have hn := lookupAt_idx_none (fun q hq => (lfTermPairs_wf hps q hq).2.1) d' i
            simp [substAt, hn, fvsOf])
          (fun hd fs ihfs d' hku => by
            simp only [substAt]
            cases hres : lookupAt (lfTermPairs ps) d' (.node hd fs) with
            | some v =>
                simp only [lookupAt, Option.map_eq_some_iff] at hres
                obtain ⟨q, hqf, rfl⟩ := hres
                have hqm := List.mem_of_find?_eq_some hqf
                rw [lift_of_closed (closed_of_supportedAt_zero (hqv q hqm).1) d']
                exact (hqv q hqm).2
            | none =>
                have hfs' : k ∉ fvsFields fs := by
                  cases hd with
                  | fv m => simp only [fvsOf, List.mem_cons, not_or] at hku; exact hku.2
                  | sym _ | num _ | str _ | expr | bind => exact hku
                have ih := ihfs d' hfs'
                cases hd with
                | fv m =>
                    simp only [fvsOf, List.mem_cons, not_or] at hku ⊢
                    exact ⟨hku.1, ih⟩
                | sym _ | num _ | str _ | expr | bind => exact ih)
          (fun _ _ => by simp [substFields, fvsFields])
          (fun e t' rest iht ihr d' hkfs => by
            simp only [fvsFields, List.mem_append, not_or] at hkfs
            simp only [substFields, fvsFields, List.mem_append, not_or]
            exact ⟨iht (d' + e) hkfs.1, ihr d' hkfs.2⟩)) d hkt
      apply hkf_rec 1 (toLFTm b₁) hkf1
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      refine ⟨(lfTermPairs_wf hps _ hq).2.2.1, fun hkm => ?_⟩
      have hkn_p : k ∈ namesOf p.2 := toLFTm_fvs_sub (hps p hp).2.1 k hkm
      have hs_eq := spineOf_of_spineList? hsp
      have hsub_s : ∀ {xs : List TTerm} {x : TTerm}, x ∈ xs → ∀ m ∈ namesOf x, m ∈ namesOf (spineOf xs) := by
        intro xs
        induction xs with
        | nil => intro _ h; cases h
        | cons hd tl ih =>
            intro x hx m hm
            simp only [spineOf, namesOf, namesOfList, List.append_nil, List.mem_append]
            rcases List.mem_cons.mp hx with rfl | hx
            · exact Or.inl hm
            · exact Or.inr (ih hx m hm)
      have := hnb_s k (by
        rw [hs_eq]
        exact hsub_s (List.mem_map.mpr ⟨p, hp, rfl⟩) k (by
          simp [namesOf, namesOfList, hkn_p]))
      omega
    have hbody_eq : toLFTm b₂ = substAt (lfTermPairs ps) 1 (toLFTm b₁) := by
      apply eq_of_instantiateAt_fvar_fresh (d := 0) hkf2 hkf_sub
      rw [← toLFTm_freshAtom (k := k),
        ← toLFTm_hoInstMap (u := freshAtom k) rfl rfl 0 b₂ hb2_hol, hu_eq,
        toLFTm_hoInstMap (u := freshAtom k) rfl rfl 0 b₁ hb1_raw, toLFTm_freshAtom]
      exact substAt_instantiateAt_fvar (fun q hq =>
        ⟨(lfTermPairs_wf hps q hq).2.1, (lfTermPairs_wf hps q hq).2.2.1,
          by simp [(lfTermPairs_wf hps q hq).2.2.2]⟩) 0 (toLFTm b₁) hkf1
    rw [hoSW_eta_lam hτ1, hoSW_eta_lam hτ2]
    refine ⟨by simp [isHolTm, hT, hb2_hol],
      by simp [locallyClosed, locallyClosedList, (isHolTy_props hT).1, hb2_lc],
      fun m hm => by
        simp only [tmTagNames, List.mem_append] at hm ⊢
        rcases hm with hm | hm
        · exact Or.inl (Or.inl hm)
        · rw [hb2_tag] at hm
          rcases hu_tag m hm with h1 | h2
          · rw [tmTagNames_open_fresh 0 b₁ hb1_raw] at h1
            exact Or.inl (Or.inr h1)
          · exact Or.inr h2,
      by simp [toLFTm_abs, substT_tm_bnd hps hT, hbody_eq]⟩
  · -- 63. abstract/def
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨⟨k, hbk, hih⟩, _⟩ := inv_fresh_cons hprems hM
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
      hoSW_updLoc_other (by decide : 1 ≠ 0), hoSW_updLoc_other (by decide : 2 ≠ 0),
      hoSW_updLoc_self, M] at hih ⊢
    intro vn vty hveq hvnlc hvty ht htlc
    have hpswf : TermSubstWf [(hoSW τ 0 (l 1), freshAtom k)] := by
      intro p hp
      simp only [List.mem_singleton] at hp; subst hp
      exact ⟨⟨vn, vty, hveq, hvnlc, hvty⟩, rfl, rfl⟩
    obtain ⟨hu_hol, hu_lc, hu_tag, hu_eq⟩ := hih [(hoSW τ 0 (l 1), freshAtom k)] hpswf rfl ht htlc
    obtain ⟨b, hτb'⟩ := isLam_of_isHolTm_apply hu_hol
    have hτb : τ (.vLocal 3) = some (.lam b) := by
      rwa [updLoc_other τ (by decide : 3 ≠ 0)] at hτb'
    have hopen := hoSWAppFrom_beta1 (arg := l 0) hτb'
    rw [hoSW_updLoc_self] at hopen
    rw [hopen] at hu_hol hu_lc hu_tag hu_eq
    have hnb_t := (inv_solWf_loc hwf (by decide : 2 < 4)).2
    have hnb_b : namesBelow bound (.lam b) := by
      obtain ⟨v, hv, _, _, hnb, _, _⟩ := hwf 3 (by decide : 3 < 4)
      rw [hτb] at hv; cases Option.some.inj hv; exact hnb
    have hk_not_tag : k ∉ tmTagNames (hoSubst (hoInstMap 0 (freshAtom k)) b) := by
      intro hkm
      rcases hu_tag k hkm with h1 | ⟨p, hp, h2⟩
      · have := hnb_t k (tmTagNames_sub_namesOf h1); omega
      · simp only [List.mem_singleton] at hp; subst hp; simp [freshAtom, tmTagNames] at h2
    obtain ⟨hb_hol, _⟩ := isHolTm_of_open_fresh 0 b hu_hol hk_not_tag
    have hb_lc : locallyClosed 1 b = true := locallyClosed_of_open_fresh 0 b hu_lc
    have hkft : k ∉ fvsOf (toLFTm (hoSW τ 0 (l 2))) := fun hm => by
      have := hnb_t k (toLFTm_fvs_sub ht k hm); omega
    have hkfb : k ∉ fvsOf (toLFTm b) := fun hm => by
      have := hnb_b k (toLFTm_fvs_sub hb_hol k hm); omega
    have hvsup : Term.supportedAt 0 (toLFTm (hoSW τ 0 (l 1))) = true := by
      rw [hveq]; exact supportedAt_varT (isHolTy_props hvty).2.2.1
    refine ⟨b, hoSW_eta_lam hτb, hb_hol, hb_lc, ?_⟩
    rw [toLFTm_hoInstMap (u := freshAtom k) rfl rfl 0 b hb_hol, toLFTm_freshAtom] at hu_eq
    have h := congrArg (abstractAt (fvar k) 0) hu_eq
    rw [abstractAt_instantiateAt_fvar k 0 (toLFTm b) hkfb] at h
    exact h.trans (abstractAt_substAt_single_fvar hvsup 0 (toLFTm (hoSW τ 0 (l 2))) hkft)
  -- === Part 5c: Capture-avoiding type substitution & polymorphic schemes (17 rules) ===
  · -- 64. tysub/fv
    injection hconcls with hc; subst hc; rw [hconcl]
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M]
    intro ps hps _ ht htlc
    cases hkv : hoSW τ 0 (l 1) with
    | app g gargs =>
        rw [hkv] at ht htlc
        cases gargs with
        | cons b grest =>
            cases grest with
            | nil =>
                by_cases hg : g = "lv"
                · subst hg
                  cases b with
                  | name k =>
                      have hnone : lookupAt (lfTypePairs ps) 0 (fvar k) = none :=
                        lookupAt_fvar_none (fun p hp =>
                          ⟨(lfTypePairs_wf hps p hp).2.1, by simp [(lfTypePairs_wf hps p hp).2.2.2]⟩) 0
                      refine ⟨ht, htlc, fun hcl _ => by simp [isHolTy] at hcl, fun _ hm => Or.inl hm, ?_⟩
                      change fvar k = match lookupAt (lfTypePairs ps) 0 (fvar k) with
                        | some v => v | none => fvar k
                      rw [hnone]
                  | _ => simp [isOpenHolTy] at ht
                · simp [isOpenHolTy, hg] at ht
            | cons _ _ => simp [isOpenHolTy] at ht
        | nil => simp [isOpenHolTy] at ht
    | _ => rw [hkv] at ht; simp [isOpenHolTy] at ht
  · -- 65. tysub/var-hit
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hlook, _⟩ := inv_atom_cons hprems hM
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at hlook ⊢
    intro ps hps hsp _ _
    rcases hlook ps hsp with ⟨habs, _⟩ | ⟨v, hveq, hfind⟩
    · simp at habs
    · simp only [TCalcSpec.Term.app.injEq, List.cons.injEq, true_and, and_true] at hveq
      subst hveq
      simp only [Option.map_eq_some_iff] at hfind
      obtain ⟨p, hpfind, hp2⟩ := hfind
      rw [← hp2]
      have hpmem := List.mem_of_find?_eq_some hpfind
      have hpwf := hps p hpmem
      have hlf := lookupAt_lfTypePairs hps (hoSW τ 0 (l 1))
      rw [hpfind] at hlf
      refine ⟨hpwf.2.1, hpwf.2.2, fun _ hall => hall p hpmem, fun m hm => Or.inr ⟨p, hpmem, hm⟩, ?_⟩
      change toLFTy p.2 = substAt (lfTypePairs ps) 0 (tyvarT _)
      simp only [tyvarT, ex, flds, substAt]
      rw [show lookupAt (lfTypePairs ps) 0 (.node .expr (.cons 0 (sym "hol:tyvar")
        (.cons 0 (str (encTag (hoSW τ 0 (l 1)))) .nil))) = some (toLFTy p.2) from hlf]
  · -- 66. tysub/var-miss
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hlook, _⟩ := inv_atom_cons hprems hM
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at hlook ⊢
    intro ps hps hsp ht htlc
    rcases hlook ps hsp with ⟨_, hnone⟩ | ⟨_, habs, _⟩
    · have hlf := lookupAt_lfTypePairs hps (hoSW τ 0 (l 1))
      rw [hnone] at hlf
      exact ⟨ht, htlc, fun hcl _ => hcl, fun _ hm => Or.inl hm, (substT_ty_tyvar_miss hps _ hlf).symm⟩
    · simp at habs
  · -- 67. tysub/app
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hih, _⟩ := inv_atom_cons hprems hM
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at hih ⊢
    intro ps hps hsp ht htlc
    simp only [isOpenHolTy, Bool.and_eq_true] at ht
    simp only [locallyClosed, locallyClosedList, Bool.and_eq_true] at htlc
    obtain ⟨hus, huslc, huscl, hustag, ks, ks', hks, hks', hkeq⟩ := hih ps hps hsp ht.2 htlc.2.1
    refine ⟨by simp [isOpenHolTy, ht.1, hus],
      by simp [locallyClosed, locallyClosedList, htlc.1, huslc],
      fun hcl hall => by
        simp only [isHolTy, Bool.and_eq_true] at hcl ⊢
        exact ⟨hcl.1, huscl hcl.2 hall⟩,
      fun m hm => by
        simp only [tyTagNames, List.mem_append] at hm ⊢
        rcases hm with hm | hm
        · exact Or.inl (Or.inl hm)
        · exact (hustag m hm).imp Or.inr id,
      by simp only [toLFTy, hks, hks', hkeq, substT_ty_tyapp hps]⟩
  · -- 68. tysub-l/nil
    injection hconcls with hc; subst hc; rw [hconcl]
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M]
    intro _ _ _ _ _
    exact ⟨rfl, rfl, fun _ _ => rfl, fun _ h => Or.inl h, [], [], rfl, rfl, rfl⟩
  · -- 69. tysub-l/cons
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨ht_ih, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨hr_ih, _⟩ := inv_atom_cons h1 hM1
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at *
    intro ps hps hsp ht htlc
    simp only [isOpenHolTySpine, Bool.and_eq_true] at ht
    simp only [locallyClosed, locallyClosedList, Bool.and_eq_true] at htlc
    obtain ⟨ha, halc, hacl, hatag, haeq⟩ := ht_ih ps hps hsp ht.1 htlc.1
    obtain ⟨hr, hrlc, hrcl, hrtag, ks, ks', hks, hks', hkeq⟩ := hr_ih ps hps hsp ht.2 htlc.2.1
    refine ⟨by simp [isOpenHolTySpine, ha, hr],
      by simp [locallyClosed, locallyClosedList, halc, hrlc],
      fun hcl hall => by
        simp only [isHolTySpine, Bool.and_eq_true] at hcl ⊢
        exact ⟨hacl hcl.1 hall, hrcl hcl.2 hall⟩,
      fun m hm => by
        simp only [tySpineTagNames, List.mem_append] at hm ⊢
        rcases hm with hm | hm
        · exact (hatag m hm).imp Or.inl id
        · exact (hrtag m hm).imp Or.inr id,
      toLFTy (hoSW τ 0 (l 1)) :: ks, toLFTy (hoSW τ 0 (l 2)) :: ks',
      by simp [toLFTySpine, hks], by simp [toLFTySpine, hks'], by simp [haeq, hkeq]⟩
  · -- 70. tysub-tm/fv
    injection hconcls with hc; subst hc; rw [hconcl]
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M]
    intro ps hps _ ht htlc
    cases hkv : hoSW τ 0 (l 1) with
    | app g gargs =>
        rw [hkv] at ht htlc
        cases gargs with
        | cons b grest =>
            cases grest with
            | nil =>
                by_cases hg : g = "lv"
                · subst hg
                  cases b with
                  | name k =>
                      have hnone : lookupAt (lfTypePairs ps) 0 (fvar k) = none :=
                        lookupAt_fvar_none (fun p hp =>
                          ⟨(lfTypePairs_wf hps.toTySubstWf p hp).2.1,
                            by simp [(lfTypePairs_wf hps.toTySubstWf p hp).2.2.2]⟩) 0
                      refine ⟨ht, htlc, fun _ hm => Or.inl hm, ?_⟩
                      change fvar k = match lookupAt (lfTypePairs ps) 0 (fvar k) with
                        | some v => v | none => fvar k
                      rw [hnone]
                  | _ => simp [isHolTm] at ht
                · simp [isHolTm, hg] at ht
            | cons _ _ => simp [isHolTm] at ht
        | nil => simp [isHolTm] at ht
    | _ => rw [hkv] at ht; simp [isHolTm] at ht
  · -- 71. tysub-tm/var
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hih, _⟩ := inv_atom_cons hprems hM
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at hih ⊢
    intro ps hps hsp ht htlc
    simp only [isHolTm, Bool.and_eq_true] at ht
    simp only [locallyClosed, locallyClosedList, Bool.and_eq_true] at htlc
    obtain ⟨_, hT2lc, hT2cl, hT2tag, hT2eq⟩ :=
      hih ps hps.toTySubstWf hsp (isHolTy_to_open ht.2) htlc.2.1
    have hT2 := hT2cl ht.2 (fun p hp => (hps p hp).2)
    refine ⟨by simp [isHolTm, ht.1, hT2],
      by simp [locallyClosed, locallyClosedList, htlc.1, hT2lc],
      fun m hm => by
        simp only [tmTagNames, List.mem_append] at hm ⊢
        rcases hm with hm | hm
        · exact Or.inl (Or.inl hm)
        · exact (hT2tag m hm).imp Or.inr id,
      by simp [toLFTm_var, substT_ty_var hps.toTySubstWf, hT2eq]⟩
  · -- 72. tysub-tm/const
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hih, _⟩ := inv_atom_cons hprems hM
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at hih ⊢
    intro ps hps hsp ht htlc
    simp only [isHolTm, Bool.and_eq_true] at ht
    simp only [locallyClosed, locallyClosedList, Bool.and_eq_true] at htlc
    obtain ⟨_, hT2lc, hT2cl, hT2tag, hT2eq⟩ :=
      hih ps hps.toTySubstWf hsp (isHolTy_to_open ht.2) htlc.2.1
    have hT2 := hT2cl ht.2 (fun p hp => (hps p hp).2)
    refine ⟨by simp [isHolTm, ht.1, hT2],
      by simp [locallyClosed, locallyClosedList, htlc.1, hT2lc],
      fun m hm => by
        simp only [tmTagNames, List.mem_append] at hm ⊢
        rcases hm with hm | hm
        · exact Or.inl (Or.inl hm)
        · exact (hT2tag m hm).imp Or.inr id,
      by simp [toLFTm_const, substT_ty_const hps.toTySubstWf, hT2eq]⟩
  · -- 73. tysub-tm/comb
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hf_ih, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨hx_ih, _⟩ := inv_atom_cons h1 hM1
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at *
    intro ps hps hsp ht htlc
    simp only [isHolTm, Bool.and_eq_true] at ht
    simp only [locallyClosed, locallyClosedList, Bool.and_eq_true] at htlc
    obtain ⟨hf2, hf2lc, hftag, hf2eq⟩ := hf_ih ps hps hsp ht.1 htlc.1
    obtain ⟨hx2, hx2lc, hxtag, hx2eq⟩ := hx_ih ps hps hsp ht.2 htlc.2.1
    refine ⟨by simp [isHolTm, hf2, hx2], by simp [locallyClosed, locallyClosedList, hf2lc, hx2lc],
      fun m hm => by
        simp only [tmTagNames, List.mem_append] at hm ⊢
        rcases hm with hm | hm
        · exact (hftag m hm).imp Or.inl id
        · exact (hxtag m hm).imp Or.inr id,
      by simp [toLFTm_comb, substT_ty_comb hps.toTySubstWf, hf2eq, hx2eq]⟩
  · -- 74. tysub-tm/abs
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hT_ih, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨⟨k, hbk, hb_ih⟩, _⟩ := inv_fresh_cons h1 hM1
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
      hoSW_updLoc_other (by decide : 0 ≠ 3), M] at hT_ih hb_ih ⊢
    intro ps hps hsp ht htlc
    simp only [hoSW_lam, isHolTm, Bool.and_eq_true] at ht
    obtain ⟨hT, hb1_raw⟩ := ht
    obtain ⟨b₁, hτ1, hb1_eq⟩ := isLam_of_isHolTm_eta (τ := τ) (i := 4) rfl hb1_raw
    rw [hb1_eq] at hb1_raw
    simp only [hoSW_lam, locallyClosed, locallyClosedList, Bool.and_eq_true, hb1_eq] at htlc
    obtain ⟨_, hT2lc, hT2cl, hT2tag, hT2eq⟩ :=
      hT_ih ps hps.toTySubstWf hsp (isHolTy_to_open hT) htlc.1
    have hT2 := hT2cl hT (fun p hp => (hps p hp).2)
    have hτ1' : updLoc τ 3 (freshAtom k) (.vLocal 4) = some (.lam b₁) := by
      rw [updLoc_other τ (by decide : 4 ≠ 3)]; exact hτ1
    have hopen1 := hoSWAppFrom_beta1 (arg := l 3) hτ1'
    rw [hoSW_updLoc_self] at hopen1
    rw [hopen1] at hb_ih
    obtain ⟨hu_hol, hu_lc, hu_tag, hu_eq⟩ := hb_ih ps hps hsp
      (isHolTm_hoInstMap rfl rfl 0 b₁ hb1_raw) (locallyClosed_hoInstMap rfl 0 b₁ htlc.2.1)
    obtain ⟨b₂, hτ2'⟩ := isLam_of_isHolTm_apply hu_hol
    have hτ2 : τ (.vLocal 5) = some (.lam b₂) := by
      rwa [updLoc_other τ (by decide : 5 ≠ 3)] at hτ2'
    have hopen2 := hoSWAppFrom_beta1 (arg := l 3) hτ2'
    rw [hoSW_updLoc_self] at hopen2
    rw [hopen2] at hu_hol hu_lc hu_tag hu_eq
    have hnb_s := (inv_solWf_loc hwf (by decide : 0 < 6)).2
    have hnb_b1 : namesBelow bound (.lam b₁) := by
      obtain ⟨v, hv, _, _, hnb, _, _⟩ := hwf 4 (by decide : 4 < 6)
      rw [hτ1] at hv; cases Option.some.inj hv; exact hnb
    have hnb_b2 : namesBelow bound (.lam b₂) := by
      obtain ⟨v, hv, _, _, hnb, _, _⟩ := hwf 5 (by decide : 5 < 6)
      rw [hτ2] at hv; cases Option.some.inj hv; exact hnb
    have hmem_sp : ∀ {xs : List TTerm} {x : TTerm}, x ∈ xs → ∀ m ∈ namesOf x, m ∈ namesOf (spineOf xs) := by
      intro xs; induction xs with
      | nil => intro _ h; cases h
      | cons hd tl ih =>
          intro x hx m hm
          simp only [spineOf, namesOf, namesOfList, List.append_nil, List.mem_append]
          exact (List.mem_cons.mp hx).elim (fun e => Or.inl (e ▸ hm)) (fun h => Or.inr (ih h m hm))
    have hk_not_tag : k ∉ tmTagNames (hoSubst (hoInstMap 0 (freshAtom k)) b₂) := by
      intro hkm
      rcases hu_tag k hkm with h1 | ⟨p, hp, h2⟩
      · rw [tmTagNames_open_fresh 0 b₁ hb1_raw] at h1
        have := hnb_b1 k (by simpa [namesOf] using tmTagNames_sub_namesOf h1); omega
      · have := hnb_s k (by
          rw [spineOf_of_spineList? hsp]
          exact hmem_sp (List.mem_map.mpr ⟨p, hp, rfl⟩) k (by
            simp [namesOf, namesOfList, tyTagNames_sub_namesOf h2]))
        omega
    obtain ⟨hb2_hol, hb2_tag⟩ := isHolTm_of_open_fresh 0 b₂ hu_hol hk_not_tag
    have hb2_lc : locallyClosed 1 b₂ = true := locallyClosed_of_open_fresh 0 b₂ hu_lc
    have hkf1 : k ∉ fvsOf (toLFTm b₁) := fun hm => by
      have := hnb_b1 k (toLFTm_fvs_sub hb1_raw k hm); omega
    have hkf2 : k ∉ fvsOf (toLFTm b₂) := fun hm => by
      have := hnb_b2 k (toLFTm_fvs_sub hb2_hol k hm); omega
    have hkf_sub : k ∉ fvsOf (substAt (lfTypePairs ps) 1 (toLFTm b₁)) := by
      have hqv : ∀ q ∈ lfTypePairs ps, Term.supportedAt 0 q.2 = true ∧ k ∉ fvsOf q.2 := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        obtain ⟨_, _, hsup, hfvs⟩ := isHolTy_props (hps p hp).2
        exact ⟨hsup, by simp [hfvs]⟩
      exact (Term.recOn (motive_1 := fun u => ∀ d, k ∉ fvsOf u → k ∉ fvsOf (substAt (lfTypePairs ps) d u))
        (motive_2 := fun fs => ∀ d, k ∉ fvsFields fs → k ∉ fvsFields (substFields (lfTypePairs ps) d fs))
        (toLFTm b₁)
        (fun i d _ => by
          have hn := lookupAt_idx_none (fun q hq => (lfTypePairs_wf hps.toTySubstWf q hq).2.1) d i
          simp [substAt, hn, fvsOf])
        (fun hd fs ihfs d hku => by
          simp only [substAt]
          cases hres : lookupAt (lfTypePairs ps) d (.node hd fs) with
          | some v =>
              simp only [lookupAt, Option.map_eq_some_iff] at hres
              obtain ⟨q, hqf, rfl⟩ := hres
              have hqm := List.mem_of_find?_eq_some hqf
              rw [lift_of_closed (closed_of_supportedAt_zero (hqv q hqm).1) d]
              exact (hqv q hqm).2
          | none =>
              cases hd with
              | fv m =>
                  simp only [fvsOf, List.mem_cons, not_or] at hku ⊢
                  exact ⟨hku.1, ihfs d hku.2⟩
              | sym _ | num _ | str _ | expr | bind => exact ihfs d hku)
        (fun _ _ => by simp [substFields, fvsFields])
        (fun e t rest iht ihr d hkfs => by
          simp only [fvsFields, List.mem_append, not_or] at hkfs
          simp only [substFields, fvsFields, List.mem_append, not_or]
          exact ⟨iht (d + e) hkfs.1, ihr d hkfs.2⟩)) 1 hkf1
    have hbody_eq : toLFTm b₂ = substAt (lfTypePairs ps) 1 (toLFTm b₁) := by
      apply eq_of_instantiateAt_fvar_fresh (d := 0) hkf2 hkf_sub
      rw [← toLFTm_freshAtom (k := k),
        ← toLFTm_hoInstMap (u := freshAtom k) rfl rfl 0 b₂ hb2_hol, hu_eq,
        toLFTm_hoInstMap (u := freshAtom k) rfl rfl 0 b₁ hb1_raw, toLFTm_freshAtom]
      exact substAt_instantiateAt_fvar (fun q hq =>
        ⟨(lfTypePairs_wf hps.toTySubstWf q hq).2.1, (lfTypePairs_wf hps.toTySubstWf q hq).2.2.1,
          by simp [(lfTypePairs_wf hps.toTySubstWf q hq).2.2.2]⟩) 0 (toLFTm b₁) hkf1
    rw [hoSW_eta_lam hτ1, hoSW_eta_lam hτ2]
    refine ⟨by simp [isHolTm, hT2, hb2_hol],
      by simp [locallyClosed, locallyClosedList, hT2lc, hb2_lc],
      fun m hm => by
        simp only [tmTagNames, List.mem_append] at hm ⊢
        rcases hm with hm | hm
        · exact (hT2tag m hm).imp Or.inl id
        · rw [hb2_tag] at hm
          rcases hu_tag m hm with h1 | h2
          · rw [tmTagNames_open_fresh 0 b₁ hb1_raw] at h1
            exact Or.inl (Or.inr h1)
          · exact Or.inr h2,
      by simp [toLFTm_abs, substT_ty_bnd hps.toTySubstWf, hT2eq, hbody_eq]⟩
  · -- 75. sch-sub/body
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hih, _⟩ := inv_atom_cons hprems hM
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at hih ⊢
    intro ps hps hsp ht htlc
    simp only [isHolSch] at ht
    simp only [locallyClosed, locallyClosedList, Bool.and_eq_true] at htlc
    obtain ⟨hT2, hT2lc, _, hT2tag, hT2eq⟩ := hih ps hps hsp ht htlc.1
    exact ⟨hT2, by simp [locallyClosed, locallyClosedList, hT2lc], hT2tag,
      by simp [toLFSch, substT_ty_schBody hps, hT2eq]⟩
  · -- 76. sch-sub/lam
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨⟨k, hbk, hih⟩, _⟩ := inv_fresh_cons hprems hM
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
      hoSW_updLoc_other (by decide : 1 ≠ 0), M] at hih ⊢
    intro ps hps hsp ht htlc
    simp only [hoSW_lam, isHolSch] at ht
    obtain ⟨b₁, hτ1, hb1_eq⟩ := isLam_of_isHolSch_eta (τ := τ) (i := 2) rfl ht
    rw [hb1_eq] at ht
    have hb1_lc : locallyClosed 1 b₁ = true := by
      rw [← hb1_eq]
      simp only [hoSW_lam, locallyClosed, locallyClosedList, Bool.and_eq_true] at htlc; exact htlc.1
    have hτ1' : updLoc τ 0 (freshAtom k) (.vLocal 2) = some (.lam b₁) := by
      rw [updLoc_other τ (by decide : 2 ≠ 0)]; exact hτ1
    have hopen1 := hoSWAppFrom_beta1 (arg := l 0) hτ1'
    rw [hoSW_updLoc_self] at hopen1
    rw [hopen1] at hih
    obtain ⟨hu_hol, hu_lc, hu_tag, hu_eq⟩ := hih ps hps hsp
      (isHolSch_hoInstMap rfl rfl 0 b₁ ht) (locallyClosed_hoInstMap rfl 0 b₁ hb1_lc)
    obtain ⟨b₂, hτ2'⟩ := isLam_of_isHolSch_apply hu_hol
    have hτ2 : τ (.vLocal 3) = some (.lam b₂) := by
      rwa [updLoc_other τ (by decide : 3 ≠ 0)] at hτ2'
    have hopen2 := hoSWAppFrom_beta1 (arg := l 0) hτ2'
    rw [hoSW_updLoc_self] at hopen2
    rw [hopen2] at hu_hol hu_lc hu_tag hu_eq
    have hnb_s := (inv_solWf_loc hwf (by decide : 1 < 4)).2
    have hnb_b1 : namesBelow bound (.lam b₁) := by
      obtain ⟨v, hv, _, _, hnb, _, _⟩ := hwf 2 (by decide : 2 < 4)
      rw [hτ1] at hv; cases Option.some.inj hv; exact hnb
    have hnb_b2 : namesBelow bound (.lam b₂) := by
      obtain ⟨v, hv, _, _, hnb, _, _⟩ := hwf 3 (by decide : 3 < 4)
      rw [hτ2] at hv; cases Option.some.inj hv; exact hnb
    have hmem_sp : ∀ {xs : List TTerm} {x : TTerm}, x ∈ xs → ∀ m ∈ namesOf x, m ∈ namesOf (spineOf xs) := by
      intro xs; induction xs with
      | nil => intro _ h; cases h
      | cons hd tl ih =>
          intro x hx m hm
          simp only [spineOf, namesOf, namesOfList, List.append_nil, List.mem_append]
          exact (List.mem_cons.mp hx).elim (fun e => Or.inl (e ▸ hm)) (fun h => Or.inr (ih h m hm))
    have hk_not_tag : k ∉ schTagNames (hoSubst (hoInstMap 0 (freshAtom k)) b₂) := by
      intro hkm
      rcases hu_tag k hkm with h1 | ⟨p, hp, h2⟩
      · rw [schTagNames_open_fresh 0 b₁ ht] at h1
        have := hnb_b1 k (by simpa [namesOf] using schTagNames_sub_namesOf h1); omega
      · have := hnb_s k (by
          rw [spineOf_of_spineList? hsp]
          exact hmem_sp (List.mem_map.mpr ⟨p, hp, rfl⟩) k (by
            simp [namesOf, namesOfList, tyTagNames_sub_namesOf h2]))
        omega
    obtain ⟨hb2_hol, hb2_tag⟩ := isHolSch_of_open_fresh 0 b₂ hu_hol hk_not_tag
    have hb2_lc : locallyClosed 1 b₂ = true := locallyClosed_of_open_fresh 0 b₂ hu_lc
    have hkf1 : k ∉ fvsOf (toLFSch b₁) := fun hm => by
      have := hnb_b1 k (toLFSch_fvs_sub ht k hm); omega
    have hkf2 : k ∉ fvsOf (toLFSch b₂) := fun hm => by
      have := hnb_b2 k (toLFSch_fvs_sub hb2_hol k hm); omega
    have hkf_sub : k ∉ fvsOf (substAt (lfTypePairs ps) 1 (toLFSch b₁)) := by
      have hqv : ∀ q ∈ lfTypePairs ps, Term.supportedAt 0 q.2 = true ∧ k ∉ fvsOf q.2 := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        refine ⟨(lfTypePairs_wf hps _ hq).2.2.1, fun hkm => ?_⟩
        have hkn_p : k ∈ namesOf p.2 := toLFTy_fvs_sub (hps p hp).2.1 k hkm
        have := hnb_s k (by
          rw [spineOf_of_spineList? hsp]
          exact hmem_sp (List.mem_map.mpr ⟨p, hp, rfl⟩) k (by simp [namesOf, namesOfList, hkn_p]))
        omega
      exact (Term.recOn (motive_1 := fun u => ∀ d, k ∉ fvsOf u → k ∉ fvsOf (substAt (lfTypePairs ps) d u))
        (motive_2 := fun fs => ∀ d, k ∉ fvsFields fs → k ∉ fvsFields (substFields (lfTypePairs ps) d fs))
        (toLFSch b₁)
        (fun i d _ => by
          have hn := lookupAt_idx_none (fun q hq => (lfTypePairs_wf hps q hq).2.1) d i
          simp [substAt, hn, fvsOf])
        (fun hd fs ihfs d hku => by
          simp only [substAt]
          cases hres : lookupAt (lfTypePairs ps) d (.node hd fs) with
          | some v =>
              simp only [lookupAt, Option.map_eq_some_iff] at hres
              obtain ⟨q, hqf, rfl⟩ := hres
              have hqm := List.mem_of_find?_eq_some hqf
              rw [lift_of_closed (closed_of_supportedAt_zero (hqv q hqm).1) d]
              exact (hqv q hqm).2
          | none =>
              cases hd with
              | fv m =>
                  simp only [fvsOf, List.mem_cons, not_or] at hku ⊢
                  exact ⟨hku.1, ihfs d hku.2⟩
              | sym _ | num _ | str _ | expr | bind => exact ihfs d hku)
        (fun _ _ => by simp [substFields, fvsFields])
        (fun e t rest iht ihr d hkfs => by
          simp only [fvsFields, List.mem_append, not_or] at hkfs
          simp only [substFields, fvsFields, List.mem_append, not_or]
          exact ⟨iht (d + e) hkfs.1, ihr d hkfs.2⟩)) 1 hkf1
    have hbody_eq : toLFSch b₂ = substAt (lfTypePairs ps) 1 (toLFSch b₁) := by
      apply eq_of_instantiateAt_fvar_fresh (d := 0) hkf2 hkf_sub
      rw [← toLFTy_freshAtom (k := k),
        ← toLFSch_hoInstMap (u := freshAtom k) rfl rfl rfl 0 b₂ hb2_hol, hu_eq,
        toLFSch_hoInstMap (u := freshAtom k) rfl rfl rfl 0 b₁ ht, toLFTy_freshAtom]
      exact substAt_instantiateAt_fvar (fun q hq =>
        ⟨(lfTypePairs_wf hps q hq).2.1, (lfTypePairs_wf hps q hq).2.2.1,
          by simp [(lfTypePairs_wf hps q hq).2.2.2]⟩) 0 (toLFSch b₁) hkf1
    rw [hoSW_eta_lam hτ1, hoSW_eta_lam hτ2]
    refine ⟨hb2_hol, by simp [locallyClosed, locallyClosedList, hb2_lc],
      fun m hm => by
        simp only [schTagNames] at hm ⊢
        rw [hb2_tag] at hm
        rcases hu_tag m hm with h1 | h2
        · rw [schTagNames_open_fresh 0 b₁ ht] at h1; exact Or.inl h1
        · exact Or.inr h2,
      by simp [toLFSch, substT_ty_bnd hps, substT_noop_sym_ty hps, hbody_eq]⟩
  · -- 77. mk-sch/nil
    injection hconcls with hc; subst hc; rw [hconcl]
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M]
    intro l hl _ hT
    simp only [spineList?, Option.some.injEq] at hl; subst hl
    exact ⟨isHolTy_to_open hT,
      by simp [locallyClosed, locallyClosedList, (isHolTy_props hT).1], rfl⟩
  · -- 78. mk-sch/cons
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hmk, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨⟨k, hbk, hsub⟩, _⟩ := inv_fresh_cons h1 hM1
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
      hoSW_updLoc_other (by decide : 4 ≠ 3), hoSW_updLoc_other (by decide : 2 ≠ 3),
      hoSW_updLoc_self, M] at hmk hsub ⊢
    intro l hl hllc hT
    simp only [spineList?, Option.map_eq_some_iff] at hl
    obtain ⟨lr, hlr, rfl⟩ := hl
    obtain ⟨hin_hol, hin_lc, hin_eq⟩ :=
      hmk lr hlr (fun x hx => hllc x (List.mem_cons_of_mem _ hx)) hT
    have hpswf : TySubstWf [(hoSW τ 0 (l 4), freshAtom k)] := by
      intro p hp; simp only [List.mem_singleton] at hp; subst hp
      exact ⟨hllc _ List.mem_cons_self, rfl, rfl⟩
    obtain ⟨hu_hol, hu_lc, hu_tag, hu_eq⟩ :=
      hsub [(hoSW τ 0 (l 4), freshAtom k)] hpswf rfl hin_hol hin_lc
    obtain ⟨b, hτb'⟩ := isLam_of_isHolSch_apply hu_hol
    have hτb : τ (.vLocal 5) = some (.lam b) := by
      rwa [updLoc_other τ (by decide : 5 ≠ 3)] at hτb'
    have hopen := hoSWAppFrom_beta1 (arg := l 3) hτb'
    rw [hoSW_updLoc_self] at hopen
    rw [hopen] at hu_hol hu_lc hu_tag hu_eq
    have hnb_in := (inv_solWf_loc hwf (by decide : 2 < 6)).2
    have hnb_b : namesBelow bound (.lam b) := by
      obtain ⟨v, hv, _, _, hnb, _, _⟩ := hwf 5 (by decide : 5 < 6)
      rw [hτb] at hv; cases Option.some.inj hv; exact hnb
    have hk_not_tag : k ∉ schTagNames (hoSubst (hoInstMap 0 (freshAtom k)) b) := by
      intro hkm
      rcases hu_tag k hkm with h1 | ⟨p, hp, h2⟩
      · have := hnb_in k (schTagNames_sub_namesOf h1); omega
      · simp only [List.mem_singleton] at hp; subst hp; simp [freshAtom, tyTagNames] at h2
    obtain ⟨hb_hol, _⟩ := isHolSch_of_open_fresh 0 b hu_hol hk_not_tag
    have hb_lc : locallyClosed 1 b = true := locallyClosed_of_open_fresh 0 b hu_lc
    have hkfin : k ∉ fvsOf (toLFSch (hoSW τ 0 (l 2))) := fun hm => by
      have := hnb_in k (toLFSch_fvs_sub hin_hol k hm); omega
    have hkfb : k ∉ fvsOf (toLFSch b) := fun hm => by
      have := hnb_b k (toLFSch_fvs_sub hb_hol k hm); omega
    rw [hoSW_eta_lam hτb]
    refine ⟨hb_hol, by simp [locallyClosed, locallyClosedList, hb_lc], ?_⟩
    simp only [toLFSch, mkLFSch, ← hin_eq]
    congr 1
    rw [toLFSch_hoInstMap (u := freshAtom k) rfl rfl rfl 0 b hb_hol, toLFTy_freshAtom] at hu_eq
    have h := congrArg (abstractAt (fvar k) 0) hu_eq
    rw [abstractAt_instantiateAt_fvar k 0 (toLFSch b) hkfb] at h
    exact h.trans (abstractAt_substAt_single_fvar (supportedAt_tyvarT _) 0 _ hkfin)
  · -- 79. sch/step
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨⟨ht, htp⟩, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨⟨lr, hlr, hall, hinst⟩, _⟩ := inv_atom_cons h1 hM1
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at *
    refine ⟨hoSW τ 0 (l 0) :: lr, by simp [hlr], fun a ha => ?_, fun hsch hschlc => ?_⟩
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨ht, htp⟩
      · exact hall a ha
    · simp only [hoSW_lam, isHolSch] at hsch
      obtain ⟨body, hτb, hbeq⟩ := isLam_of_isHolSch_eta (τ := τ) (i := 1) rfl hsch
      rw [hbeq] at hsch
      have hblc : locallyClosed 1 body = true := by
        rw [← hbeq]
        simp only [hoSW_lam, locallyClosed, locallyClosedList, Bool.and_eq_true] at hschlc; exact hschlc.1
      have hopen := hoSWAppFrom_beta1 (arg := l 0) hτb
      have htlc := (isHolTy_props ht).1
      have htsup := (isHolTy_props ht).2.2.1
      have hres := hinst (by rw [hopen]; exact isHolSch_hoInstMap (isHolTy_to_open ht) htlc 0 body hsch)
        (by rw [hopen]; exact locallyClosed_hoInstMap htlc 0 body hblc)
      rw [hopen, toLFSch_hoInstMap (isHolTy_to_open ht) htlc htsup 0 body hsch] at hres
      rw [hoSW_eta_lam hτb]
      exact hres
  · -- 80. sch/done
    injection hconcls with hc; subst hc; rw [hconcl]
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M]
    exact ⟨[], rfl, (fun _ h => nomatch h), fun _ _ => rfl⟩
  -- === Part 5d: Free-variable absence (`absent-from`) & closedness (`closed`) (11 rules) ===
  · -- 81. nfv/fv
    injection hconcls with hc; subst hc; rw [hconcl]
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M]
    intro vn vty hveq _ hvty ht _
    rw [hveq]
    have hlift := lift0_closed (supportedAt_varT (n := encTag vn) (isHolTy_props hvty).2.2.1)
    cases hkv : hoSW τ 0 (l 1) with
    | app g gargs =>
        rw [hkv] at ht
        cases gargs with
        | cons b grest =>
            cases grest with
            | nil =>
                by_cases hg : g = "lv"
                · subst hg; cases b with
                  | name k =>
                      rw [occursIn, toLFTm_var,
                        show toLFTm (.app "fv" [.app "lv" [.name k]]) = .node (.fv k) .nil from rfl,
                        occursAt, hlift]
                      simp [varT, ex, occursFields]
                  | _ => simp [isHolTm] at ht
                · simp [isHolTm, hg] at ht
            | cons _ _ => simp [isHolTm] at ht
        | nil => simp [isHolTm] at ht
    | _ => rw [hkv] at ht; simp [isHolTm] at ht
  · -- 82. nfv/const
    injection hconcls with hc; subst hc; rw [hconcl]
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M]
    intro vn vty hveq _ hvty ht _
    rw [hveq]
    have hvsup := (isHolTy_props hvty).2.2.1
    have hlift := lift0_closed (supportedAt_varT (n := encTag vn) hvsup)
    have hty : isHolTy (hoSW τ 0 (l 2)) = true := by
      simp only [isHolTm, Bool.and_eq_true] at ht; exact ht.2
    have hnov := toLFTy_noVar (encTag vn) (toLFTy vty) hvsup 0 hty
    simp only [occursIn, toLFTm_var, toLFTm_const, constT, ex, flds, sym, str, occursAt,
      occursFields, hlift, Nat.add_zero, hnov, Bool.or_false, Bool.or_eq_false_iff,
      decide_eq_false_iff_not]
    exact ⟨by simp [varT, ex, flds, sym], by simp [varT, ex, sym], by simp [varT, ex, str]⟩
  · -- 83. nfv/var
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hned, _⟩ := inv_neq_cons hprems hM
    have hne : hoSW τ 0 (l 0) ≠ hoSW τ 0 (ap "var" [l 1, l 2]) := by
      have ha := hoSW_mask_eq_of_noWild (wild := (ri "nfv/var" ["$v", "$n", "$T"] [pn (l 0) (ap "var" [l 1, l 2])] [ap "nfv" [l 0, ap "var" [l 1, l 2]]]).isWild) (τ := τ) 0 (l 0) (by decide)
      have hb := hoSW_mask_eq_of_noWild (wild := (ri "nfv/var" ["$v", "$n", "$T"] [pn (l 0) (ap "var" [l 1, l 2])] [ap "nfv" [l 0, ap "var" [l 1, l 2]]]).isWild) (τ := τ) 0 (ap "var" [l 1, l 2]) (by decide)
      rw [ha, hb] at hned
      exact hoDiffers_ne_of_ground hned
        (hoHasUnknown_false_of_noMeta _ (solWf_hoSW_loc_noMeta hwf (by decide)))
        (by
          simp only [ap, l, hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte,
            List.map_cons, List.map_nil, hoHasUnknown, hoHasUnknownList, Bool.or_false,
            Bool.or_eq_false_iff]
          exact ⟨hoHasUnknown_false_of_noMeta _ (solWf_hoSW_loc_noMeta hwf (by decide)),
                 hoHasUnknown_false_of_noMeta _ (solWf_hoSW_loc_noMeta hwf (by decide))⟩)
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at hne ⊢
    intro vn vty hveq _ hvty ht _
    rw [hveq] at hne ⊢
    have hvsup := (isHolTy_props hvty).2.2.1
    have hlift := lift0_closed (supportedAt_varT (n := encTag vn) hvsup)
    have hty : isHolTy (hoSW τ 0 (l 2)) = true := by
      simp only [isHolTm, Bool.and_eq_true] at ht; exact ht.2
    have hnov := toLFTy_noVar (encTag vn) (toLFTy vty) hvsup 0 hty
    have hne' : varT (encTag vn) (toLFTy vty) ≠
        varT (encTag (hoSW τ 0 (l 1))) (toLFTy (hoSW τ 0 (l 2))) :=
      fun he => hne (toLFTm_inj he)
    simp only [occursIn, toLFTm_var]
    change occursAt (varT (encTag vn) (toLFTy vty)) 0
        (Term.node .expr (.cons 0 (sym "hol:var") (.cons 0 (str (encTag (hoSW τ 0 (l 1))))
          (.cons 0 (toLFTy (hoSW τ 0 (l 2))) .nil)))) = false
    simp only [occursAt, occursFields, hlift, Nat.add_zero, hnov, Bool.or_false,
      Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨hne',
      by rw [show sym "hol:var" = .node (.sym "hol:var") .nil from rfl, occursAt, hlift]
         simp [varT, ex, occursFields],
      by rw [show str (encTag (hoSW τ 0 (l 1))) = .node (.str (encTag (hoSW τ 0 (l 1)))) .nil from rfl,
             occursAt, hlift]
         simp [varT, ex, occursFields]⟩
  · -- 84. nfv/comb
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hf_ih, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨hx_ih, _⟩ := inv_atom_cons h1 hM1
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at *
    intro vn vty hveq hvnlc hvty ht htlc
    simp only [isHolTm, Bool.and_eq_true] at ht
    simp only [locallyClosed, locallyClosedList, Bool.and_eq_true] at htlc
    have h1' := hf_ih vn vty hveq hvnlc hvty ht.1 htlc.1
    have h2' := hx_ih vn vty hveq hvnlc hvty ht.2 htlc.2.1
    rw [hveq] at h1' h2' ⊢
    have hlift := lift0_closed (supportedAt_varT (n := encTag vn) (isHolTy_props hvty).2.2.1)
    simp only [occursIn, toLFTm_var, toLFTm_comb, combT, ex, flds, sym, occursAt, occursFields,
      hlift, Nat.add_zero, Bool.or_false, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h1' h2' ⊢
    exact ⟨by simp [varT, ex, flds, sym], by simp [varT, ex, sym], h1', h2'⟩
  · -- 85. nfv/abs
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨⟨k, _, hih⟩, _⟩ := inv_fresh_cons hprems hM
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
      hoSW_updLoc_other (by decide : 1 ≠ 0), M] at hih ⊢
    intro vn vty hveq hvnlc hvty ht htlc
    simp only [hoSW_lam, isHolTm, Bool.and_eq_true] at ht
    obtain ⟨hT, hb_raw⟩ := ht
    obtain ⟨body, hτb, hbeq⟩ := isLam_of_isHolTm_eta (τ := τ) (i := 2) rfl hb_raw
    rw [hbeq] at hb_raw
    have hblc : locallyClosed 1 body = true := by
      rw [← hbeq]
      simp only [hoSW_lam, locallyClosed, locallyClosedList, Bool.and_eq_true] at htlc; exact htlc.2.1
    have hτb' : updLoc τ 0 (freshAtom k) (.vLocal 2) = some (.lam body) := by
      rw [updLoc_other τ (by decide : 2 ≠ 0)]; exact hτb
    have hopen := hoSWAppFrom_beta1 (arg := l 0) hτb'
    rw [hoSW_updLoc_self] at hopen
    rw [hopen] at hih
    have hocc := hih vn vty hveq hvnlc hvty (isHolTm_hoInstMap rfl rfl 0 body hb_raw)
      (locallyClosed_hoInstMap rfl 0 body hblc)
    rw [toLFTm_hoInstMap (u := freshAtom k) rfl rfl 0 body hb_raw, toLFTm_freshAtom, hveq] at hocc
    have hvsup := (isHolTy_props hvty).2.2.1
    have hb_occ := occursAt_of_instantiateAt_fvar (supportedAt_varT hvsup) 0 (toLFTm body) hocc
    have hT_occ := toLFTy_noVar (encTag vn) (toLFTy vty) hvsup 0 hT
    have hlift := lift0_closed (supportedAt_varT (n := encTag vn) hvsup)
    rw [hoSW_eta_lam hτb, hveq]
    simp only [occursIn, toLFTm_var, toLFTm_abs, bnd, occursAt, occursFields, hlift,
      Nat.add_zero, Nat.zero_add, hT_occ, hb_occ, Bool.or_false, decide_eq_false_iff_not]
    simp [varT, ex]
  · -- 86. abs-from/nil
    injection hconcls with hc; subst hc; rw [hconcl]
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M]
    exact ⟨[], rfl, fun _ _ _ _ _ _ _ h => nomatch h⟩
  · -- 87. abs-from/cons
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hh_ih, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨⟨gs, hgsp, hgs_ih⟩, _⟩ := inv_atom_cons h1 hM1
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at *
    refine ⟨hoSW τ 0 (l 1) :: gs, by simp [hgsp], fun vn vty hv hvnlc hvty hall h hm => ?_⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hh_ih vn vty hv hvnlc hvty (hall _ List.mem_cons_self).1 (hall _ List.mem_cons_self).2
    · exact hgs_ih vn vty hv hvnlc hvty (fun x hx => hall x (List.mem_cons_of_mem _ hx)) h hm
  · -- 88. closed/fv
    injection hconcls with hc; subst hc; rw [hconcl]
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M]
    intro ht _ vn vty hvsup
    have hlift := lift0_closed (supportedAt_varT (n := vn) hvsup)
    cases hkv : hoSW τ 0 (l 0) with
    | app g gargs =>
        rw [hkv] at ht
        cases gargs with
        | cons b grest =>
            cases grest with
            | nil =>
                by_cases hg : g = "lv"
                · subst hg; cases b with
                  | name k =>
                      rw [occursIn,
                        show toLFTm (.app "fv" [.app "lv" [.name k]]) = .node (.fv k) .nil from rfl,
                        occursAt, hlift]
                      simp [varT, ex, occursFields]
                  | _ => simp [isHolTm] at ht
                · simp [isHolTm, hg] at ht
            | cons _ _ => simp [isHolTm] at ht
        | nil => simp [isHolTm] at ht
    | _ => rw [hkv] at ht; simp [isHolTm] at ht
  · -- 89. closed/const
    injection hconcls with hc; subst hc; rw [hconcl]
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M]
    intro ht _ vn vty hvsup
    have hlift := lift0_closed (supportedAt_varT (n := vn) hvsup)
    have hty : isHolTy (hoSW τ 0 (l 1)) = true := by
      simp only [isHolTm, Bool.and_eq_true] at ht; exact ht.2
    have hnov := toLFTy_noVar vn vty hvsup 0 hty
    simp only [occursIn, toLFTm_const, constT, ex, flds, sym, str, occursAt, occursFields,
      hlift, Nat.add_zero, hnov, Bool.or_false, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨by simp [varT, ex, flds, sym], by simp [varT, ex, sym], by simp [varT, ex, str]⟩
  · -- 90. closed/comb
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hf_ih, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨hx_ih, _⟩ := inv_atom_cons h1 hM1
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at *
    intro ht htlc vn vty hvsup
    simp only [isHolTm, Bool.and_eq_true] at ht
    simp only [locallyClosed, locallyClosedList, Bool.and_eq_true] at htlc
    have h1' := hf_ih ht.1 htlc.1 vn vty hvsup
    have h2' := hx_ih ht.2 htlc.2.1 vn vty hvsup
    have hlift := lift0_closed (supportedAt_varT (n := vn) hvsup)
    simp only [occursIn, toLFTm_comb, combT, ex, flds, sym, occursAt, occursFields, hlift,
      Nat.add_zero, Bool.or_false, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h1' h2' ⊢
    exact ⟨by simp [varT, ex, flds, sym], by simp [varT, ex, sym], h1', h2'⟩
  · -- 91. closed/abs
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨⟨k, _, hih⟩, _⟩ := inv_fresh_cons hprems hM
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at hih ⊢
    intro ht htlc vn vty hvsup
    simp only [hoSW_lam, isHolTm, Bool.and_eq_true] at ht
    obtain ⟨hT, hb_raw⟩ := ht
    obtain ⟨body, hτb, hbeq⟩ := isLam_of_isHolTm_eta (τ := τ) (i := 1) rfl hb_raw
    rw [hbeq] at hb_raw
    have hblc : locallyClosed 1 body = true := by
      rw [← hbeq]
      simp only [hoSW_lam, locallyClosed, locallyClosedList, Bool.and_eq_true] at htlc; exact htlc.2.1
    have hτb' : updLoc τ 0 (freshAtom k) (.vLocal 1) = some (.lam body) := by
      rw [updLoc_other τ (by decide : 1 ≠ 0)]; exact hτb
    have hopen := hoSWAppFrom_beta1 (arg := l 0) hτb'
    rw [hoSW_updLoc_self] at hopen
    rw [hopen] at hih
    have hocc := hih (isHolTm_hoInstMap rfl rfl 0 body hb_raw)
      (locallyClosed_hoInstMap rfl 0 body hblc) vn vty hvsup
    rw [toLFTm_hoInstMap (u := freshAtom k) rfl rfl 0 body hb_raw, toLFTm_freshAtom] at hocc
    have hb_occ := occursAt_of_instantiateAt_fvar (supportedAt_varT hvsup) 0 (toLFTm body) hocc
    have hT_occ := toLFTy_noVar vn vty hvsup 0 hT
    have hlift := lift0_closed (supportedAt_varT (n := vn) hvsup)
    rw [hoSW_eta_lam hτb]
    simp only [occursIn, toLFTm_abs, bnd, occursAt, occursFields, hlift,
      Nat.add_zero, Nat.zero_add, hT_occ, hb_occ, Bool.or_false, decide_eq_false_iff_not]
    simp [varT, ex]
  -- === Part 5e: Type-variable containment & occurrence (`FTV`, 23 rules) ===
  · -- 92. tyin-ty/var
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hm, _⟩ := inv_atom_cons hprems hM
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at hm ⊢
    intro ls hl _ a hocc
    have hlift := lift0_closed (supportedAt_tyvarT (encTag a))
    simp only [occursIn, toLFTy_tyvar] at hocc
    change occursAt (tyvarT (encTag a)) 0
        (Term.node .expr (.cons 0 (sym "hol:tyvar") (.cons 0 (str (encTag (hoSW τ 0 (l 0)))) .nil))) = true at hocc
    simp only [occursAt, occursFields, hlift, Nat.add_zero, Bool.or_false, Bool.or_eq_true,
      decide_eq_true_eq] at hocc
    rcases hocc with heq | h1 | h2
    · simp only [tyvarT, ex, flds, sym, str, Term.node.injEq, Fields.cons.injEq,
        Head.str.injEq, true_and, and_true] at heq
      rw [encTag_inj heq]; exact hm ls hl
    · rw [show sym "hol:tyvar" = .node (.sym "hol:tyvar") .nil from rfl, occursAt, hlift] at h1
      simp [tyvarT, ex, occursFields] at h1
    · rw [show str (encTag (hoSW τ 0 (l 0))) = .node (.str (encTag (hoSW τ 0 (l 0)))) .nil from rfl,
          occursAt, hlift] at h2
      simp [tyvarT, ex, occursFields] at h2
  · -- 93. tyin-ty/app
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hih, _⟩ := inv_atom_cons hprems hM
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at hih ⊢
    intro l hl hty a hocc
    simp only [isHolTy, Bool.and_eq_true] at hty
    obtain ⟨_, _, ks, hks, _, _⟩ := isHolTySpine_props hty.2
    have hlift := lift0_closed (supportedAt_tyvarT (encTag a))
    simp only [occursIn, toLFTy, hks, tyappT, ex, flds, sym, str, occursAt, occursFields,
      hlift, Nat.add_zero, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at hocc
    rcases hocc with h1 | h2 | h3 | h4
    · simp [tyvarT, ex, flds, sym] at h1
    · simp [tyvarT, ex, sym] at h2
    · simp [tyvarT, ex, str] at h3
    · exact hih l hl hty.2 ks hks a h4
  · -- 94. tyin-l/nil
    injection hconcls with hc; subst hc; rw [hconcl]
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M]
    intro _ _ _ ks hks _ hocc
    simp only [toLFTySpine, Option.some.injEq] at hks; subst hks
    simp [flds, occursFields] at hocc
  · -- 95. tyin-l/cons
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨ht_ih, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨hr_ih, _⟩ := inv_atom_cons h1 hM1
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at *
    intro l hl hts ks hks a hocc
    simp only [isHolTySpine, Bool.and_eq_true] at hts
    simp only [toLFTySpine, Option.map_eq_some_iff] at hks
    obtain ⟨kr, hkr, rfl⟩ := hks
    simp only [flds, occursFields, Nat.add_zero, Bool.or_eq_true] at hocc
    exact hocc.elim (ht_ih l hl hts.1 a) (hr_ih l hl hts.2 kr hkr a)
  · -- 96. tyin-tm/fv
    injection hconcls with hc; subst hc; rw [hconcl]
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M]
    intro _ _ ht a hocc
    have hlift := lift0_closed (supportedAt_tyvarT (encTag a))
    cases hkv : hoSW τ 0 (l 1) with
    | app g gargs =>
        rw [hkv] at ht hocc
        cases gargs with
        | cons b grest =>
            cases grest with
            | nil =>
                by_cases hg : g = "lv"
                · subst hg; cases b with
                  | name k =>
                      rw [occursIn,
                        show toLFTm (.app "fv" [.app "lv" [.name k]]) = .node (.fv k) .nil from rfl,
                        occursAt, hlift] at hocc
                      simp [tyvarT, ex, occursFields] at hocc
                  | _ => simp [isHolTm] at ht
                · simp [isHolTm, hg] at ht
            | cons _ _ => simp [isHolTm] at ht
        | nil => simp [isHolTm] at ht
    | _ => rw [hkv] at ht; simp [isHolTm] at ht
  · -- 97. tyin-tm/var
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hih, _⟩ := inv_atom_cons hprems hM
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at hih ⊢
    intro l hl ht a hocc
    simp only [isHolTm, Bool.and_eq_true] at ht
    have hlift := lift0_closed (supportedAt_tyvarT (encTag a))
    simp only [occursIn, toLFTm_var, varT, ex, flds, sym, str, occursAt, occursFields,
      hlift, Nat.add_zero, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at hocc
    rcases hocc with h1 | h2 | h3 | h4
    · simp [tyvarT, ex, flds, sym] at h1
    · simp [tyvarT, ex, sym] at h2
    · simp [tyvarT, ex, str] at h3
    · exact hih l hl ht.2 a h4
  · -- 98. tyin-tm/const
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hih, _⟩ := inv_atom_cons hprems hM
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at hih ⊢
    intro l hl ht a hocc
    simp only [isHolTm, Bool.and_eq_true] at ht
    have hlift := lift0_closed (supportedAt_tyvarT (encTag a))
    simp only [occursIn, toLFTm_const, constT, ex, flds, sym, str, occursAt, occursFields,
      hlift, Nat.add_zero, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at hocc
    rcases hocc with h1 | h2 | h3 | h4
    · simp [tyvarT, ex, flds, sym] at h1
    · simp [tyvarT, ex, sym] at h2
    · simp [tyvarT, ex, str] at h3
    · exact hih l hl ht.2 a h4
  · -- 99. tyin-tm/comb
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hf_ih, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨hx_ih, _⟩ := inv_atom_cons h1 hM1
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at *
    intro l hl ht a hocc
    simp only [isHolTm, Bool.and_eq_true] at ht
    have hlift := lift0_closed (supportedAt_tyvarT (encTag a))
    simp only [occursIn, toLFTm_comb, combT, ex, flds, sym, occursAt, occursFields,
      hlift, Nat.add_zero, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at hocc
    rcases hocc with h1 | h2 | h3 | h4
    · simp [tyvarT, ex, flds, sym] at h1
    · simp [tyvarT, ex, sym] at h2
    · exact hf_ih l hl ht.1 a h3
    · exact hx_ih l hl ht.2 a h4
  · -- 100. tyin-tm/abs
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hT_ih, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨⟨k, _, hb_ih⟩, _⟩ := inv_fresh_cons h1 hM1
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
      hoSW_updLoc_other (by decide : 0 ≠ 2), M] at hT_ih hb_ih ⊢
    intro ls hl ht a hocc
    simp only [hoSW_lam, isHolTm, Bool.and_eq_true] at ht
    obtain ⟨hT, hb_raw⟩ := ht
    obtain ⟨body, hτb, hbeq⟩ := isLam_of_isHolTm_eta (τ := τ) (i := 3) rfl hb_raw
    rw [hbeq] at hb_raw
    have hlift := lift0_closed (supportedAt_tyvarT (encTag a))
    rw [hoSW_eta_lam hτb] at hocc
    simp only [occursIn, toLFTm_abs, bnd, occursAt, occursFields, hlift, Nat.add_zero,
      Nat.zero_add, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at hocc
    rcases hocc with h1 | h2 | h3
    · simp [tyvarT, ex] at h1
    · exact hT_ih ls hl hT a h2
    · have hτb' : updLoc τ 2 (freshAtom k) (.vLocal 3) = some (.lam body) := by
        rw [updLoc_other τ (by decide : 3 ≠ 2)]; exact hτb
      have hopen := hoSWAppFrom_beta1 (arg := l 2) hτb'
      rw [hoSW_updLoc_self] at hopen
      rw [hopen] at hb_ih
      apply hb_ih ls hl (isHolTm_hoInstMap rfl rfl 0 body hb_raw) a
      rw [occursIn, toLFTm_hoInstMap (u := freshAtom k) rfl rfl 0 body hb_raw, toLFTm_freshAtom]
      cases hf : occursAt (tyvarT (encTag a)) 0 (Term.instantiateAt 0 (fvar k) (toLFTm body))
      · have := occursAt_of_instantiateAt_fvar (supportedAt_tyvarT (encTag a)) 0 (toLFTm body) hf
        rw [this] at h3; cases h3
      · rfl
  · -- 101. tyocc-ty/hit
    injection hconcls with hc; subst hc; rw [hconcl]
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M]
    intro _
    have hlift := lift0_closed (supportedAt_tyvarT (encTag (hoSW τ 0 (l 0))))
    simp only [occursIn, toLFTy_tyvar]
    change occursAt (tyvarT (encTag (hoSW τ 0 (l 0)))) 0
      (Term.node .expr (.cons 0 (sym "hol:tyvar") (.cons 0 (str (encTag (hoSW τ 0 (l 0)))) .nil))) = true
    rw [occursAt, hlift]
    simp [tyvarT, ex, flds]
  · -- 102. tyocc-ty/app
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hih, _⟩ := inv_atom_cons hprems hM
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at hih ⊢
    intro hty
    simp only [isHolTy, Bool.and_eq_true] at hty
    obtain ⟨_, _, ks, hks, _, _⟩ := isHolTySpine_props hty.2
    simp [occursIn, toLFTy, hks, tyappT, ex, flds, occursAt, occursFields, hih hty.2 ks hks]
  · -- 103. tyocc-l/hd
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hih, _⟩ := inv_atom_cons hprems hM
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at hih ⊢
    intro hts ks hks
    simp only [isHolTySpine, Bool.and_eq_true] at hts
    simp only [toLFTySpine, Option.map_eq_some_iff] at hks
    obtain ⟨kr, _, rfl⟩ := hks
    simp [flds, occursFields, show occursAt _ 0 _ = true from hih hts.1]
  · -- 104. tyocc-l/tl
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hih, _⟩ := inv_atom_cons hprems hM
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at hih ⊢
    intro hts ks hks
    simp only [isHolTySpine, Bool.and_eq_true] at hts
    simp only [toLFTySpine, Option.map_eq_some_iff] at hks
    obtain ⟨kr, hkr, rfl⟩ := hks
    simp [flds, occursFields, hih hts.2 kr hkr]
  · -- 105. all-tyty/nil
    injection hconcls with hc; subst hc; rw [hconcl]
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M]
    exact ⟨[], rfl, fun _ _ h => nomatch h⟩
  · -- 106. all-tyty/cons
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨ha_ih, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨⟨lr, hlr, hr_ih⟩, _⟩ := inv_atom_cons h1 hM1
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at *
    refine ⟨hoSW τ 0 (l 0) :: lr, by simp [hlr], fun hty a ha => ?_⟩
    exact (List.mem_cons.mp ha).elim (fun e => e ▸ ha_ih hty) (hr_ih hty a)
  · -- 107. tyocc-tm/var
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hih, _⟩ := inv_atom_cons hprems hM
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at hih ⊢
    intro ht; simp only [isHolTm, Bool.and_eq_true] at ht
    simp [occursIn, toLFTm_var, varT, ex, flds, occursAt, occursFields,
      show occursAt _ 0 _ = true from hih ht.2]
  · -- 108. tyocc-tm/const
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hih, _⟩ := inv_atom_cons hprems hM
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at hih ⊢
    intro ht; simp only [isHolTm, Bool.and_eq_true] at ht
    simp [occursIn, toLFTm_const, constT, ex, flds, occursAt, occursFields,
      show occursAt _ 0 _ = true from hih ht.2]
  · -- 109. tyocc-tm/c-l
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hih, _⟩ := inv_atom_cons hprems hM
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at hih ⊢
    intro ht; simp only [isHolTm, Bool.and_eq_true] at ht
    simp [occursIn, toLFTm_comb, combT, ex, flds, occursAt, occursFields,
      show occursAt _ 0 _ = true from hih ht.1]
  · -- 110. tyocc-tm/c-r
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hih, _⟩ := inv_atom_cons hprems hM
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at hih ⊢
    intro ht; simp only [isHolTm, Bool.and_eq_true] at ht
    simp [occursIn, toLFTm_comb, combT, ex, flds, occursAt, occursFields,
      show occursAt _ 0 _ = true from hih ht.2]
  · -- 111. tyocc-tm/a-ty
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hih, _⟩ := inv_atom_cons hprems hM
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at hih ⊢
    intro ht
    simp only [hoSW_lam, isHolTm, Bool.and_eq_true] at ht
    obtain ⟨body, hτb, _⟩ := isLam_of_isHolTm_eta (τ := τ) (i := 2) rfl ht.2
    rw [hoSW_eta_lam hτb]
    simp [occursIn, toLFTm_abs, bnd, occursAt, occursFields,
      show occursAt _ 0 _ = true from hih ht.1]
  · -- 112. tyocc-tm/a-b
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨⟨k, _, hih⟩, _⟩ := inv_fresh_cons hprems hM
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
      hoSW_updLoc_other (by decide : 1 ≠ 0), M] at hih ⊢
    intro ht
    simp only [hoSW_lam, isHolTm, Bool.and_eq_true] at ht
    obtain ⟨body, hτb, hbeq⟩ := isLam_of_isHolTm_eta (τ := τ) (i := 2) rfl ht.2
    have hb_raw : isHolTm body = true := hbeq ▸ ht.2
    have hτb' : updLoc τ 0 (freshAtom k) (.vLocal 2) = some (.lam body) := by
      rw [updLoc_other τ (by decide : 2 ≠ 0)]; exact hτb
    have hopen := hoSWAppFrom_beta1 (arg := l 0) hτb'
    rw [hoSW_updLoc_self] at hopen
    rw [hopen] at hih
    have hocc := hih (isHolTm_hoInstMap rfl rfl 0 body hb_raw)
    rw [occursIn, toLFTm_hoInstMap (u := freshAtom k) rfl rfl 0 body hb_raw, toLFTm_freshAtom] at hocc
    have hocc1 := occursAt_tyvar_of_instantiateAt_fvar (encTag (hoSW τ 0 (l 1))) k 0 (toLFTm body) hocc
    rw [hoSW_eta_lam hτb]
    simp [occursIn, toLFTm_abs, bnd, occursAt, occursFields, hocc1]
  · -- 113. all-tytm/nil
    injection hconcls with hc; subst hc; rw [hconcl]
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M]
    exact ⟨[], rfl, fun _ _ h => nomatch h⟩
  · -- 114. all-tytm/cons
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨ha_ih, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨⟨lr, hlr, hr_ih⟩, _⟩ := inv_atom_cons h1 hM1
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at *
    refine ⟨hoSW τ 0 (l 0) :: lr, by simp [hlr], fun ht a ha => ?_⟩
    exact (List.mem_cons.mp ha).elim (fun e => e ▸ ha_ih ht) (hr_ih ht a)
  -- === Part 5f: Arity-checked type lists & substitution images (6 rules) ===
  · -- 115. tylist/nil
    injection hconcls with hc; subst hc; rw [hconcl]
    exact ⟨[], rfl, rfl, fun _ h => nomatch h⟩
  · -- 116. tylist/cons
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨ht, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨⟨lr, hlr, hlen, hall⟩, _⟩ := inv_atom_cons h1 hM1
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M, unaryNat?] at *
    refine ⟨hoSW τ 0 (l 0) :: lr, by simp [hlr], by simp [hlen], fun a ha => ?_⟩
    exact (List.mem_cons.mp ha).elim (fun e => e ▸ ht) (hall a)
  · -- 117. image/nil
    injection hconcls with hc; subst hc; rw [hconcl]
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M]
    intro _ _ _ gs hgs _
    simp only [spineList?, Option.some.injEq] at hgs; subst hgs
    exact ⟨[], rfl, (fun _ h => nomatch h), by simp⟩
  · -- 118. image/cons
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hsub, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨himg, _, h2, hM2⟩ := inv_atom_cons h1 hM1
    obtain ⟨hadd, _⟩ := inv_atom_cons h2 hM2
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at *
    intro ps hps hssp gs hgs hgall
    simp only [spineList?, Option.map_eq_some_iff] at hgs
    obtain ⟨gr, hgr, rfl⟩ := hgs
    obtain ⟨hh2, hh2lc, _, hh2eq⟩ :=
      hsub ps hps hssp (hgall _ List.mem_cons_self).1 (hgall _ List.mem_cons_self).2
    obtain ⟨gr2, hgr2sp, hgr2all, hgr2mem⟩ :=
      himg ps hps hssp gr hgr (fun x hx => hgall x (List.mem_cons_of_mem _ hx))
    obtain ⟨lres, hlres, hrmem⟩ := hadd gr2 hgr2sp
    refine ⟨lres, hlres, fun x hx => ((hrmem x).mp hx).elim
        (fun e => e ▸ ⟨hh2, hh2lc⟩) (hgr2all x), fun m => ?_⟩
    simp only [List.map_cons, List.mem_cons, ← hh2eq]
    constructor
    · intro hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
      rcases (hrmem x).mp hx with rfl | hx
      · exact Or.inl rfl
      · exact Or.inr ((hgr2mem (toLFTm x)).mp (List.mem_map.mpr ⟨x, hx, rfl⟩))
    · rintro (rfl | hm)
      · exact List.mem_map.mpr ⟨hoSW τ 0 (l 2), (hrmem _).mpr (Or.inl rfl), rfl⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((hgr2mem m).mpr hm)
        exact List.mem_map.mpr ⟨x, (hrmem x).mpr (Or.inr hx), rfl⟩
  · -- 119. tyimg/nil
    injection hconcls with hc; subst hc; rw [hconcl]
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M]
    intro _ _ _ gs hgs _
    simp only [spineList?, Option.some.injEq] at hgs; subst hgs
    exact ⟨[], rfl, (fun _ h => nomatch h), by simp⟩
  · -- 120. tyimg/cons
    injection hconcls with hc; subst hc; rw [hconcl]
    obtain ⟨hsub, _, h1, hM1⟩ := inv_atom_cons hprems hM
    obtain ⟨himg, _, h2, hM2⟩ := inv_atom_cons h1 hM1
    obtain ⟨hadd, _⟩ := inv_atom_cons h2 hM2
    simp only [hoSW_app_ite, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, M] at *
    intro ps hps hssp gs hgs hgall
    simp only [spineList?, Option.map_eq_some_iff] at hgs
    obtain ⟨gr, hgr, rfl⟩ := hgs
    obtain ⟨hh2, hh2lc, _, hh2eq⟩ :=
      hsub ps hps hssp (hgall _ List.mem_cons_self).1 (hgall _ List.mem_cons_self).2
    obtain ⟨gr2, hgr2sp, hgr2all, hgr2mem⟩ :=
      himg ps hps hssp gr hgr (fun x hx => hgall x (List.mem_cons_of_mem _ hx))
    obtain ⟨lres, hlres, hrmem⟩ := hadd gr2 hgr2sp
    refine ⟨lres, hlres, fun x hx => ((hrmem x).mp hx).elim
        (fun e => e ▸ ⟨hh2, hh2lc⟩) (hgr2all x), fun m => ?_⟩
    simp only [List.map_cons, List.mem_cons, ← hh2eq]
    constructor
    · intro hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
      rcases (hrmem x).mp hx with rfl | hx
      · exact Or.inl rfl
      · exact Or.inr ((hgr2mem (toLFTm x)).mp (List.mem_map.mpr ⟨x, hx, rfl⟩))
    · rintro (rfl | hm)
      · exact List.mem_map.mpr ⟨hoSW τ 0 (l 2), (hrmem _).mpr (Or.inl rfl), rfl⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((hgr2mem m).mpr hm)
        exact List.mem_map.mpr ⟨x, (hrmem x).mpr (Or.inr hx), rfl⟩

end RulePreservation

/-! ## Explicit Part 3 extension preservation steps (`admit` rules)

Each of OpenTheory's 7 Part 3 extension operations (`hol/new-type`, `hol/new-constant`,
`hol/new-axiom` with finite distinct boolean hypotheses, `hol/new-basic-def`, idempotent
`hol/new-basic-def-same`, `hol/new-basic-tydef`, and idempotent `hol/new-basic-tydef-same`) is
modeled as an explicit monotone step on `(ds, grants, store)`, preserving `StoreOk` and
`OwnerLicensed`. In particular, idempotent re-definitions (`*-same`) add NO new declaration or
axiom grant: they read only the sealed `def-const-rec` / `def-typeop-rec` row already validated
by `StoreOk`. -/

section Part3Extensions

/-- Monotone insertion of one sealed fact into a store predicate. -/
def storeInsert (fact : TTerm) (store : TTerm → Prop) : TTerm → Prop :=
  fun a => a = fact ∨ store a

/-- Object-level HOL Light `bool` type term in `HOLLightKernel.tcalc` encoding. -/
def hlBoolTy : TTerm := .app "tyapp" [.app "g" [.str "bool"], .app "nil" []]

/-- Object-level HOL Light function type term `A -> B` in `HOLLightKernel.tcalc` encoding. -/
def hlFunTy (a b : TTerm) : TTerm :=
  .app "tyapp" [.app "g" [.str "fun"], .app "cons" [a, .app "cons" [b, .app "nil" []]]]

/-- Object-level HOL Light equality term `(= : T -> T -> bool) lhs rhs`. -/
def hlEqTm (ty lhs rhs : TTerm) : TTerm :=
  .app "comb" [.app "comb" [.app "const" [.app "g" [.str "="], hlFunTy ty (hlFunTy ty hlBoolTy)], lhs], rhs]

/-- Pointwise left-inverse axiom term of `hol/new-basic-tydef`: `abs (rep a) = a`. -/
def hlTydefAbsRepTm (absN repN rty aty : TTerm) : TTerm :=
  let aVar : TTerm := .app "var" [.app "g" [.str "a"], aty]
  hlEqTm aty
    (.app "comb" [.app "const" [absN, hlFunTy rty aty],
      .app "comb" [.app "const" [repN, hlFunTy aty rty], aVar]])
    aVar

/-- Pointwise characteristic-predicate axiom term of `hol/new-basic-tydef`:
    `P r = (rep (abs r) = r)`. -/
def hlTydefRepAbsTm (absN repN pred rty aty : TTerm) : TTerm :=
  let rVar : TTerm := .app "var" [.app "g" [.str "r"], rty]
  hlEqTm hlBoolTy
    (.app "comb" [pred, rVar])
    (hlEqTm rty
      (.app "comb" [.app "const" [repN, hlFunTy aty rty],
        .app "comb" [.app "const" [absN, hlFunTy rty aty], rVar]])
      rVar)

private theorem isHolTy_hlBoolTy : isHolTy hlBoolTy = true := by
  simp [hlBoolTy, isHolTy, isHolTySpine, locallyClosed, locallyClosedList]

private theorem isHolTy_hlFunTy {a b : TTerm} (ha : isHolTy a = true) (hb : isHolTy b = true) :
    isHolTy (hlFunTy a b) = true := by
  simp [hlFunTy, isHolTy, isHolTySpine, locallyClosed, locallyClosedList, ha, hb]

private theorem isHolTm_hlEqTm {ty lhs rhs : TTerm}
    (hty : isHolTy ty = true) (hl : isHolTm lhs = true) (hr : isHolTm rhs = true) :
    isHolTm (hlEqTm ty lhs rhs) = true := by
  have heq : isHolTy (hlFunTy ty (hlFunTy ty hlBoolTy)) = true :=
    isHolTy_hlFunTy hty (isHolTy_hlFunTy hty isHolTy_hlBoolTy)
  simp [hlEqTm, isHolTm, locallyClosed, locallyClosedList, heq, hl, hr]

private theorem lc_hlEqTm {ty lhs rhs : TTerm}
    (hty : isHolTy ty = true) (hl : locallyClosed 0 lhs = true) (hr : locallyClosed 0 rhs = true) :
    locallyClosed 0 (hlEqTm ty lhs rhs) = true := by
  have htlc := (isHolTy_props hty).1
  simp [hlEqTm, hlFunTy, hlBoolTy, locallyClosed, locallyClosedList, htlc, hl, hr]

private theorem toLFTm_hlEqTm (ty lhs rhs : TTerm) :
    toLFTm (hlEqTm ty lhs rhs) = eqT (toLFTy ty) (toLFTm lhs) (toLFTm rhs) := by
  simp [hlEqTm, hlFunTy, hlBoolTy, toLFTm_comb, toLFTm_const, toLFTy_fun, toLFTy_bool,
    encTag_eq, eqT]

private theorem ownerEnv_install_mono {ds ds' : List OwnerDecl} {d : OwnerDecl}
    (h : installDecl? ds d = some ds') :
    ∀ n r, OwnerEnv ds n = some r → OwnerEnv ds' n = some r := by
  obtain ⟨_, rfl⟩ := (install_iff ds d ds').mp h
  intro n r hn
  simp only [OwnerEnv, ownerRules, envOf, List.map_append, ← List.append_assoc,
    List.lookup_append] at hn ⊢
  rw [hn]; rfl

private theorem toLFSet_nil : toLFSet (.app "nil" []) = setT [] := rfl

private theorem ownerEnv_install_new {ds ds' : List OwnerDecl} {d : OwnerDecl}
    (h : installDecl? ds d = some ds') :
    OwnerEnv ds' d.label = some d.formation := by
  obtain ⟨hfresh, rfl⟩ := (install_iff ds d ds').mp h
  have hnone : (ownerRules ds).lookup d.label = none := by
    rw [List.lookup_eq_none_iff]
    intro p hp
    exact bne_iff_ne.mpr (fun he => hfresh (List.mem_map.mpr ⟨p, hp, he.symm⟩))
  change (ownerRules (ds ++ [d])).lookup d.label = some d.formation
  have hcat : ownerRules (ds ++ [d]) = ownerRules ds ++ [(d.label, d.formation)] := by
    simp [ownerRules, List.append_assoc]
  rw [hcat, List.lookup_append, hnone]
  simp

private theorem lfProvable_weaken {ds ds' : List OwnerDecl} {g g' : List Tm} {j : Tm}
    (hext : ∀ n r, OwnerEnv ds n = some r → OwnerEnv ds' n = some r)
    (hsub : ∀ x ∈ g, x ∈ g')
    (h : LFProvable ds g j) : LFProvable ds' g' j :=
  (h.weaken_decls hext).weaken_grants hsub

/-- `M` is covariant under simultaneous declaration installation (`ds ⊆ ds'`) and
    axiom-grant extension (`g ⊆ g'`). -/
theorem m_weaken {ds ds' : List OwnerDecl} {g g' : List Tm}
    (hext : ∀ n r, OwnerEnv ds n = some r → OwnerEnv ds' n = some r)
    (hsub : ∀ x ∈ g, x ∈ g') :
    ∀ {a : TTerm}, M ds g a → M ds' g' a
  | .app f args, ha => by
      dsimp only [M] at ha ⊢
      split at ha
      case h_1 =>
        split at ha
        · exact ⟨ha.1, lfProvable_weaken hext hsub ha.2⟩
        · exact ha
      case h_2 =>
        split at ha
        · exact ⟨ha.1, ha.2.1, ha.2.2.1, lfProvable_weaken hext hsub ha.2.2.2⟩
        · exact ha
      case h_3 =>
        split at ha
        · exact ⟨ha.1, ha.2.1, ha.2.2.1, lfProvable_weaken hext hsub ha.2.2.2⟩
        · exact ha
      case h_4 =>
        split at ha
        · obtain ⟨n, ty, u, h1, h2, h3, h4, h5, h6⟩ := ha
          exact ⟨n, ty, u, h1, h2, h3, h4, h5, lfProvable_weaken hext hsub h6⟩
        · exact ha
      case h_5 =>
        split at ha
        · obtain ⟨v, tau, h1, h2, h3, h4⟩ := ha
          exact ⟨v, tau, h1, h2, h3, lfProvable_weaken hext hsub h4⟩
        · exact ha
      case h_6 =>
        split at ha
        · obtain ⟨ar, h1, h2, h3⟩ := ha
          exact ⟨ar, h1, h2, hext _ _ h3⟩
        · exact ha
      case h_7 =>
        split at ha
        · obtain ⟨h1, h2, h3, h4⟩ := ha
          exact ⟨h1, h2, h3, fun ds'' g'' hext' hsub' =>
            h4 ds'' g'' (fun n r hr => hext' n r (hext n r hr))
              (fun x hx => hsub' x (hsub x hx))⟩
        · exact ha
      case h_8 =>
        split at ha
        · exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, lfProvable_weaken hext hsub ha.2.2.2.2⟩
        · exact ha
      case h_9 =>
        split at ha
        · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ha
          exact ⟨h1, h2, h3, h4, h5, h6, h7,
            lfProvable_weaken hext hsub h8, lfProvable_weaken hext hsub h9⟩
        · exact ha
      case h_10 =>
        split at ha
        · obtain ⟨⟨gs, ss, h1, h2, h3, h4, h5⟩, h6, h7, h8, h9⟩ := ha
          exact ⟨⟨gs, ss, h1, h2, h3, h4, fun h hh =>
            let ⟨a1, a2, a3⟩ := h5 h hh
            ⟨a1, a2, lfProvable_weaken hext hsub a3⟩⟩,
            h6, h7, lfProvable_weaken hext hsub h8, lfProvable_weaken hext hsub h9⟩
        · exact ha
      all_goals first
        | exact ha
        | (split at ha
           · obtain ⟨l, h1, h2, h3⟩ := ha
             exact ⟨l, h1, fun x hx => ⟨(h2 x hx).1, lfProvable_weaken hext hsub (h2 x hx).2⟩, h3⟩
           · exact ha)
        | (split at ha
           · obtain ⟨l, h1, h2, h3⟩ := ha
             exact ⟨l, h1, h2, fun x hx => ⟨(h3 x hx).1, lfProvable_weaken hext hsub (h3 x hx).2⟩⟩
           · exact ha)
  | .bvar _, ha | .code _, ha | .str _, ha | .name _, ha
  | .var _, ha | .loc _, ha | .fresh _, ha | .lam _, ha => ha

theorem storeOk_weaken {ds ds' : List OwnerDecl} {g g' : List Tm} {store : TTerm → Prop}
    (hext : ∀ n r, OwnerEnv ds n = some r → OwnerEnv ds' n = some r)
    (hsub : ∀ x ∈ g, x ∈ g') (hStore : StoreOk ds g store) :
    StoreOk ds' g' store :=
  fun _ ha => m_weaken hext hsub (hStore _ ha)

private theorem storeOk_insert {ds : List OwnerDecl} {g : List Tm} {store : TTerm → Prop}
    {fact : TTerm} (hf : M ds g fact) (hStore : StoreOk ds g store) :
    StoreOk ds g (storeInsert fact store) := by
  intro a ha
  rcases ha with rfl | hs
  · exact hf
  · exact hStore a hs

/-- **Part 3 step 1 (`hol/new-type`)**: installing a fresh type operator `o` of arity `ar`
    preserves `OwnerLicensed` and validates inserting `(tyop-arity op k)`. -/
theorem admit_new_type {sig : ArticleSignature} {ds ds' : List OwnerDecl} {grants : List Tm}
    {store : TTerm → Prop} {o : TypeOp} {ar : Nat} {op k : TTerm}
    (lic : OwnerLicensed sig ds) (hAgree : sig.operator (opName o) = o)
    (hInst : installDecl? ds (.operator o ar) = some ds')
    (hName : opName o = encTag op) (hAr : unaryNat? k = some ar)
    (hOpLc : locallyClosed 0 op = true)
    (hStore : StoreOk ds grants store) :
    OwnerLicensed sig ds' ∧
    StoreOk ds' grants (storeInsert (.app "tyop-arity" [op, k]) store) := by
  refine ⟨install_preserves (d := .operator o ar) lic hAgree hInst, ?_⟩
  have hnew : OwnerEnv ds' ("hol:ty." ++ encTag op) = some (newTypeRule (encTag op) ar) := by
    simpa [OwnerDecl.label, OwnerDecl.formation, hName] using ownerEnv_install_new hInst
  exact storeOk_insert (by simp [M]; exact ⟨ar, hAr, hOpLc, hnew⟩)
    (storeOk_weaken (ownerEnv_install_mono hInst) (fun _ h => h) hStore)

private theorem constScheme_of_undef {ds : List OwnerDecl} {grants : List Tm}
    {c sch : TTerm} (hclc : locallyClosed 0 c = true)
    (hsch : isHolSch sch = true) (hschlc : locallyClosed 0 sch = true)
    (hEnv : OwnerEnv ds ("hol:const." ++ encTag c) = some (newConstantRule (encTag c) (.tyvar "A"))) :
    M ds grants (.app "const-scheme" [c, sch]) := by
  simp only [M]
  refine ⟨hclc, hsch, hschlc, fun ds' grants' hext _ _ out _ _ _ _ hTp _ => ?_⟩
  exact LFProvable.step (hext _ _ hEnv) (undefinedConstant_instance ⟨0, []⟩ (encTag c) (toLFTy out))
    fun y hy => by simp only [List.mem_singleton] at hy; subst hy; exact hTp

/-- **Part 3 step 2 (`hol/new-constant`)**: installing a fresh constant `n` preserves
    `OwnerLicensed` and validates inserting `(const-scheme c sch)` for any closed HOL scheme `sch`
    (in particular the scheme built by `mk-sch` in `hol/new-constant`). -/
theorem admit_new_constant {sig : ArticleSignature} {ds ds' : List OwnerDecl} {grants : List Tm}
    {store : TTerm → Prop} {n : Name} {c sch : TTerm}
    (lic : OwnerLicensed sig ds) (hAgree : sig.constant n.component = .mk n .undefined)
    (hInst : installDecl? ds (.undefinedConstant n) = some ds')
    (hName : n.component = encTag c) (hclc : locallyClosed 0 c = true)
    (hsch : isHolSch sch = true) (hschlc : locallyClosed 0 sch = true)
    (hStore : StoreOk ds grants store) :
    OwnerLicensed sig ds' ∧
    StoreOk ds' grants (storeInsert (.app "const-scheme" [c, sch]) store) := by
  refine ⟨install_preserves (d := .undefinedConstant n) lic hAgree hInst, ?_⟩
  have hnew : OwnerEnv ds' ("hol:const." ++ encTag c) =
      some (newConstantRule (encTag c) (.tyvar "A")) := by
    simpa [OwnerDecl.label, OwnerDecl.formation, hName] using ownerEnv_install_new hInst
  exact storeOk_insert (constScheme_of_undef hclc hsch hschlc hnew)
    (storeOk_weaken (ownerEnv_install_mono hInst) (fun _ h => h) hStore)

/-- **Part 3 step 3 (`hol/new-axiom`)**: adjoining an OpenTheory policy-licensed theorem `out`
    (with arbitrary finite distinct boolean hypotheses `g`; stock HOL Light restricts to `g = nil`)
    extends `grants` while preserving `SourceAtom` soundness and `StoreOk`. -/
theorem admit_new_axiom {sig : ArticleSignature} {policy : AxiomPolicy}
    {ds : List OwnerDecl} {grants : List Tm} {store : TTerm → Prop}
    {g p : TTerm} {gs : List TTerm} {out : Theorem}
    (hGrants : ∀ j ∈ grants, SourceAtom sig policy j)
    (hStore : StoreOk ds grants store)
    (hgsp : spineList? g = some gs)
    (hgs : ∀ h ∈ gs, isHolTm h = true ∧ locallyClosed 0 h = true)
    (hp : isHolTm p = true) (hplc : locallyClosed 0 p = true)
    (hDer : Mettapedia.Logic.Derives (PolicyPrimitiveRule policy) out)
    (hEncH : EncSet (toLFSet g) out.sequent.hyp)
    (hEncC : encCT out.sequent.concl = toLFTm p)
    (hCleanC : DBOver sig out.sequent.concl.term)
    (hCleanH : ∀ t ∈ out.sequent.hyp, DBOver sig t.term) :
    let jNew := jd "hol.thm" [toLFSet g, toLFTm p]
    (∀ j ∈ jNew :: grants, SourceAtom sig policy j) ∧
    StoreOk ds (jNew :: grants) (storeInsert (.app "thm" [g, p]) store) := by
  intro jNew
  refine ⟨?_, ?_⟩
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | hold
    · dsimp only [jNew]; rw [← hEncC]
      exact SourceAtom.thm (toLFSet g) out hDer hEncH hCleanC hCleanH
    · exact hGrants j hold
  · have hThm : M ds (jNew :: grants) (.app "thm" [g, p]) := by
      simp only [M]
      exact ⟨⟨gs, hgsp, hgs⟩, hp, hplc, LFProvable.grant List.mem_cons_self⟩
    exact storeOk_insert hThm
      (storeOk_weaken (fun _ _ h => h) (fun _ h => List.mem_cons_of_mem _ h) hStore)

/-- **Part 3 step 4 (`hol/new-basic-def`)**: given a fresh constant extension `ds'` validating
    `(const-scheme c sch)` (e.g., via `OwnerDecl.definedConstant` or `OwnerDecl.undefinedConstant`)
    and a policy-licensed definitional theorem `out` for `⊢ c = rhs`, inserting all three
    `hol/new-basic-def` rows (`const-scheme`, `def-const-rec`, and `thm nil (c = rhs)`)
    preserves `SourceAtom` soundness and `StoreOk`. -/
theorem admit_new_basic_def {sig : ArticleSignature} {policy : AxiomPolicy}
    {ds ds' : List OwnerDecl} {grants : List Tm} {store : TTerm → Prop}
    {c sch rhs ty : TTerm} {out : Theorem}
    (hext : ∀ n r, OwnerEnv ds n = some r → OwnerEnv ds' n = some r)
    (hScheme : M ds' grants (.app "const-scheme" [c, sch]))
    (hGrants : ∀ j ∈ grants, SourceAtom sig policy j)
    (hStore : StoreOk ds grants store)
    (hclc : locallyClosed 0 c = true)
    (hty : isHolTy ty = true) (hrhs : isHolTm rhs = true) (hrhslc : locallyClosed 0 rhs = true)
    (hDer : Mettapedia.Logic.Derives (PolicyPrimitiveRule policy) out)
    (hEmptyH : out.sequent.hyp = ∅)
    (hEncC : encCT out.sequent.concl = eqT (toLFTy ty) (constT (encTag c) (toLFTy ty)) (toLFTm rhs))
    (hCleanC : DBOver sig out.sequent.concl.term) :
    let eqAtom := hlEqTm ty (.app "const" [c, ty]) rhs
    let jDef := jd "hol.thm" [setT [], eqT (toLFTy ty) (constT (encTag c) (toLFTy ty)) (toLFTm rhs)]
    let store' :=
      storeInsert (.app "thm" [.app "nil" [], eqAtom])
        (storeInsert (.app "def-const-rec" [c, .app "def-rec" [rhs, ty]])
          (storeInsert (.app "const-scheme" [c, sch]) store))
    (∀ j ∈ jDef :: grants, SourceAtom sig policy j) ∧
    StoreOk ds' (jDef :: grants) store' := by
  intro eqAtom jDef store'
  have hsub : ∀ x ∈ grants, x ∈ jDef :: grants := fun _ h => List.mem_cons_of_mem _ h
  have hEncSet : EncSet (setT []) out.sequent.hyp :=
    ⟨[], setMembers_setT' [], by simp [hEmptyH]⟩
  refine ⟨?_, ?_⟩
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | hold
    · dsimp only [jDef]; rw [← hEncC]
      exact SourceAtom.thm (setT []) out hDer hEncSet hCleanC (by simp [hEmptyH])
    · exact hGrants j hold
  · have hEqTm : isHolTm eqAtom = true :=
      isHolTm_hlEqTm hty (by simp [isHolTm, hclc, hty]) hrhs
    have hEqLc : locallyClosed 0 eqAtom = true :=
      lc_hlEqTm hty (by simp [locallyClosed, locallyClosedList, hclc, (isHolTy_props hty).1]) hrhslc
    have hEqLF : toLFTm eqAtom = eqT (toLFTy ty) (constT (encTag c) (toLFTy ty)) (toLFTm rhs) := by
      simp [eqAtom, toLFTm_hlEqTm, toLFTm_const]
    have hThm : M ds' (jDef :: grants) (.app "thm" [.app "nil" [], eqAtom]) := by
      simp only [M, toLFSet_nil, hEqLF]
      exact ⟨⟨[], rfl, by simp⟩, hEqTm, hEqLc, LFProvable.grant List.mem_cons_self⟩
    have hRec : M ds' (jDef :: grants) (.app "def-const-rec" [c, .app "def-rec" [rhs, ty]]) := by
      simp only [M]
      exact ⟨hclc, hty, hrhs, hrhslc, LFProvable.grant List.mem_cons_self⟩
    have hSch' : M ds' (jDef :: grants) (.app "const-scheme" [c, sch]) :=
      m_weaken (fun _ _ h => h) hsub hScheme
    exact storeOk_insert hThm (storeOk_insert hRec (storeOk_insert hSch'
      (storeOk_weaken hext hsub hStore)))

/-- **Part 3 step 5 (`hol/new-basic-def-same`)**: idempotent re-definition adds NO new
    declaration and NO new axiom grant; it replays `⊢ c = rhs` directly from the sealed
    `def-const-rec` row already validated by `StoreOk`. -/
theorem admit_new_basic_def_same {ds : List OwnerDecl} {grants : List Tm} {store : TTerm → Prop}
    {c rhs ty : TTerm}
    (hStore : StoreOk ds grants store)
    (hRec : store (.app "def-const-rec" [c, .app "def-rec" [rhs, ty]])) :
    StoreOk ds grants
      (storeInsert (.app "thm" [.app "nil" [], hlEqTm ty (.app "const" [c, ty]) rhs]) store) := by
  have hm := hStore _ hRec
  simp only [M] at hm
  obtain ⟨hclc, hty, hrhs, hrhslc, hpf⟩ := hm
  have hEqTm : isHolTm (hlEqTm ty (.app "const" [c, ty]) rhs) = true :=
    isHolTm_hlEqTm hty (by simp [isHolTm, hclc, hty]) hrhs
  have hEqLc : locallyClosed 0 (hlEqTm ty (.app "const" [c, ty]) rhs) = true :=
    lc_hlEqTm hty (by simp [locallyClosed, locallyClosedList, hclc, (isHolTy_props hty).1]) hrhslc
  have hThm : M ds grants (.app "thm" [.app "nil" [], hlEqTm ty (.app "const" [c, ty]) rhs]) := by
    simp only [M, toLFSet_nil, toLFTm_hlEqTm, toLFTm_const]
    exact ⟨⟨[], rfl, by simp⟩, hEqTm, hEqLc, hpf⟩
  exact storeOk_insert hThm hStore

private theorem isHolTm_hlTydefAbsRep {absN repN rty aty : TTerm}
    (habs : locallyClosed 0 absN = true) (hrep : locallyClosed 0 repN = true)
    (hrty : isHolTy rty = true) (haty : isHolTy aty = true) :
    isHolTm (hlTydefAbsRepTm absN repN rty aty) = true ∧
    locallyClosed 0 (hlTydefAbsRepTm absN repN rty aty) = true ∧
    toLFTm (hlTydefAbsRepTm absN repN rty aty) =
      eqT (toLFTy aty)
        (combT (constT (encTag absN) (funT (toLFTy rty) (toLFTy aty)))
          (combT (constT (encTag repN) (funT (toLFTy aty) (toLFTy rty)))
            (varT "a" (toLFTy aty))))
        (varT "a" (toLFTy aty)) := by
  have hrlc := (isHolTy_props hrty).1
  have halc := (isHolTy_props haty).1
  have hfa := isHolTy_hlFunTy hrty haty
  have hfr := isHolTy_hlFunTy haty hrty
  have hva : isHolTm (.app "var" [.app "g" [.str "a"], aty]) = true := by
    simp [isHolTm, locallyClosed, locallyClosedList, haty]
  have hvalc : locallyClosed 0 (.app "var" [.app "g" [.str "a"], aty]) = true := by
    simp [locallyClosed, locallyClosedList, halc]
  refine ⟨isHolTm_hlEqTm haty (by simp [isHolTm, habs, hrep, hfa, hfr, hva]) hva,
    lc_hlEqTm haty (by simp [hlFunTy, locallyClosed, locallyClosedList, habs, hrep, hrlc, halc]) hvalc,
    ?_⟩
  simp [hlTydefAbsRepTm, toLFTm_hlEqTm, toLFTm_comb, toLFTm_const, toLFTm_var,
    hlFunTy, toLFTy_fun]
  rfl

private theorem isHolTm_hlTydefRepAbs {absN repN pred rty aty : TTerm}
    (habs : locallyClosed 0 absN = true) (hrep : locallyClosed 0 repN = true)
    (hP : isHolTm pred = true) (hPlc : locallyClosed 0 pred = true)
    (hrty : isHolTy rty = true) (haty : isHolTy aty = true) :
    isHolTm (hlTydefRepAbsTm absN repN pred rty aty) = true ∧
    locallyClosed 0 (hlTydefRepAbsTm absN repN pred rty aty) = true ∧
    toLFTm (hlTydefRepAbsTm absN repN pred rty aty) =
      eqT boolT
        (combT (toLFTm pred) (varT "r" (toLFTy rty)))
        (eqT (toLFTy rty)
          (combT (constT (encTag repN) (funT (toLFTy aty) (toLFTy rty)))
            (combT (constT (encTag absN) (funT (toLFTy rty) (toLFTy aty)))
              (varT "r" (toLFTy rty))))
          (varT "r" (toLFTy rty))) := by
  have hrlc := (isHolTy_props hrty).1
  have halc := (isHolTy_props haty).1
  have hfa := isHolTy_hlFunTy hrty haty
  have hfr := isHolTy_hlFunTy haty hrty
  have hvr : isHolTm (.app "var" [.app "g" [.str "r"], rty]) = true := by
    simp [isHolTm, locallyClosed, locallyClosedList, hrty]
  have hvrlc : locallyClosed 0 (.app "var" [.app "g" [.str "r"], rty]) = true := by
    simp [locallyClosed, locallyClosedList, hrlc]
  have hrhsTm : isHolTm (hlEqTm rty
      (.app "comb" [.app "const" [repN, hlFunTy aty rty],
        .app "comb" [.app "const" [absN, hlFunTy rty aty],
          .app "var" [.app "g" [.str "r"], rty]]])
      (.app "var" [.app "g" [.str "r"], rty])) = true :=
    isHolTm_hlEqTm hrty (by simp [isHolTm, habs, hrep, hfa, hfr, hvr]) hvr
  have hrhsLc : locallyClosed 0 (hlEqTm rty
      (.app "comb" [.app "const" [repN, hlFunTy aty rty],
        .app "comb" [.app "const" [absN, hlFunTy rty aty],
          .app "var" [.app "g" [.str "r"], rty]]])
      (.app "var" [.app "g" [.str "r"], rty])) = true :=
    lc_hlEqTm hrty
      (by simp [hlFunTy, locallyClosed, locallyClosedList, habs, hrep, hrlc, halc]) hvrlc
  refine ⟨isHolTm_hlEqTm isHolTy_hlBoolTy (by simp [isHolTm, hP, hvr]) hrhsTm,
    lc_hlEqTm isHolTy_hlBoolTy (by simp [locallyClosed, locallyClosedList, hPlc, hrlc]) hrhsLc,
    ?_⟩
  simp [hlTydefRepAbsTm, toLFTm_hlEqTm, toLFTm_comb, toLFTm_const, toLFTm_var,
    hlFunTy, hlBoolTy, toLFTy_fun, toLFTy_bool]
  rfl

/-- **Part 3 step 6 (`hol/new-basic-tydef`)**: given an extension `ds'` validating the fresh
    type operator `(tyop-arity op k)` and both morphism schemes `(const-scheme absN absSch)` and
    `(const-scheme repN repSch)`, plus policy-licensed pointwise bijection theorems `out₁`
    (`abs (rep a) = a`) and `out₂` (`P r = (rep (abs r) = r)`), inserting all six
    `hol/new-basic-tydef` rows preserves `SourceAtom` soundness and `StoreOk`. -/
theorem admit_new_basic_tydef {sig : ArticleSignature} {policy : AxiomPolicy}
    {ds ds' : List OwnerDecl} {grants : List Tm} {store : TTerm → Prop}
    {op k absN repN absSch repSch vs pred rty aty : TTerm} {out₁ out₂ : Theorem}
    (hext : ∀ n r, OwnerEnv ds n = some r → OwnerEnv ds' n = some r)
    (hOp : M ds' grants (.app "tyop-arity" [op, k]))
    (hAbsSch : M ds' grants (.app "const-scheme" [absN, absSch]))
    (hRepSch : M ds' grants (.app "const-scheme" [repN, repSch]))
    (hGrants : ∀ j ∈ grants, SourceAtom sig policy j)
    (hStore : StoreOk ds grants store)
    (hoplc : locallyClosed 0 op = true)
    (habslc : locallyClosed 0 absN = true) (hreplc : locallyClosed 0 repN = true)
    (hP : isHolTm pred = true) (hPlc : locallyClosed 0 pred = true)
    (hrty : isHolTy rty = true) (haty : isHolTy aty = true)
    (hDer₁ : Mettapedia.Logic.Derives (PolicyPrimitiveRule policy) out₁)
    (hEmpty₁ : out₁.sequent.hyp = ∅)
    (hEnc₁ : encCT out₁.sequent.concl = toLFTm (hlTydefAbsRepTm absN repN rty aty))
    (hClean₁ : DBOver sig out₁.sequent.concl.term)
    (hDer₂ : Mettapedia.Logic.Derives (PolicyPrimitiveRule policy) out₂)
    (hEmpty₂ : out₂.sequent.hyp = ∅)
    (hEnc₂ : encCT out₂.sequent.concl = toLFTm (hlTydefRepAbsTm absN repN pred rty aty))
    (hClean₂ : DBOver sig out₂.sequent.concl.term) :
    let tm₁ := hlTydefAbsRepTm absN repN rty aty
    let tm₂ := hlTydefRepAbsTm absN repN pred rty aty
    let j₁ := jd "hol.thm" [setT [], toLFTm tm₁]
    let j₂ := jd "hol.thm" [setT [], toLFTm tm₂]
    let store' :=
      storeInsert (.app "thm" [.app "nil" [], tm₂])
        (storeInsert (.app "thm" [.app "nil" [], tm₁])
          (storeInsert (.app "def-typeop-rec" [op, .app "td-rec" [absN, repN, vs, pred, rty, aty]])
            (storeInsert (.app "const-scheme" [repN, repSch])
              (storeInsert (.app "const-scheme" [absN, absSch])
                (storeInsert (.app "tyop-arity" [op, k]) store)))))
    (∀ j ∈ j₁ :: j₂ :: grants, SourceAtom sig policy j) ∧
    StoreOk ds' (j₁ :: j₂ :: grants) store' := by
  intro tm₁ tm₂ j₁ j₂ store'
  have hsub : ∀ x ∈ grants, x ∈ j₁ :: j₂ :: grants :=
    fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  have hE1 : EncSet (setT []) out₁.sequent.hyp :=
    ⟨[], setMembers_setT' [], by simp [hEmpty₁]⟩
  have hE2 : EncSet (setT []) out₂.sequent.hyp :=
    ⟨[], setMembers_setT' [], by simp [hEmpty₂]⟩
  refine ⟨?_, ?_⟩
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · dsimp only [j₁]; rw [← hEnc₁]
      exact SourceAtom.thm (setT []) out₁ hDer₁ hE1 hClean₁ (by simp [hEmpty₁])
    · rcases List.mem_cons.mp hj with rfl | hold
      · dsimp only [j₂]; rw [← hEnc₂]
        exact SourceAtom.thm (setT []) out₂ hDer₂ hE2 hClean₂ (by simp [hEmpty₂])
      · exact hGrants j hold
  · obtain ⟨h1tm, h1lc, h1lf⟩ := isHolTm_hlTydefAbsRep habslc hreplc hrty haty
    obtain ⟨h2tm, h2lc, h2lf⟩ := isHolTm_hlTydefRepAbs habslc hreplc hP hPlc hrty haty
    have hT1 : M ds' (j₁ :: j₂ :: grants) (.app "thm" [.app "nil" [], tm₁]) := by
      simp only [M, toLFSet_nil]
      exact ⟨⟨[], rfl, by simp⟩, h1tm, h1lc, LFProvable.grant List.mem_cons_self⟩
    have hT2 : M ds' (j₁ :: j₂ :: grants) (.app "thm" [.app "nil" [], tm₂]) := by
      simp only [M, toLFSet_nil]
      exact ⟨⟨[], rfl, by simp⟩, h2tm, h2lc,
        LFProvable.grant (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    have hRec : M ds' (j₁ :: j₂ :: grants)
        (.app "def-typeop-rec" [op, .app "td-rec" [absN, repN, vs, pred, rty, aty]]) := by
      simp only [M]
      refine ⟨hoplc, habslc, hreplc, hP, hPlc, hrty, haty, ?_, ?_⟩
      · rw [← h1lf]; exact LFProvable.grant List.mem_cons_self
      · rw [← h2lf]; exact LFProvable.grant (List.mem_cons_of_mem _ List.mem_cons_self)
    exact storeOk_insert hT2 (storeOk_insert hT1 (storeOk_insert hRec
      (storeOk_insert (m_weaken (fun _ _ h => h) hsub hRepSch)
        (storeOk_insert (m_weaken (fun _ _ h => h) hsub hAbsSch)
          (storeOk_insert (m_weaken (fun _ _ h => h) hsub hOp)
            (storeOk_weaken hext hsub hStore))))))

/-- **Part 3 step 7 (`hol/new-basic-tydef-same`)**: idempotent type re-definition adds NO new
    declaration and NO new axiom grant; it replays both pointwise bijection axioms directly
    from the sealed `def-typeop-rec` row already validated by `StoreOk`. -/
theorem admit_new_basic_tydef_same {ds : List OwnerDecl} {grants : List Tm}
    {store : TTerm → Prop} {op absN repN vs pred rty aty : TTerm}
    (hStore : StoreOk ds grants store)
    (hRec : store (.app "def-typeop-rec" [op, .app "td-rec" [absN, repN, vs, pred, rty, aty]])) :
    StoreOk ds grants
      (storeInsert (.app "thm" [.app "nil" [], hlTydefRepAbsTm absN repN pred rty aty])
        (storeInsert (.app "thm" [.app "nil" [], hlTydefAbsRepTm absN repN rty aty]) store)) := by
  have hm := hStore _ hRec
  simp only [M] at hm
  obtain ⟨_, habslc, hreplc, hP, hPlc, hrty, haty, hpf1, hpf2⟩ := hm
  obtain ⟨h1tm, h1lc, h1lf⟩ := isHolTm_hlTydefAbsRep habslc hreplc hrty haty
  obtain ⟨h2tm, h2lc, h2lf⟩ := isHolTm_hlTydefRepAbs habslc hreplc hP hPlc hrty haty
  have hT1 : M ds grants (.app "thm" [.app "nil" [], hlTydefAbsRepTm absN repN rty aty]) := by
    simp only [M, toLFSet_nil, h1lf]
    exact ⟨⟨[], rfl, by simp⟩, h1tm, h1lc, hpf1⟩
  have hT2 : M ds grants (.app "thm" [.app "nil" [], hlTydefRepAbsTm absN repN pred rty aty]) := by
    simp only [M, toLFSet_nil, h2lf]
    exact ⟨⟨[], rfl, by simp⟩, h2tm, h2lc, hpf2⟩
  exact storeOk_insert hT2 (storeOk_insert hT1 hStore)

end Part3Extensions

/-! ## Top-level soundness, model-validity, and consistency theorems -/

/-- **Main inductive soundness theorem (`holLightKernel_sound`)**: every judgment derivable from
    the 120-rule list `holLightRules` over any valid sealed store satisfies `M ds grants`.
    (Equivalence between `holLightRules` and the decoding of `holLightKernelBody` is checked by
    build-time `#guard` evaluation above, not proved as a kernel theorem; see module docstring.) -/
theorem holLightKernel_sound {ds : List OwnerDecl} {grants : List Tm}
    {store : TTerm → Prop} {famHead : String → String}
    (hStore : StoreOk ds grants store)
    {j : TTerm} (h : SDerivable (PaperTheory store famHead holLightRules) [] j) :
    M ds grants j :=
  paper_sound hStore holLightKernel_rules_preserve (fun _ hm => False.elim (List.not_mem_nil hm)) h

/-- **`LogicalFramework` simulation**: every derived `(thm G P)` yields an explicit
    `Derivable (presOf (OwnerEnv ds) ⟨0, []⟩)` proof of `(hol.thm (toLFSet G) (toLFTm P))`. -/
theorem holLightKernel_derives_lf {ds : List OwnerDecl} {grants : List Tm}
    {store : TTerm → Prop} {famHead : String → String}
    (hStore : StoreOk ds grants store)
    {g p : TTerm}
    (h : SDerivable (PaperTheory store famHead holLightRules) [] (.app "thm" [g, p])) :
    LFProvable ds grants (jd "hol.thm" [toLFSet g, toLFTm p]) :=
  (holLightKernel_sound hStore h).2.2.2

/-- **OpenTheory soundness** (via `HOLOpenTheory/Soundness.lean`'s `owner_derivation_sound`):
    every theorem derived by `HOLLightKernel.tcalc` denotes a genuine OpenTheory `Theorem`
    derivable under `PolicyPrimitiveRule policy`, preserving both conclusion and hypothesis set
    up to order and duplicates. -/
theorem holLightKernel_derives_opentheory {sig : ArticleSignature} {ds : List OwnerDecl}
    {policy : AxiomPolicy} {grants : List Tm} {store : TTerm → Prop} {famHead : String → String}
    (recv : ArticleReceiver sig) (lic : OwnerLicensed sig ds)
    (hGrants : ∀ j ∈ grants, SourceAtom sig policy j)
    (hStore : StoreOk ds grants store)
    {g p : TTerm}
    (h : SDerivable (PaperTheory store famHead holLightRules) [] (.app "thm" [g, p])) :
    ∃ th : Theorem,
      Mettapedia.Logic.Derives (PolicyPrimitiveRule policy) th ∧
      encCT th.sequent.concl = toLFTm p ∧
      EncSet (toLFSet g) th.sequent.hyp ∧
      DBOver sig th.sequent.concl.term ∧
      ∀ t ∈ th.sequent.hyp, DBOver sig t.term := by
  obtain ⟨data, hd⟩ := holLightKernel_derives_lf hStore h
  apply owner_derivation_sound recv lic _ hd
  intro j hj
  rcases List.mem_append.mp hj with hg | hdata
  · exact hGrants j hg
  · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hdata
    exact .given t

/-- **HOL Light primitive-rule soundness** (via `PrimitiveTransport.derives_source`):
    for any hypothesis-free axiom policy (in particular `emptyAxiomPolicy`), every derived theorem
    is derivable directly in `Mettapedia.Languages.HOLLight.Rule policy`. -/
theorem holLightKernel_derives_holLight {sig : ArticleSignature} {ds : List OwnerDecl}
    {policy : AxiomPolicy} {grants : List Tm} {store : TTerm → Prop} {famHead : String → String}
    (recv : ArticleReceiver sig) (lic : OwnerLicensed sig ds)
    (hHypFree : ∀ sq, policy sq → sq.hyp = ∅)
    (hGrants : ∀ j ∈ grants, SourceAtom sig policy j)
    (hStore : StoreOk ds grants store)
    {g p : TTerm}
    (h : SDerivable (PaperTheory store famHead holLightRules) [] (.app "thm" [g, p])) :
    ∃ th : Theorem,
      Mettapedia.Logic.Derives (Mettapedia.Languages.HOLLight.Rule policy) th ∧
      encCT th.sequent.concl = toLFTm p ∧
      EncSet (toLFSet g) th.sequent.hyp := by
  obtain ⟨th, d, hc, hg, _, _⟩ :=
    holLightKernel_derives_opentheory recv lic hGrants hStore h
  exact ⟨th, Mettapedia.Languages.HOLLight.PrimitiveTransport.derives_source policy hHypFree d,
    hc, hg⟩

/-- **Located CMR reachability bridge** (via `HOLLightLocatedAdequacy.validated_reaches_iff_derives`):
    every theorem derived under a hypothesis-free finite axiom list reaches the canonical validated
    HOL Light calculus catalog. -/
theorem holLightKernel_reaches_validatedHolCalculus {sig : ArticleSignature} {ds : List OwnerDecl}
    {axioms : List Sequent} {policy : AxiomPolicy} {grants : List Tm}
    {store : TTerm → Prop} {famHead : String → String}
    (recv : ArticleReceiver sig) (lic : OwnerLicensed sig ds)
    (admitted : ∀ sq ∈ axioms, sq.hyp = ∅ ∧ policy sq ∧ sq.IsBool)
    (inList : ∀ sq, policy sq → sq ∈ axioms)
    (hGrants : ∀ j ∈ grants, SourceAtom sig policy j)
    (hStore : StoreOk ds grants store)
    {g p : TTerm}
    (h : SDerivable (PaperTheory store famHead holLightRules) [] (.app "thm" [g, p])) :
    ∃ th : Theorem,
      Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.InferenceKernelReachability.Reaches
        (Mettapedia.Languages.HOLLight.FirstOrder.validatedHolCalculus axioms)
        (Mettapedia.Languages.HOLLight.FirstOrder.sequentJ th.sequent) ∧
      encCT th.sequent.concl = toLFTm p ∧
      EncSet (toLFSet g) th.sequent.hyp := by
  have hHypFree : ∀ sq, policy sq → sq.hyp = ∅ :=
    fun sq hsq => (admitted sq (inList sq hsq)).1
  obtain ⟨th, d, hc, hg⟩ := holLightKernel_derives_holLight recv lic hHypFree hGrants hStore h
  exact ⟨th,
    (Mettapedia.Logic.TierZero.Adequacy.HOLLightLocatedAdequacy.validated_reaches_iff_derives
      axioms policy admitted inList th.sequent).mpr ⟨th, d, rfl⟩,
    hc, hg⟩

/-- **Part 4 export sequent soundness (`hol/export-thm`)**: verifying `(check-export G S P)` yields
    a genuine OpenTheory theorem whose hypothesis set matches the alpha-distinct exported list `S`
    exactly. -/
theorem holLightKernel_export_sound {sig : ArticleSignature} {ds : List OwnerDecl}
    {policy : AxiomPolicy} {grants : List Tm} {store : TTerm → Prop} {famHead : String → String}
    (recv : ArticleReceiver sig) (lic : OwnerLicensed sig ds)
    (hGrants : ∀ j ∈ grants, SourceAtom sig policy j)
    (hStore : StoreOk ds grants store)
    {g s p : TTerm}
    (h : SDerivable (PaperTheory store famHead holLightRules) [] (.app "check-export" [g, s, p])) :
    ∃ (ss : List TTerm) (th : Theorem),
      spineList? s = some ss ∧ ss.Nodup ∧
      Mettapedia.Logic.Derives (PolicyPrimitiveRule policy) th ∧
      encCT th.sequent.concl = toLFTm p ∧
      EncSet (toLFSet s) th.sequent.hyp := by
  obtain ⟨⟨gs, ss, hgsp, hssp, hnd, hiff, _⟩, _, _, _, ⟨data, hd⟩⟩ :=
    holLightKernel_sound hStore h
  obtain ⟨th, d, hc, ⟨ms, hms, hmm⟩, _, _⟩ := owner_derivation_sound recv lic (fun j hj => by
    rcases List.mem_append.mp hj with hg | hdata
    · exact hGrants j hg
    · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hdata; exact .given t) hd
  rw [toLFSet_of_spine hgsp, setMembers_setT'] at hms
  cases Option.some.inj hms
  refine ⟨ss, th, hssp, hnd, d, hc, ss.map toLFTm, by rw [toLFSet_of_spine hssp, setMembers_setT'],
    fun x => ?_⟩
  rw [← hmm x]
  simp only [List.mem_map, hiff]

/-- **Extensional Henkin model validity** (via `ExtensionalHOLInterpretation.derives_models`):
    every derived theorem is valid in every extensional Henkin model satisfying the background
    theory `Θ`. -/
theorem holLightKernel_extensional_models.{w} {sig : ArticleSignature} {ds : List OwnerDecl}
    {policy : AxiomPolicy} {grants : List Tm} {store : TTerm → Prop} {famHead : String → String}
    (recv : ArticleReceiver sig) (lic : OwnerLicensed sig ds)
    (hGrants : ∀ j ∈ grants, SourceAtom sig policy j)
    (hStore : StoreOk ds grants store)
    {Θ : Mettapedia.Logic.HOL.ClosedTheorySet Symbol}
    (background : VariableFreeSubstitutionClosed Θ)
    (axiomsProvable : ∀ sq, policy sq → TranslatedProvable Θ sq)
    (model : Mettapedia.Logic.HOL.HenkinModel.{0, 0, w} AtomicTy Symbol)
    (extensional : model.FunctionsRespectEqv)
    (backgroundHolds : ∀ ψ ∈ Θ, model.models ψ)
    {g p : TTerm}
    (h : SDerivable (PaperTheory store famHead holLightRules) [] (.app "thm" [g, p])) :
    ∃ (th : Theorem) (φ : Mettapedia.Logic.HOL.ClosedFormula Symbol),
      encCT th.sequent.concl = toLFTm p ∧
      EncSet (toLFSet g) th.sequent.hyp ∧
      Translates [] th.sequent.concl.term .prop φ ∧
      ((∀ ψ ∈ translatedHypotheses th.sequent.hyp, model.models ψ) → model.models φ) := by
  obtain ⟨th, d, hc, hg, _, _⟩ := holLightKernel_derives_opentheory recv lic hGrants hStore h
  have hax : ∀ tagged ∈ th.axioms, TranslatedProvable Θ tagged := fun tagged ht =>
    axiomsProvable tagged (derives_only_authorized_axioms policy d tagged ht)
  obtain ⟨φ, hφ, hmod⟩ :=
    derives_models background d hax model extensional backgroundHolds
  exact ⟨th, φ, hc, hg, hφ, hmod⟩

private theorem standard_empty_licensed :
    OwnerLicensed ⟨ArticleNames.normalizedOperator, fun n => .mk (.global n) .undefined⟩ [] where
  labels := by decide +kernel
  assigned _ h := nomatch h

/-- **Standard full-domain model validity** (via `KernelAtlas.StandardMeaning`):
    every theorem derived by the axiom-free 120-rule `HOLLightKernel.tcalc` holds in
    `ModelInterpretation.Controls.initialModel` (`initialModel_fullDomains`). -/
theorem holLightKernel_standard_model.{w} {famHead : String → String} {g p : TTerm}
    (h : SDerivable (PaperTheory (fun _ => False) famHead holLightRules) [] (.app "thm" [g, p])) :
    ∃ th : Theorem,
      encCT th.sequent.concl = toLFTm p ∧
      EncSet (toLFSet g) th.sequent.hyp ∧
      Mettapedia.Languages.HOLLight.KernelAtlas.StandardMeaning.{w} th := by
  obtain ⟨th, d, hc, hg, _, _⟩ := holLightKernel_derives_opentheory standardReceiver
    standard_empty_licensed (policy := emptyAxiomPolicy)
    (fun _ h => False.elim (List.not_mem_nil h))
    (storeOk_empty [] []) h
  have hax : ∀ tagged ∈ th.axioms, TranslatedProvable ∅ tagged := fun tagged ht =>
    False.elim (derives_only_authorized_axioms emptyAxiomPolicy d tagged ht)
  have hbg : VariableFreeSubstitutionClosed (∅ : Mettapedia.Logic.HOL.ClosedTheorySet Symbol) :=
    ⟨fun _ hmem => False.elim (Set.notMem_empty _ hmem),
     fun _ _ hmem => False.elim (Set.notMem_empty _ hmem)⟩
  obtain ⟨φ, hφ, hmod⟩ := derives_models hbg d hax
    Mettapedia.Languages.HOLLight.ModelInterpretation.Controls.initialModel.{w}
    (Mettapedia.Logic.HOL.HenkinModel.functionsRespectEqv_of_fullDomains _
      Mettapedia.Languages.HOLLight.ModelInterpretation.Controls.initialModel_fullDomains)
    (fun _ hmem => False.elim (Set.notMem_empty _ hmem))
  exact ⟨th, hc, hg, φ, hφ, hmod⟩

/-- The encoding of `bool`, `λ p : bool. p`, `T = ((λ p. p) = (λ p. p))`, and
    `F = ((λ p. p) = (λ x : bool. T))` in `HOLLightKernel.tcalc` syntax. -/
def holBoolTerm : TTerm := .app "tyapp" [.app "g" [.str "bool"], .app "nil" []]
def holBoolFunTerm : TTerm :=
  .app "tyapp" [.app "g" [.str "fun"], .app "cons" [holBoolTerm, .app "cons" [holBoolTerm, .app "nil" []]]]
def holIdBoolTerm : TTerm := .app "abs" [holBoolTerm, .lam (.bvar 0)]
def holTruthTerm : TTerm := eqTTerm holBoolFunTerm holIdBoolTerm holIdBoolTerm
def holFalseTerm : TTerm :=
  eqTTerm holBoolFunTerm holIdBoolTerm (.app "abs" [holBoolTerm, .lam holTruthTerm])

theorem toLFTm_holFalseTerm : toLFTm holFalseTerm = encCT falsity := rfl

private theorem falsity_dbOver :
    DBOver ⟨ArticleNames.normalizedOperator, fun n => .mk (.global n) .undefined⟩ falsity.term := by
  have hb : TyOverSig ArticleNames.normalizedOperator Ty.bool := ⟨rfl, trivial⟩
  have hbb : TyOverSig ArticleNames.normalizedOperator (.function Ty.bool Ty.bool) :=
    ⟨rfl, hb, hb, trivial⟩
  have heq : TyOverSig ArticleNames.normalizedOperator (Ty.equality (.function Ty.bool Ty.bool)) :=
    ⟨rfl, hbb, ⟨rfl, hbb, hb, trivial⟩, trivial⟩
  exact ⟨⟨⟨rfl, heq⟩, ⟨hb, trivial⟩⟩, ⟨hb, ⟨⟨⟨rfl, heq⟩, ⟨hb, trivial⟩⟩, ⟨hb, trivial⟩⟩⟩⟩

/-- **Unconditional consistency of the axiom-free 120-rule `HOLLightKernel.tcalc`**:
    falsity `⊢ F` (`holFalseTerm`) is NOT derivable from the empty store and empty context,
    with zero string-name restrictions on intermediate variables. -/
theorem holLightKernel_consistent {famHead : String → String} :
    ¬ SDerivable (PaperTheory (fun _ => False) famHead holLightRules) []
        (.app "thm" [.app "nil" [], holFalseTerm]) := by
  intro h
  obtain ⟨th, d, hc, ⟨ms, hms, hmm⟩, hclean, _⟩ :=
    holLightKernel_derives_opentheory standardReceiver standard_empty_licensed
      (policy := emptyAxiomPolicy) (fun _ h => False.elim (List.not_mem_nil h)) (storeOk_empty [] []) h
  rw [toLFSet_of_spine spineList?_nil, List.map_nil, setMembers_setT'] at hms
  cases Option.some.inj hms
  have hhyp : th.sequent.hyp = ∅ := by
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    exact List.not_mem_nil ((hmm (encCT x)).mpr ⟨x, hx, rfl⟩)
  have hconcl : th.sequent.concl = falsity :=
    encCT_injectiveOn _ hclean falsity_dbOver (hc.trans toLFTm_holFalseTerm)
  have hseq : th.sequent = ⟨∅, falsity⟩ := by
    cases hsq : th.sequent
    simp only [hsq] at hhyp hconcl
    simp [hhyp, hconcl]
  exact falsity_not_derivable d hseq

/-! ## Positive and negative controls -/

section Controls

protected def varXBool : TTerm := .app "var" [.app "g" [.str "x"], holBoolTerm]
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.HOLLightKernelSoundness (varXBool)

/-- Positive control: `hol/ty.bool` + `hol/tm.var` + `hol/REFL` genuinely derive `⊢ (x : bool) = x`
    inside `SDerivable (PaperTheory (fun _ => False) id holLightRules) []`. -/
theorem positive_control_refl_x :
    SDerivable (PaperTheory (fun _ => False) id holLightRules) []
      (.app "thm" [.app "nil" [], eqTTerm holBoolTerm varXBool varXBool]) := by
  have hty : SDerivable (PaperTheory (fun _ => False) id holLightRules) []
      (.app "ty" [holBoolTerm]) := by
    refine .rule (r := ⟨[], .app "ty" [holBoolTerm]⟩)
      (PaperTheory.inferRule (r := ri "hol/ty.bool" [] [] [ap "ty" [holBoolTerm]])
      (by simp [holLightRules, holBoolTerm])
      ⟨ap "ty" [holBoolTerm], fun _ => none, 0, rfl, rfl,
        (fun i hi => nomatch hi), .nil, rfl⟩) (fun _ h => nomatch h)
  have htm : SDerivable (PaperTheory (fun _ => False) id holLightRules) []
      (.app "tm" [varXBool, holBoolTerm]) := by
    let τ : HOSolution := fun
      | .vLocal 0 => some holBoolTerm
      | .vLocal 1 => some (.str "x")
      | _ => none
    have hmem_tmvar : ri "hol/tm.var" ["$A", "$n"] [pa "ty" [l 0]]
        [ap "tm" [ap "var" [ap "g" [l 1], l 0], l 0]] ∈ holLightRules := by
      unfold holLightRules; simp only [List.mem_cons]; right; right; right; right; left; trivial
    refine .rule (r := ⟨[.req (.app "ty" [holBoolTerm])], .app "tm" [varXBool, holBoolTerm]⟩)
      (PaperTheory.inferRule hmem_tmvar
      ⟨_, τ, 0, rfl, rfl, fun i hi => by
          rcases i with _ | _ | k
          · exact ⟨holBoolTerm, rfl, rfl, rfl, (fun _ h => by cases h), rfl, rfl⟩
          · exact ⟨.str "x", rfl, rfl, rfl, (fun _ h => by cases h), rfl, rfl⟩
          · change k + 2 < 2 at hi; omega,
        .cons .atom .nil, rfl⟩) ?_
    intro p hp
    simp only [List.mem_singleton] at hp; subst hp
    exact .req hty
  let τr : HOSolution := fun
    | .vLocal 0 => some varXBool
    | .vLocal 1 => some holBoolTerm
    | _ => none
  have hmem_refl : ri "hol/REFL" ["$t", "$A"] [pa "tm" [l 0, l 1]]
      [ap "thm" [a0 "nil", eqTTerm (l 1) (l 0) (l 0)]] ∈ holLightRules := by
    unfold holLightRules; simp only [List.mem_cons]
    right; right; right; right; right; right; right; right; right; left; rfl
  refine .rule (r := ⟨[.req (.app "tm" [varXBool, holBoolTerm])],
      .app "thm" [.app "nil" [], eqTTerm holBoolTerm varXBool varXBool]⟩)
    (PaperTheory.inferRule hmem_refl
    ⟨_, τr, 0, rfl, rfl, fun i hi => by
        rcases i with _ | _ | k
        · exact ⟨varXBool, rfl, rfl, rfl, (fun _ h => by cases h), rfl, rfl⟩
        · exact ⟨holBoolTerm, rfl, rfl, rfl, (fun _ h => by cases h), rfl, rfl⟩
        · change k + 2 < 2 at hi; omega,
      .cons .atom .nil, rfl⟩) ?_
  intro p hp
  simp only [List.mem_singleton] at hp; subst hp
  exact .req htm

/-- Negative control 1: `⊢ F` is not derivable in the axiom-free kernel. -/
theorem negative_control_false_unprovable :
    ¬ SDerivable (PaperTheory (fun _ => False) id holLightRules) []
        (.app "thm" [.app "nil" [], holFalseTerm]) :=
  holLightKernel_consistent

/-- Negative control 2: a non-boolean type variable `(x : A)` cannot be assumed as a theorem
    `{x} ⊢ x`. -/
theorem negative_control_assume_nonbool :
    ¬ SDerivable (PaperTheory (fun _ => False) id holLightRules) []
        (.app "thm" [.app "cons" [.app "var" [.app "g" [.str "x"], .app "tyvar" [.app "g" [.str "A"]]],
          .app "nil" []],
          .app "var" [.app "g" [.str "x"], .app "tyvar" [.app "g" [.str "A"]]]]) := by
  intro h
  obtain ⟨th, d, hc, _, _, _⟩ :=
    holLightKernel_derives_opentheory standardReceiver standard_empty_licensed
      (policy := emptyAxiomPolicy) (fun _ h => False.elim (List.not_mem_nil h)) (storeOk_empty [] []) h
  have hbool : th.sequent.concl.ty = Ty.bool := (derives_isBool d).1
  cases ht : th.sequent.concl.term with
  | free v =>
      have hty := th.sequent.concl.checked
      simp only [ht, DBTerm.inferType, Option.some.injEq] at hty
      have hvt : v.ty = Ty.bool := hty.trans hbool
      simp [encCT, ht, encDB, hvt, encTy_bool, toLFTm_var, toLFTy_tyvar, varT, boolT,
        tyappT, tyvarT, ex, flds, sym, str] at hc
  | const _ _ | bound _ | app _ _ | abs _ _ =>
      simp [encCT, ht, encDB, constT, combT, bnd, varT, toLFTm_var, ex, flds, sym] at hc

protected def varYBool : TTerm := .app "var" [.app "g" [.str "y"], holBoolTerm]
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.HOLLightKernelSoundness (varYBool)

/-- Negative control 3: the Part 5d `absent-from` helper rules refuse to claim `(x : bool)` is
    absent from the singleton hypothesis list `[(x : bool) = (y : bool)]` (blocking unsound
    `hol/ABS` generalization over a variable free in the hypotheses). -/
theorem negative_control_abs_free_hyp :
    ¬ SDerivable (PaperTheory (fun _ => False) id holLightRules) []
        (.app "absent-from" [varXBool,
          .app "cons" [eqTTerm holBoolTerm varXBool varYBool, .app "nil" []]]) := by
  intro h
  have hm := holLightKernel_sound (storeOk_empty [] []) h
  obtain ⟨gs, hgsp, habs⟩ := hm
  cases Option.some.inj (hgsp.symm.trans (rfl : spineList? _ = some [eqTTerm holBoolTerm varXBool varYBool]))
  have hocc := habs (.app "g" [.str "x"]) holBoolTerm rfl rfl rfl
    (fun t ht => by
      simp only [List.mem_singleton] at ht; subst ht
      exact ⟨rfl, rfl⟩)
    (eqTTerm holBoolTerm varXBool varYBool) List.mem_cons_self
  exact absurd hocc (by decide)

end Controls

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.HOLLightKernelSoundness
