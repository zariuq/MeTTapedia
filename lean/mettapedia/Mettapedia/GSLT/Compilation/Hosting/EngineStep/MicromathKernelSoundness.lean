module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
public meta import Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.MicromathKernelHelpers
public meta import Mettapedia.GSLT.Compilation.Hosting.EngineStep.MicromathKernelHelpers

/-!
# Soundness and Semantic Verification of `MicromathKernel.tcalc`

Proves end-to-end semantic soundness, lockstep `InstructionSemantics` simulation, snapshot
role/challenge-definition locking, transactional `take`-and-republish slot overwrite
correctness, verdict soundness and mutual exclusion, and static `Checking.Certificate`
extraction for the declarative 48-rule Micromath proof kernel
`Mettapedia/metta/gslt/module/MicromathKernel.tcalc` (`40` `infer` rules + `8` transactional
`admit` rules using `take` over `6` `store-map` tables), targeting
`Mettapedia.Languages.Micromath` (`Kernel`, `ModelExtension`, `InstructionSemantics`,
`Checking`) through the single total translation in `MicromathKernelHelpers`.

1. **What is proved vs. what is checked (honest boundary):**
   * **Proved in the Lean kernel:** exact rule and declaration counts
     (`micromathKernel_rule_counts`, zero axioms: `48` total = `40` `infer` + `8` `admit`,
     `8` `admit-step`, `6` `store-map`), preservation of all `39` non-`sread/unset` `infer`
     rules under unmodified `RuleFileReader.PaperTheory` (`micromathKernel_infer_raw_sound`),
     preservation of all `40` `infer` rules including `sread/unset` under universal
     `store-map` key absence (`micromathKernel_sound`), preservation of all `8` transactional
     `take`-and-republish `admit` steps (`micromathAdmitStep_preserves_inv`,
     `micromathReachable_inv`), exact lockstep simulation of `InstructionSemantics.step` and
     `List.foldlM` (`micromathKernel_run_simulation`), semantic soundness of all three final
     verdicts `v-inc`, `v-prv`, and `v-dis` under both uniform snapshot validity and bounded
     pointwise validity (`micromathKernel_verdict_soundness`,
     `micromathKernel_verdict_soundness_bounded`), store-level verdict uniqueness
     (`micromathKernel_verdict_unique`), cross-proof semantic disjointness over a shared
     trusted snapshot (`micromathKernel_verdicts_semantically_disjoint`), `Checking.Certificate`
     extraction for definition-free runs (`micromathKernel_static_certificate`), snapshot
     sealing / phase exclusivity (`micromathKernel_snapshot_sealed`), and positive and
     negative kernel controls.
   * **Checked by build-time `#guard` evaluation (NOT a kernel proof term):**
     `micromathKernelText` embeds the entire `425`-line `MicromathKernel.tcalc` verbatim via
     `include_str` (zero header slicing needed). Elaboration-time `#guard` checks verify that
     `TCalcSpec.Text.readFile micromathKernelText` produces `84` top-level entries matching
     `micromathRules` (`48` rules via `decodeRules (.spine "cons" "nil")`),
     `micromathAdmitStepForms` (`8` entries), and `micromathStoreMapForms` (`6` entries),
     with no unclassified top-level forms. We omit `native_decide` (`Lean.ofReduceBool`).
2. **Sharp snapshot validity boundary (matching `repos/Micromath/kernel.c`):**
   * Like upstream `load_theorems` in `kernel.c`, `mm/load-axiom` allows trusted snapshot
     claims to mention unissued future symbols `> initFrontier` (such as previously executed
     projection theorems `rule_proj1(99, 100, slot)`). Accordingly, semantic verdict
     soundness assumes `ModelExtension.UniformlyValid initFrontier base snapAxioms` — and
     for bounded snapshots (`∀ c ∈ snapAxioms, Bounded initFrontier c`), plain pointwise
     validity `Holds base c` suffices (`micromathKernel_verdict_soundness_bounded`).
   * `negative_control_nonuniform_future_snapshot_axiom` explicitly exhibits a reachable
     derivation of `v-inc` from a pointwise-true-on-`boolBase` unbounded future axiom
     `⟨2, 0, 0, 1⟩` at `frontier = 1`, proving that uniform validity (or boundedness) is
     sharp and not an artifact of the proof.
3. **Wildcard negation & C runner boundaries (honest boundaries):**
   * `RuleFileReader.PremInst.neq` and `PremInst.absent` now read disequations and negated
     store scans directly through `TCalcSpec.HigherOrder.hoDiffers` with wildcard local slots
     (`$_` / `$_*`) left unbound (Law 6 sound disequation, matching both compiled C11 and
     interpreted reference engines). The existing `MicromathTheory` / `AbsentSlotSafe`
     wrapper is retained unchanged for API stability, and all `39` non-`sread/unset` `infer`
     rules hold directly under unmodified `RuleFileReader.PaperTheory`. For the `5` `admit`
     rules using `absent`, `MicromathAdmitStep` enforces universal `store-map` key absence
     `∀ v, ¬ store (.app tbl [key, v])`.
   * Transactional `take`-and-republish rules (`mm/opaque`, `mm/define-first`,
     `mm/define-over`, `mm/infer-first`, `mm/infer-over`) evaluate all premises read-only
     against the pre-step `store` (supporting in-place aliasing `dest == main/u/v/x`), then
     apply `txUpdate store taken added` (`t ∈ added ∨ (store t ∧ t ∉ taken)`), preserving
     same-claim overwrites (`t ∈ taken ∩ added`).
   * This module does not verify the C code generator (`rulec`) or binary `MLMETA`/`MLPROOF`
     decoders (`tests/micromath/mm_paper_bench.c`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.MicromathKernelSoundness

open TCalcSpec TCalcSpec.HigherOrder TCalcSpec.Text TCalcSpec.Theory
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.MicromathKernelHelpers
open Mettapedia.Languages.Micromath
open Mettapedia.Languages.Micromath.ModelExtension
open Mettapedia.Languages.Micromath.InstructionSemantics

/-! ## Verbatim embedded `MicromathKernel.tcalc` and whole-file `#guard` check -/

private def micromathKernelText : String :=
  include_str "../../../../../../../metta/gslt/module/MicromathKernel.tcalc"

/-- Part 2: Static binary-superposition calculus (`5` zero-premise `infer` rules). -/
def micromathRulesPart2 : List PaperRule := [
  { kind := .infer, name := "rule/proj1", localNames := ["$x", "$y"],
    prems := [],
    concls := [(.app "rule-proj1" [(.loc 0), (.loc 1), (.app "eq" [(.loc 0), (.app "app" [(.app "bz" []), (.loc 0), (.loc 1)])])])] },
  { kind := .infer, name := "rule/proj2", localNames := ["$x", "$y"],
    prems := [],
    concls := [(.app "rule-proj2" [(.loc 0), (.loc 1), (.app "eq" [(.loc 1), (.app "app" [(.app "b1" [(.app "bz" [])]), (.loc 0), (.loc 1)])])])] },
  { kind := .infer, name := "rule/refl", localNames := ["$a"],
    prems := [],
    concls := [(.app "rule-refl" [(.loc 0), (.app "eq" [(.loc 0), (.app "app" [(.loc 0), (.app "bz" []), (.app "b1" [(.app "bz" [])])])])])] },
  { kind := .infer, name := "rule/sub1", localNames := ["$x", "$t", "$u", "$w", "$u1", "$a", "$b", "$w1", "$x1"],
    prems := [],
    concls := [(.app "rule-sub1" [(.app "eq" [(.loc 0), (.app "app" [(.loc 1), (.loc 2), (.loc 3)])]), (.app "eq" [(.loc 4), (.app "app" [(.loc 2), (.loc 5), (.loc 6)])]), (.app "eq" [(.loc 7), (.app "app" [(.loc 3), (.loc 5), (.loc 6)])]), (.app "eq" [(.loc 8), (.app "app" [(.loc 0), (.loc 5), (.loc 6)])]), (.app "eq" [(.loc 8), (.app "app" [(.loc 1), (.loc 4), (.loc 7)])])])] },
  { kind := .infer, name := "rule/sub2", localNames := ["$x", "$t", "$u", "$w", "$u1", "$a", "$b", "$w1", "$x1"],
    prems := [],
    concls := [(.app "rule-sub2" [(.app "eq" [(.loc 0), (.app "app" [(.loc 1), (.loc 2), (.loc 3)])]), (.app "eq" [(.loc 4), (.app "app" [(.loc 2), (.loc 5), (.loc 6)])]), (.app "eq" [(.loc 7), (.app "app" [(.loc 3), (.loc 5), (.loc 6)])]), (.app "eq" [(.loc 8), (.app "app" [(.loc 1), (.loc 4), (.loc 7)])]), (.app "eq" [(.loc 8), (.app "app" [(.loc 0), (.loc 5), (.loc 6)])])])] }
]

/-- Part 3: Slots, instructions, snapshot roles, verdicts, and 8 transactional `admit` rules
    (`16` `infer` + `8` `admit` = `24` rules). -/
def micromathRulesPart3 : List PaperRule := [
  { kind := .infer, name := "sread/unset", localNames := ["$s", "$_"],
    prems := [.absent (.app "slot-val" [(.loc 0), (.loc 1)])],
    concls := [(.app "slot-read" [(.loc 0), (.app "eq" [(.app "bz" []), (.app "app" [(.app "bz" []), (.app "bz" []), (.app "bz" [])])])])] },
  { kind := .infer, name := "sread/live", localNames := ["$s", "$c"],
    prems := [.atom "slot-val" [(.loc 0), (.loc 1)]],
    concls := [(.app "slot-read" [(.loc 0), (.loc 1)])] },
  { kind := .infer, name := "claim/wf", localNames := ["$o", "$f", "$x", "$y"],
    prems := [.atom "bin-wf" [(.loc 0)], .atom "bin-wf" [(.loc 1)], .atom "bin-wf" [(.loc 2)], .atom "bin-wf" [(.loc 3)]],
    concls := [(.app "claim-wf" [(.app "eq" [(.loc 0), (.app "app" [(.loc 1), (.loc 2), (.loc 3)])])])] },
  { kind := .infer, name := "eval/proj1", localNames := ["$x", "$y", "$c"],
    prems := [.atom "bin-wf" [(.loc 0)], .atom "bin-wf" [(.loc 1)], .atom "rule-proj1" [(.loc 0), (.loc 1), (.loc 2)]],
    concls := [(.app "eval-op" [(.app "op-proj1" [(.loc 0), (.loc 1)]), (.loc 2)])] },
  { kind := .infer, name := "eval/proj2", localNames := ["$x", "$y", "$c"],
    prems := [.atom "bin-wf" [(.loc 0)], .atom "bin-wf" [(.loc 1)], .atom "rule-proj2" [(.loc 0), (.loc 1), (.loc 2)]],
    concls := [(.app "eval-op" [(.app "op-proj2" [(.loc 0), (.loc 1)]), (.loc 2)])] },
  { kind := .infer, name := "eval/refl", localNames := ["$a", "$c"],
    prems := [.atom "bin-wf" [(.loc 0)], .atom "rule-refl" [(.loc 0), (.loc 1)]],
    concls := [(.app "eval-op" [(.app "op-refl" [(.loc 0)]), (.loc 1)])] },
  { kind := .infer, name := "eval/sub1", localNames := ["$sm", "$cm", "$su", "$cu", "$sv", "$cv", "$sx", "$cx", "$c"],
    prems := [.atom "slot-read" [(.loc 0), (.loc 1)], .atom "slot-read" [(.loc 2), (.loc 3)], .atom "slot-read" [(.loc 4), (.loc 5)], .atom "slot-read" [(.loc 6), (.loc 7)], .atom "rule-sub1" [(.loc 1), (.loc 3), (.loc 5), (.loc 7), (.loc 8)]],
    concls := [(.app "eval-op" [(.app "op-sub1" [(.app "pair" [(.loc 0), (.loc 2)]), (.app "pair" [(.loc 4), (.loc 6)])]), (.loc 8)])] },
  { kind := .infer, name := "eval/sub2", localNames := ["$sm", "$cm", "$su", "$cu", "$sv", "$cv", "$sx", "$cx", "$c"],
    prems := [.atom "slot-read" [(.loc 0), (.loc 1)], .atom "slot-read" [(.loc 2), (.loc 3)], .atom "slot-read" [(.loc 4), (.loc 5)], .atom "slot-read" [(.loc 6), (.loc 7)], .atom "rule-sub2" [(.loc 1), (.loc 3), (.loc 5), (.loc 7), (.loc 8)]],
    concls := [(.app "eval-op" [(.app "op-sub2" [(.app "pair" [(.loc 0), (.loc 2)]), (.app "pair" [(.loc 4), (.loc 6)])]), (.loc 8)])] },
  { kind := .infer, name := "role/absent", localNames := ["$last"],
    prems := [],
    concls := [(.app "role-ok" [(.loc 0), (.app "bz" [])])] },
  { kind := .infer, name := "role/present", localNames := ["$r", "$last"],
    prems := [.atom "bin-wf" [(.loc 0)], .atom "bin-lt" [(.app "b1" [(.app "bz" [])]), (.loc 0)], .atom "bin-le" [(.loc 0), (.loc 1)]],
    concls := [(.app "role-ok" [(.loc 1), (.loc 0)])] },
  { kind := .infer, name := "roles/valid", localNames := ["$last", "$tr", "$fa", "$ch"],
    prems := [.atom "role-ok" [(.loc 0), (.loc 1)], .atom "role-ok" [(.loc 0), (.loc 2)], .atom "role-ok" [(.loc 0), (.loc 3)], .atom "opt-distinct" [(.loc 1), (.loc 2)], .atom "opt-distinct" [(.loc 1), (.loc 3)], .atom "opt-distinct" [(.loc 2), (.loc 3)]],
    concls := [(.app "roles-valid" [(.loc 0), (.app "roles" [(.loc 1), (.loc 2), (.loc 3)])])] },
  { kind := .infer, name := "chdef/none", localNames := ["$rs"],
    prems := [],
    concls := [(.app "check-ch-def" [(.loc 0), (.app "none" []), (.app "ff" [])])] },
  { kind := .infer, name := "chdef/some", localNames := ["$tr", "$fa", "$ch", "$wslot", "$f", "$x", "$y"],
    prems := [.neq (.loc 0) (.app "bz" []), .neq (.loc 1) (.app "bz" []), .neq (.loc 2) (.app "bz" []), .atom "slot-read" [(.loc 3), (.app "eq" [(.loc 2), (.app "app" [(.loc 4), (.loc 5), (.loc 6)])])], .atom "bin-lt" [(.loc 4), (.loc 2)], .atom "bin-lt" [(.loc 5), (.loc 2)], .atom "bin-lt" [(.loc 6), (.loc 2)]],
    concls := [(.app "check-ch-def" [(.app "roles" [(.loc 0), (.loc 1), (.loc 2)]), (.app "some" [(.loc 3)]), (.app "tt" [])])] },
  { kind := .infer, name := "verdict/inconsistent", localNames := ["$k"],
    prems := [.atom "snapshot-locked" [(.app "ok" []), (.app "ok" [])], .atom "last-thm" [(.loc 0), (.app "some" [(.app "eq" [(.app "bz" []), (.app "app" [(.app "b1" [(.app "bz" [])]), (.app "bz" []), (.app "b1" [(.app "bz" [])])])])])]],
    concls := [(.app "check-verdict" [(.loc 0), (.app "v-inc" [])])] },
  { kind := .infer, name := "verdict/proven", localNames := ["$tr", "$fa", "$ch", "$k"],
    prems := [.atom "snapshot-locked" [(.app "ok" []), (.app "ok" [])], .atom "challenge-def" [(.app "ok" []), (.app "tt" [])], .atom "snap-roles" [(.app "ok" []), (.app "roles" [(.loc 0), (.loc 1), (.loc 2)])], .atom "last-thm" [(.loc 3), (.app "some" [(.app "eq" [(.loc 0), (.app "app" [(.loc 2), (.app "bz" []), (.app "b1" [(.app "bz" [])])])])])]],
    concls := [(.app "check-verdict" [(.loc 3), (.app "v-prv" [])])] },
  { kind := .infer, name := "verdict/disproven", localNames := ["$tr", "$fa", "$ch", "$k", "$_", "$_"],
    prems := [.atom "snapshot-locked" [(.app "ok" []), (.app "ok" [])], .atom "challenge-def" [(.app "ok" []), (.app "tt" [])], .atom "snap-roles" [(.app "ok" []), (.app "roles" [(.loc 0), (.loc 1), (.loc 2)])], .atom "last-thm" [(.loc 3), (.app "some" [(.app "eq" [(.loc 1), (.app "app" [(.loc 2), (.loc 4), (.loc 5)])])])]],
    concls := [(.app "check-verdict" [(.loc 3), (.app "v-dis" [])])] },
  { kind := .admit, name := "mm/init-world", localNames := ["$_", "$last"],
    prems := [.absent (.app "frontier" [(.app "ok" []), (.loc 0)]), .atom "bin-wf" [(.loc 1)], .atom "bin-le" [(.app "b1" [(.app "bz" [])]), (.loc 1)]],
    concls := [(.app "frontier" [(.app "ok" []), (.loc 1)])] },
  { kind := .admit, name := "mm/load-axiom", localNames := ["$_", "$_", "$slot", "$_", "$c"],
    prems := [.atom "read" [(.app "frontier" [(.app "ok" []), (.loc 0)])], .absent (.app "snapshot-locked" [(.app "ok" []), (.loc 1)]), .absent (.app "slot-val" [(.loc 2), (.loc 3)]), .atom "claim-wf" [(.loc 4)]],
    concls := [(.app "slot-val" [(.loc 2), (.loc 4)])] },
  { kind := .admit, name := "mm/lock-snapshot", localNames := ["$last", "$_", "$rs", "$wslot", "$isdef"],
    prems := [.atom "read" [(.app "frontier" [(.app "ok" []), (.loc 0)])], .absent (.app "snapshot-locked" [(.app "ok" []), (.loc 1)]), .atom "roles-valid" [(.loc 0), (.loc 2)], .atom "check-ch-def" [(.loc 2), (.loc 3), (.loc 4)]],
    concls := [(.app "snapshot-locked" [(.app "ok" []), (.app "ok" [])]), (.app "snap-roles" [(.app "ok" []), (.loc 2)]), (.app "challenge-def" [(.app "ok" []), (.loc 4)]), (.app "last-thm" [(.app "ok" []), (.app "none" [])])] },
  { kind := .admit, name := "mm/opaque", localNames := ["$p", "$s"],
    prems := [.atom "read" [(.app "snapshot-locked" [(.app "ok" []), (.app "ok" [])])], .atom "take" [(.app "frontier" [(.app "ok" []), (.loc 0)])], .atom "bin-succ" [(.loc 0), (.loc 1)]],
    concls := [(.app "frontier" [(.app "ok" []), (.loc 1)])] },
  { kind := .admit, name := "mm/define-first", localNames := ["$p", "$_", "$dest", "$_", "$f", "$x", "$y", "$s"],
    prems := [.atom "read" [(.app "snapshot-locked" [(.app "ok" []), (.app "ok" [])])], .atom "take" [(.app "frontier" [(.app "ok" []), (.loc 0)]), (.app "last-thm" [(.app "ok" []), (.loc 1)])], .absent (.app "slot-val" [(.loc 2), (.loc 3)]), .atom "bin-wf" [(.loc 4)], .atom "bin-wf" [(.loc 5)], .atom "bin-wf" [(.loc 6)], .atom "bin-le" [(.loc 4), (.loc 0)], .atom "bin-le" [(.loc 5), (.loc 0)], .atom "bin-le" [(.loc 6), (.loc 0)], .atom "bin-succ" [(.loc 0), (.loc 7)]],
    concls := [(.app "frontier" [(.app "ok" []), (.loc 7)]), (.app "slot-val" [(.loc 2), (.app "eq" [(.loc 7), (.app "app" [(.loc 4), (.loc 5), (.loc 6)])])]), (.app "last-thm" [(.app "ok" []), (.app "some" [(.app "eq" [(.loc 7), (.app "app" [(.loc 4), (.loc 5), (.loc 6)])])])])] },
  { kind := .admit, name := "mm/define-over", localNames := ["$p", "$dest", "$_", "$_", "$f", "$x", "$y", "$s"],
    prems := [.atom "read" [(.app "snapshot-locked" [(.app "ok" []), (.app "ok" [])])], .atom "take" [(.app "frontier" [(.app "ok" []), (.loc 0)]), (.app "slot-val" [(.loc 1), (.loc 2)]), (.app "last-thm" [(.app "ok" []), (.loc 3)])], .atom "bin-wf" [(.loc 4)], .atom "bin-wf" [(.loc 5)], .atom "bin-wf" [(.loc 6)], .atom "bin-le" [(.loc 4), (.loc 0)], .atom "bin-le" [(.loc 5), (.loc 0)], .atom "bin-le" [(.loc 6), (.loc 0)], .atom "bin-succ" [(.loc 0), (.loc 7)]],
    concls := [(.app "frontier" [(.app "ok" []), (.loc 7)]), (.app "slot-val" [(.loc 1), (.app "eq" [(.loc 7), (.app "app" [(.loc 4), (.loc 5), (.loc 6)])])]), (.app "last-thm" [(.app "ok" []), (.app "some" [(.app "eq" [(.loc 7), (.app "app" [(.loc 4), (.loc 5), (.loc 6)])])])])] },
  { kind := .admit, name := "mm/infer-first", localNames := ["$_", "$dest", "$_", "$op", "$c"],
    prems := [.atom "read" [(.app "snapshot-locked" [(.app "ok" []), (.app "ok" [])])], .atom "take" [(.app "last-thm" [(.app "ok" []), (.loc 0)])], .absent (.app "slot-val" [(.loc 1), (.loc 2)]), .atom "eval-op" [(.loc 3), (.loc 4)]],
    concls := [(.app "slot-val" [(.loc 1), (.loc 4)]), (.app "last-thm" [(.app "ok" []), (.app "some" [(.loc 4)])])] },
  { kind := .admit, name := "mm/infer-over", localNames := ["$dest", "$_", "$_", "$op", "$c"],
    prems := [.atom "read" [(.app "snapshot-locked" [(.app "ok" []), (.app "ok" [])])], .atom "take" [(.app "slot-val" [(.loc 0), (.loc 1)]), (.app "last-thm" [(.app "ok" []), (.loc 2)])], .atom "eval-op" [(.loc 3), (.loc 4)]],
    concls := [(.app "slot-val" [(.loc 0), (.loc 4)]), (.app "last-thm" [(.app "ok" []), (.app "some" [(.loc 4)])])] }
]

/-- Part 4: Canonical unbounded LSB-first binary naturals & optional distinctness
    (`19` `infer` rules). -/
def micromathRulesPart4 : List PaperRule := [
  { kind := .infer, name := "bpos/one", localNames := [],
    prems := [],
    concls := [(.app "bin-pos" [(.app "b1" [(.app "bz" [])])])] },
  { kind := .infer, name := "bpos/even", localNames := ["$n"],
    prems := [.atom "bin-pos" [(.loc 0)]],
    concls := [(.app "bin-pos" [(.app "b0" [(.loc 0)])])] },
  { kind := .infer, name := "bpos/odd", localNames := ["$n"],
    prems := [.atom "bin-pos" [(.loc 0)]],
    concls := [(.app "bin-pos" [(.app "b1" [(.loc 0)])])] },
  { kind := .infer, name := "bwf/zero", localNames := [],
    prems := [],
    concls := [(.app "bin-wf" [(.app "bz" [])])] },
  { kind := .infer, name := "bwf/pos", localNames := ["$n"],
    prems := [.atom "bin-pos" [(.loc 0)]],
    concls := [(.app "bin-wf" [(.loc 0)])] },
  { kind := .infer, name := "bsucc/z", localNames := [],
    prems := [],
    concls := [(.app "bin-succ" [(.app "bz" []), (.app "b1" [(.app "bz" [])])])] },
  { kind := .infer, name := "bsucc/0", localNames := ["$n"],
    prems := [],
    concls := [(.app "bin-succ" [(.app "b0" [(.loc 0)]), (.app "b1" [(.loc 0)])])] },
  { kind := .infer, name := "bsucc/1", localNames := ["$n", "$m"],
    prems := [.atom "bin-succ" [(.loc 0), (.loc 1)]],
    concls := [(.app "bin-succ" [(.app "b1" [(.loc 0)]), (.app "b0" [(.loc 1)])])] },
  { kind := .infer, name := "blt/z0", localNames := ["$y"],
    prems := [],
    concls := [(.app "bin-lt" [(.app "bz" []), (.app "b0" [(.loc 0)])])] },
  { kind := .infer, name := "blt/z1", localNames := ["$y"],
    prems := [],
    concls := [(.app "bin-lt" [(.app "bz" []), (.app "b1" [(.loc 0)])])] },
  { kind := .infer, name := "blt/00", localNames := ["$x", "$y"],
    prems := [.atom "bin-lt" [(.loc 0), (.loc 1)]],
    concls := [(.app "bin-lt" [(.app "b0" [(.loc 0)]), (.app "b0" [(.loc 1)])])] },
  { kind := .infer, name := "blt/11", localNames := ["$x", "$y"],
    prems := [.atom "bin-lt" [(.loc 0), (.loc 1)]],
    concls := [(.app "bin-lt" [(.app "b1" [(.loc 0)]), (.app "b1" [(.loc 1)])])] },
  { kind := .infer, name := "blt/01", localNames := ["$x", "$y"],
    prems := [.atom "bin-le" [(.loc 0), (.loc 1)]],
    concls := [(.app "bin-lt" [(.app "b0" [(.loc 0)]), (.app "b1" [(.loc 1)])])] },
  { kind := .infer, name := "blt/10", localNames := ["$x", "$y"],
    prems := [.atom "bin-lt" [(.loc 0), (.loc 1)]],
    concls := [(.app "bin-lt" [(.app "b1" [(.loc 0)]), (.app "b0" [(.loc 1)])])] },
  { kind := .infer, name := "ble/eq", localNames := ["$x"],
    prems := [],
    concls := [(.app "bin-le" [(.loc 0), (.loc 0)])] },
  { kind := .infer, name := "ble/lt", localNames := ["$x", "$y"],
    prems := [.neq (.loc 0) (.loc 1), .atom "bin-lt" [(.loc 0), (.loc 1)]],
    concls := [(.app "bin-le" [(.loc 0), (.loc 1)])] },
  { kind := .infer, name := "odis/lz", localNames := ["$b"],
    prems := [],
    concls := [(.app "opt-distinct" [(.app "bz" []), (.loc 0)])] },
  { kind := .infer, name := "odis/rz", localNames := ["$a"],
    prems := [.neq (.loc 0) (.app "bz" [])],
    concls := [(.app "opt-distinct" [(.loc 0), (.app "bz" [])])] },
  { kind := .infer, name := "odis/ne", localNames := ["$a", "$b"],
    prems := [.neq (.loc 0) (.app "bz" []), .neq (.loc 1) (.app "bz" []), .neq (.loc 0) (.loc 1)],
    concls := [(.app "opt-distinct" [(.loc 0), (.loc 1)])] }
]

/-- All 48 authored rules (`40` `infer` + `8` `admit`) in exact file order. -/
def micromathRules : List PaperRule :=
  micromathRulesPart2 ++ micromathRulesPart3 ++ micromathRulesPart4

/-- All 8 `admit-step` forms in exact file order. -/
def micromathAdmitStepForms : List TCalcSpec.Term := [
  (.app "admit-step" [(.app "mm/init-world" []), (.app "$last" [])]),
  (.app "admit-step" [(.app "mm/load-axiom" []), (.app "$slot" []), (.app "$c" [])]),
  (.app "admit-step" [(.app "mm/lock-snapshot" []), (.app "$rs" []), (.app "$wslot" [])]),
  (.app "admit-step" [(.app "mm/opaque" []), (.app "$s" [])]),
  (.app "admit-step" [(.app "mm/define-first" []), (.app "$s" []), (.app "app" [(.app "$f" []), (.app "$x" []), (.app "$y" [])]), (.app "$dest" [])]),
  (.app "admit-step" [(.app "mm/define-over" []), (.app "$s" []), (.app "app" [(.app "$f" []), (.app "$x" []), (.app "$y" [])]), (.app "$dest" [])]),
  (.app "admit-step" [(.app "mm/infer-first" []), (.app "$op" []), (.app "$dest" [])]),
  (.app "admit-step" [(.app "mm/infer-over" []), (.app "$op" []), (.app "$dest" [])])
]

/-- All 6 `store-map` forms in exact file order. -/
def micromathStoreMapForms : List TCalcSpec.Term := [
  (.app "store-map" [(.app "frontier" []), (.app "epoch-on-take" [])]),
  (.app "store-map" [(.app "snapshot-locked" [])]),
  (.app "store-map" [(.app "snap-roles" [])]),
  (.app "store-map" [(.app "challenge-def" [])]),
  (.app "store-map" [(.app "slot-val" []), (.app "epoch-on-take" [])]),
  (.app "store-map" [(.app "last-thm" []), (.app "epoch-on-take" [])])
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

-- Build-time whole-file `#guard` check (evaluation, NOT a kernel proof term).
#guard match readFile micromathKernelText with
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
          es.length == 84 &&
          rs.length == 48 &&
          ruleListBeq rs micromathRules &&
          TCalcSpec.Term.beqList steps micromathAdmitStepForms &&
          TCalcSpec.Term.beqList smaps micromathStoreMapForms &&
          others.isEmpty
      | none => false
  | .error _ => false

/-- Kernel-verified exact rule and declaration counts (zero axioms). -/
theorem micromathKernel_rule_counts :
    micromathRules.length = 48 ∧
    (micromathRules.filter (·.kind == .infer)).length = 40 ∧
    (micromathRules.filter (·.kind == .admit)).length = 8 ∧
    micromathRulesPart2.length = 5 ∧
    micromathRulesPart3.length = 24 ∧
    micromathRulesPart4.length = 19 ∧
    micromathAdmitStepForms.length = 8 ∧
    micromathStoreMapForms.length = 6 := by
  decide +kernel

/-! ## Raw command alphabet (`admit-step`), three-phase environment, `StoreOk`, and `EnvInv` -/

/-- The 8 raw admission commands matching `(admit-step ...)` in `MicromathKernel.tcalc`. -/
inductive MicromathCmd where
  | initWorld (last : TTerm)
  | loadAxiom (slot claim : TTerm)
  | lockSnapshot (roles wslot : TTerm)
  | opaque (sym : TTerm)
  | defineFirst (sym f x y dest : TTerm)
  | defineOver (sym f x y dest : TTerm)
  | inferFirst (op dest : TTerm)
  | inferOver (op dest : TTerm)
  deriving Repr

/-- Whether a command belongs to the post-lock proof-stream replay phase. -/
def MicromathCmd.isReplay : MicromathCmd → Bool
  | .initWorld _ | .loadAxiom _ _ | .lockSnapshot _ _ => false
  | .opaque _ | .defineFirst _ _ _ _ _ | .defineOver _ _ _ _ _
  | .inferFirst _ _ | .inferOver _ _ => true

/-- Whether a command is a definition allocation (`mm/define-first` or `mm/define-over`). -/
def MicromathCmd.isDefine : MicromathCmd → Bool
  | .defineFirst _ _ _ _ _ | .defineOver _ _ _ _ _ => true
  | _ => false

/-- Three-phase semantic snapshot/replay environment modeled by the 6 `store-map` tables. -/
inductive MicromathEnv where
  | uninit
  | loading (initFrontier : Nat) (snapSlots : SlotAssoc)
  | locked
      (initFrontier : Nat)
      (snapSlots : SlotAssoc)
      (roles : SnapRoles)
      (chDef : Option (TTerm × Symbol × Symbol × Symbol))
      (frontier : Nat)
      (slots : SlotAssoc)
      (lastThm : Option Claim)
      (ops : List Instruction)
      (defs : List Claim)

namespace MicromathEnv

def curFrontier? : MicromathEnv → Option Nat
  | .uninit => none
  | .loading f _ => some f
  | .locked _ _ _ _ f _ _ _ _ => some f

def isLocked : MicromathEnv → Bool
  | .locked .. => true
  | _ => false

def snapRoles? : MicromathEnv → Option SnapRoles
  | .locked _ _ r _ _ _ _ _ _ => some r
  | _ => none

def chDefFlag? : MicromathEnv → Option Bool
  | .locked _ _ _ ch _ _ _ _ _ => some ch.isSome
  | _ => none

def curSlots : MicromathEnv → SlotAssoc
  | .uninit => []
  | .loading _ ss => ss
  | .locked _ _ _ _ _ sl _ _ _ => sl

def lastThm? : MicromathEnv → Option (Option Claim)
  | .locked _ _ _ _ _ _ lt _ _ => some lt
  | _ => none

/-- Exact `Option` snapshot metadata (shared by all proof replays after lock). -/
def snapshotData? : MicromathEnv →
    Option (Nat × SlotAssoc × SnapRoles × Option (TTerm × Symbol × Symbol × Symbol))
  | .locked initF ss r ch _ _ _ _ _ => some (initF, ss, r, ch)
  | _ => none

end MicromathEnv

/-- Witness that a locked snapshot contains a trusted definition `⟨r.challenge, df, dx, dy⟩`
    with `df, dx, dy < r.challenge` and all three semantic roles non-zero. -/
def ChDefWitnessOk (snapSlots : SlotAssoc) (r : SnapRoles)
    (w : TTerm × Symbol × Symbol × Symbol) : Prop :=
  r.truth ≠ 0 ∧ r.falsity ≠ 0 ∧ r.challenge ≠ 0 ∧
  lookupSlot snapSlots w.1 = some ⟨r.challenge, w.2.1, w.2.2.1, w.2.2.2⟩ ∧
  w.2.1 < r.challenge ∧ w.2.2.1 < r.challenge ∧ w.2.2.2 < r.challenge

/-- Tight biconditional relation between the 6 declared `store-map` tables in `store` and
    `MicromathEnv`. Every fact outside the 6 tables is strictly absent. -/
def StoreOk (env : MicromathEnv) (store : TTerm → Prop) : Prop :=
  ∀ t, store t ↔
    match t with
    | .app "frontier" [k, v] =>
        k = mkOk ∧ ∃ n, env.curFrontier? = some n ∧ v = ofBinNat n
    | .app "snapshot-locked" [k, v] =>
        k = mkOk ∧ v = mkOk ∧ env.isLocked = true
    | .app "snap-roles" [k, rs] =>
        k = mkOk ∧ ∃ r, env.snapRoles? = some r ∧ rs = ofRoles r
    | .app "challenge-def" [k, b] =>
        k = mkOk ∧ ∃ fl, env.chDefFlag? = some fl ∧ b = (if fl then mkTt else mkFf)
    | .app "slot-val" [s, c] =>
        ∃ cl, lookupSlot env.curSlots s = some cl ∧ c = ofClaim cl
    | .app "last-thm" [k, v] =>
        k = mkOk ∧ ∃ opt, env.lastThm? = some opt ∧
          v = match opt with | none => mkNone | some cl => mkSome (ofClaim cl)
    | _ => False

/-- Inductive invariant on `MicromathEnv` connecting every reachable state to
    `InstructionSemantics.step` and `Micromath.Derives`. -/
def EnvInv : MicromathEnv → Prop
  | .uninit => True
  | .loading initF snapSlots =>
      1 ≤ initF ∧ NodupKeys snapSlots
  | .locked initF snapSlots roles chDef frontier slots lastThm ops defs =>
      1 ≤ initF ∧
      initF ≤ frontier ∧
      NodupKeys snapSlots ∧
      NodupKeys slots ∧
      roles.Valid initF ∧
      (∀ w, chDef = some w → ChDefWitnessOk snapSlots roles w) ∧
      ops.foldlM InstructionSemantics.step ⟨initF, toSlotFn snapSlots⟩ =
        some ⟨frontier, toSlotFn slots⟩ ∧
      (∀ c ∈ Set.range (toSlotFn slots),
        Derives (Checking.basis (snapSlots.map Prod.snd ++ defs)) c) ∧
      (∀ c, lastThm = some c → c ∈ Set.range (toSlotFn slots))

theorem empty_envInv : EnvInv .uninit := trivial

theorem empty_storeOk : StoreOk .uninit (fun _ => False) := by
  intro t
  cases t with
  | app s args =>
      constructor
      · intro h; cases h
      · intro h
        unfold MicromathEnv.curFrontier? MicromathEnv.isLocked MicromathEnv.snapRoles?
          MicromathEnv.chDefFlag? MicromathEnv.curSlots MicromathEnv.lastThm? at h
        split at h <;> simp_all [lookupSlot]
  | code _ | str _ | name _ | var _ | loc _ | fresh _ | bvar _ | lam _ =>
      simp

/-! ## `MicromathTheory`: 39 raw `PaperTheory` rules + universal key absence on `sread/unset` -/

/-- All rules except `sread/unset` (`39` `infer` rules + `8` `admit` rules); none of these
    `39` `infer` rules contain any `absent` premise. -/
def micromathRulesNoUnset : List PaperRule :=
  micromathRules.filter (·.name != "sread/unset")

/-- Universal `store-map` key absence side condition for `sread/unset` (matching the
    declared `(store-map slot-val epoch-on-take)` table in compiled C11 and `tcalc/reference`).
    For all other 39 `infer` rules, this is `True`. -/
def AbsentSlotSafe (store : TTerm → Prop) (r : PaperRule) (inst : ScopedInst String TTerm) : Prop :=
  r.name = "sread/unset" →
    ∃ s, inst.concl = .app "slot-read" [s, mkEq mkBz (mkApp mkBz mkBz mkBz)] ∧
      ∀ v, ¬ store (.app "slot-val" [s, v])

/-- Scoped rule theory for `MicromathKernel.tcalc`: identical to `RuleFileReader.PaperTheory`
    on all 39 non-`sread/unset` `infer` rules and all store facts, with universal key absence
    on `sread/unset`. -/
inductive MicromathTheory (store : TTerm → Prop) : ScopedInst String TTerm → Prop where
  | storeFact {a : TTerm} (hs : store a) : MicromathTheory store ⟨[], a⟩
  | inferRule {r : PaperRule} {inst : ScopedInst String TTerm}
      (hr : r ∈ micromathRules) (hi : InferInst store id r inst)
      (hKey : AbsentSlotSafe store r inst) :
      MicromathTheory store inst

theorem micromathTheory_of_raw_noUnset {store : TTerm → Prop} {inst : ScopedInst String TTerm}
    (h : PaperTheory store id micromathRulesNoUnset inst) : MicromathTheory store inst := by
  cases h with
  | storeFact hs => exact .storeFact hs
  | inferRule hr hi =>
      rw [micromathRulesNoUnset, List.mem_filter] at hr
      exact MicromathTheory.inferRule hr.1 hi (fun heq => by simp [heq] at hr)

/-! ## Inductive soundness motive `micromathMotive` -/

/-- Semantic interpretation assigned to every judgment head of `MicromathKernel.tcalc`. -/
def micromathMotive (env : MicromathEnv) : TTerm → Prop
  -- 6 store-map tables
  | .app "frontier" [k, v] =>
      k = mkOk ∧ ∃ n, env.curFrontier? = some n ∧ CanonBin v n
  | .app "snapshot-locked" [k, v] =>
      k = mkOk ∧ v = mkOk ∧ env.isLocked = true
  | .app "snap-roles" [k, rs] =>
      k = mkOk ∧ ∃ r, env.snapRoles? = some r ∧ rs = ofRoles r
  | .app "challenge-def" [k, b] =>
      k = mkOk ∧ ∃ fl, env.chDefFlag? = some fl ∧ b = (if fl then mkTt else mkFf)
  | .app "slot-val" [s, c] =>
      ∃ cl, lookupSlot env.curSlots s = some cl ∧ CanonClaim c cl
  | .app "last-thm" [k, v] =>
      k = mkOk ∧ ∃ opt, env.lastThm? = some opt ∧
        v = match opt with | none => mkNone | some cl => mkSome (ofClaim cl)
  -- Part 2: static binary-superposition calculus
  | .app "rule-proj1" [x, y, c] => c = mkEq x (mkApp mkBz x y)
  | .app "rule-proj2" [x, y, c] => c = mkEq y (mkApp mkOne x y)
  | .app "rule-refl" [a, c] => c = mkEq a (mkApp a mkBz mkOne)
  | .app "rule-sub1" [cm, cu, cv, cx, c] =>
      ∀ m l r z : Claim,
        CanonClaim cm m → CanonClaim cu l → CanonClaim cv r → CanonClaim cx z →
        ∃ concl, substitute1? m l r z = some concl ∧ CanonClaim c concl
  | .app "rule-sub2" [cm, cu, cv, cx, c] =>
      ∀ m l r z : Claim,
        CanonClaim cm m → CanonClaim cu l → CanonClaim cv r → CanonClaim cx z →
        ∃ concl, substitute2? m l r z = some concl ∧ CanonClaim c concl
  -- Part 3: slots, instructions, snapshot roles, challenge definition, verdicts
  | .app "slot-read" [s, c] => CanonClaim c (readSlot env.curSlots s)
  | .app "claim-wf" [c] => ∃ cl, CanonClaim c cl
  | .app "eval-op" [op, c] =>
      ∃ inf cl, toInference? op = some inf ∧
        inf.result (toSlotFn env.curSlots) = some cl ∧ CanonClaim c cl
  | .app "role-ok" [last, r] =>
      ∀ nlast, CanonBin last nlast → ∃ nr, CanonBin r nr ∧ RoleOk nlast nr
  | .app "roles-valid" [last, rs] =>
      ∀ nlast, CanonBin last nlast → ∃ r : SnapRoles, rs = ofRoles r ∧ r.Valid nlast
  | .app "check-ch-def" [rs, wslot, isdef] =>
      ∀ r : SnapRoles, rs = ofRoles r →
        (isdef = mkFf ∧ wslot = mkNone) ∨
        (isdef = mkTt ∧ ∃ w, wslot = mkSome w.1 ∧ ChDefWitnessOk env.curSlots r w)
  | .app "check-verdict" [k, v] =>
      k = mkOk ∧ env.isLocked = true ∧
      match v with
      | .app "v-inc" [] => env.lastThm? = some (some ⟨0, 1, 0, 1⟩)
      | .app "v-prv" [] =>
          env.chDefFlag? = some true ∧
          ∃ r, env.snapRoles? = some r ∧ env.lastThm? = some (some ⟨r.truth, r.challenge, 0, 1⟩)
      | .app "v-dis" [] =>
          env.chDefFlag? = some true ∧
          ∃ r ca cb, env.snapRoles? = some r ∧ env.lastThm? = some (some ⟨r.falsity, r.challenge, ca, cb⟩)
      | _ => False
  -- Part 4: canonical unbounded binary naturals & optional distinctness
  | .app "bin-pos" [n] => ∃ k, CanonBinPos n k
  | .app "bin-wf" [n] => ∃ k, CanonBin n k
  | .app "bin-succ" [x, y] => ∀ nx, CanonBin x nx → CanonBinPos y (nx + 1)
  | .app "bin-lt" [x, y] => ∀ nx ny, CanonBin x nx → CanonBin y ny → nx < ny
  | .app "bin-le" [x, y] => ∀ nx ny, CanonBin x nx → CanonBin y ny → nx ≤ ny
  | .app "opt-distinct" [a, b] => a ≠ mkBz → b ≠ mkBz → a ≠ b
  | _ => False

theorem micromathMotive_of_store {env : MicromathEnv} {store : TTerm → Prop}
    (hS : StoreOk env store) {a : TTerm} (ha : store a) : micromathMotive env a := by
  have hm := (hS a).mp ha
  split at hm
  · obtain ⟨rfl, n, hn, rfl⟩ := hm
    exact ⟨rfl, n, hn, canonBin_ofBinNat n⟩
  · exact hm
  · exact hm
  · exact hm
  · exact hm
  · exact hm
  · cases hm

/-! ## Premise-list inversion helpers and preservation of all 48 rules -/

private theorem inv_prem_nil {store : TTerm → Prop} {famHead : String → String}
    {wild : Nat → Bool} {bound : Nat} {τ : HOSolution} {ps : List (ScopedPrem String TTerm)}
    (h : PremListInst store famHead wild bound τ [] ps) : ps = [] := by
  cases h; rfl

private theorem inv_prem_atom {store : TTerm → Prop} {famHead : String → String}
    {wild : Nat → Bool} {bound : Nat} {τ : HOSolution} {p : String} {args : List TTerm}
    {rest : List PaperPrem} {ps : List (ScopedPrem String TTerm)}
    (h : PremListInst store famHead wild bound τ (.atom p args :: rest) ps) :
    ∃ ips, ps = .req (.app p (args.map (hoSW τ 0))) :: ips ∧
      PremListInst store famHead wild bound τ rest ips := by
  cases h with
  | cons hp hrest =>
      cases hp with
      | atom => exact ⟨_, rfl, hrest⟩

private theorem inv_prem_neq {store : TTerm → Prop} {famHead : String → String}
    {wild : Nat → Bool} {bound : Nat} {τ : HOSolution} {a b : TTerm}
    {rest : List PaperPrem} {ps : List (ScopedPrem String TTerm)}
    (h : PremListInst store famHead wild bound τ (.neq a b :: rest) ps) :
    hoDiffers 0 plainHOState []
      (hoSW (hoMaskWilds wild τ) 0 a) (hoSW (hoMaskWilds wild τ) 0 b) = true ∧
      PremListInst store famHead wild bound τ rest ps := by
  cases h with
  | cons hp hrest =>
      cases hp with
      | neq hne => exact ⟨hne, hrest⟩

private theorem inv_prem_absent {store : TTerm → Prop} {famHead : String → String}
    {wild : Nat → Bool} {bound : Nat} {τ : HOSolution} {g : TTerm}
    {rest : List PaperPrem} {ps : List (ScopedPrem String TTerm)}
    (h : PremListInst store famHead wild bound τ (.absent g :: rest) ps) :
    (∀ a, store a → hoDiffers 0 plainHOState [] (hoSW (hoMaskWilds wild τ) 0 g) a = true) ∧
      PremListInst store famHead wild bound τ rest ps := by
  cases h with
  | cons hp hrest =>
      cases hp with
      | absent habs => exact ⟨habs, hrest⟩

local macro "red_ho" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| (
    dsimp only [hoSW, hoSWList, List.map] $loc
    try simp only [hoSWAppFrom, String.reduceEq, ↓reduceIte] $loc
    dsimp only [micromathMotive] $loc))

private theorem part2_rules_preserve {env : MicromathEnv} {store : TTerm → Prop}
    {r : PaperRule} (hr : r ∈ micromathRulesPart2) {inst : ScopedInst String TTerm}
    (hi : InferInst store id r inst) :
    micromathMotive env inst.concl := by
  rcases hi with ⟨c, τ, bound, _, hconcl, _, hprems, hinst⟩
  simp only [micromathRulesPart2, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · -- rule/proj1
    cases hconcl; rw [hinst]; red_ho at ⊢; rfl
  · -- rule/proj2
    cases hconcl; rw [hinst]; red_ho at ⊢; rfl
  · -- rule/refl
    cases hconcl; rw [hinst]; red_ho at ⊢; rfl
  · -- rule/sub1
    cases hconcl; rw [hinst]; red_ho at ⊢
    intro m l r z hm hl hr' hz
    obtain ⟨hmx, hmt, hmu, hmw⟩ := canonClaim_fields hm
    obtain ⟨hlu1, hlu, hla, hlb⟩ := canonClaim_fields hl
    obtain ⟨hrw1, hrw, hra, hrb⟩ := canonClaim_fields hr'
    obtain ⟨hzx1, hzx, hza, hzb⟩ := canonClaim_fields hz
    cases m; cases l; cases r; cases z
    simp only at hmx hmt hmu hmw hlu1 hlu hla hlb hrw1 hrw hra hrb hzx1 hzx hza hzb
    have e1 := hlu.unique_val hmu
    have e2 := hrw.unique_val hmw
    have e3 := hra.unique_val hla
    have e4 := hrb.unique_val hlb
    have e5 := hzx.unique_val hmx
    have e6 := hza.unique_val hla
    have e7 := hzb.unique_val hlb
    subst e1 e2 e3 e4 e5 e6 e7
    exact ⟨_, substitute1?_of_pattern _ _ _ _ _ _ _ _ _, canonClaim_mk hzx1 hmt hlu1 hrw1⟩
  · -- rule/sub2
    cases hconcl; rw [hinst]; red_ho at ⊢
    intro m l r z hm hl hr' hz
    obtain ⟨hmx, hmt, hmu, hmw⟩ := canonClaim_fields hm
    obtain ⟨hlu1, hlu, hla, hlb⟩ := canonClaim_fields hl
    obtain ⟨hrw1, hrw, hra, hrb⟩ := canonClaim_fields hr'
    obtain ⟨hzx1, hzt, hzu1, hzw1⟩ := canonClaim_fields hz
    cases m; cases l; cases r; cases z
    simp only at hmx hmt hmu hmw hlu1 hlu hla hlb hrw1 hrw hra hrb hzx1 hzt hzu1 hzw1
    have e1 := hlu.unique_val hmu
    have e2 := hrw.unique_val hmw
    have e3 := hra.unique_val hla
    have e4 := hrb.unique_val hlb
    have e5 := hzt.unique_val hmt
    have e6 := hzu1.unique_val hlu1
    have e7 := hzw1.unique_val hrw1
    subst e1 e2 e3 e4 e5 e6 e7
    exact ⟨_, substitute2?_of_pattern _ _ _ _ _ _ _ _ _, canonClaim_mk hzx1 hmx hla hlb⟩

private theorem part3_rules_preserve {env : MicromathEnv} {store : TTerm → Prop}
    (hS : StoreOk env store)
    {r : PaperRule} (hr : r ∈ micromathRulesPart3) {inst : ScopedInst String TTerm}
    (hi : InferInst store id r inst)
    (hKey : AbsentSlotSafe store r inst)
    (hp : ∀ p ∈ inst.prems, PremHolds (micromathMotive env) p) :
    micromathMotive env inst.concl := by
  rcases hi with ⟨c, τ, bound, hkind, hconcl, hwf, hprems, hinst⟩
  simp only [micromathRulesPart3, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- sread/unset
    obtain ⟨s, hs, hall⟩ := hKey rfl
    rw [hs]; dsimp only [micromathMotive]
    have hnone : lookupSlot env.curSlots s = none := by
      cases hlk : lookupSlot env.curSlots s with
      | none => rfl
      | some cl =>
          exfalso
          exact hall (ofClaim cl) ((hS _).mpr ⟨cl, hlk, rfl⟩)
    simp [readSlot, hnone, CanonClaim, ofClaim_default]
  · -- sread/live
    cases hconcl
    obtain ⟨_, heq, hnil⟩ := inv_prem_atom hprems
    cases inv_prem_nil hnil
    have h1 : micromathMotive env _ := hp (.req _) (heq ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h1 ⊢
    obtain ⟨cl, hlk, hcc⟩ := h1
    simp [readSlot, hlk, hcc]
  · -- claim/wf
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hr2⟩ := inv_prem_atom hr1
    obtain ⟨_, heq3, hr3⟩ := inv_prem_atom hr2
    obtain ⟨_, heq4, hnil⟩ := inv_prem_atom hr3
    cases inv_prem_nil hnil; subst heq2 heq3 heq4
    have h1 : micromathMotive env _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : micromathMotive env _ := hp (.req _) (heq1 ▸ (List.mem_cons_of_mem _ List.mem_cons_self))
    have h3 : micromathMotive env _ := hp (.req _) (heq1 ▸ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have h4 : micromathMotive env _ := hp (.req _) (heq1 ▸ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    rw [hinst]; red_ho at h1 h2 h3 h4 ⊢
    obtain ⟨no, ho⟩ := h1; obtain ⟨nf, hf⟩ := h2
    obtain ⟨nx, hx⟩ := h3; obtain ⟨ny, hy⟩ := h4
    exact ⟨⟨no, nf, nx, ny⟩, canonClaim_mk ho hf hx hy⟩
  · -- eval/proj1
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hr2⟩ := inv_prem_atom hr1
    obtain ⟨_, heq3, hnil⟩ := inv_prem_atom hr2
    cases inv_prem_nil hnil; subst heq2 heq3
    have h1 : micromathMotive env _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : micromathMotive env _ := hp (.req _) (heq1 ▸ (List.mem_cons_of_mem _ List.mem_cons_self))
    have h3 : micromathMotive env _ := hp (.req _) (heq1 ▸ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    rw [hinst]; red_ho at h1 h2 h3 ⊢
    obtain ⟨nx, hx⟩ := h1; obtain ⟨ny, hy⟩ := h2
    refine ⟨.proj1 nx ny, projectionFirst nx ny, ?_, rfl, ?_⟩
    · simp [toInference?, hx.toCanonBin?_eq, hy.toCanonBin?_eq]
    · rw [h3]; exact canonClaim_mk hx .zero hx hy
  · -- eval/proj2
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hr2⟩ := inv_prem_atom hr1
    obtain ⟨_, heq3, hnil⟩ := inv_prem_atom hr2
    cases inv_prem_nil hnil; subst heq2 heq3
    have h1 : micromathMotive env _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : micromathMotive env _ := hp (.req _) (heq1 ▸ (List.mem_cons_of_mem _ List.mem_cons_self))
    have h3 : micromathMotive env _ := hp (.req _) (heq1 ▸ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    rw [hinst]; red_ho at h1 h2 h3 ⊢
    obtain ⟨nx, hx⟩ := h1; obtain ⟨ny, hy⟩ := h2
    refine ⟨.proj2 nx ny, projectionSecond nx ny, ?_, rfl, ?_⟩
    · simp [toInference?, hx.toCanonBin?_eq, hy.toCanonBin?_eq]
    · rw [h3]; exact canonClaim_mk hy .one hx hy
  · -- eval/refl
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hnil⟩ := inv_prem_atom hr1
    cases inv_prem_nil hnil; subst heq2
    have h1 : micromathMotive env _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : micromathMotive env _ := hp (.req _) (heq1 ▸ (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [hinst]; red_ho at h1 h2 ⊢
    obtain ⟨na, ha⟩ := h1
    refine ⟨.refl na, reflexivity na, ?_, rfl, ?_⟩
    · simp [toInference?, ha.toCanonBin?_eq]
    · rw [h2]; exact canonClaim_mk ha ha .zero .one
  · -- eval/sub1
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hr2⟩ := inv_prem_atom hr1
    obtain ⟨_, heq3, hr3⟩ := inv_prem_atom hr2
    obtain ⟨_, heq4, hr4⟩ := inv_prem_atom hr3
    obtain ⟨_, heq5, hnil⟩ := inv_prem_atom hr4
    cases inv_prem_nil hnil; subst heq2 heq3 heq4 heq5
    have h1 : micromathMotive env _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : micromathMotive env _ := hp (.req _) (heq1 ▸ (List.mem_cons_of_mem _ List.mem_cons_self))
    have h3 : micromathMotive env _ := hp (.req _) (heq1 ▸ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have h4 : micromathMotive env _ := hp (.req _) (heq1 ▸ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    have h5 : micromathMotive env _ := hp (.req _) (heq1 ▸ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    rw [hinst]; red_ho at h1 h2 h3 h4 h5 ⊢
    obtain ⟨concl, hsub, hcc⟩ := h5 _ _ _ _ h1 h2 h3 h4
    exact ⟨.subst1 (encTermNat _) (encTermNat _) (encTermNat _) (encTermNat _),
      concl, rfl, by simpa [Inference.result, toSlotFn_enc] using hsub, hcc⟩
  · -- eval/sub2
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hr2⟩ := inv_prem_atom hr1
    obtain ⟨_, heq3, hr3⟩ := inv_prem_atom hr2
    obtain ⟨_, heq4, hr4⟩ := inv_prem_atom hr3
    obtain ⟨_, heq5, hnil⟩ := inv_prem_atom hr4
    cases inv_prem_nil hnil; subst heq2 heq3 heq4 heq5
    have h1 : micromathMotive env _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : micromathMotive env _ := hp (.req _) (heq1 ▸ (List.mem_cons_of_mem _ List.mem_cons_self))
    have h3 : micromathMotive env _ := hp (.req _) (heq1 ▸ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have h4 : micromathMotive env _ := hp (.req _) (heq1 ▸ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    have h5 : micromathMotive env _ := hp (.req _) (heq1 ▸ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    rw [hinst]; red_ho at h1 h2 h3 h4 h5 ⊢
    obtain ⟨concl, hsub, hcc⟩ := h5 _ _ _ _ h1 h2 h3 h4
    exact ⟨.subst2 (encTermNat _) (encTermNat _) (encTermNat _) (encTermNat _),
      concl, rfl, by simpa [Inference.result, toSlotFn_enc] using hsub, hcc⟩
  · -- role/absent
    cases hconcl; rw [hinst]; red_ho at ⊢
    intro _ _; exact ⟨0, .zero, .inl rfl⟩
  · -- role/present
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hr2⟩ := inv_prem_atom hr1
    obtain ⟨_, heq3, hnil⟩ := inv_prem_atom hr2
    cases inv_prem_nil hnil; subst heq2 heq3
    have h1 : micromathMotive env _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : micromathMotive env _ := hp (.req _) (heq1 ▸ (List.mem_cons_of_mem _ List.mem_cons_self))
    have h3 : micromathMotive env _ := hp (.req _) (heq1 ▸ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    rw [hinst]; red_ho at h1 h2 h3 ⊢
    intro nlast hlast
    obtain ⟨nr, hr'⟩ := h1
    exact ⟨nr, hr', .inr ⟨h2 1 nr .one hr', h3 nr nlast hr' hlast⟩⟩
  · -- roles/valid
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hr2⟩ := inv_prem_atom hr1
    obtain ⟨_, heq3, hr3⟩ := inv_prem_atom hr2
    obtain ⟨_, heq4, hr4⟩ := inv_prem_atom hr3
    obtain ⟨_, heq5, hr5⟩ := inv_prem_atom hr4
    obtain ⟨_, heq6, hnil⟩ := inv_prem_atom hr5
    cases inv_prem_nil hnil; subst heq2 heq3 heq4 heq5 heq6
    have h1 : micromathMotive env _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : micromathMotive env _ := hp (.req _) (heq1 ▸ (List.mem_cons_of_mem _ List.mem_cons_self))
    have h3 : micromathMotive env _ := hp (.req _) (heq1 ▸ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have h4 : micromathMotive env _ := hp (.req _) (heq1 ▸ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    have h5 : micromathMotive env _ := hp (.req _) (heq1 ▸ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    have h6 : micromathMotive env _ := hp (.req _) (heq1 ▸ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
    rw [hinst]; red_ho at h1 h2 h3 h4 h5 h6 ⊢
    intro nlast hlast
    obtain ⟨ntr, htr, htrok⟩ := h1 nlast hlast
    obtain ⟨nfa, hfa, hfaok⟩ := h2 nlast hlast
    obtain ⟨nch, hch, hchok⟩ := h3 nlast hlast
    refine ⟨⟨ntr, nfa, nch⟩, ?_, ⟨htrok, hfaok, hchok, ?_, ?_, ?_⟩⟩
    · simp [ofRoles, htr.ofBinNat_eq, hfa.ofBinNat_eq, hch.ofBinNat_eq]
    · intro h1z h2z heq
      exact h4 (fun h => h1z (htr.eq_zero_iff.mp h)) (fun h => h2z (hfa.eq_zero_iff.mp h))
        ((htr.eq_iff hfa).mpr heq)
    · intro h1z h2z heq
      exact h5 (fun h => h1z (htr.eq_zero_iff.mp h)) (fun h => h2z (hch.eq_zero_iff.mp h))
        ((htr.eq_iff hch).mpr heq)
    · intro h1z h2z heq
      exact h6 (fun h => h1z (hfa.eq_zero_iff.mp h)) (fun h => h2z (hch.eq_zero_iff.mp h))
        ((hfa.eq_iff hch).mpr heq)
  · -- chdef/none
    cases hconcl; rw [hinst]; red_ho at ⊢
    intro _ _; exact .inl ⟨rfl, rfl⟩
  · -- chdef/some
    cases hconcl
    obtain ⟨hne1d, hr1⟩ := inv_prem_neq hprems
    obtain ⟨hne2d, hr2⟩ := inv_prem_neq hr1
    obtain ⟨hne3d, hr3⟩ := inv_prem_neq hr2
    have hne1 := hoDiffers_neq_loc_const hwf (by decide) (by decide) hne1d
    have hne2 := hoDiffers_neq_loc_const hwf (by decide) (by decide) hne2d
    have hne3 := hoDiffers_neq_loc_const hwf (by decide) (by decide) hne3d
    obtain ⟨_, heq1, hr4⟩ := inv_prem_atom hr3
    obtain ⟨_, heq2, hr5⟩ := inv_prem_atom hr4
    obtain ⟨_, heq3, hr6⟩ := inv_prem_atom hr5
    obtain ⟨_, heq4, hnil⟩ := inv_prem_atom hr6
    cases inv_prem_nil hnil; subst heq2 heq3 heq4
    have hsr : micromathMotive env _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have hlf : micromathMotive env _ := hp (.req _) (heq1 ▸ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hlx : micromathMotive env _ := hp (.req _) (heq1 ▸ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have hly : micromathMotive env _ := hp (.req _) (heq1 ▸ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    rw [hinst]; red_ho at hne1 hne2 hne3 hsr hlf hlx hly ⊢
    intro r hrs
    right
    refine ⟨rfl, ?_⟩
    unfold ofRoles mkRoles at hrs
    have hargs := (TCalcSpec.Term.app.inj hrs).2
    injection hargs with htr r1
    injection r1 with hfa r2
    injection r2 with hch _
    have htr0 : r.truth ≠ 0 := fun h => hne1 (by rw [htr, h, ofBinNat_zero])
    have hfa0 : r.falsity ≠ 0 := fun h => hne2 (by rw [hfa, h, ofBinNat_zero])
    have hch0 : r.challenge ≠ 0 := fun h => hne3 (by rw [hch, h, ofBinNat_zero])
    obtain ⟨hcOut, hcF, hcX, hcY⟩ := canonClaim_fields hsr
    have hOutEq : (readSlot env.curSlots (hoSWKey τ 0 (.vLocal 3))).out = r.challenge :=
      hcOut.unique_val (hch ▸ canonBin_ofBinNat r.challenge)
    cases hlk : lookupSlot env.curSlots (hoSWKey τ 0 (.vLocal 3)) with
    | none =>
        simp [readSlot, hlk, projectionFirst] at hOutEq
        exact absurd hOutEq.symm hch0
    | some cl =>
        simp only [readSlot, hlk, Option.getD_some] at hOutEq hcOut hcF hcX hcY
        cases cl with
        | mk co cf cx cy =>
            simp only at hOutEq hcOut hcF hcX hcY
            subst hOutEq
            exact ⟨(hoSWKey τ 0 (.vLocal 3), cf, cx, cy), rfl, htr0, hfa0, hch0, hlk,
              hlf cf r.challenge hcF hcOut,
              hlx cx r.challenge hcX hcOut,
              hly cy r.challenge hcY hcOut⟩
  · -- verdict/inconsistent
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hnil⟩ := inv_prem_atom hr1
    cases inv_prem_nil hnil; subst heq2
    have h1 : micromathMotive env _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : micromathMotive env _ := hp (.req _) (heq1 ▸ (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [hinst]; red_ho at h1 h2 ⊢
    obtain ⟨_, _, hlock⟩ := h1
    obtain ⟨hk, opt, hopt, hv⟩ := h2
    refine ⟨hk, hlock, ?_⟩
    cases opt with
    | none => exact absurd (TCalcSpec.Term.app.inj hv).1 (by decide)
    | some cl =>
        have hce : mkEq mkBz (mkApp mkOne mkBz mkOne) = ofClaim cl :=
          (List.cons.inj (TCalcSpec.Term.app.inj hv).2).1
        rw [← ofClaim_inconsistent] at hce
        have hcl := ofClaim_inj hce
        subst hcl; exact hopt
  · -- verdict/proven
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hr2⟩ := inv_prem_atom hr1
    obtain ⟨_, heq3, hr3⟩ := inv_prem_atom hr2
    obtain ⟨_, heq4, hnil⟩ := inv_prem_atom hr3
    cases inv_prem_nil hnil; subst heq2 heq3 heq4
    have h1 : micromathMotive env _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : micromathMotive env _ := hp (.req _) (heq1 ▸ (List.mem_cons_of_mem _ List.mem_cons_self))
    have h3 : micromathMotive env _ := hp (.req _) (heq1 ▸ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have h4 : micromathMotive env _ := hp (.req _) (heq1 ▸ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    rw [hinst]; red_ho at h1 h2 h3 h4 ⊢
    obtain ⟨_, _, hlock⟩ := h1
    obtain ⟨_, fl, hfl, hfb⟩ := h2
    have hft : fl = true := by
      cases fl with
      | true => rfl
      | false => exact absurd (TCalcSpec.Term.app.inj hfb).1 (by decide)
    subst hft
    obtain ⟨_, r, hr', hrs⟩ := h3
    obtain ⟨hk, opt, hopt, hv⟩ := h4
    refine ⟨hk, hlock, hfl, r, hr', ?_⟩
    have hargs := (TCalcSpec.Term.app.inj hrs).2
    injection hargs with htr r1
    injection r1 with _ r2
    injection r2 with hch _
    cases opt with
    | none => exact absurd (TCalcSpec.Term.app.inj hv).1 (by decide)
    | some cl =>
        have hce : mkEq (hoSWKey τ 0 (.vLocal 0))
            (mkApp (hoSWKey τ 0 (.vLocal 2)) mkBz mkOne) = ofClaim cl :=
          (List.cons.inj (TCalcSpec.Term.app.inj hv).2).1
        rw [htr, hch] at hce
        have hce' : ofClaim ⟨r.truth, r.challenge, 0, 1⟩ = ofClaim cl := by
          simpa [ofClaim] using hce
        have hcl := ofClaim_inj hce'
        subst hcl; exact hopt
  · -- verdict/disproven
    cases hconcl
    obtain ⟨_, heq1, hr1⟩ := inv_prem_atom hprems
    obtain ⟨_, heq2, hr2⟩ := inv_prem_atom hr1
    obtain ⟨_, heq3, hr3⟩ := inv_prem_atom hr2
    obtain ⟨_, heq4, hnil⟩ := inv_prem_atom hr3
    cases inv_prem_nil hnil; subst heq2 heq3 heq4
    have h1 : micromathMotive env _ := hp (.req _) (heq1 ▸ List.mem_cons_self)
    have h2 : micromathMotive env _ := hp (.req _) (heq1 ▸ (List.mem_cons_of_mem _ List.mem_cons_self))
    have h3 : micromathMotive env _ := hp (.req _) (heq1 ▸ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have h4 : micromathMotive env _ := hp (.req _) (heq1 ▸ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    rw [hinst]; red_ho at h1 h2 h3 h4 ⊢
    obtain ⟨_, _, hlock⟩ := h1
    obtain ⟨_, fl, hfl, hfb⟩ := h2
    have hft : fl = true := by
      cases fl with
      | true => rfl
      | false => exact absurd (TCalcSpec.Term.app.inj hfb).1 (by decide)
    subst hft
    obtain ⟨_, r, hr', hrs⟩ := h3
    obtain ⟨hk, opt, hopt, hv⟩ := h4
    have hargs := (TCalcSpec.Term.app.inj hrs).2
    injection hargs with _ r1
    injection r1 with hfa r2
    injection r2 with hch _
    cases opt with
    | none => exact absurd (TCalcSpec.Term.app.inj hv).1 (by decide)
    | some cl =>
        have hce : mkEq (hoSWKey τ 0 (.vLocal 1))
            (mkApp (hoSWKey τ 0 (.vLocal 2))
              (hoSWKey τ 0 (.vLocal 4)) (hoSWKey τ 0 (.vLocal 5))) = ofClaim cl :=
          (List.cons.inj (TCalcSpec.Term.app.inj hv).2).1
        obtain ⟨hco, hcf, _, _⟩ := canonClaim_fields hce
        have efa := hco.unique_val (hfa ▸ canonBin_ofBinNat r.falsity)
        have ech := hcf.unique_val (hch ▸ canonBin_ofBinNat r.challenge)
        cases cl
        simp only at efa ech
        subst efa ech
        exact ⟨hk, hlock, hfl, r, _, _, hr', hopt⟩
  -- 8 admit rules (vacuous under r.kind = .infer)
  · cases hkind
  · cases hkind
  · cases hkind
  · cases hkind
  · cases hkind
  · cases hkind
  · cases hkind
  · cases hkind

private theorem part4_rules_preserve {env : MicromathEnv} {store : TTerm → Prop}
    {r : PaperRule} (hr : r ∈ micromathRulesPart4) {inst : ScopedInst String TTerm}
    (hi : InferInst store id r inst)
    (hp : ∀ p ∈ inst.prems, PremHolds (micromathMotive env) p) :
    micromathMotive env inst.concl := by
  rcases hi with ⟨c, τ, bound, _, hconcl, hwf, hprems, hinst⟩
  simp only [micromathRulesPart4, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- bpos/one
    cases hconcl; rw [hinst]; red_ho at ⊢; exact ⟨1, .one⟩
  · -- bpos/even
    cases hconcl
    obtain ⟨_, heq, hnil⟩ := inv_prem_atom hprems; cases inv_prem_nil hnil
    have h1 : micromathMotive env _ := hp (.req _) (heq ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h1 ⊢
    obtain ⟨k, hk⟩ := h1; exact ⟨2 * k, .even hk⟩
  · -- bpos/odd
    cases hconcl
    obtain ⟨_, heq, hnil⟩ := inv_prem_atom hprems; cases inv_prem_nil hnil
    have h1 : micromathMotive env _ := hp (.req _) (heq ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h1 ⊢
    obtain ⟨k, hk⟩ := h1; exact ⟨2 * k + 1, .odd hk⟩
  · -- bwf/zero
    cases hconcl; rw [hinst]; red_ho at ⊢; exact ⟨0, .zero⟩
  · -- bwf/pos
    cases hconcl
    obtain ⟨_, heq, hnil⟩ := inv_prem_atom hprems; cases inv_prem_nil hnil
    have h1 : micromathMotive env _ := hp (.req _) (heq ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h1 ⊢
    obtain ⟨k, hk⟩ := h1; exact ⟨k, .pos hk⟩
  · -- bsucc/z
    cases hconcl; rw [hinst]; red_ho at ⊢
    intro nx hx; have h0 := hx.unique_val .zero; subst h0; exact .one
  · -- bsucc/0
    cases hconcl; rw [hinst]; red_ho at ⊢
    intro nx hx; obtain ⟨k, rfl, _, hkp, _⟩ := hx.b0_inv; exact .odd hkp
  · -- bsucc/1
    cases hconcl
    obtain ⟨_, heq, hnil⟩ := inv_prem_atom hprems; cases inv_prem_nil hnil
    have h1 : micromathMotive env _ := hp (.req _) (heq ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h1 ⊢
    intro nx hx; obtain ⟨k, rfl, hk⟩ := hx.b1_inv
    have hm := h1 k hk
    have heq2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [← heq2]; exact .even hm
  · -- blt/z0
    cases hconcl; rw [hinst]; red_ho at ⊢
    intro nx ny hx hy
    have h0 := hx.unique_val .zero
    obtain ⟨k, rfl, hkpos, _, _⟩ := hy.b0_inv
    omega
  · -- blt/z1
    cases hconcl; rw [hinst]; red_ho at ⊢
    intro nx ny hx hy
    have h0 := hx.unique_val .zero
    obtain ⟨k, rfl, _⟩ := hy.b1_inv
    omega
  · -- blt/00
    cases hconcl
    obtain ⟨_, heq, hnil⟩ := inv_prem_atom hprems; cases inv_prem_nil hnil
    have h1 : micromathMotive env _ := hp (.req _) (heq ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h1 ⊢
    intro nx ny hx hy
    obtain ⟨kx, rfl, _, _, hkx⟩ := hx.b0_inv
    obtain ⟨ky, rfl, _, _, hky⟩ := hy.b0_inv
    have := h1 kx ky hkx hky; omega
  · -- blt/11
    cases hconcl
    obtain ⟨_, heq, hnil⟩ := inv_prem_atom hprems; cases inv_prem_nil hnil
    have h1 : micromathMotive env _ := hp (.req _) (heq ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h1 ⊢
    intro nx ny hx hy
    obtain ⟨kx, rfl, hkx⟩ := hx.b1_inv
    obtain ⟨ky, rfl, hky⟩ := hy.b1_inv
    have := h1 kx ky hkx hky; omega
  · -- blt/01
    cases hconcl
    obtain ⟨_, heq, hnil⟩ := inv_prem_atom hprems; cases inv_prem_nil hnil
    have h1 : micromathMotive env _ := hp (.req _) (heq ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h1 ⊢
    intro nx ny hx hy
    obtain ⟨kx, rfl, _, _, hkx⟩ := hx.b0_inv
    obtain ⟨ky, rfl, hky⟩ := hy.b1_inv
    have := h1 kx ky hkx hky; omega
  · -- blt/10
    cases hconcl
    obtain ⟨_, heq, hnil⟩ := inv_prem_atom hprems; cases inv_prem_nil hnil
    have h1 : micromathMotive env _ := hp (.req _) (heq ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h1 ⊢
    intro nx ny hx hy
    obtain ⟨kx, rfl, hkx⟩ := hx.b1_inv
    obtain ⟨ky, rfl, _, _, hky⟩ := hy.b0_inv
    have := h1 kx ky hkx hky; omega
  · -- ble/eq
    cases hconcl; rw [hinst]; red_ho at ⊢
    intro nx ny hx hy; rw [hx.unique_val hy]
  · -- ble/lt
    cases hconcl
    obtain ⟨_, hr1⟩ := inv_prem_neq hprems
    obtain ⟨_, heq, hnil⟩ := inv_prem_atom hr1; cases inv_prem_nil hnil
    have h1 : micromathMotive env _ := hp (.req _) (heq ▸ List.mem_cons_self)
    rw [hinst]; red_ho at h1 ⊢
    intro nx ny hx hy; exact Nat.le_of_lt (h1 nx ny hx hy)
  · -- odis/lz
    cases hconcl; rw [hinst]; red_ho at ⊢
    intro h _; exact absurd rfl h
  · -- odis/rz
    cases hconcl
    obtain ⟨_, _⟩ := inv_prem_neq hprems
    rw [hinst]; red_ho at ⊢
    intro _ h; exact absurd rfl h
  · -- odis/ne
    cases hconcl
    obtain ⟨_, hr1⟩ := inv_prem_neq hprems
    obtain ⟨_, hr2⟩ := inv_prem_neq hr1
    obtain ⟨hned, _⟩ := inv_prem_neq hr2
    have hne := hoDiffers_neq_loc_loc hwf (by decide) (by decide) (by decide) (by decide) hned
    rw [hinst]; red_ho at hne ⊢
    intro _ _; exact hne

/-- Every one of the 48 authored rules in `MicromathKernel.tcalc` preserves `micromathMotive`
    (`40` `infer` rules constructively, `8` `admit` rules vacuously). -/
theorem micromathKernel_rules_preserve {env : MicromathEnv} {store : TTerm → Prop}
    (hS : StoreOk env store)
    {r : PaperRule} (hr : r ∈ micromathRules) {inst : ScopedInst String TTerm}
    (hi : InferInst store id r inst)
    (hKey : AbsentSlotSafe store r inst)
    (hp : ∀ p ∈ inst.prems, PremHolds (micromathMotive env) p) :
    micromathMotive env inst.concl := by
  simp only [micromathRules, List.mem_append] at hr
  rcases hr with (h2 | h3) | h4
  · exact part2_rules_preserve h2 hi
  · exact part3_rules_preserve hS h3 hi hKey hp
  · exact part4_rules_preserve h4 hi hp

/-- **Whole-rule-list soundness of `MicromathKernel.tcalc`** under `MicromathTheory`
    (all `40` `infer` rules including `sread/unset`). -/
theorem micromathKernel_sound {env : MicromathEnv} {store : TTerm → Prop}
    (hS : StoreOk env store)
    {j : TTerm} (hd : SDerivable (MicromathTheory store) [] j) :
    micromathMotive env j :=
  hd.sound (fun _ hinst hprems =>
    match hinst with
    | .storeFact hs => micromathMotive_of_store hS hs
    | MicromathTheory.inferRule hr hi hKey => micromathKernel_rules_preserve hS hr hi hKey hprems)
    (fun _ hm => by cases hm)

/-- **Unmodified `RuleFileReader.PaperTheory` soundness** for all `39` non-`sread/unset`
    `infer` rules (static superposition, live slot reads, claim well-formedness, instruction
    evaluation, snapshot roles, challenge definition check, verdicts, and canonical binary
    arithmetic). -/
theorem micromathKernel_infer_raw_sound {env : MicromathEnv} {store : TTerm → Prop}
    (hS : StoreOk env store)
    {j : TTerm} (hd : SDerivable (PaperTheory store id micromathRulesNoUnset) [] j) :
    micromathMotive env j :=
  paper_sound (store := store) (famHead := id) (rules := micromathRulesNoUnset)
    (fun _ hs => micromathMotive_of_store hS hs)
    (fun r hr inst hi hprems => by
      rw [micromathRulesNoUnset, List.mem_filter] at hr
      exact micromathKernel_rules_preserve hS hr.1 hi
        (fun heq => by simp [heq] at hr) hprems)
    (fun _ hm => by cases hm) hd

/-! ## All 8 transactional `admit` transitions (`MicromathAdmitStep`) & `MicromathReachable` -/

/-- Exact single transactional admission transition matching the 8 `(admit ...)` rules of
    `MicromathKernel.tcalc`. All premises are checked read-only against pre-step `store`,
    `absent` enforces universal `store-map` key absence, and `take`-and-republish applies
    atomic `txUpdate store taken added` (deleting `taken`, then inserting `added`). -/
inductive MicromathAdmitStep (store : TTerm → Prop) :
    MicromathCmd → (TTerm → Prop) → Prop where
  | initWorld {last : TTerm} :
      (∀ v, ¬ store (.app "frontier" [mkOk, v])) →
      SDerivable (MicromathTheory store) [] (.app "bin-wf" [last]) →
      SDerivable (MicromathTheory store) [] (.app "bin-le" [mkOne, last]) →
      MicromathAdmitStep store (.initWorld last)
        (txUpdate store [] [.app "frontier" [mkOk, last]])
  | loadAxiom {fval slot c : TTerm} :
      store (.app "frontier" [mkOk, fval]) →
      (∀ v, ¬ store (.app "snapshot-locked" [mkOk, v])) →
      (∀ v, ¬ store (.app "slot-val" [slot, v])) →
      SDerivable (MicromathTheory store) [] (.app "claim-wf" [c]) →
      MicromathAdmitStep store (.loadAxiom slot c)
        (txUpdate store [] [.app "slot-val" [slot, c]])
  | lockSnapshot {last rs wslot isdef : TTerm} :
      store (.app "frontier" [mkOk, last]) →
      (∀ v, ¬ store (.app "snapshot-locked" [mkOk, v])) →
      SDerivable (MicromathTheory store) [] (.app "roles-valid" [last, rs]) →
      SDerivable (MicromathTheory store) [] (.app "check-ch-def" [rs, wslot, isdef]) →
      MicromathAdmitStep store (.lockSnapshot rs wslot)
        (txUpdate store [] [
          .app "snapshot-locked" [mkOk, mkOk],
          .app "snap-roles" [mkOk, rs],
          .app "challenge-def" [mkOk, isdef],
          .app "last-thm" [mkOk, mkNone]])
  | opaque {p s : TTerm} :
      store (.app "snapshot-locked" [mkOk, mkOk]) →
      store (.app "frontier" [mkOk, p]) →
      SDerivable (MicromathTheory store) [] (.app "bin-succ" [p, s]) →
      MicromathAdmitStep store (.opaque s)
        (txUpdate store
          [.app "frontier" [mkOk, p]]
          [.app "frontier" [mkOk, s]])
  | defineFirst {p oldLast dest f x y s : TTerm} :
      store (.app "snapshot-locked" [mkOk, mkOk]) →
      store (.app "frontier" [mkOk, p]) →
      store (.app "last-thm" [mkOk, oldLast]) →
      (∀ v, ¬ store (.app "slot-val" [dest, v])) →
      SDerivable (MicromathTheory store) [] (.app "bin-wf" [f]) →
      SDerivable (MicromathTheory store) [] (.app "bin-wf" [x]) →
      SDerivable (MicromathTheory store) [] (.app "bin-wf" [y]) →
      SDerivable (MicromathTheory store) [] (.app "bin-le" [f, p]) →
      SDerivable (MicromathTheory store) [] (.app "bin-le" [x, p]) →
      SDerivable (MicromathTheory store) [] (.app "bin-le" [y, p]) →
      SDerivable (MicromathTheory store) [] (.app "bin-succ" [p, s]) →
      MicromathAdmitStep store (.defineFirst s f x y dest)
        (txUpdate store
          [.app "frontier" [mkOk, p], .app "last-thm" [mkOk, oldLast]]
          [.app "frontier" [mkOk, s],
           .app "slot-val" [dest, mkEq s (mkApp f x y)],
           .app "last-thm" [mkOk, mkSome (mkEq s (mkApp f x y))]])
  | defineOver {p dest oldSlot oldLast f x y s : TTerm} :
      store (.app "snapshot-locked" [mkOk, mkOk]) →
      store (.app "frontier" [mkOk, p]) →
      store (.app "slot-val" [dest, oldSlot]) →
      store (.app "last-thm" [mkOk, oldLast]) →
      SDerivable (MicromathTheory store) [] (.app "bin-wf" [f]) →
      SDerivable (MicromathTheory store) [] (.app "bin-wf" [x]) →
      SDerivable (MicromathTheory store) [] (.app "bin-wf" [y]) →
      SDerivable (MicromathTheory store) [] (.app "bin-le" [f, p]) →
      SDerivable (MicromathTheory store) [] (.app "bin-le" [x, p]) →
      SDerivable (MicromathTheory store) [] (.app "bin-le" [y, p]) →
      SDerivable (MicromathTheory store) [] (.app "bin-succ" [p, s]) →
      MicromathAdmitStep store (.defineOver s f x y dest)
        (txUpdate store
          [.app "frontier" [mkOk, p],
           .app "slot-val" [dest, oldSlot],
           .app "last-thm" [mkOk, oldLast]]
          [.app "frontier" [mkOk, s],
           .app "slot-val" [dest, mkEq s (mkApp f x y)],
           .app "last-thm" [mkOk, mkSome (mkEq s (mkApp f x y))]])
  | inferFirst {oldLast dest op c : TTerm} :
      store (.app "snapshot-locked" [mkOk, mkOk]) →
      store (.app "last-thm" [mkOk, oldLast]) →
      (∀ v, ¬ store (.app "slot-val" [dest, v])) →
      SDerivable (MicromathTheory store) [] (.app "eval-op" [op, c]) →
      MicromathAdmitStep store (.inferFirst op dest)
        (txUpdate store
          [.app "last-thm" [mkOk, oldLast]]
          [.app "slot-val" [dest, c], .app "last-thm" [mkOk, mkSome c]])
  | inferOver {dest oldSlot oldLast op c : TTerm} :
      store (.app "snapshot-locked" [mkOk, mkOk]) →
      store (.app "slot-val" [dest, oldSlot]) →
      store (.app "last-thm" [mkOk, oldLast]) →
      SDerivable (MicromathTheory store) [] (.app "eval-op" [op, c]) →
      MicromathAdmitStep store (.inferOver op dest)
        (txUpdate store
          [.app "slot-val" [dest, oldSlot], .app "last-thm" [mkOk, oldLast]]
          [.app "slot-val" [dest, c], .app "last-thm" [mkOk, mkSome c]])

/-- Multi-step reachability from the empty store, recording the exact raw command trace. -/
inductive MicromathReachable : List MicromathCmd → (TTerm → Prop) → Prop where
  | empty : MicromathReachable [] (fun _ => False)
  | step {cmds cmd s1 s2} :
      MicromathReachable cmds s1 →
      MicromathAdmitStep s1 cmd s2 →
      MicromathReachable (cmds ++ [cmd]) s2

/-! ## Store-update helper lemmas and `MicromathAdmitStep` invariant preservation -/

private theorem head_ne {s1 s2 : String} {a1 a2 : List TTerm} (h : s1 ≠ s2) :
    TCalcSpec.Term.app s1 a1 ≠ TCalcSpec.Term.app s2 a2 :=
  fun heq => h (TCalcSpec.Term.app.inj heq).1

private theorem app_two_inj {s : String} {a1 b1 a2 b2 : TTerm} :
    TCalcSpec.Term.app s [a1, b1] = TCalcSpec.Term.app s [a2, b2] ↔ a1 = a2 ∧ b1 = b2 := by
  constructor
  · intro h
    have ha := (TCalcSpec.Term.app.inj h).2
    injection ha with h1 hr
    injection hr with h2 _
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩; rfl

private theorem slot_tx_fresh_iff {slots : SlotAssoc} {dest s c : TTerm} {clNew : Claim}
    (hfresh : lookupSlot slots dest = none) :
    ((s = dest ∧ c = ofClaim clNew) ∨ (∃ cl, lookupSlot slots s = some cl ∧ c = ofClaim cl)) ↔
      (∃ cl, lookupSlot (setSlot slots dest clNew) s = some cl ∧ c = ofClaim cl) := by
  by_cases hsd : s = dest
  · subst hsd
    simp [hfresh, lookupSlot_setSlot_self]
  · simp [hsd, lookupSlot_setSlot_ne slots hsd]

private theorem slot_tx_over_iff {slots : SlotAssoc} {dest s c : TTerm} {clOld clNew : Claim}
    (hold : lookupSlot slots dest = some clOld) :
    ((s = dest ∧ c = ofClaim clNew) ∨
      ((∃ cl, lookupSlot slots s = some cl ∧ c = ofClaim cl) ∧
        ¬ (s = dest ∧ c = ofClaim clOld))) ↔
      (∃ cl, lookupSlot (setSlot slots dest clNew) s = some cl ∧ c = ofClaim cl) := by
  by_cases hsd : s = dest
  · subst hsd
    simp [hold, lookupSlot_setSlot_self]
  · simp [hsd, lookupSlot_setSlot_ne slots hsd]

/-- Helper constructing `StoreOk env' store'` cleanly by case splitting on the 6 table heads. -/
private theorem storeOk_intro {env' : MicromathEnv} {store' : TTerm → Prop}
    (hf : ∀ k v, store' (.app "frontier" [k, v]) ↔
      k = mkOk ∧ ∃ n, env'.curFrontier? = some n ∧ v = ofBinNat n)
    (hl : ∀ k v, store' (.app "snapshot-locked" [k, v]) ↔
      k = mkOk ∧ v = mkOk ∧ env'.isLocked = true)
    (hr : ∀ k rs, store' (.app "snap-roles" [k, rs]) ↔
      k = mkOk ∧ ∃ r, env'.snapRoles? = some r ∧ rs = ofRoles r)
    (hc : ∀ k b, store' (.app "challenge-def" [k, b]) ↔
      k = mkOk ∧ ∃ fl, env'.chDefFlag? = some fl ∧ b = (if fl then mkTt else mkFf))
    (hs : ∀ s c, store' (.app "slot-val" [s, c]) ↔
      ∃ cl, lookupSlot env'.curSlots s = some cl ∧ c = ofClaim cl)
    (ht : ∀ k v, store' (.app "last-thm" [k, v]) ↔
      k = mkOk ∧ ∃ opt, env'.lastThm? = some opt ∧
        v = match opt with | none => mkNone | some cl => mkSome (ofClaim cl))
    (hother : ∀ t,
      (∀ k v, t ≠ .app "frontier" [k, v]) →
      (∀ k v, t ≠ .app "snapshot-locked" [k, v]) →
      (∀ k rs, t ≠ .app "snap-roles" [k, rs]) →
      (∀ k b, t ≠ .app "challenge-def" [k, b]) →
      (∀ s c, t ≠ .app "slot-val" [s, c]) →
      (∀ k v, t ≠ .app "last-thm" [k, v]) →
      ¬ store' t) :
    StoreOk env' store' := by
  unfold StoreOk
  intro t
  split
  · next k v => exact hf k v
  · next k v => exact hl k v
  · next k rs => exact hr k rs
  · next k b => exact hc k b
  · next s c => exact hs s c
  · next k v => exact ht k v
  · next h1 h2 h3 h4 h5 h6 =>
      exact ⟨fun hst => hother t
        (fun k v he => h1 k v he)
        (fun k v he => h2 k v he)
        (fun k rs he => h3 k rs he)
        (fun k b he => h4 k b he)
        (fun s c he => h5 s c he)
        (fun k v he => h6 k v he) hst, False.elim⟩

private theorem storeOk_not_other {env : MicromathEnv} {store : TTerm → Prop}
    (hS : StoreOk env store) {t : TTerm}
    (h1 : ∀ k v, t ≠ .app "frontier" [k, v])
    (h2 : ∀ k v, t ≠ .app "snapshot-locked" [k, v])
    (h3 : ∀ k v, t ≠ .app "snap-roles" [k, v])
    (h4 : ∀ k v, t ≠ .app "challenge-def" [k, v])
    (h5 : ∀ k v, t ≠ .app "slot-val" [k, v])
    (h6 : ∀ k v, t ≠ .app "last-thm" [k, v]) :
    ¬ store t := by
  intro ht
  have hm := (hS t).mp ht
  split at hm
  · exact h1 _ _ rfl
  · exact h2 _ _ rfl
  · exact h3 _ _ rfl
  · exact h4 _ _ rfl
  · exact h5 _ _ rfl
  · exact h6 _ _ rfl
  · exact hm

/-- **Single-step invariant preservation** for all 8 transactional `admit` rules of
    `MicromathKernel.tcalc`, also recording that `snapshotData?` is unchanged across every
    replay command and `defs` grows only on `defineFirst`/`defineOver`. -/
theorem micromathAdmitStep_preserves_inv {env : MicromathEnv} {store store' : TTerm → Prop}
    {cmd : MicromathCmd}
    (hInv : EnvInv env) (hS : StoreOk env store)
    (hStep : MicromathAdmitStep store cmd store') :
    ∃ env', EnvInv env' ∧ StoreOk env' store' ∧
      (env.isLocked = true →
        cmd.isReplay = true ∧ env'.snapshotData? = env.snapshotData?) ∧
      (match env, env' with
       | .locked _ _ _ _ _ _ _ _ d1, .locked _ _ _ _ _ _ _ _ d2 =>
           cmd.isDefine = false → d2 = d1
       | _, .locked _ _ _ _ _ _ _ _ d2 => d2 = []
       | _, _ => True) := by
  have hSraw := hS
  unfold StoreOk at hSraw
  cases hStep with
  | initWorld habs hwf hle =>
      cases env with
      | loading initF _ =>
          exfalso; exact habs (ofBinNat initF) ((hS _).mpr ⟨rfl, initF, rfl, rfl⟩)
      | locked _ _ _ _ f _ _ _ _ =>
          exfalso; exact habs (ofBinNat f) ((hS _).mpr ⟨rfl, f, rfl, rfl⟩)
      | uninit =>
          obtain ⟨nlast, hlast⟩ := micromathKernel_sound hS hwf
          have hge1 : 1 ≤ nlast := micromathKernel_sound hS hle 1 nlast .one hlast
          have heqLast : _ = ofBinNat nlast := hlast.ofBinNat_eq.symm
          refine ⟨.loading nlast [], ⟨hge1, List.nodup_nil⟩, ?_, (fun h => by cases h), trivial⟩
          apply storeOk_intro
          · intro k v
            simp [txUpdate, hSraw, MicromathEnv.curFrontier?, heqLast]
          · intro k v; simp [txUpdate, hSraw, head_ne (by decide : "snapshot-locked" ≠ "frontier"), MicromathEnv.isLocked]
          · intro k v; simp [txUpdate, hSraw, head_ne (by decide : "snap-roles" ≠ "frontier"), MicromathEnv.snapRoles?]
          · intro k v; simp [txUpdate, hSraw, head_ne (by decide : "challenge-def" ≠ "frontier"), MicromathEnv.chDefFlag?]
          · intro s c; simp [txUpdate, hSraw, head_ne (by decide : "slot-val" ≠ "frontier"), MicromathEnv.curSlots, lookupSlot]
          · intro k v; simp [txUpdate, hSraw, head_ne (by decide : "last-thm" ≠ "frontier"), MicromathEnv.lastThm?]
          · intro t h1 h2 h3 h4 h5 h6
            simp only [txUpdate, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
              and_true, not_or]
            exact ⟨h1 _ _, storeOk_not_other hS h1 h2 h3 h4 h5 h6⟩
  | loadAxiom hfr hunlock hslot hcw =>
      rename_i fval slot c
      cases env with
      | uninit =>
          have := (hS _).mp hfr; simp [MicromathEnv.curFrontier?] at this
      | locked _ _ _ _ _ _ _ _ _ =>
          exfalso; exact hunlock mkOk ((hS _).mpr ⟨rfl, rfl, rfl⟩)
      | loading initF snapSlots =>
          obtain ⟨hge1, hnd⟩ := hInv
          obtain ⟨cl, hcl⟩ := micromathKernel_sound hS hcw
          have hfresh : lookupSlot snapSlots slot = none := by
            cases hlk : lookupSlot snapSlots slot with
            | none => rfl
            | some c0 => exfalso; exact hslot (ofClaim c0) ((hS _).mpr ⟨c0, hlk, rfl⟩)
          have hcEq : c = ofClaim cl := hcl
          refine ⟨.loading initF (setSlot snapSlots slot cl),
            ⟨hge1, nodupKeys_setSlot hnd slot cl⟩, ?_, (fun h => by cases h), trivial⟩
          apply storeOk_intro
          · intro k v; simp [txUpdate, hSraw, head_ne (by decide : "frontier" ≠ "slot-val"), MicromathEnv.curFrontier?]
          · intro k v; simp [txUpdate, hSraw, head_ne (by decide : "snapshot-locked" ≠ "slot-val"), MicromathEnv.isLocked]
          · intro k v; simp [txUpdate, hSraw, head_ne (by decide : "snap-roles" ≠ "slot-val"), MicromathEnv.snapRoles?]
          · intro k v; simp [txUpdate, hSraw, head_ne (by decide : "challenge-def" ≠ "slot-val"), MicromathEnv.chDefFlag?]
          · intro s c'
            simp only [txUpdate, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
              and_true, app_two_inj, hSraw, MicromathEnv.curSlots, hcEq]
            exact slot_tx_fresh_iff hfresh
          · intro k v; simp [txUpdate, hSraw, head_ne (by decide : "last-thm" ≠ "slot-val"), MicromathEnv.lastThm?]
          · intro t h1 h2 h3 h4 h5 h6
            simp only [txUpdate, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
              and_true, not_or]
            exact ⟨h5 _ _, storeOk_not_other hS h1 h2 h3 h4 h5 h6⟩
  | lockSnapshot hfr hunlock hrv hchd =>
      rename_i last rs wslot isdef
      cases env with
      | uninit =>
          have := (hS _).mp hfr; simp [MicromathEnv.curFrontier?] at this
      | locked _ _ _ _ _ _ _ _ _ =>
          exfalso; exact hunlock mkOk ((hS _).mpr ⟨rfl, rfl, rfl⟩)
      | loading initF snapSlots =>
          obtain ⟨hge1, hnd⟩ := hInv
          obtain ⟨_, n, hn, hlastEq⟩ := (hS _).mp hfr
          simp only [MicromathEnv.curFrontier?, Option.some.injEq] at hn
          subst hn
          obtain ⟨roles, hrsEq, hrValid⟩ :=
            micromathKernel_sound hS hrv initF (hlastEq ▸ canonBin_ofBinNat initF)
          have hch := micromathKernel_sound hS hchd roles hrsEq
          have hder0 : ∀ c ∈ Set.range (toSlotFn snapSlots),
              Derives (Checking.basis (snapSlots.map Prod.snd ++ [])) c := by
            intro c hc; rw [List.append_nil]; exact range_toSlotFn_derives_axioms snapSlots hc
          rcases hch with ⟨hisdef, _⟩ | ⟨hisdef, w, _, hwok⟩
          · refine ⟨.locked initF snapSlots roles none initF snapSlots none [] [],
              ⟨hge1, Nat.le_refl _, hnd, hnd, hrValid, (fun _ h => nomatch h), rfl, hder0,
               (fun _ h => nomatch h)⟩,
              ?_, (fun h => by cases h), rfl⟩
            apply storeOk_intro
            · intro k v
              simp [txUpdate, hSraw, MicromathEnv.curFrontier?,
                head_ne (by decide : "frontier" ≠ "snapshot-locked"),
                head_ne (by decide : "frontier" ≠ "snap-roles"),
                head_ne (by decide : "frontier" ≠ "challenge-def"),
                head_ne (by decide : "frontier" ≠ "last-thm")]
            · intro k v
              simp [txUpdate, hSraw, MicromathEnv.isLocked,
                head_ne (by decide : "snapshot-locked" ≠ "snap-roles"),
                head_ne (by decide : "snapshot-locked" ≠ "challenge-def"),
                head_ne (by decide : "snapshot-locked" ≠ "last-thm")]
            · intro k v
              simp [txUpdate, hSraw, MicromathEnv.snapRoles?, hrsEq,
                head_ne (by decide : "snap-roles" ≠ "snapshot-locked"),
                head_ne (by decide : "snap-roles" ≠ "challenge-def"),
                head_ne (by decide : "snap-roles" ≠ "last-thm")]
            · intro k v
              simp [txUpdate, hSraw, MicromathEnv.chDefFlag?, hisdef,
                head_ne (by decide : "challenge-def" ≠ "snapshot-locked"),
                head_ne (by decide : "challenge-def" ≠ "snap-roles"),
                head_ne (by decide : "challenge-def" ≠ "last-thm")]
            · intro s c
              simp [txUpdate, hSraw, MicromathEnv.curSlots,
                head_ne (by decide : "slot-val" ≠ "snapshot-locked"),
                head_ne (by decide : "slot-val" ≠ "snap-roles"),
                head_ne (by decide : "slot-val" ≠ "challenge-def"),
                head_ne (by decide : "slot-val" ≠ "last-thm")]
            · intro k v
              simp [txUpdate, hSraw, MicromathEnv.lastThm?,
                head_ne (by decide : "last-thm" ≠ "snapshot-locked"),
                head_ne (by decide : "last-thm" ≠ "snap-roles"),
                head_ne (by decide : "last-thm" ≠ "challenge-def")]
            · intro t h1 h2 h3 h4 h5 h6
              rintro (hm | ⟨hm, _⟩)
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl | rfl
                · exact h2 _ _ rfl
                · exact h3 _ _ rfl
                · exact h4 _ _ rfl
                · exact h6 _ _ rfl
              · exact storeOk_not_other hS h1 h2 h3 h4 h5 h6 hm
          · refine ⟨.locked initF snapSlots roles (some w) initF snapSlots none [] [],
              ⟨hge1, Nat.le_refl _, hnd, hnd, hrValid,
               (fun w' hw' => by cases Option.some.inj hw'; exact hwok),
               rfl, hder0, (fun _ h => nomatch h)⟩,
              ?_, (fun h => by cases h), rfl⟩
            apply storeOk_intro
            · intro k v
              simp [txUpdate, hSraw, MicromathEnv.curFrontier?,
                head_ne (by decide : "frontier" ≠ "snapshot-locked"),
                head_ne (by decide : "frontier" ≠ "snap-roles"),
                head_ne (by decide : "frontier" ≠ "challenge-def"),
                head_ne (by decide : "frontier" ≠ "last-thm")]
            · intro k v
              simp [txUpdate, hSraw, MicromathEnv.isLocked,
                head_ne (by decide : "snapshot-locked" ≠ "snap-roles"),
                head_ne (by decide : "snapshot-locked" ≠ "challenge-def"),
                head_ne (by decide : "snapshot-locked" ≠ "last-thm")]
            · intro k v
              simp [txUpdate, hSraw, MicromathEnv.snapRoles?, hrsEq,
                head_ne (by decide : "snap-roles" ≠ "snapshot-locked"),
                head_ne (by decide : "snap-roles" ≠ "challenge-def"),
                head_ne (by decide : "snap-roles" ≠ "last-thm")]
            · intro k v
              simp [txUpdate, hSraw, MicromathEnv.chDefFlag?, hisdef,
                head_ne (by decide : "challenge-def" ≠ "snapshot-locked"),
                head_ne (by decide : "challenge-def" ≠ "snap-roles"),
                head_ne (by decide : "challenge-def" ≠ "last-thm")]
            · intro s c
              simp [txUpdate, hSraw, MicromathEnv.curSlots,
                head_ne (by decide : "slot-val" ≠ "snapshot-locked"),
                head_ne (by decide : "slot-val" ≠ "snap-roles"),
                head_ne (by decide : "slot-val" ≠ "challenge-def"),
                head_ne (by decide : "slot-val" ≠ "last-thm")]
            · intro k v
              simp [txUpdate, hSraw, MicromathEnv.lastThm?,
                head_ne (by decide : "last-thm" ≠ "snapshot-locked"),
                head_ne (by decide : "last-thm" ≠ "snap-roles"),
                head_ne (by decide : "last-thm" ≠ "challenge-def")]
            · intro t h1 h2 h3 h4 h5 h6
              rintro (hm | ⟨hm, _⟩)
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl | rfl
                · exact h2 _ _ rfl
                · exact h3 _ _ rfl
                · exact h4 _ _ rfl
                · exact h6 _ _ rfl
              · exact storeOk_not_other hS h1 h2 h3 h4 h5 h6 hm
  | «opaque» hlock hfr hsucc =>
      rename_i p s
      cases env with
      | uninit => have := (hS _).mp hlock; simp [MicromathEnv.isLocked] at this
      | loading _ _ => have := (hS _).mp hlock; simp [MicromathEnv.isLocked] at this
      | locked initF snapSlots roles chDef frontier slots lastThm ops defs =>
          obtain ⟨hge1, hle, hnds, hnd, hrv, hcw, hfold, hder, hlt⟩ := hInv
          obtain ⟨_, n, hn, hpEq⟩ := (hS _).mp hfr
          simp only [MicromathEnv.curFrontier?, Option.some.injEq] at hn
          subst hn
          have hsPos := micromathKernel_sound hS hsucc frontier (hpEq ▸ canonBin_ofBinNat frontier)
          have hsEq : s = ofBinNat (frontier + 1) := hsPos.ofBinNat_eq.symm
          have hfold' : (ops ++ [Instruction.opaque]).foldlM InstructionSemantics.step
              ⟨initF, toSlotFn snapSlots⟩ = some ⟨frontier + 1, toSlotFn slots⟩ :=
            foldlM_step_snoc hfold rfl
          refine ⟨.locked initF snapSlots roles chDef (frontier + 1) slots lastThm
              (ops ++ [Instruction.opaque]) defs,
            ⟨hge1, Nat.le_succ_of_le hle, hnds, hnd, hrv, hcw, hfold', hder, hlt⟩,
            ?_, (fun _ => ⟨rfl, rfl⟩), (fun _ => rfl)⟩
          apply storeOk_intro
          · intro k v
            simp [txUpdate, hSraw, MicromathEnv.curFrontier?, hpEq, hsEq]
          · intro k v; simp [txUpdate, hSraw, MicromathEnv.isLocked, head_ne (by decide : "snapshot-locked" ≠ "frontier")]
          · intro k v; simp [txUpdate, hSraw, MicromathEnv.snapRoles?, head_ne (by decide : "snap-roles" ≠ "frontier")]
          · intro k v; simp [txUpdate, hSraw, MicromathEnv.chDefFlag?, head_ne (by decide : "challenge-def" ≠ "frontier")]
          · intro sl c; simp [txUpdate, hSraw, MicromathEnv.curSlots, head_ne (by decide : "slot-val" ≠ "frontier")]
          · intro k v; simp [txUpdate, hSraw, MicromathEnv.lastThm?, head_ne (by decide : "last-thm" ≠ "frontier")]
          · intro t h1 h2 h3 h4 h5 h6
            simp only [txUpdate, List.mem_cons, List.not_mem_nil, or_false, not_or]
            exact ⟨h1 _ _, fun hm => storeOk_not_other hS h1 h2 h3 h4 h5 h6 hm.1⟩
  | defineFirst hlock hfr hltm habs hwff hwfx hwfy hlef hlex hley hsucc =>
      rename_i p oldLast dest f x y s
      cases env with
      | uninit => have := (hS _).mp hlock; simp [MicromathEnv.isLocked] at this
      | loading _ _ => have := (hS _).mp hlock; simp [MicromathEnv.isLocked] at this
      | locked initF snapSlots roles chDef frontier slots lastThm ops defs =>
          obtain ⟨hge1, hle, hnds, hnd, hrv, hcw, hfold, hder, _⟩ := hInv
          obtain ⟨_, n, hn, hpEq⟩ := (hS _).mp hfr
          simp only [MicromathEnv.curFrontier?, Option.some.injEq] at hn; subst hn
          obtain ⟨_, opt, hopt, holdEq⟩ := (hS _).mp hltm
          simp only [MicromathEnv.lastThm?, Option.some.injEq] at hopt; subst hopt
          obtain ⟨nf, hf⟩ := micromathKernel_sound hS hwff
          obtain ⟨nx, hx⟩ := micromathKernel_sound hS hwfx
          obtain ⟨ny, hy⟩ := micromathKernel_sound hS hwfy
          have hfp : nf ≤ frontier :=
            micromathKernel_sound hS hlef nf frontier hf (hpEq ▸ canonBin_ofBinNat frontier)
          have hxp : nx ≤ frontier :=
            micromathKernel_sound hS hlex nx frontier hx (hpEq ▸ canonBin_ofBinNat frontier)
          have hyp : ny ≤ frontier :=
            micromathKernel_sound hS hley ny frontier hy (hpEq ▸ canonBin_ofBinNat frontier)
          have hsPos := micromathKernel_sound hS hsucc frontier (hpEq ▸ canonBin_ofBinNat frontier)
          have hsEq : s = ofBinNat (frontier + 1) := hsPos.ofBinNat_eq.symm
          let defCl : Claim := definition frontier nf nx ny
          have hdefEq : mkEq s (mkApp f x y) = ofClaim defCl :=
            canonClaim_mk (.pos hsPos) hf hx hy
          have hfresh : lookupSlot slots dest = none := by
            cases hlk : lookupSlot slots dest with
            | none => rfl
            | some c0 => exfalso; exact habs (ofClaim c0) ((hS _).mpr ⟨c0, hlk, rfl⟩)
          have hstep : InstructionSemantics.step ⟨frontier, toSlotFn slots⟩
              (.define nf nx ny (encTermNat dest)) =
              some ⟨frontier + 1, toSlotFn (setSlot slots dest defCl)⟩ := by
            simp only [InstructionSemantics.step, hfp, hxp, hyp, and_self, ↓reduceIte,
              toSlotFn_setSlot]; rfl
          have hder' : ∀ c ∈ Set.range (toSlotFn (setSlot slots dest defCl)),
              Derives (Checking.basis (snapSlots.map Prod.snd ++ (defs ++ [defCl]))) c := by
            intro c hc
            rw [toSlotFn_setSlot] at hc
            obtain ⟨k, rfl⟩ := hc
            by_cases hk : k = encTermNat dest
            · subst hk; rw [Function.update_self]
              exact .assumption (by simp [Checking.basis])
            · rw [Function.update_of_ne hk]
              exact derives_mono (fun _ hm => by simp [Checking.basis] at hm ⊢; tauto)
                (hder _ ⟨k, rfl⟩)
          have hlt' : ∀ c, some defCl = some c →
              c ∈ Set.range (toSlotFn (setSlot slots dest defCl)) := by
            intro c hc; cases Option.some.inj hc
            exact ⟨encTermNat dest, by rw [toSlotFn_setSlot, Function.update_self]⟩
          refine ⟨.locked initF snapSlots roles chDef (frontier + 1)
              (setSlot slots dest defCl) (some defCl)
              (ops ++ [.define nf nx ny (encTermNat dest)]) (defs ++ [defCl]),
            ⟨hge1, Nat.le_succ_of_le hle, hnds, nodupKeys_setSlot hnd dest defCl, hrv, hcw,
             foldlM_step_snoc hfold hstep, hder', hlt'⟩,
            ?_, (fun _ => ⟨rfl, rfl⟩), (fun h => by cases h)⟩
          apply storeOk_intro
          · intro k v
            simp [txUpdate, hSraw, MicromathEnv.curFrontier?, hpEq, hsEq,
              head_ne (by decide : "frontier" ≠ "slot-val"),
              head_ne (by decide : "frontier" ≠ "last-thm")]
          · intro k v
            simp [txUpdate, hSraw, MicromathEnv.isLocked,
              head_ne (by decide : "snapshot-locked" ≠ "frontier"),
              head_ne (by decide : "snapshot-locked" ≠ "slot-val"),
              head_ne (by decide : "snapshot-locked" ≠ "last-thm")]
          · intro k v
            simp [txUpdate, hSraw, MicromathEnv.snapRoles?,
              head_ne (by decide : "snap-roles" ≠ "frontier"),
              head_ne (by decide : "snap-roles" ≠ "slot-val"),
              head_ne (by decide : "snap-roles" ≠ "last-thm")]
          · intro k v
            simp [txUpdate, hSraw, MicromathEnv.chDefFlag?,
              head_ne (by decide : "challenge-def" ≠ "frontier"),
              head_ne (by decide : "challenge-def" ≠ "slot-val"),
              head_ne (by decide : "challenge-def" ≠ "last-thm")]
          · intro sl c'
            simp only [txUpdate, List.mem_cons, List.not_mem_nil, or_false, app_two_inj,
              hSraw, MicromathEnv.curSlots, hdefEq,
              head_ne (by decide : "slot-val" ≠ "frontier"),
              head_ne (by decide : "slot-val" ≠ "last-thm"),
              false_or, not_false_eq_true, and_true]
            exact slot_tx_fresh_iff hfresh
          · intro k v
            simp [txUpdate, hSraw, MicromathEnv.lastThm?, holdEq, hdefEq,
              head_ne (by decide : "last-thm" ≠ "frontier"),
              head_ne (by decide : "last-thm" ≠ "slot-val")]
          · intro t h1 h2 h3 h4 h5 h6
            rintro (hm | ⟨hm, _⟩)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl
              · exact h1 _ _ rfl
              · exact h5 _ _ rfl
              · exact h6 _ _ rfl
            · exact storeOk_not_other hS h1 h2 h3 h4 h5 h6 hm
  | defineOver hlock hfr hslot hltm hwff hwfx hwfy hlef hlex hley hsucc =>
      rename_i p dest oldSlot oldLast f x y s
      cases env with
      | uninit => have := (hS _).mp hlock; simp [MicromathEnv.isLocked] at this
      | loading _ _ => have := (hS _).mp hlock; simp [MicromathEnv.isLocked] at this
      | locked initF snapSlots roles chDef frontier slots lastThm ops defs =>
          obtain ⟨hge1, hle, hnds, hnd, hrv, hcw, hfold, hder, _⟩ := hInv
          obtain ⟨_, n, hn, hpEq⟩ := (hS _).mp hfr
          simp only [MicromathEnv.curFrontier?, Option.some.injEq] at hn; subst hn
          obtain ⟨clOld, holdLk, holdSlEq⟩ := (hS _).mp hslot
          obtain ⟨_, opt, hopt, holdEq⟩ := (hS _).mp hltm
          simp only [MicromathEnv.lastThm?, Option.some.injEq] at hopt; subst hopt
          obtain ⟨nf, hf⟩ := micromathKernel_sound hS hwff
          obtain ⟨nx, hx⟩ := micromathKernel_sound hS hwfx
          obtain ⟨ny, hy⟩ := micromathKernel_sound hS hwfy
          have hfp : nf ≤ frontier :=
            micromathKernel_sound hS hlef nf frontier hf (hpEq ▸ canonBin_ofBinNat frontier)
          have hxp : nx ≤ frontier :=
            micromathKernel_sound hS hlex nx frontier hx (hpEq ▸ canonBin_ofBinNat frontier)
          have hyp : ny ≤ frontier :=
            micromathKernel_sound hS hley ny frontier hy (hpEq ▸ canonBin_ofBinNat frontier)
          have hsPos := micromathKernel_sound hS hsucc frontier (hpEq ▸ canonBin_ofBinNat frontier)
          have hsEq : s = ofBinNat (frontier + 1) := hsPos.ofBinNat_eq.symm
          let defCl : Claim := definition frontier nf nx ny
          have hdefEq : mkEq s (mkApp f x y) = ofClaim defCl :=
            canonClaim_mk (.pos hsPos) hf hx hy
          have hstep : InstructionSemantics.step ⟨frontier, toSlotFn slots⟩
              (.define nf nx ny (encTermNat dest)) =
              some ⟨frontier + 1, toSlotFn (setSlot slots dest defCl)⟩ := by
            simp only [InstructionSemantics.step, hfp, hxp, hyp, and_self, ↓reduceIte,
              toSlotFn_setSlot]; rfl
          have hder' : ∀ c ∈ Set.range (toSlotFn (setSlot slots dest defCl)),
              Derives (Checking.basis (snapSlots.map Prod.snd ++ (defs ++ [defCl]))) c := by
            intro c hc
            rw [toSlotFn_setSlot] at hc
            obtain ⟨k, rfl⟩ := hc
            by_cases hk : k = encTermNat dest
            · subst hk; rw [Function.update_self]
              exact .assumption (by simp [Checking.basis])
            · rw [Function.update_of_ne hk]
              exact derives_mono (fun _ hm => by simp [Checking.basis] at hm ⊢; tauto)
                (hder _ ⟨k, rfl⟩)
          have hlt' : ∀ c, some defCl = some c →
              c ∈ Set.range (toSlotFn (setSlot slots dest defCl)) := by
            intro c hc; cases Option.some.inj hc
            exact ⟨encTermNat dest, by rw [toSlotFn_setSlot, Function.update_self]⟩
          refine ⟨.locked initF snapSlots roles chDef (frontier + 1)
              (setSlot slots dest defCl) (some defCl)
              (ops ++ [.define nf nx ny (encTermNat dest)]) (defs ++ [defCl]),
            ⟨hge1, Nat.le_succ_of_le hle, hnds, nodupKeys_setSlot hnd dest defCl, hrv, hcw,
             foldlM_step_snoc hfold hstep, hder', hlt'⟩,
            ?_, (fun _ => ⟨rfl, rfl⟩), (fun h => by cases h)⟩
          apply storeOk_intro
          · intro k v
            simp [txUpdate, hSraw, MicromathEnv.curFrontier?, hpEq, hsEq,
              head_ne (by decide : "frontier" ≠ "slot-val"),
              head_ne (by decide : "frontier" ≠ "last-thm")]
          · intro k v
            simp [txUpdate, hSraw, MicromathEnv.isLocked,
              head_ne (by decide : "snapshot-locked" ≠ "frontier"),
              head_ne (by decide : "snapshot-locked" ≠ "slot-val"),
              head_ne (by decide : "snapshot-locked" ≠ "last-thm")]
          · intro k v
            simp [txUpdate, hSraw, MicromathEnv.snapRoles?,
              head_ne (by decide : "snap-roles" ≠ "frontier"),
              head_ne (by decide : "snap-roles" ≠ "slot-val"),
              head_ne (by decide : "snap-roles" ≠ "last-thm")]
          · intro k v
            simp [txUpdate, hSraw, MicromathEnv.chDefFlag?,
              head_ne (by decide : "challenge-def" ≠ "frontier"),
              head_ne (by decide : "challenge-def" ≠ "slot-val"),
              head_ne (by decide : "challenge-def" ≠ "last-thm")]
          · intro sl c'
            simp only [txUpdate, List.mem_cons, List.not_mem_nil, or_false, app_two_inj,
              hSraw, MicromathEnv.curSlots, hdefEq, holdSlEq,
              head_ne (by decide : "slot-val" ≠ "frontier"),
              head_ne (by decide : "slot-val" ≠ "last-thm"),
              false_or]
            exact slot_tx_over_iff holdLk
          · intro k v
            simp [txUpdate, hSraw, MicromathEnv.lastThm?, holdEq, hdefEq,
              head_ne (by decide : "last-thm" ≠ "frontier"),
              head_ne (by decide : "last-thm" ≠ "slot-val")]
          · intro t h1 h2 h3 h4 h5 h6
            rintro (hm | ⟨hm, _⟩)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl
              · exact h1 _ _ rfl
              · exact h5 _ _ rfl
              · exact h6 _ _ rfl
            · exact storeOk_not_other hS h1 h2 h3 h4 h5 h6 hm
  | inferFirst hlock hltm habs heval =>
      rename_i oldLast dest op c
      cases env with
      | uninit => have := (hS _).mp hlock; simp [MicromathEnv.isLocked] at this
      | loading _ _ => have := (hS _).mp hlock; simp [MicromathEnv.isLocked] at this
      | locked initF snapSlots roles chDef frontier slots lastThm ops defs =>
          obtain ⟨hge1, hle, hnds, hnd, hrv, hcw, hfold, hder, _⟩ := hInv
          obtain ⟨_, opt, hopt, holdEq⟩ := (hS _).mp hltm
          simp only [MicromathEnv.lastThm?, Option.some.injEq] at hopt; subst hopt
          obtain ⟨inf, cl, _, hres, hcc⟩ := micromathKernel_sound hS heval
          have hcEq : c = ofClaim cl := hcc
          have hfresh : lookupSlot slots dest = none := by
            cases hlk : lookupSlot slots dest with
            | none => rfl
            | some c0 => exfalso; exact habs (ofClaim c0) ((hS _).mpr ⟨c0, hlk, rfl⟩)
          dsimp only [MicromathEnv.curSlots] at hres
          have hstep : InstructionSemantics.step ⟨frontier, toSlotFn slots⟩
              (.infer inf (encTermNat dest)) =
              some ⟨frontier, toSlotFn (setSlot slots dest cl)⟩ := by
            simp [InstructionSemantics.step, hres, toSlotFn_setSlot]
          have hderCl : Derives (Checking.basis (snapSlots.map Prod.snd ++ defs)) cl :=
            derives_cut hder (Inference.derives hres)
          have hder' : ∀ c' ∈ Set.range (toSlotFn (setSlot slots dest cl)),
              Derives (Checking.basis (snapSlots.map Prod.snd ++ defs)) c' := by
            intro c' hc'
            rw [toSlotFn_setSlot] at hc'
            obtain ⟨k, rfl⟩ := hc'
            by_cases hk : k = encTermNat dest
            · subst hk; rw [Function.update_self]; exact hderCl
            · rw [Function.update_of_ne hk]; exact hder _ ⟨k, rfl⟩
          have hlt' : ∀ c', some cl = some c' →
              c' ∈ Set.range (toSlotFn (setSlot slots dest cl)) := by
            intro c' hc'; cases Option.some.inj hc'
            exact ⟨encTermNat dest, by rw [toSlotFn_setSlot, Function.update_self]⟩
          refine ⟨.locked initF snapSlots roles chDef frontier
              (setSlot slots dest cl) (some cl)
              (ops ++ [.infer inf (encTermNat dest)]) defs,
            ⟨hge1, hle, hnds, nodupKeys_setSlot hnd dest cl, hrv, hcw,
             foldlM_step_snoc hfold hstep, hder', hlt'⟩,
            ?_, (fun _ => ⟨rfl, rfl⟩), (fun _ => rfl)⟩
          apply storeOk_intro
          · intro k v
            simp [txUpdate, hSraw, MicromathEnv.curFrontier?,
              head_ne (by decide : "frontier" ≠ "slot-val"),
              head_ne (by decide : "frontier" ≠ "last-thm")]
          · intro k v
            simp [txUpdate, hSraw, MicromathEnv.isLocked,
              head_ne (by decide : "snapshot-locked" ≠ "slot-val"),
              head_ne (by decide : "snapshot-locked" ≠ "last-thm")]
          · intro k v
            simp [txUpdate, hSraw, MicromathEnv.snapRoles?,
              head_ne (by decide : "snap-roles" ≠ "slot-val"),
              head_ne (by decide : "snap-roles" ≠ "last-thm")]
          · intro k v
            simp [txUpdate, hSraw, MicromathEnv.chDefFlag?,
              head_ne (by decide : "challenge-def" ≠ "slot-val"),
              head_ne (by decide : "challenge-def" ≠ "last-thm")]
          · intro sl c'
            simp only [txUpdate, List.mem_cons, List.not_mem_nil, or_false, app_two_inj,
              hSraw, MicromathEnv.curSlots, hcEq,
              head_ne (by decide : "slot-val" ≠ "last-thm"),
              not_false_eq_true, and_true]
            exact slot_tx_fresh_iff hfresh
          · intro k v
            simp [txUpdate, hSraw, MicromathEnv.lastThm?, holdEq, hcEq,
              head_ne (by decide : "last-thm" ≠ "slot-val")]
          · intro t h1 h2 h3 h4 h5 h6
            rintro (hm | ⟨hm, _⟩)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl
              · exact h5 _ _ rfl
              · exact h6 _ _ rfl
            · exact storeOk_not_other hS h1 h2 h3 h4 h5 h6 hm
  | inferOver hlock hslot hltm heval =>
      rename_i dest oldSlot oldLast op c
      cases env with
      | uninit => have := (hS _).mp hlock; simp [MicromathEnv.isLocked] at this
      | loading _ _ => have := (hS _).mp hlock; simp [MicromathEnv.isLocked] at this
      | locked initF snapSlots roles chDef frontier slots lastThm ops defs =>
          obtain ⟨hge1, hle, hnds, hnd, hrv, hcw, hfold, hder, _⟩ := hInv
          obtain ⟨clOld, holdLk, holdSlEq⟩ := (hS _).mp hslot
          obtain ⟨_, opt, hopt, holdEq⟩ := (hS _).mp hltm
          simp only [MicromathEnv.lastThm?, Option.some.injEq] at hopt; subst hopt
          obtain ⟨inf, cl, _, hres, hcc⟩ := micromathKernel_sound hS heval
          have hcEq : c = ofClaim cl := hcc
          dsimp only [MicromathEnv.curSlots] at hres
          have hstep : InstructionSemantics.step ⟨frontier, toSlotFn slots⟩
              (.infer inf (encTermNat dest)) =
              some ⟨frontier, toSlotFn (setSlot slots dest cl)⟩ := by
            simp [InstructionSemantics.step, hres, toSlotFn_setSlot]
          have hderCl : Derives (Checking.basis (snapSlots.map Prod.snd ++ defs)) cl :=
            derives_cut hder (Inference.derives hres)
          have hder' : ∀ c' ∈ Set.range (toSlotFn (setSlot slots dest cl)),
              Derives (Checking.basis (snapSlots.map Prod.snd ++ defs)) c' := by
            intro c' hc'
            rw [toSlotFn_setSlot] at hc'
            obtain ⟨k, rfl⟩ := hc'
            by_cases hk : k = encTermNat dest
            · subst hk; rw [Function.update_self]; exact hderCl
            · rw [Function.update_of_ne hk]; exact hder _ ⟨k, rfl⟩
          have hlt' : ∀ c', some cl = some c' →
              c' ∈ Set.range (toSlotFn (setSlot slots dest cl)) := by
            intro c' hc'; cases Option.some.inj hc'
            exact ⟨encTermNat dest, by rw [toSlotFn_setSlot, Function.update_self]⟩
          refine ⟨.locked initF snapSlots roles chDef frontier
              (setSlot slots dest cl) (some cl)
              (ops ++ [.infer inf (encTermNat dest)]) defs,
            ⟨hge1, hle, hnds, nodupKeys_setSlot hnd dest cl, hrv, hcw,
             foldlM_step_snoc hfold hstep, hder', hlt'⟩,
            ?_, (fun _ => ⟨rfl, rfl⟩), (fun _ => rfl)⟩
          apply storeOk_intro
          · intro k v
            simp [txUpdate, hSraw, MicromathEnv.curFrontier?,
              head_ne (by decide : "frontier" ≠ "slot-val"),
              head_ne (by decide : "frontier" ≠ "last-thm")]
          · intro k v
            simp [txUpdate, hSraw, MicromathEnv.isLocked,
              head_ne (by decide : "snapshot-locked" ≠ "slot-val"),
              head_ne (by decide : "snapshot-locked" ≠ "last-thm")]
          · intro k v
            simp [txUpdate, hSraw, MicromathEnv.snapRoles?,
              head_ne (by decide : "snap-roles" ≠ "slot-val"),
              head_ne (by decide : "snap-roles" ≠ "last-thm")]
          · intro k v
            simp [txUpdate, hSraw, MicromathEnv.chDefFlag?,
              head_ne (by decide : "challenge-def" ≠ "slot-val"),
              head_ne (by decide : "challenge-def" ≠ "last-thm")]
          · intro sl c'
            simp only [txUpdate, List.mem_cons, List.not_mem_nil, or_false, app_two_inj,
              hSraw, MicromathEnv.curSlots, hcEq, holdSlEq,
              head_ne (by decide : "slot-val" ≠ "last-thm")]
            exact slot_tx_over_iff holdLk
          · intro k v
            simp [txUpdate, hSraw, MicromathEnv.lastThm?, holdEq, hcEq,
              head_ne (by decide : "last-thm" ≠ "slot-val")]
          · intro t h1 h2 h3 h4 h5 h6
            rintro (hm | ⟨hm, _⟩)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl
              · exact h5 _ _ rfl
              · exact h6 _ _ rfl
            · exact storeOk_not_other hS h1 h2 h3 h4 h5 h6 hm

/-- **Multi-step reachability invariant** for `MicromathKernel.tcalc`. -/
theorem micromathReachable_inv {cmds : List MicromathCmd} {store : TTerm → Prop}
    (hReach : MicromathReachable cmds store) :
    ∃ env, EnvInv env ∧ StoreOk env store ∧
      ((∀ c ∈ cmds, c.isDefine = false) →
        match env with
        | .locked _ _ _ _ _ _ _ _ defs => defs = []
        | _ => True) := by
  induction hReach with
  | empty => exact ⟨.uninit, empty_envInv, empty_storeOk, fun _ => trivial⟩
  | step _ hStep ih =>
      obtain ⟨env, hInv, hS, hnd0⟩ := ih
      obtain ⟨env', hInv', hS', _, hdef⟩ := micromathAdmitStep_preserves_inv hInv hS hStep
      refine ⟨env', hInv', hS', fun hno => ?_⟩
      have hnoPrev : ∀ c : MicromathCmd, c ∈ _ → c.isDefine = false :=
        fun c hc => hno c (List.mem_append_left _ hc)
      have hnoCur := hno _ (List.mem_append_right _ List.mem_cons_self)
      have hp := hnd0 hnoPrev
      cases env <;> cases env' <;> simp_all

/-- Multi-step extension from an already-locked store preserves `snapshotData?` identically. -/
inductive MicromathReplayFrom : (TTerm → Prop) → List MicromathCmd → (TTerm → Prop) → Prop where
  | refl {s} : MicromathReplayFrom s [] s
  | step {s1 cmds s2 cmd s3} :
      MicromathReplayFrom s1 cmds s2 →
      MicromathAdmitStep s2 cmd s3 →
      MicromathReplayFrom s1 (cmds ++ [cmd]) s3

theorem micromathReplayFrom_preserves_snapshot
    {env0 : MicromathEnv} {s0 s1 : TTerm → Prop} {cmds : List MicromathCmd}
    (hInv0 : EnvInv env0) (hS0 : StoreOk env0 s0) (hLock0 : env0.isLocked = true)
    (hRep : MicromathReplayFrom s0 cmds s1) :
    ∃ env1, EnvInv env1 ∧ StoreOk env1 s1 ∧
      env1.snapshotData? = env0.snapshotData? ∧
      (∀ c ∈ cmds, c.isReplay = true) := by
  induction hRep with
  | refl => exact ⟨env0, hInv0, hS0, rfl, fun _ hm => by cases hm⟩
  | step _ hStep ih =>
      obtain ⟨envm, hInvm, hSm, hsnapm, hrepm⟩ := ih
      have hlockm : envm.isLocked = true := by
        cases env0 <;> cases envm <;> simp_all [MicromathEnv.isLocked, MicromathEnv.snapshotData?]
      obtain ⟨env', hInv', hS', hlockPres, _⟩ := micromathAdmitStep_preserves_inv hInvm hSm hStep
      obtain ⟨hcmdRep, hsnap'⟩ := hlockPres hlockm
      refine ⟨env', hInv', hS', hsnap'.trans hsnapm, fun c hc => ?_⟩
      rcases List.mem_append.mp hc with h1 | h2
      · exact hrepm c h1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        subst h2; exact hcmdRep

/-! ## Headline Simulation, Verdict Soundness, Mutual Exclusion, & Certificate Theorems -/

/-- **Headline Lockstep Simulation Theorem:**
    Every locked reachable execution of `MicromathKernel.tcalc` corresponds to a valid
    `InstructionSemantics` instruction list `ops` executed via `List.foldlM step` from the
    locked snapshot state `⟨initFrontier, toSlotFn snapSlots⟩` to the live store state
    `⟨frontier, toSlotFn slots⟩`, extending every uniformly valid snapshot model through
    `initFrontier` via `InstructionSemantics.run_extends`. -/
theorem micromathKernel_run_simulation
    {cmds : List MicromathCmd} {store : TTerm → Prop}
    (hReach : MicromathReachable cmds store)
    (hLocked : store (.app "snapshot-locked" [mkOk, mkOk])) :
    ∃ (initF frontier : Nat) (snapSlots slots : SlotAssoc) (roles : SnapRoles)
      (chDef : Option (TTerm × Symbol × Symbol × Symbol)) (ops : List Instruction)
      (defs : List Claim),
      1 ≤ initF ∧ initF ≤ frontier ∧
      roles.Valid initF ∧
      (∀ w, chDef = some w → ChDefWitnessOk snapSlots roles w) ∧
      ops.foldlM InstructionSemantics.step ⟨initF, toSlotFn snapSlots⟩ =
        some ⟨frontier, toSlotFn slots⟩ ∧
      (∀ s c, SDerivable (MicromathTheory store) [] (.app "slot-read" [s, c]) →
        c = ofClaim (toSlotFn slots (encTermNat s))) ∧
      (∀ c ∈ Set.range (toSlotFn slots),
        Derives (Checking.basis (snapSlots.map Prod.snd ++ defs)) c) ∧
      (∀ {D : Type _} (base : Assignment D),
        Projects base →
        UniformlyValid initF base (Checking.basis (snapSlots.map Prod.snd)) →
        ∃ final : Assignment D,
          AgreesThrough initF base final ∧
          InstructionSemantics.Valid ⟨frontier, toSlotFn slots⟩ final) := by
  obtain ⟨env, hInv, hS, _⟩ := micromathReachable_inv hReach
  cases env with
  | uninit => have := (hS _).mp hLocked; simp [MicromathEnv.isLocked] at this
  | loading _ _ => have := (hS _).mp hLocked; simp [MicromathEnv.isLocked] at this
  | locked initF snapSlots roles chDef frontier slots lastThm ops defs =>
      obtain ⟨hge1, hle, _, _, hrv, hcw, hfold, hder, _⟩ := hInv
      refine ⟨initF, frontier, snapSlots, slots, roles, chDef, ops, defs,
        hge1, hle, hrv, hcw, hfold, ?_, hder, ?_⟩
      · intro s c hd
        have hm := micromathKernel_sound hS hd
        rw [toSlotFn_enc]; exact hm
      · intro D base hproj hax
        exact InstructionSemantics.run_extends (fun _ => ModelExtension.first) ops
          (snapState_valid hge1 hproj hax) hfold

/-- Semantic consequence of each of the three Micromath verdicts over an arbitrary carrier `D`
    and snapshot assignment `base`. -/
def VerdictHolds {D : Type _} (base : Assignment D) (r : SnapRoles) : MicromathKernelHelpers.Verdict → Prop
  | .inconsistent => ∀ a b : D, a = b
  | .proven => ∀ a b : D, base r.truth a b = base r.challenge a b
  | .disproven => ∃ g h : BinaryOperation D, ∀ a b : D, base r.falsity a b = base r.challenge (g a b) (h a b)

/-- **Helper: Verdict soundness from an explicit locked `EnvInv` + `StoreOk` state.** -/
theorem verdict_sound_of_inv
    {initF frontier : Nat} {snapSlots slots : SlotAssoc} {roles : SnapRoles}
    {chDef : Option (TTerm × Symbol × Symbol × Symbol)} {lastThm : Option Claim}
    {ops : List Instruction} {defs : List Claim} {store : TTerm → Prop}
    {k vTerm : TTerm}
    (hInv : EnvInv (.locked initF snapSlots roles chDef frontier slots lastThm ops defs))
    (hS : StoreOk (.locked initF snapSlots roles chDef frontier slots lastThm ops defs) store)
    (hVer : SDerivable (MicromathTheory store) [] (.app "check-verdict" [k, vTerm])) :
    k = mkOk ∧
    ∃ v : MicromathKernelHelpers.Verdict, vTerm = ofVerdict v ∧
      (v ≠ .inconsistent → ∃ w, chDef = some w ∧ ChDefWitnessOk snapSlots roles w) ∧
      (∀ {D : Type _} (base : Assignment D),
        Projects base →
        UniformlyValid initF base (Checking.basis (snapSlots.map Prod.snd)) →
        VerdictHolds base roles v) := by
  obtain ⟨hge1, _, _, _, hrv, hcw, hfold, _, hlt⟩ := hInv
  have hm := micromathKernel_sound hS hVer
  obtain ⟨hk, _, hbody⟩ := hm
  refine ⟨hk, ?_⟩
  split at hbody
  · simp only [MicromathEnv.lastThm?, Option.some.injEq] at hbody
    refine ⟨.inconsistent, rfl, fun h => absurd rfl h, ?_⟩
    intro D base hproj hax
    obtain ⟨final, _, hval⟩ :=
      InstructionSemantics.run_extends (fun _ => ModelExtension.first) ops
        (snapState_valid hge1 hproj hax) hfold
    have hmem := hlt ⟨0, 1, 0, 1⟩ hbody
    have hh : Holds final ⟨0, 1, 0, 1⟩ := hval.slots _ hmem final (fun _ _ => rfl)
    exact subsingleton_of_inconsistent hval.projections hh
  · obtain ⟨hfl, r, hr', hbody'⟩ := hbody
    simp only [MicromathEnv.chDefFlag?, MicromathEnv.snapRoles?, MicromathEnv.lastThm?,
      Option.some.injEq] at hfl hr' hbody'
    subst hr'
    cases hcd : chDef with
    | none => simp [hcd] at hfl
    | some w =>
        have hwok := hcw w hcd
        have htrLe : roles.truth ≤ initF := by
          rcases hrv.truthOk with h0 | ⟨_, hle⟩
          · exact absurd h0 hwok.1
          · exact hle
        have hchLe : roles.challenge ≤ initF := by
          rcases hrv.challengeOk with h0 | ⟨_, hle⟩
          · exact absurd h0 hwok.2.2.1
          · exact hle
        refine ⟨.proven, rfl, fun _ => ⟨w, rfl, hwok⟩, ?_⟩
        intro D base hproj hax
        obtain ⟨final, hag, hval⟩ :=
          InstructionSemantics.run_extends (fun _ => ModelExtension.first) ops
            (snapState_valid hge1 hproj hax) hfold
        have hmem := hlt ⟨roles.truth, roles.challenge, 0, 1⟩ hbody'
        have hh := hval.slots _ hmem final (fun _ _ => rfl)
        exact proven_holds_base hge1 hproj hag htrLe hchLe hh
  · obtain ⟨hfl, r, ca, cb, hr', hbody'⟩ := hbody
    simp only [MicromathEnv.chDefFlag?, MicromathEnv.snapRoles?, MicromathEnv.lastThm?,
      Option.some.injEq] at hfl hr' hbody'
    subst hr'
    cases hcd : chDef with
    | none => simp [hcd] at hfl
    | some w =>
        have hwok := hcw w hcd
        have hfaLe : roles.falsity ≤ initF := by
          rcases hrv.falsityOk with h0 | ⟨_, hle⟩
          · exact absurd h0 hwok.2.1
          · exact hle
        have hchLe : roles.challenge ≤ initF := by
          rcases hrv.challengeOk with h0 | ⟨_, hle⟩
          · exact absurd h0 hwok.2.2.1
          · exact hle
        refine ⟨.disproven, rfl, fun _ => ⟨w, rfl, hwok⟩, ?_⟩
        intro D base hproj hax
        obtain ⟨final, hag, hval⟩ :=
          InstructionSemantics.run_extends (fun _ => ModelExtension.first) ops
            (snapState_valid hge1 hproj hax) hfold
        have hmem := hlt ⟨roles.falsity, roles.challenge, ca, cb⟩ hbody'
        have hh := hval.slots _ hmem final (fun _ _ => rfl)
        exact disproven_holds_base hag hfaLe hchLe hh
  · cases hbody

/-- **Headline Verdict Soundness Theorem (general uniform snapshot validity):**
    Whenever `MicromathKernel.tcalc` reaches a store from `{}` and derives
    `(check-verdict k vTerm)`:
    1. `k = ok` and `vTerm = ofVerdict v` for `v ∈ {inconsistent, proven, disproven}`;
    2. the snapshot was initialized (`initF ≥ 1`), validated (`roles.Valid initF`), and
       locked before proof replay;
    3. if `v ∈ {proven, disproven}`, all three roles are non-zero and the trusted snapshot
       contained a strictly lower-addressed definition `⟨roles.challenge, df, dx, dy⟩`
       (`df, dx, dy < roles.challenge`) prior to any slot overwrite; and
    4. in **every** model `(D, base)` satisfying `Projects base` and
       `UniformlyValid initF base snapAxioms`, `VerdictHolds base roles v` holds:
       * `inconsistent`: `∀ a b : D, a = b` (no nontrivial model exists);
       * `proven`: `∀ a b : D, base roles.truth a b = base roles.challenge a b`
         (conservative elimination of all proof-introduced symbols);
       * `disproven`: `∃ g h : D → D → D, ∀ a b : D, base roles.falsity a b = base roles.challenge (g a b) (h a b)`. -/
theorem micromathKernel_verdict_soundness
    {cmds : List MicromathCmd} {store : TTerm → Prop} {k vTerm : TTerm}
    (hReach : MicromathReachable cmds store)
    (hVer : SDerivable (MicromathTheory store) [] (.app "check-verdict" [k, vTerm])) :
    k = mkOk ∧
    ∃ (initF : Nat) (snapSlots : SlotAssoc) (roles : SnapRoles) (v : MicromathKernelHelpers.Verdict),
      1 ≤ initF ∧ roles.Valid initF ∧ vTerm = ofVerdict v ∧
      (v ≠ .inconsistent → ∃ w, ChDefWitnessOk snapSlots roles w) ∧
      (∀ {D : Type _} (base : Assignment D),
        Projects base →
        UniformlyValid initF base (Checking.basis (snapSlots.map Prod.snd)) →
        VerdictHolds base roles v) := by
  obtain ⟨env, hInv, hS, _⟩ := micromathReachable_inv hReach
  have hm := micromathKernel_sound hS hVer
  cases env with
  | uninit => simp [micromathMotive, MicromathEnv.isLocked] at hm
  | loading _ _ => simp [micromathMotive, MicromathEnv.isLocked] at hm
  | locked initF snapSlots roles chDef frontier slots lastThm ops defs =>
      obtain ⟨hk, v, hv, hw, hsem⟩ := verdict_sound_of_inv hInv hS hVer
      exact ⟨hk, initF, snapSlots, roles, v, hInv.1, hInv.2.2.2.2.1, hv,
        fun hne => let ⟨w, _, hwok⟩ := hw hne; ⟨w, hwok⟩, hsem⟩

/-- **Corollary (Bounded Snapshot Pointwise Soundness):**
    When every loaded snapshot axiom only mentions symbols `≤ initF`, plain pointwise
    validity `Holds base c` suffices (no separate uniform-validity premise needed). -/
theorem micromathKernel_verdict_soundness_bounded
    {cmds : List MicromathCmd} {store : TTerm → Prop} {k vTerm : TTerm}
    (hReach : MicromathReachable cmds store)
    (hVer : SDerivable (MicromathTheory store) [] (.app "check-verdict" [k, vTerm])) :
    k = mkOk ∧
    ∃ (initF : Nat) (snapSlots : SlotAssoc) (roles : SnapRoles) (v : MicromathKernelHelpers.Verdict),
      1 ≤ initF ∧ roles.Valid initF ∧ vTerm = ofVerdict v ∧
      (∀ {D : Type _} (base : Assignment D),
        Projects base →
        (∀ c ∈ snapSlots.map Prod.snd, Bounded initF c) →
        (∀ c ∈ snapSlots.map Prod.snd, Holds base c) →
        VerdictHolds base roles v) := by
  obtain ⟨hk, initF, snapSlots, roles, v, hge1, hrv, hv, _, hsem⟩ :=
    micromathKernel_verdict_soundness hReach hVer
  exact ⟨hk, initF, snapSlots, roles, v, hge1, hrv, hv,
    fun base hproj hb hh => hsem base hproj (uniformlyValid_of_bounded hb hh)⟩

/-- **Store-Level Verdict Uniqueness:**
    In any reachable store, at most one verdict is derivable (`v-inc`, `v-prv`, `v-dis` are
    pairwise mutually exclusive because `truth, falsity > 1` and `truth ≠ falsity`). -/
theorem micromathKernel_verdict_unique
    {cmds : List MicromathCmd} {store : TTerm → Prop} {k1 k2 v1 v2 : TTerm}
    (hReach : MicromathReachable cmds store)
    (h1 : SDerivable (MicromathTheory store) [] (.app "check-verdict" [k1, v1]))
    (h2 : SDerivable (MicromathTheory store) [] (.app "check-verdict" [k2, v2])) :
    k1 = mkOk ∧ k2 = mkOk ∧ v1 = v2 := by
  obtain ⟨env, hInv, hS, _⟩ := micromathReachable_inv hReach
  have hm1 := micromathKernel_sound hS h1
  have hm2 := micromathKernel_sound hS h2
  cases env with
  | uninit => simp [micromathMotive, MicromathEnv.isLocked] at hm1
  | loading _ _ => simp [micromathMotive, MicromathEnv.isLocked] at hm1
  | locked initF snapSlots roles chDef frontier slots lastThm ops defs =>
      have hrv : roles.Valid initF := hInv.2.2.2.2.1
      obtain ⟨hk1, _, hb1⟩ := hm1
      obtain ⟨hk2, _, hb2⟩ := hm2
      refine ⟨hk1, hk2, ?_⟩
      obtain ⟨_, ver1, rfl, hw1, _⟩ := verdict_sound_of_inv.{0} hInv hS h1
      obtain ⟨_, ver2, rfl, hw2, _⟩ := verdict_sound_of_inv.{0} hInv hS h2
      cases ver1 <;> cases ver2
      · rfl
      · exfalso
        simp only [ofVerdict, mkVInc, mkVPrv, MicromathEnv.lastThm?, MicromathEnv.snapRoles?,
          Option.some.injEq] at hb1 hb2
        obtain ⟨_, r, rfl, hlt2⟩ := hb2
        rw [hb1] at hlt2
        have h0 : (0 : Nat) = roles.truth := congrArg Claim.out (Option.some.inj hlt2)
        obtain ⟨w, _, hwok⟩ := hw2 (by decide)
        exact hwok.1 h0.symm
      · exfalso
        simp only [ofVerdict, mkVInc, mkVDis, MicromathEnv.lastThm?, MicromathEnv.snapRoles?,
          Option.some.injEq] at hb1 hb2
        obtain ⟨_, r, _, _, rfl, hlt2⟩ := hb2
        rw [hb1] at hlt2
        have h0 : (0 : Nat) = roles.falsity := congrArg Claim.out (Option.some.inj hlt2)
        obtain ⟨w, _, hwok⟩ := hw2 (by decide)
        exact hwok.2.1 h0.symm
      · exfalso
        simp only [ofVerdict, mkVInc, mkVPrv, MicromathEnv.lastThm?, MicromathEnv.snapRoles?,
          Option.some.injEq] at hb1 hb2
        obtain ⟨_, r, rfl, hlt1⟩ := hb1
        rw [hb2] at hlt1
        have h0 : (0 : Nat) = roles.truth := congrArg Claim.out (Option.some.inj hlt1)
        obtain ⟨w, _, hwok⟩ := hw1 (by decide)
        exact hwok.1 h0.symm
      · rfl
      · exfalso
        simp only [ofVerdict, mkVPrv, mkVDis, MicromathEnv.lastThm?, MicromathEnv.snapRoles?,
          Option.some.injEq] at hb1 hb2
        obtain ⟨_, r1, rfl, hlt1⟩ := hb1
        obtain ⟨_, r2, _, _, hr2, hlt2⟩ := hb2
        subst hr2
        rw [hlt1] at hlt2
        have heq : roles.truth = roles.falsity := congrArg Claim.out (Option.some.inj hlt2)
        obtain ⟨w, _, hwok⟩ := hw1 (by decide)
        exact hrv.trNeFa hwok.1 hwok.2.1 heq
      · exfalso
        simp only [ofVerdict, mkVInc, mkVDis, MicromathEnv.lastThm?, MicromathEnv.snapRoles?,
          Option.some.injEq] at hb1 hb2
        obtain ⟨_, r, _, _, rfl, hlt1⟩ := hb1
        rw [hb2] at hlt1
        have h0 : (0 : Nat) = roles.falsity := congrArg Claim.out (Option.some.inj hlt1)
        obtain ⟨w, _, hwok⟩ := hw1 (by decide)
        exact hwok.2.1 h0.symm
      · exfalso
        simp only [ofVerdict, mkVPrv, mkVDis, MicromathEnv.lastThm?, MicromathEnv.snapRoles?,
          Option.some.injEq] at hb1 hb2
        obtain ⟨_, r1, _, _, rfl, hlt1⟩ := hb1
        obtain ⟨_, r2, hr2, hlt2⟩ := hb2
        subst hr2
        rw [hlt1] at hlt2
        have heq : roles.falsity = roles.truth := congrArg Claim.out (Option.some.inj hlt2)
        obtain ⟨w, _, hwok⟩ := hw1 (by decide)
        exact hrv.trNeFa hwok.1 hwok.2.1 heq.symm
      · rfl

/-- **Cross-Proof Semantic Disjointness Over a Shared Locked Snapshot:**
    Given any locked snapshot store `s0` admitting a uniformly valid model `(D, base)`:
    1. If `D` has two distinct elements `d1 ≠ d2`, NO proof replay from `s0` can derive `v-inc`.
    2. If `D` is inhabited (`d0 : D`) and `base` separates the ranges of `truth` and `falsity`
       (`∀ x y a b, base roles.truth x y ≠ base roles.falsity a b`), then NO pair of replays
       from `s0` can derive both `v-prv` and `v-dis`. -/
theorem micromathKernel_verdicts_semantically_disjoint
    {initF : Nat} {snapSlots : SlotAssoc} {roles : SnapRoles}
    {chDef : Option (TTerm × Symbol × Symbol × Symbol)}
    {s0 : TTerm → Prop}
    (hInv0 : EnvInv (.locked initF snapSlots roles chDef initF snapSlots none [] []))
    (hS0 : StoreOk (.locked initF snapSlots roles chDef initF snapSlots none [] []) s0)
    {D : Type _} (base : Assignment D)
    (hproj : Projects base)
    (hax : UniformlyValid initF base (Checking.basis (snapSlots.map Prod.snd))) :
    ((∃ d1 d2 : D, d1 ≠ d2) →
      ∀ {p s1 k}, MicromathReplayFrom s0 p s1 →
        ¬ SDerivable (MicromathTheory s1) [] (.app "check-verdict" [k, mkVInc])) ∧
    (Nonempty D →
      (∀ x y a b : D, base roles.truth x y ≠ base roles.falsity a b) →
      ∀ {p1 p2 s1 s2 k1 k2},
        MicromathReplayFrom s0 p1 s1 →
        MicromathReplayFrom s0 p2 s2 →
        SDerivable (MicromathTheory s1) [] (.app "check-verdict" [k1, mkVPrv]) →
        SDerivable (MicromathTheory s2) [] (.app "check-verdict" [k2, mkVDis]) →
        False) := by
  constructor
  · rintro ⟨d1, d2, hne⟩ p s1 k hrep hinc
    obtain ⟨env1, hInv1, hS1, hsnap1, _⟩ :=
      micromathReplayFrom_preserves_snapshot hInv0 hS0 rfl hrep
    cases env1 with
    | uninit | loading _ _ => simp [MicromathEnv.snapshotData?] at hsnap1
    | locked i1 ss1 r1 ch1 f1 sl1 lt1 ops1 defs1 =>
        simp only [MicromathEnv.snapshotData?, Option.some.injEq, Prod.mk.injEq] at hsnap1
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hsnap1
        obtain ⟨_, v, hv, _, hsem⟩ := verdict_sound_of_inv hInv1 hS1 hinc
        cases v with
        | inconsistent => exact hne (hsem base hproj hax d1 d2)
        | proven => exact absurd (TCalcSpec.Term.app.inj hv).1 (by decide)
        | disproven => exact absurd (TCalcSpec.Term.app.inj hv).1 (by decide)
  · rintro ⟨d0⟩ hsep p1 p2 s1 s2 k1 k2 hrep1 hrep2 hprv hdis
    obtain ⟨env1, hInv1, hS1, hsnap1, _⟩ :=
      micromathReplayFrom_preserves_snapshot hInv0 hS0 rfl hrep1
    obtain ⟨env2, hInv2, hS2, hsnap2, _⟩ :=
      micromathReplayFrom_preserves_snapshot hInv0 hS0 rfl hrep2
    cases env1 with
    | uninit | loading _ _ => simp [MicromathEnv.snapshotData?] at hsnap1
    | locked i1 ss1 r1 ch1 f1 sl1 lt1 ops1 defs1 =>
        cases env2 with
        | uninit | loading _ _ => simp [MicromathEnv.snapshotData?] at hsnap2
        | locked i2 ss2 r2 ch2 f2 sl2 lt2 ops2 defs2 =>
            simp only [MicromathEnv.snapshotData?, Option.some.injEq, Prod.mk.injEq] at hsnap1 hsnap2
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hsnap1
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hsnap2
            obtain ⟨_, v1, hv1, _, hsem1⟩ := verdict_sound_of_inv hInv1 hS1 hprv
            obtain ⟨_, v2, hv2, _, hsem2⟩ := verdict_sound_of_inv hInv2 hS2 hdis
            cases v1 with
            | inconsistent => exact absurd (TCalcSpec.Term.app.inj hv1).1 (by decide)
            | disproven => exact absurd (TCalcSpec.Term.app.inj hv1).1 (by decide)
            | proven =>
                cases v2 with
                | inconsistent => exact absurd (TCalcSpec.Term.app.inj hv2).1 (by decide)
                | proven => exact absurd (TCalcSpec.Term.app.inj hv2).1 (by decide)
                | disproven =>
                    have hp := hsem1 base hproj hax
                    obtain ⟨g, h, hd⟩ := hsem2 base hproj hax
                    have heq1 := hp (g d0 d0) (h d0 d0)
                    have heq2 := hd d0 d0
                    exact hsep (g d0 d0) (h d0 d0) d0 d0 (heq1.trans heq2.symm)

/-- **Static Certificate Extraction for Definition-Free Runs:**
    Whenever a locked reachable execution contains no `mm/define-first` or `mm/define-over`
    steps, every live slot claim is derivable in `Micromath.Derives` from the loaded snapshot
    axioms alone (not even adding `projectionFirst 0 0`) and admits a verified
    `Checking.Certificate`. -/
theorem micromathKernel_static_certificate
    {cmds : List MicromathCmd} {store : TTerm → Prop}
    (hReach : MicromathReachable cmds store)
    (hLocked : store (.app "snapshot-locked" [mkOk, mkOk]))
    (hNoDef : ∀ c ∈ cmds, c.isDefine = false) :
    ∃ (snapAxioms : List Claim),
      ∀ s cTerm,
        SDerivable (MicromathTheory store) [] (.app "slot-read" [s, cTerm]) →
        ∃ (cl : Claim) (cert : Checking.Certificate),
          cTerm = ofClaim cl ∧
          Derives (Checking.basis snapAxioms) cl ∧
          Checking.accepted snapAxioms cert = true ∧
          cert.concl = cl := by
  obtain ⟨env, hInv, hS, hdefs⟩ := micromathReachable_inv hReach
  have hd0 := hdefs hNoDef
  cases env with
  | uninit => have := (hS _).mp hLocked; simp [MicromathEnv.isLocked] at this
  | loading _ _ => have := (hS _).mp hLocked; simp [MicromathEnv.isLocked] at this
  | locked initF snapSlots roles chDef frontier slots lastThm ops defs =>
      dsimp only at hd0; subst hd0
      obtain ⟨_, _, _, _, _, _, _, hder, _⟩ := hInv
      refine ⟨snapSlots.map Prod.snd, fun s cTerm hs => ?_⟩
      have hm : CanonClaim cTerm (readSlot slots s) := micromathKernel_sound hS hs
      have hmem : readSlot slots s ∈ Set.range (toSlotFn slots) :=
        ⟨encTermNat s, toSlotFn_enc slots s⟩
      have hd : Derives (Checking.basis (snapSlots.map Prod.snd)) (readSlot slots s) := by
        simpa [List.append_nil] using hder _ hmem
      obtain ⟨cert, hacc, hconcl⟩ := static_certificate_of_derives hd
      exact ⟨readSlot slots s, cert, hm, hd, hacc, hconcl⟩

/-- **Snapshot Phase Sealing Theorem:**
    Once a reachable store is locked (`snapshot-locked ok ok`), `mm/init-world`,
    `mm/load-axiom`, and `mm/lock-snapshot` are permanently refused. -/
theorem micromathKernel_snapshot_sealed
    {cmds : List MicromathCmd} {store : TTerm → Prop}
    (hReach : MicromathReachable cmds store)
    (hLocked : store (.app "snapshot-locked" [mkOk, mkOk])) :
    (∀ last s', ¬ MicromathAdmitStep store (.initWorld last) s') ∧
    (∀ slot c s', ¬ MicromathAdmitStep store (.loadAxiom slot c) s') ∧
    (∀ rs ws s', ¬ MicromathAdmitStep store (.lockSnapshot rs ws) s') := by
  obtain ⟨env, hInv, hS, _⟩ := micromathReachable_inv hReach
  cases env with
  | uninit => have := (hS _).mp hLocked; simp [MicromathEnv.isLocked] at this
  | loading _ _ => have := (hS _).mp hLocked; simp [MicromathEnv.isLocked] at this
  | locked initF snapSlots roles chDef frontier slots lastThm ops defs =>
      refine ⟨?_, ?_, ?_⟩
      · intro last s' hst
        cases hst with
        | initWorld habs _ _ => exact habs (ofBinNat frontier) ((hS _).mpr ⟨rfl, frontier, rfl, rfl⟩)
      · intro slot c s' hst
        cases hst with
        | loadAxiom _ habs _ _ => exact habs mkOk hLocked
      · intro rs ws s' hst
        cases hst with
        | lockSnapshot _ habs _ _ => exact habs mkOk hLocked

/-! ## Positive and Negative Kernel Controls -/

section Controls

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

private theorem sder_infer {store : TTerm → Prop} {r : PaperRule}
    (hr : r ∈ micromathRules) (hne : r.name ≠ "sread/unset")
    (ps : List (ScopedPrem String TTerm)) {j : TTerm}
    (hi : InferInst store id r ⟨ps, j⟩)
    (hp : ∀ p ∈ ps, SPremDerivable (MicromathTheory store) [] p) :
    SDerivable (MicromathTheory store) [] j :=
  .rule (MicromathTheory.inferRule hr hi (fun heq => absurd heq hne)) hp

private theorem mem_p2 (i : Fin micromathRulesPart2.length) :
    micromathRulesPart2[i.val] ∈ micromathRules :=
  List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem i.isLt))

private theorem mem_p3 (i : Fin micromathRulesPart3.length) :
    micromathRulesPart3[i.val] ∈ micromathRules :=
  List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem i.isLt))

private theorem mem_p4 (i : Fin micromathRulesPart4.length) :
    micromathRulesPart4[i.val] ∈ micromathRules :=
  List.mem_append_right _ (List.getElem_mem i.isLt)

private theorem isClosed_ofBinNat (n : Nat) :
    locallyClosed 0 (ofBinNat n) = true ∧ noMeta (ofBinNat n) = true ∧ namesOf (ofBinNat n) = [] ∧
      TCalcSpec.HigherOrder.hoIsNormal (ofBinNat n) = true ∧
      TCalcSpec.HigherOrder.hoHasText (ofBinNat n) = false := by
  by_cases h0 : n = 0
  · subst h0; rw [ofBinNat_zero]; decide
  · by_cases he : n % 2 = 0
    · have hk : 0 < n / 2 := by omega
      have heq : 2 * (n / 2) = n := by omega
      obtain ⟨h1, h2, h3, h4, h5⟩ := isClosed_ofBinNat (n / 2)
      rw [← heq, ofBinNat_two_mul hk]
      simp [locallyClosed, locallyClosedList, noMeta, noMetaList, namesOf, namesOfList,
        TCalcSpec.HigherOrder.hoIsNormal, TCalcSpec.HigherOrder.hoIsNormalList,
        TCalcSpec.HigherOrder.hoHasText, TCalcSpec.HigherOrder.hoHasTextList,
        h1, h2, h3, h4, h5]
    · have heq : 2 * (n / 2) + 1 = n := by omega
      obtain ⟨h1, h2, h3, h4, h5⟩ := isClosed_ofBinNat (n / 2)
      rw [← heq, ofBinNat_two_mul_add_one]
      simp [locallyClosed, locallyClosedList, noMeta, noMetaList, namesOf, namesOfList,
        TCalcSpec.HigherOrder.hoIsNormal, TCalcSpec.HigherOrder.hoIsNormalList,
        TCalcSpec.HigherOrder.hoHasText, TCalcSpec.HigherOrder.hoHasTextList,
        h1, h2, h3, h4, h5]
termination_by n
decreasing_by all_goals omega

private theorem mk_bpos_one (store : TTerm → Prop) :
    SDerivable (MicromathTheory store) [] (.app "bin-pos" [mkOne]) :=
  sder_infer (mem_p4 ⟨0, by decide⟩) (by decide) []
    ⟨_, groundSol [], 0, rfl, rfl,
      groundSol_wf (by decide) (by decide) (by decide), .nil, rfl⟩
    (fun _ hm => by cases hm)

private theorem mk_bpos_even (store : TTerm → Prop) {t : TTerm}
    (ht : locallyClosed 0 t = true ∧ noMeta t = true ∧ namesOf t = [] ∧
      TCalcSpec.HigherOrder.hoIsNormal t = true ∧ TCalcSpec.HigherOrder.hoHasText t = false)
    (hd : SDerivable (MicromathTheory store) [] (.app "bin-pos" [t])) :
    SDerivable (MicromathTheory store) [] (.app "bin-pos" [mkB0 t]) :=
  sder_infer (mem_p4 ⟨1, by decide⟩) (by decide) [.req (.app "bin-pos" [t])]
    ⟨_, groundSol [t], 0, rfl, rfl,
      groundSol_wf (by simp [ht.1]) (by simp [ht.2.1]) (by simp [ht.2.2.1])
        (by simp [ht.2.2.2.1]) (by simp [ht.2.2.2.2]),
      .cons .atom .nil, rfl⟩
    (fun _ hm => by simp only [List.mem_singleton] at hm; subst hm; exact .req hd)

private theorem mk_bpos_odd (store : TTerm → Prop) {t : TTerm}
    (ht : locallyClosed 0 t = true ∧ noMeta t = true ∧ namesOf t = [] ∧
      TCalcSpec.HigherOrder.hoIsNormal t = true ∧ TCalcSpec.HigherOrder.hoHasText t = false)
    (hd : SDerivable (MicromathTheory store) [] (.app "bin-pos" [t])) :
    SDerivable (MicromathTheory store) [] (.app "bin-pos" [mkB1 t]) :=
  sder_infer (mem_p4 ⟨2, by decide⟩) (by decide) [.req (.app "bin-pos" [t])]
    ⟨_, groundSol [t], 0, rfl, rfl,
      groundSol_wf (by simp [ht.1]) (by simp [ht.2.1]) (by simp [ht.2.2.1])
        (by simp [ht.2.2.2.1]) (by simp [ht.2.2.2.2]),
      .cons .atom .nil, rfl⟩
    (fun _ hm => by simp only [List.mem_singleton] at hm; subst hm; exact .req hd)

private theorem mk_bwf_zero (store : TTerm → Prop) :
    SDerivable (MicromathTheory store) [] (.app "bin-wf" [mkBz]) :=
  sder_infer (mem_p4 ⟨3, by decide⟩) (by decide) []
    ⟨_, groundSol [], 0, rfl, rfl,
      groundSol_wf (by decide) (by decide) (by decide), .nil, rfl⟩
    (fun _ hm => by cases hm)

private theorem mk_bwf_pos (store : TTerm → Prop) {t : TTerm}
    (ht : locallyClosed 0 t = true ∧ noMeta t = true ∧ namesOf t = [] ∧
      TCalcSpec.HigherOrder.hoIsNormal t = true ∧ TCalcSpec.HigherOrder.hoHasText t = false)
    (hd : SDerivable (MicromathTheory store) [] (.app "bin-pos" [t])) :
    SDerivable (MicromathTheory store) [] (.app "bin-wf" [t]) :=
  sder_infer (mem_p4 ⟨4, by decide⟩) (by decide) [.req (.app "bin-pos" [t])]
    ⟨_, groundSol [t], 0, rfl, rfl,
      groundSol_wf (by simp [ht.1]) (by simp [ht.2.1]) (by simp [ht.2.2.1])
        (by simp [ht.2.2.2.1]) (by simp [ht.2.2.2.2]),
      .cons .atom .nil, rfl⟩
    (fun _ hm => by simp only [List.mem_singleton] at hm; subst hm; exact .req hd)

private theorem mk_bpos_ofBinNat (store : TTerm → Prop) (k : Nat) (hk : 0 < k) :
    SDerivable (MicromathTheory store) [] (.app "bin-pos" [ofBinNat k]) := by
  by_cases h1 : k = 1
  · subst h1; rw [ofBinNat_one]; exact mk_bpos_one store
  · by_cases he : k % 2 = 0
    · have hd : 0 < k / 2 := by omega
      have heq : 2 * (k / 2) = k := by omega
      rw [← heq, ofBinNat_two_mul hd]
      exact mk_bpos_even store (isClosed_ofBinNat _) (mk_bpos_ofBinNat store (k / 2) hd)
    · have hd : 0 < k / 2 := by omega
      have heq : 2 * (k / 2) + 1 = k := by omega
      rw [← heq, ofBinNat_two_mul_add_one]
      exact mk_bpos_odd store (isClosed_ofBinNat _) (mk_bpos_ofBinNat store (k / 2) hd)
termination_by k
decreasing_by all_goals omega

private theorem mk_bwf_ofBinNat (store : TTerm → Prop) (n : Nat) :
    SDerivable (MicromathTheory store) [] (.app "bin-wf" [ofBinNat n]) := by
  cases n with
  | zero => rw [ofBinNat_zero]; exact mk_bwf_zero store
  | succ k => exact mk_bwf_pos store (isClosed_ofBinNat _) (mk_bpos_ofBinNat store (k + 1) (Nat.succ_pos k))

private theorem mk_ble_eq (store : TTerm → Prop) {t : TTerm}
    (ht : locallyClosed 0 t = true ∧ noMeta t = true ∧ namesOf t = [] ∧
      TCalcSpec.HigherOrder.hoIsNormal t = true ∧ TCalcSpec.HigherOrder.hoHasText t = false) :
    SDerivable (MicromathTheory store) [] (.app "bin-le" [t, t]) :=
  sder_infer (mem_p4 ⟨14, by decide⟩) (by decide) []
    ⟨_, groundSol [t], 0, rfl, rfl,
      groundSol_wf (by simp [ht.1]) (by simp [ht.2.1]) (by simp [ht.2.2.1])
        (by simp [ht.2.2.2.1]) (by simp [ht.2.2.2.2]), .nil, rfl⟩
    (fun _ hm => by cases hm)

private theorem mk_sread_live {store : TTerm → Prop} {s c : TTerm}
    (hs : locallyClosed 0 s = true ∧ noMeta s = true ∧ namesOf s = [] ∧
      TCalcSpec.HigherOrder.hoIsNormal s = true ∧ TCalcSpec.HigherOrder.hoHasText s = false)
    (hc : locallyClosed 0 c = true ∧ noMeta c = true ∧ namesOf c = [] ∧
      TCalcSpec.HigherOrder.hoIsNormal c = true ∧ TCalcSpec.HigherOrder.hoHasText c = false)
    (hmem : store (.app "slot-val" [s, c])) :
    SDerivable (MicromathTheory store) [] (.app "slot-read" [s, c]) :=
  sder_infer (mem_p3 ⟨1, by decide⟩) (by decide) [.req (.app "slot-val" [s, c])]
    ⟨_, groundSol [s, c], 0, rfl, rfl,
      groundSol_wf (by simp [hs.1, hc.1]) (by simp [hs.2.1, hc.2.1]) (by simp [hs.2.2.1, hc.2.2.1])
        (by simp [hs.2.2.2.1, hc.2.2.2.1]) (by simp [hs.2.2.2.2, hc.2.2.2.2]),
      .cons .atom .nil, rfl⟩
    (fun _ hm => by simp only [List.mem_singleton] at hm; subst hm; exact .req (SDerivable.rule (MicromathTheory.storeFact hmem) (fun _ h => nomatch h)))

/-- **Positive Control 1 (unissued future symbols + in-place `dest == main` overwrite):**
    Executes the exact 5-instruction `InstructionSemantics.substitution_overwrite` program
    (`proj1 1 0 → slot 0`, `proj2 17 19 → slot 1`, `proj1 17 19 → slot 2`,
     `sub1(0,1,2,1) → slot 3`, `sub2(0,1,2,3) → slot 0` overwriting `main` in place!)
    at `frontier = 1` (so `17` and `19` are unissued future symbols) inside
    `MicromathReachable`, deriving `slot-read (code 0) (ofClaim (projectionSecond 17 19))`. -/
theorem positive_control_sub_in_place_overwrite :
    ∃ cmds store, MicromathReachable cmds store ∧
      SDerivable (MicromathTheory store) []
        (.app "slot-read" [.code 0, ofClaim (projectionSecond 17 19)]) := by
  let b0 : TTerm := mkBz
  let b1 : TTerm := mkOne
  let b17 : TTerm := mkB1 (mkB0 (mkB0 (mkB0 mkOne)))
  let b19 : TTerm := mkB1 (mkB1 (mkB0 (mkB0 mkOne)))
  have hb0 : ofBinNat 0 = b0 := ofBinNat_zero
  have hb1 : ofBinNat 1 = b1 := ofBinNat_one
  have hb17 : ofBinNat 17 = b17 := by
    have : CanonBinPos b17 17 := .odd (.even (.even (.even .one)))
    exact this.ofBinNat_eq
  have hb19 : ofBinNat 19 = b19 := by
    have : CanonBinPos b19 19 := .odd (.odd (.even (.even .one)))
    exact this.ofBinNat_eq
  let c0 : TTerm := mkEq b1 (mkApp b0 b1 b0)
  let c1 : TTerm := mkEq b19 (mkApp b1 b17 b19)
  let c2 : TTerm := mkEq b17 (mkApp b0 b17 b19)
  let c3 : TTerm := mkEq b19 (mkApp b0 b19 b17)
  have hc0 : ofClaim (projectionFirst 1 0) = c0 := by simp [c0, ofClaim, projectionFirst, hb0, hb1]
  have hc1 : ofClaim (projectionSecond 17 19) = c1 := by simp [c1, ofClaim, projectionSecond, hb1, hb17, hb19]
  have hc2 : ofClaim (projectionFirst 17 19) = c2 := by simp [c2, ofClaim, projectionFirst, hb0, hb17, hb19]
  let s0 : TTerm → Prop := fun _ => False
  have st1 : MicromathAdmitStep s0 (.initWorld b1) _ :=
    .initWorld (fun _ h => h) (hb1 ▸ mk_bwf_ofBinNat s0 1) (mk_ble_eq s0 (by decide))
  let s1 := txUpdate s0 [] [.app "frontier" [mkOk, b1]]
  have hrol : SDerivable (MicromathTheory s1) [] (.app "roles-valid" [b1, mkRoles mkBz mkBz mkBz]) := by
    have hro : SDerivable (MicromathTheory s1) [] (.app "role-ok" [b1, mkBz]) :=
      sder_infer (mem_p3 ⟨8, by decide⟩) (by decide) []
        ⟨_, groundSol [b1], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide), .nil, rfl⟩
        (fun _ hm => by cases hm)
    have hod : SDerivable (MicromathTheory s1) [] (.app "opt-distinct" [mkBz, mkBz]) :=
      sder_infer (mem_p4 ⟨16, by decide⟩) (by decide) []
        ⟨_, groundSol [mkBz], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide), .nil, rfl⟩
        (fun _ hm => by cases hm)
    exact sder_infer (mem_p3 ⟨10, by decide⟩) (by decide)
      [.req (.app "role-ok" [b1, mkBz]), .req (.app "role-ok" [b1, mkBz]),
       .req (.app "role-ok" [b1, mkBz]), .req (.app "opt-distinct" [mkBz, mkBz]),
       .req (.app "opt-distinct" [mkBz, mkBz]), .req (.app "opt-distinct" [mkBz, mkBz])]
      ⟨_, groundSol [b1, mkBz, mkBz, mkBz], 0, rfl, rfl,
        groundSol_wf (by decide) (by decide) (by decide),
        .cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom .nil))))), rfl⟩
      (fun _ hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> exact .req ‹_›)
  have hchd : SDerivable (MicromathTheory s1) []
      (.app "check-ch-def" [mkRoles mkBz mkBz mkBz, mkNone, mkFf]) :=
    sder_infer (mem_p3 ⟨11, by decide⟩) (by decide) []
      ⟨_, groundSol [mkRoles mkBz mkBz mkBz], 0, rfl, rfl,
        groundSol_wf (by decide) (by decide) (by decide), .nil, rfl⟩
      (fun _ hm => by cases hm)
  have st2 : MicromathAdmitStep s1 (.lockSnapshot (mkRoles mkBz mkBz mkBz) mkNone) _ :=
    .lockSnapshot (.inl List.mem_cons_self)
      (fun _ h => by simp [s1, s0, txUpdate] at h)
      hrol hchd
  let s2 := txUpdate s1 []
    [.app "snapshot-locked" [mkOk, mkOk], .app "snap-roles" [mkOk, mkRoles mkBz mkBz mkBz],
     .app "challenge-def" [mkOk, mkFf], .app "last-thm" [mkOk, mkNone]]
  -- Step 3: proj1 1 0 -> slot 0
  have mkP1 : ∀ st (nx ny : Nat),
      SDerivable (MicromathTheory st) []
        (.app "eval-op" [.app "op-proj1" [ofBinNat nx, ofBinNat ny], ofClaim (projectionFirst nx ny)]) := by
    intro st nx ny
    have hx := isClosed_ofBinNat nx; have hy := isClosed_ofBinNat ny
    have hc : locallyClosed 0 (ofClaim (projectionFirst nx ny)) = true ∧
        noMeta (ofClaim (projectionFirst nx ny)) = true ∧
        namesOf (ofClaim (projectionFirst nx ny)) = [] ∧
        TCalcSpec.HigherOrder.hoIsNormal (ofClaim (projectionFirst nx ny)) = true ∧
        TCalcSpec.HigherOrder.hoHasText (ofClaim (projectionFirst nx ny)) = false := by
      simp [ofClaim, projectionFirst, locallyClosed, locallyClosedList, noMeta, noMetaList,
        namesOf, namesOfList, TCalcSpec.HigherOrder.hoIsNormal, TCalcSpec.HigherOrder.hoIsNormalList,
        TCalcSpec.HigherOrder.hoHasText, TCalcSpec.HigherOrder.hoHasTextList,
        hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2,
        hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2]
    have hr : SDerivable (MicromathTheory st) []
        (.app "rule-proj1" [ofBinNat nx, ofBinNat ny, ofClaim (projectionFirst nx ny)]) :=
      sder_infer (mem_p2 ⟨0, by decide⟩) (by decide) []
        ⟨_, groundSol [ofBinNat nx, ofBinNat ny], 0, rfl, rfl,
          groundSol_wf (by simp [hx.1, hy.1]) (by simp [hx.2.1, hy.2.1]) (by simp [hx.2.2.1, hy.2.2.1])
            (by simp [hx.2.2.2.1, hy.2.2.2.1]) (by simp [hx.2.2.2.2, hy.2.2.2.2]),
          .nil, by simp [ofClaim, projectionFirst, hoSW, hoSWList, hoSWAppFrom, hoSWKey, groundSol, hoLift]⟩
        (fun _ hm => by cases hm)
    exact sder_infer (mem_p3 ⟨3, by decide⟩) (by decide)
      [.req (.app "bin-wf" [ofBinNat nx]), .req (.app "bin-wf" [ofBinNat ny]),
       .req (.app "rule-proj1" [ofBinNat nx, ofBinNat ny, ofClaim (projectionFirst nx ny)])]
      ⟨_, groundSol [ofBinNat nx, ofBinNat ny, ofClaim (projectionFirst nx ny)], 0, rfl, rfl,
        groundSol_wf (by simp [hx.1, hy.1, hc.1]) (by simp [hx.2.1, hy.2.1, hc.2.1])
          (by simp [hx.2.2.1, hy.2.2.1, hc.2.2.1])
          (by simp [hx.2.2.2.1, hy.2.2.2.1, hc.2.2.2.1])
          (by simp [hx.2.2.2.2, hy.2.2.2.2, hc.2.2.2.2]),
        .cons .atom (.cons .atom (.cons .atom .nil)), rfl⟩
      (fun _ hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact .req (mk_bwf_ofBinNat st nx)
        · exact .req (mk_bwf_ofBinNat st ny)
        · exact .req hr)
  have mkP2 : ∀ st (nx ny : Nat),
      SDerivable (MicromathTheory st) []
        (.app "eval-op" [.app "op-proj2" [ofBinNat nx, ofBinNat ny], ofClaim (projectionSecond nx ny)]) := by
    intro st nx ny
    have hx := isClosed_ofBinNat nx; have hy := isClosed_ofBinNat ny
    have hc : locallyClosed 0 (ofClaim (projectionSecond nx ny)) = true ∧
        noMeta (ofClaim (projectionSecond nx ny)) = true ∧
        namesOf (ofClaim (projectionSecond nx ny)) = [] ∧
        TCalcSpec.HigherOrder.hoIsNormal (ofClaim (projectionSecond nx ny)) = true ∧
        TCalcSpec.HigherOrder.hoHasText (ofClaim (projectionSecond nx ny)) = false := by
      simp [ofClaim, projectionSecond, locallyClosed, locallyClosedList, noMeta, noMetaList,
        namesOf, namesOfList, TCalcSpec.HigherOrder.hoIsNormal, TCalcSpec.HigherOrder.hoIsNormalList,
        TCalcSpec.HigherOrder.hoHasText, TCalcSpec.HigherOrder.hoHasTextList,
        hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2,
        hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2]
    have hr : SDerivable (MicromathTheory st) []
        (.app "rule-proj2" [ofBinNat nx, ofBinNat ny, ofClaim (projectionSecond nx ny)]) :=
      sder_infer (mem_p2 ⟨1, by decide⟩) (by decide) []
        ⟨_, groundSol [ofBinNat nx, ofBinNat ny], 0, rfl, rfl,
          groundSol_wf (by simp [hx.1, hy.1]) (by simp [hx.2.1, hy.2.1]) (by simp [hx.2.2.1, hy.2.2.1])
            (by simp [hx.2.2.2.1, hy.2.2.2.1]) (by simp [hx.2.2.2.2, hy.2.2.2.2]),
          .nil, by simp [ofClaim, projectionSecond, hoSW, hoSWList, hoSWAppFrom, hoSWKey, groundSol, hoLift]⟩
        (fun _ hm => by cases hm)
    exact sder_infer (mem_p3 ⟨4, by decide⟩) (by decide)
      [.req (.app "bin-wf" [ofBinNat nx]), .req (.app "bin-wf" [ofBinNat ny]),
       .req (.app "rule-proj2" [ofBinNat nx, ofBinNat ny, ofClaim (projectionSecond nx ny)])]
      ⟨_, groundSol [ofBinNat nx, ofBinNat ny, ofClaim (projectionSecond nx ny)], 0, rfl, rfl,
        groundSol_wf (by simp [hx.1, hy.1, hc.1]) (by simp [hx.2.1, hy.2.1, hc.2.1])
          (by simp [hx.2.2.1, hy.2.2.1, hc.2.2.1])
          (by simp [hx.2.2.2.1, hy.2.2.2.1, hc.2.2.2.1])
          (by simp [hx.2.2.2.2, hy.2.2.2.2, hc.2.2.2.2]),
        .cons .atom (.cons .atom (.cons .atom .nil)), rfl⟩
      (fun _ hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact .req (mk_bwf_ofBinNat st nx)
        · exact .req (mk_bwf_ofBinNat st ny)
        · exact .req hr)
  have hev3 : SDerivable (MicromathTheory s2) [] (.app "eval-op" [.app "op-proj1" [b1, b0], c0]) := by
    rw [← hb1, ← hb0, ← hc0]; exact mkP1 s2 1 0
  have st3 : MicromathAdmitStep s2 (.inferFirst (.app "op-proj1" [b1, b0]) (.code 0)) _ :=
    .inferFirst (oldLast := mkNone) (by simp [s2, txUpdate]) (by simp [s2, txUpdate])
      (fun _ h => by simp [s2, s1, s0, txUpdate] at h) hev3
  let s3 := txUpdate s2 [.app "last-thm" [mkOk, mkNone]]
    [.app "slot-val" [.code 0, c0], .app "last-thm" [mkOk, mkSome c0]]
  have hev4 : SDerivable (MicromathTheory s3) [] (.app "eval-op" [.app "op-proj2" [b17, b19], c1]) := by
    rw [← hb17, ← hb19, ← hc1]; exact mkP2 s3 17 19
  have st4 : MicromathAdmitStep s3 (.inferFirst (.app "op-proj2" [b17, b19]) (.code 1)) _ :=
    .inferFirst (oldLast := mkSome c0) (by simp [s3, s2, txUpdate]) (by simp [s3, txUpdate])
      (fun _ h => by simp [s3, s2, s1, s0, txUpdate] at h) hev4
  let s4 := txUpdate s3 [.app "last-thm" [mkOk, mkSome c0]]
    [.app "slot-val" [.code 1, c1], .app "last-thm" [mkOk, mkSome c1]]
  have hev5 : SDerivable (MicromathTheory s4) [] (.app "eval-op" [.app "op-proj1" [b17, b19], c2]) := by
    rw [← hb17, ← hb19, ← hc2]; exact mkP1 s4 17 19
  have st5 : MicromathAdmitStep s4 (.inferFirst (.app "op-proj1" [b17, b19]) (.code 2)) _ :=
    .inferFirst (oldLast := mkSome c1) (by simp [s4, s3, s2, txUpdate]) (by simp [s4, txUpdate])
      (fun _ h => by simp [s4, s3, s2, s1, s0, txUpdate] at h) hev5
  let s5 := txUpdate s4 [.app "last-thm" [mkOk, mkSome c1]]
    [.app "slot-val" [.code 2, c2], .app "last-thm" [mkOk, mkSome c2]]
  -- Step 6: sub1(0, 1, 2, 1) -> slot 3  (yields c3 = ⟨19, 0, 19, 17⟩)
  have hsub1 : SDerivable (MicromathTheory s5) []
      (.app "eval-op" [.app "op-sub1" [mkPair (.code 0) (.code 1), mkPair (.code 2) (.code 1)], c3]) := by
    have hr : SDerivable (MicromathTheory s5) [] (.app "rule-sub1" [c0, c1, c2, c1, c3]) :=
      sder_infer (mem_p2 ⟨3, by decide⟩) (by decide) []
        ⟨_, groundSol [b1, b0, b1, b0, b19, b17, b19, b17, b19], 0, rfl, rfl,
          groundSol_wf (by decide) (by decide) (by decide), .nil, by decide⟩
        (fun _ hm => by cases hm)
    exact sder_infer (mem_p3 ⟨6, by decide⟩) (by decide)
      [.req (.app "slot-read" [.code 0, c0]), .req (.app "slot-read" [.code 1, c1]),
       .req (.app "slot-read" [.code 2, c2]), .req (.app "slot-read" [.code 1, c1]),
       .req (.app "rule-sub1" [c0, c1, c2, c1, c3])]
      ⟨_, groundSol [.code 0, c0, .code 1, c1, .code 2, c2, .code 1, c1, c3], 0, rfl, rfl,
        groundSol_wf (by decide) (by decide) (by decide),
        .cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom .nil)))), rfl⟩
      (fun _ hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl
        · exact .req (mk_sread_live (by decide) (by decide) (by simp [s5, s4, s3, txUpdate]))
        · exact .req (mk_sread_live (by decide) (by decide) (by simp [s5, s4, txUpdate]))
        · exact .req (mk_sread_live (by decide) (by decide) (by simp [s5, txUpdate]))
        · exact .req (mk_sread_live (by decide) (by decide) (by simp [s5, s4, txUpdate]))
        · exact .req hr)
  have st6 : MicromathAdmitStep s5
      (.inferFirst (.app "op-sub1" [mkPair (.code 0) (.code 1), mkPair (.code 2) (.code 1)]) (.code 3)) _ :=
    .inferFirst (oldLast := mkSome c2) (by simp [s5, s4, s3, s2, txUpdate]) (by simp [s5, txUpdate])
      (fun _ h => by simp [s5, s4, s3, s2, s1, s0, txUpdate] at h) hsub1
  let s6 := txUpdate s5 [.app "last-thm" [mkOk, mkSome c2]]
    [.app "slot-val" [.code 3, c3], .app "last-thm" [mkOk, mkSome c3]]
  -- Step 7: sub2(0, 1, 2, 3) -> slot 0 (IN-PLACE OVERWRITE dest == main!)
  have hsub2 : SDerivable (MicromathTheory s6) []
      (.app "eval-op" [.app "op-sub2" [mkPair (.code 0) (.code 1), mkPair (.code 2) (.code 3)], c1]) := by
    have hr : SDerivable (MicromathTheory s6) [] (.app "rule-sub2" [c0, c1, c2, c3, c1]) :=
      sder_infer (mem_p2 ⟨4, by decide⟩) (by decide) []
        ⟨_, groundSol [b1, b0, b1, b0, b19, b17, b19, b17, b19], 0, rfl, rfl,
          groundSol_wf (by decide) (by decide) (by decide), .nil, by decide⟩
        (fun _ hm => by cases hm)
    exact sder_infer (mem_p3 ⟨7, by decide⟩) (by decide)
      [.req (.app "slot-read" [.code 0, c0]), .req (.app "slot-read" [.code 1, c1]),
       .req (.app "slot-read" [.code 2, c2]), .req (.app "slot-read" [.code 3, c3]),
       .req (.app "rule-sub2" [c0, c1, c2, c3, c1])]
      ⟨_, groundSol [.code 0, c0, .code 1, c1, .code 2, c2, .code 3, c3, c1], 0, rfl, rfl,
        groundSol_wf (by decide) (by decide) (by decide),
        .cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom .nil)))), rfl⟩
      (fun _ hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl
        · exact .req (mk_sread_live (by decide) (by decide) (by simp [s6, s5, s4, s3, txUpdate]))
        · exact .req (mk_sread_live (by decide) (by decide) (by simp [s6, s5, s4, txUpdate]))
        · exact .req (mk_sread_live (by decide) (by decide) (by simp [s6, s5, txUpdate]))
        · exact .req (mk_sread_live (by decide) (by decide) (by simp [s6, txUpdate]))
        · exact .req hr)
  have st7 : MicromathAdmitStep s6
      (.inferOver (.app "op-sub2" [mkPair (.code 0) (.code 1), mkPair (.code 2) (.code 3)]) (.code 0)) _ :=
    .inferOver (oldSlot := c0) (oldLast := mkSome c3) (by simp [s6, s5, s4, s3, s2, txUpdate])
      (by simp [s6, s5, s4, s3, txUpdate]) (by simp [s6, txUpdate]) hsub2
  let s7 := txUpdate s6 [.app "slot-val" [.code 0, c0], .app "last-thm" [mkOk, mkSome c3]]
    [.app "slot-val" [.code 0, c1], .app "last-thm" [mkOk, mkSome c1]]
  refine ⟨_, s7, .step (.step (.step (.step (.step (.step (.step .empty st1) st2) st3) st4) st5) st6) st7, ?_⟩
  rw [hc1]
  exact mk_sread_live (by decide) (by decide) (by simp [s7, txUpdate])

/-- **Negative Control 1 (non-canonical binary numeral `(b0 bz)` and zero frontier rejected):** -/
theorem negative_control_noncanonical_bin_and_zero_frontier
    {env : MicromathEnv} {store : TTerm → Prop} (hS : StoreOk env store) :
    ¬ SDerivable (MicromathTheory store) [] (.app "bin-wf" [mkB0 mkBz]) ∧
    (∀ s', ¬ MicromathAdmitStep store (.initWorld mkBz) s') ∧
    (∀ s', ¬ MicromathAdmitStep store (.initWorld (mkB0 mkBz)) s') := by
  refine ⟨?_, ?_, ?_⟩
  · intro hd
    exact CanonBin.not_b0_bz (micromathKernel_sound hS hd)
  · intro s' hst
    cases hst with
    | initWorld _ _ hle =>
        have h : 1 ≤ 0 := micromathKernel_sound hS hle 1 0 .one .zero
        omega
  · intro s' hst
    cases hst with
    | initWorld _ hwf _ =>
        exact CanonBin.not_b0_bz (micromathKernel_sound hS hwf)

/-- **Negative Control 2 (forward operand in `mm/define-first` and `mm/define-over` rejected):**
    When `frontier = 1`, defining with operand `f = 2 > 1` is refused (contrasting with
    `positive_control_sub_in_place_overwrite` where future symbols `17, 19` succeed in
    `proj1`/`proj2`). -/
theorem negative_control_forward_define
    {env : MicromathEnv} {store : TTerm → Prop}
    (hS : StoreOk env store) (hf : env.curFrontier? = some 1)
    {s x y dest : TTerm} :
    (∀ s', ¬ MicromathAdmitStep store (.defineFirst s (ofBinNat 2) x y dest) s') ∧
    (∀ s', ¬ MicromathAdmitStep store (.defineOver s (ofBinNat 2) x y dest) s') := by
  constructor
  · intro s' hst
    cases hst with
    | defineFirst _ hfr _ _ _ _ _ hlef _ _ _ =>
        obtain ⟨_, n, hn, hpEq⟩ := (hS _).mp hfr
        rw [hf, Option.some.injEq] at hn; subst hn
        have h : 2 ≤ 1 :=
          micromathKernel_sound hS hlef 2 1 (canonBin_ofBinNat 2) (hpEq ▸ canonBin_ofBinNat 1)
        omega
  · intro s' hst
    cases hst with
    | defineOver _ hfr _ _ _ _ _ hlef _ _ _ =>
        obtain ⟨_, n, hn, hpEq⟩ := (hS _).mp hfr
        rw [hf, Option.some.injEq] at hn; subst hn
        have h : 2 ≤ 1 :=
          micromathKernel_sound hS hlef 2 1 (canonBin_ofBinNat 2) (hpEq ▸ canonBin_ofBinNat 1)
        omega

/-- **Negative Control 3 (wrong fresh symbol ID rejected in `mm/opaque` and `mm/define-*`):** -/
theorem negative_control_wrong_fresh_symbol
    {env : MicromathEnv} {store : TTerm → Prop} {p k : Nat}
    (hS : StoreOk env store) (hf : env.curFrontier? = some p) (hne : k ≠ p + 1)
    {f x y dest : TTerm} :
    (∀ s', ¬ MicromathAdmitStep store (.opaque (ofBinNat k)) s') ∧
    (∀ s', ¬ MicromathAdmitStep store (.defineFirst (ofBinNat k) f x y dest) s') := by
  constructor
  · intro s' hst
    cases hst with
    | «opaque» _ hfr hsucc =>
        obtain ⟨_, n, hn, hpEq⟩ := (hS _).mp hfr
        rw [hf, Option.some.injEq] at hn; subst hn
        have hsPos := micromathKernel_sound hS hsucc p (hpEq ▸ canonBin_ofBinNat p)
        exact hne ((canonBin_ofBinNat k).unique_val (.pos hsPos))
  · intro s' hst
    cases hst with
    | defineFirst _ hfr _ _ _ _ _ _ _ _ hsucc =>
        obtain ⟨_, n, hn, hpEq⟩ := (hS _).mp hfr
        rw [hf, Option.some.injEq] at hn; subst hn
        have hsPos := micromathKernel_sound hS hsucc p (hpEq ▸ canonBin_ofBinNat p)
        exact hne ((canonBin_ofBinNat k).unique_val (.pos hsPos))

/-- **Negative Control 4 (empty and `opaque`-only proofs yield no verdict):** -/
theorem negative_control_empty_and_opaque_no_verdict
    {initF frontier : Nat} {snapSlots slots : SlotAssoc} {roles : SnapRoles}
    {chDef : Option (TTerm × Symbol × Symbol × Symbol)} {ops : List Instruction}
    {defs : List Claim} {store : TTerm → Prop}
    (hS : StoreOk (.locked initF snapSlots roles chDef frontier slots none ops defs) store)
    {k v : TTerm} :
    ¬ SDerivable (MicromathTheory store) [] (.app "check-verdict" [k, v]) := by
  intro hd
  have hm := micromathKernel_sound hS hd
  obtain ⟨_, _, hbody⟩ := hm
  split at hbody
  · simp [MicromathEnv.lastThm?] at hbody
  · obtain ⟨_, _, _, hlt⟩ := hbody; simp [MicromathEnv.lastThm?] at hlt
  · obtain ⟨_, _, _, _, _, hlt⟩ := hbody; simp [MicromathEnv.lastThm?] at hlt
  · exact hbody

/-- **Negative Control 5 (missing challenge-definition witness blocks `v-prv` and `v-dis`):** -/
theorem negative_control_missing_chdef_blocks_goal
    {initF frontier : Nat} {snapSlots slots : SlotAssoc} {roles : SnapRoles}
    {lastThm : Option Claim} {ops : List Instruction} {defs : List Claim}
    {store : TTerm → Prop}
    (hS : StoreOk (.locked initF snapSlots roles none frontier slots lastThm ops defs) store)
    {k : TTerm} :
    ¬ SDerivable (MicromathTheory store) [] (.app "check-verdict" [k, mkVPrv]) ∧
    ¬ SDerivable (MicromathTheory store) [] (.app "check-verdict" [k, mkVDis]) := by
  constructor
  · intro hd
    obtain ⟨_, _, hfl, _⟩ := micromathKernel_sound hS hd
    simp [MicromathEnv.chDefFlag?] at hfl
  · intro hd
    obtain ⟨_, _, hfl, _⟩ := micromathKernel_sound hS hd
    simp [MicromathEnv.chDefFlag?] at hfl

/-- **Negative Control 6 (`rule/sub1` single-guard mutation rejected):**
    Mutating `subst_v.x` from `0` to `1` (`right.x ≠ left.x`) is refused. -/
theorem negative_control_sub1_guard_mismatch
    {env : MicromathEnv} {store : TTerm → Prop} (hS : StoreOk env store) {c : TTerm} :
    ¬ SDerivable (MicromathTheory store) []
      (.app "rule-sub1" [
        ofClaim ⟨2, 3, 4, 5⟩,
        ofClaim ⟨6, 4, 0, 1⟩,
        ofClaim ⟨7, 5, 1, 1⟩,
        ofClaim ⟨8, 2, 0, 1⟩,
        c]) := by
  intro hd
  have hm := micromathKernel_sound hS hd
  obtain ⟨concl, hsub, _⟩ := hm ⟨2, 3, 4, 5⟩ ⟨6, 4, 0, 1⟩ ⟨7, 5, 1, 1⟩ ⟨8, 2, 0, 1⟩
    rfl rfl rfl rfl
  simp [substitute1?, Substitute1Guard] at hsub

/-- **Negative Control 7 (duplicate non-zero role rejected by `roles-valid`):** -/
theorem negative_control_duplicate_role
    {env : MicromathEnv} {store : TTerm → Prop} (hS : StoreOk env store) :
    ¬ SDerivable (MicromathTheory store) []
      (.app "roles-valid" [ofBinNat 3, ofRoles ⟨2, 2, 3⟩]) := by
  intro hd
  obtain ⟨r, hrs, hrv⟩ := micromathKernel_sound hS hd 3 (canonBin_ofBinNat 3)
  have heq := ofRoles_inj hrs
  subst heq
  exact hrv.trNeFa (by decide) (by decide) rfl

/-- **Negative Control 8 (sharpness of `UniformlyValid` — unbounded future snapshot axiom):**
    Matches `ModelExtension.Controls.pointwise_is_not_uniform`: the claim `⟨2, 0, 0, 1⟩` holds
    pointwise under `ModelExtension.Controls.boolBase` (`Projects boolBase`), yet mentions
    unissued future symbol `2 > initFrontier = 1`. Loading it via `mm/load-axiom`, defining
    `2 := Y(X, Y)` via `mm/define-first`, and applying `sub2` yields `v-inc` (`X = Y(X, Y)`)
    inside `MicromathReachable`, showing that uniform validity (or `Bounded initFrontier`) is
    strictly necessary. -/
theorem negative_control_nonuniform_future_snapshot_axiom :
    Projects ModelExtension.Controls.boolBase ∧
    Holds ModelExtension.Controls.boolBase ⟨2, 0, 0, 1⟩ ∧
    ∃ cmds store, MicromathReachable cmds store ∧
      SDerivable (MicromathTheory store) [] (.app "check-verdict" [mkOk, mkVInc]) := by
  refine ⟨ModelExtension.Controls.boolBase_projects,
    ModelExtension.Controls.pointwise_future_claim, ?_⟩
  let b0 : TTerm := mkBz
  let b1 : TTerm := mkOne
  let b2 : TTerm := mkB0 mkOne
  have hb0 : ofBinNat 0 = b0 := ofBinNat_zero
  have hb1 : ofBinNat 1 = b1 := ofBinNat_one
  have hb2 : ofBinNat 2 = b2 := (CanonBinPos.even .one).ofBinNat_eq
  let cAx : TTerm := mkEq b2 (mkApp b0 b0 b1)
  let cDef : TTerm := mkEq b2 (mkApp b1 b0 b1)
  let cP1 : TTerm := mkEq b0 (mkApp b0 b0 b1)
  let cP2 : TTerm := mkEq b1 (mkApp b1 b0 b1)
  let cInc : TTerm := mkEq b0 (mkApp b1 b0 b1)
  let s0 : TTerm → Prop := fun _ => False
  have st1 : MicromathAdmitStep s0 (.initWorld b1) _ :=
    .initWorld (fun _ h => h) (hb1 ▸ mk_bwf_ofBinNat s0 1) (mk_ble_eq s0 (by decide))
  let s1 := txUpdate s0 [] [.app "frontier" [mkOk, b1]]
  have hcw : SDerivable (MicromathTheory s1) [] (.app "claim-wf" [cAx]) :=
    sder_infer (mem_p3 ⟨2, by decide⟩) (by decide)
      [.req (.app "bin-wf" [b2]), .req (.app "bin-wf" [b0]),
       .req (.app "bin-wf" [b0]), .req (.app "bin-wf" [b1])]
      ⟨_, groundSol [b2, b0, b0, b1], 0, rfl, rfl,
        groundSol_wf (by decide) (by decide) (by decide),
        .cons .atom (.cons .atom (.cons .atom (.cons .atom .nil))), by decide⟩
      (fun _ hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · exact .req (hb2 ▸ mk_bwf_ofBinNat s1 2)
        · exact .req (hb0 ▸ mk_bwf_ofBinNat s1 0)
        · exact .req (hb0 ▸ mk_bwf_ofBinNat s1 0)
        · exact .req (hb1 ▸ mk_bwf_ofBinNat s1 1))
  have st2 : MicromathAdmitStep s1 (.loadAxiom (.code 0) cAx) _ :=
    .loadAxiom (fval := b1) (by simp [s1, txUpdate])
      (fun _ h => by simp [s1, s0, txUpdate] at h)
      (fun _ h => by simp [s1, s0, txUpdate] at h) hcw
  let s2 := txUpdate s1 [] [.app "slot-val" [.code 0, cAx]]
  have hrol : SDerivable (MicromathTheory s2) [] (.app "roles-valid" [b1, mkRoles mkBz mkBz mkBz]) := by
    have hro : SDerivable (MicromathTheory s2) [] (.app "role-ok" [b1, mkBz]) :=
      sder_infer (mem_p3 ⟨8, by decide⟩) (by decide) []
        ⟨_, groundSol [b1], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide), .nil, rfl⟩
        (fun _ hm => by cases hm)
    have hod : SDerivable (MicromathTheory s2) [] (.app "opt-distinct" [mkBz, mkBz]) :=
      sder_infer (mem_p4 ⟨16, by decide⟩) (by decide) []
        ⟨_, groundSol [mkBz], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide), .nil, rfl⟩
        (fun _ hm => by cases hm)
    exact sder_infer (mem_p3 ⟨10, by decide⟩) (by decide)
      [.req (.app "role-ok" [b1, mkBz]), .req (.app "role-ok" [b1, mkBz]),
       .req (.app "role-ok" [b1, mkBz]), .req (.app "opt-distinct" [mkBz, mkBz]),
       .req (.app "opt-distinct" [mkBz, mkBz]), .req (.app "opt-distinct" [mkBz, mkBz])]
      ⟨_, groundSol [b1, mkBz, mkBz, mkBz], 0, rfl, rfl,
        groundSol_wf (by decide) (by decide) (by decide),
        .cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom .nil))))), rfl⟩
      (fun _ hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> exact .req ‹_›)
  have hchd : SDerivable (MicromathTheory s2) []
      (.app "check-ch-def" [mkRoles mkBz mkBz mkBz, mkNone, mkFf]) :=
    sder_infer (mem_p3 ⟨11, by decide⟩) (by decide) []
      ⟨_, groundSol [mkRoles mkBz mkBz mkBz], 0, rfl, rfl,
        groundSol_wf (by decide) (by decide) (by decide), .nil, rfl⟩
      (fun _ hm => by cases hm)
  have st3 : MicromathAdmitStep s2 (.lockSnapshot (mkRoles mkBz mkBz mkBz) mkNone) _ :=
    .lockSnapshot (by simp [s2, s1, txUpdate])
      (fun _ h => by simp [s2, s1, s0, txUpdate] at h) hrol hchd
  let s3 := txUpdate s2 []
    [.app "snapshot-locked" [mkOk, mkOk], .app "snap-roles" [mkOk, mkRoles mkBz mkBz mkBz],
     .app "challenge-def" [mkOk, mkFf], .app "last-thm" [mkOk, mkNone]]
  -- Define 2 := Y(X, Y) in slot 1
  have hle01 : SDerivable (MicromathTheory s3) [] (.app "bin-le" [b0, b1]) := by
    have hlt01 : SDerivable (MicromathTheory s3) [] (.app "bin-lt" [b0, b1]) :=
      sder_infer (mem_p4 ⟨9, by decide⟩) (by decide) []
        ⟨_, groundSol [mkBz], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide),
          .nil, by decide⟩
        (fun _ hm => by cases hm)
    exact sder_infer (mem_p4 ⟨15, by decide⟩) (by decide) [.req (.app "bin-lt" [b0, b1])]
      ⟨_, groundSol [b0, b1], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide),
        .cons (.neq (by decide)) (.cons .atom .nil), rfl⟩
      (fun _ hm => by simp only [List.mem_singleton] at hm; subst hm; exact .req hlt01)
  have hsucc12 : SDerivable (MicromathTheory s3) [] (.app "bin-succ" [b1, b2]) := by
    have hs01 : SDerivable (MicromathTheory s3) [] (.app "bin-succ" [mkBz, mkOne]) :=
      sder_infer (mem_p4 ⟨5, by decide⟩) (by decide) []
        ⟨_, groundSol [], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide), .nil, rfl⟩
        (fun _ hm => by cases hm)
    exact sder_infer (mem_p4 ⟨7, by decide⟩) (by decide) [.req (.app "bin-succ" [mkBz, mkOne])]
      ⟨_, groundSol [mkBz, mkOne], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide),
        .cons .atom .nil, by decide⟩
      (fun _ hm => by simp only [List.mem_singleton] at hm; subst hm; exact .req hs01)
  have st4 : MicromathAdmitStep s3 (.defineFirst b2 b1 b0 b1 (.code 1)) _ :=
    .defineFirst (p := b1) (oldLast := mkNone) (by simp [s3, txUpdate]) (by simp [s3, s2, s1, txUpdate])
      (by simp [s3, txUpdate]) (fun _ h => by simp [s3, s2, s1, s0, txUpdate] at h)
      (hb1 ▸ mk_bwf_ofBinNat s3 1) (hb0 ▸ mk_bwf_ofBinNat s3 0) (hb1 ▸ mk_bwf_ofBinNat s3 1)
      (mk_ble_eq s3 (by decide)) hle01 (mk_ble_eq s3 (by decide)) hsucc12
  let s4 := txUpdate s3 [.app "frontier" [mkOk, b1], .app "last-thm" [mkOk, mkNone]]
    [.app "frontier" [mkOk, b2], .app "slot-val" [.code 1, mkEq b2 (mkApp b1 b0 b1)],
     .app "last-thm" [mkOk, mkSome (mkEq b2 (mkApp b1 b0 b1))]]
  -- slot 2 := proj1(0, 1) = ⟨0, 0, 0, 1⟩
  have hp1 : SDerivable (MicromathTheory s4) [] (.app "eval-op" [.app "op-proj1" [b0, b1], cP1]) := by
    have hr : SDerivable (MicromathTheory s4) [] (.app "rule-proj1" [b0, b1, cP1]) :=
      sder_infer (mem_p2 ⟨0, by decide⟩) (by decide) []
        ⟨_, groundSol [b0, b1], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide),
          .nil, by decide⟩
        (fun _ hm => by cases hm)
    exact sder_infer (mem_p3 ⟨3, by decide⟩) (by decide)
      [.req (.app "bin-wf" [b0]), .req (.app "bin-wf" [b1]), .req (.app "rule-proj1" [b0, b1, cP1])]
      ⟨_, groundSol [b0, b1, cP1], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide),
        .cons .atom (.cons .atom (.cons .atom .nil)), rfl⟩
      (fun _ hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact .req (hb0 ▸ mk_bwf_ofBinNat s4 0)
        · exact .req (hb1 ▸ mk_bwf_ofBinNat s4 1)
        · exact .req hr)
  have st5 : MicromathAdmitStep s4 (.inferFirst (.app "op-proj1" [b0, b1]) (.code 2)) _ :=
    .inferFirst (oldLast := mkSome (mkEq b2 (mkApp b1 b0 b1))) (by simp [s4, s3, txUpdate]) (by simp [s4, txUpdate])
      (fun _ h => by simp [s4, s3, s2, s1, s0, txUpdate] at h) hp1
  let s5 := txUpdate s4 [.app "last-thm" [mkOk, mkSome (mkEq b2 (mkApp b1 b0 b1))]]
    [.app "slot-val" [.code 2, cP1], .app "last-thm" [mkOk, mkSome cP1]]
  -- slot 3 := proj2(0, 1) = ⟨1, 1, 0, 1⟩
  have hp2 : SDerivable (MicromathTheory s5) [] (.app "eval-op" [.app "op-proj2" [b0, b1], cP2]) := by
    have hr : SDerivable (MicromathTheory s5) [] (.app "rule-proj2" [b0, b1, cP2]) :=
      sder_infer (mem_p2 ⟨1, by decide⟩) (by decide) []
        ⟨_, groundSol [b0, b1], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide),
          .nil, by decide⟩
        (fun _ hm => by cases hm)
    exact sder_infer (mem_p3 ⟨4, by decide⟩) (by decide)
      [.req (.app "bin-wf" [b0]), .req (.app "bin-wf" [b1]), .req (.app "rule-proj2" [b0, b1, cP2])]
      ⟨_, groundSol [b0, b1, cP2], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide),
        .cons .atom (.cons .atom (.cons .atom .nil)), rfl⟩
      (fun _ hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact .req (hb0 ▸ mk_bwf_ofBinNat s5 0)
        · exact .req (hb1 ▸ mk_bwf_ofBinNat s5 1)
        · exact .req hr)
  have st6 : MicromathAdmitStep s5 (.inferFirst (.app "op-proj2" [b0, b1]) (.code 3)) _ :=
    .inferFirst (oldLast := mkSome cP1) (by simp [s5, s4, s3, txUpdate]) (by simp [s5, txUpdate])
      (fun _ h => by simp [s5, s4, s3, s2, s1, s0, txUpdate] at h) hp2
  let s6 := txUpdate s5 [.app "last-thm" [mkOk, mkSome cP1]]
    [.app "slot-val" [.code 3, cP2], .app "last-thm" [mkOk, mkSome cP2]]
  -- slot 4 := sub2(slot 0 = ⟨2,0,0,1⟩, slot 2 = ⟨0,0,0,1⟩, slot 3 = ⟨1,1,0,1⟩, slot 2 = ⟨0,0,0,1⟩)
  -- Wait: sub1(slot 1 = ⟨2,1,0,1⟩, slot 2 = ⟨0,0,0,1⟩, slot 3 = ⟨1,1,0,1⟩, ⟨0,2,0,1⟩) -> ⟨0,1,0,1⟩!
  -- First derive ⟨0, 2, 0, 1⟩ via sub2(slot 0 = ⟨2,0,0,1⟩, slot 2, slot 3, slot 2):
  let c02 : TTerm := mkEq b0 (mkApp b2 b0 b1)
  have hsub2 : SDerivable (MicromathTheory s6) []
      (.app "eval-op" [.app "op-sub2" [mkPair (.code 0) (.code 2), mkPair (.code 3) (.code 2)], c02]) := by
    have hr : SDerivable (MicromathTheory s6) [] (.app "rule-sub2" [cAx, cP1, cP2, cP1, c02]) :=
      sder_infer (mem_p2 ⟨4, by decide⟩) (by decide) []
        ⟨_, groundSol [b2, b0, b0, b1, b0, b0, b1, b1, b0], 0, rfl, rfl,
          groundSol_wf (by decide) (by decide) (by decide), .nil, by decide⟩
        (fun _ hm => by cases hm)
    exact sder_infer (mem_p3 ⟨7, by decide⟩) (by decide)
      [.req (.app "slot-read" [.code 0, cAx]), .req (.app "slot-read" [.code 2, cP1]),
       .req (.app "slot-read" [.code 3, cP2]), .req (.app "slot-read" [.code 2, cP1]),
       .req (.app "rule-sub2" [cAx, cP1, cP2, cP1, c02])]
      ⟨_, groundSol [.code 0, cAx, .code 2, cP1, .code 3, cP2, .code 2, cP1, c02], 0, rfl, rfl,
        groundSol_wf (by decide) (by decide) (by decide),
        .cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom .nil)))), rfl⟩
      (fun _ hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl
        · exact .req (mk_sread_live (by decide) (by decide) (by simp [s6, s5, s4, s3, s2, txUpdate]))
        · exact .req (mk_sread_live (by decide) (by decide) (by simp [s6, s5, txUpdate]))
        · exact .req (mk_sread_live (by decide) (by decide) (by simp [s6, txUpdate]))
        · exact .req (mk_sread_live (by decide) (by decide) (by simp [s6, s5, txUpdate]))
        · exact .req hr)
  have st7 : MicromathAdmitStep s6
      (.inferFirst (.app "op-sub2" [mkPair (.code 0) (.code 2), mkPair (.code 3) (.code 2)]) (.code 4)) _ :=
    .inferFirst (oldLast := mkSome cP2) (by simp [s6, s5, s4, s3, txUpdate]) (by simp [s6, txUpdate])
      (fun _ h => by simp [s6, s5, s4, s3, s2, s1, s0, txUpdate] at h) hsub2
  let s7 := txUpdate s6 [.app "last-thm" [mkOk, mkSome cP2]]
    [.app "slot-val" [.code 4, c02], .app "last-thm" [mkOk, mkSome c02]]
  -- Now sub1(slot 1 = ⟨2,1,0,1⟩, slot 2 = ⟨0,0,0,1⟩, slot 3 = ⟨1,1,0,1⟩, slot 4 = ⟨0,2,0,1⟩) = ⟨0,1,0,1⟩!
  have hcDefEq : mkEq b2 (mkApp b1 b0 b1) = cDef := rfl
  have hsub1 : SDerivable (MicromathTheory s7) []
      (.app "eval-op" [.app "op-sub1" [mkPair (.code 1) (.code 2), mkPair (.code 3) (.code 4)], cInc]) := by
    have hr : SDerivable (MicromathTheory s7) [] (.app "rule-sub1" [cDef, cP1, cP2, c02, cInc]) :=
      sder_infer (mem_p2 ⟨3, by decide⟩) (by decide) []
        ⟨_, groundSol [b2, b1, b0, b1, b0, b0, b1, b1, b0], 0, rfl, rfl,
          groundSol_wf (by decide) (by decide) (by decide), .nil, by decide⟩
        (fun _ hm => by cases hm)
    exact sder_infer (mem_p3 ⟨6, by decide⟩) (by decide)
      [.req (.app "slot-read" [.code 1, cDef]), .req (.app "slot-read" [.code 2, cP1]),
       .req (.app "slot-read" [.code 3, cP2]), .req (.app "slot-read" [.code 4, c02]),
       .req (.app "rule-sub1" [cDef, cP1, cP2, c02, cInc])]
      ⟨_, groundSol [.code 1, cDef, .code 2, cP1, .code 3, cP2, .code 4, c02, cInc], 0, rfl, rfl,
        groundSol_wf (by decide) (by decide) (by decide),
        .cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom .nil)))), rfl⟩
      (fun _ hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl
        · exact .req (mk_sread_live (by decide) (by decide)
            (by rw [← hcDefEq]; simp [s7, s6, s5, s4, txUpdate]))
        · exact .req (mk_sread_live (by decide) (by decide) (by simp [s7, s6, s5, txUpdate]))
        · exact .req (mk_sread_live (by decide) (by decide) (by simp [s7, s6, txUpdate]))
        · exact .req (mk_sread_live (by decide) (by decide) (by simp [s7, txUpdate]))
        · exact .req hr)
  have st8 : MicromathAdmitStep s7
      (.inferFirst (.app "op-sub1" [mkPair (.code 1) (.code 2), mkPair (.code 3) (.code 4)]) (.code 5)) _ :=
    .inferFirst (oldLast := mkSome c02) (by simp [s7, s6, s5, s4, s3, txUpdate]) (by simp [s7, txUpdate])
      (fun _ h => by simp [s7, s6, s5, s4, s3, s2, s1, s0, txUpdate] at h) hsub1
  let s8 := txUpdate s7 [.app "last-thm" [mkOk, mkSome c02]]
    [.app "slot-val" [.code 5, cInc], .app "last-thm" [mkOk, mkSome cInc]]
  refine ⟨_, s8,
    .step (.step (.step (.step (.step (.step (.step (.step .empty st1) st2) st3) st4) st5) st6) st7) st8, ?_⟩
  exact sder_infer (mem_p3 ⟨13, by decide⟩) (by decide)
    [.req (.app "snapshot-locked" [mkOk, mkOk]), .req (.app "last-thm" [mkOk, mkSome cInc])]
    ⟨_, groundSol [mkOk], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide),
      .cons .atom (.cons .atom .nil), by decide⟩
    (fun _ hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact .req (SDerivable.rule (MicromathTheory.storeFact (by simp [s8, s7, s6, s5, s4, s3, txUpdate])) (fun _ h => nomatch h))
      · exact .req (SDerivable.rule (MicromathTheory.storeFact (by simp [s8, txUpdate])) (fun _ h => nomatch h)))

/-- **Positive Control 2 (challenge proven after in-place overwrite of challenge-def witness):**
    Exercises `mm/init-world` (`frontier = 4`), `mm/load-axiom` (`slot 0 := ⟨4, 2, 0, 1⟩`),
    `mm/lock-snapshot` with non-zero pairwise-distinct roles `(truth=2, falsity=3, challenge=4)`
    and `chdef/some` witness `slot 0`, `eval/refl`, and `mm/infer-over` overwriting `slot 0`
    in place with `sub2` yielding `⟨2, 4, 0, 1⟩`, then derives `check-verdict ok v-prv`. -/
theorem positive_control_challenge_proven_after_def_overwrite :
    ∃ cmds store, MicromathReachable cmds store ∧
      SDerivable (MicromathTheory store) [] (.app "check-verdict" [mkOk, mkVPrv]) := by
  let b0 : TTerm := mkBz
  let b1 : TTerm := mkOne
  let b2 : TTerm := mkB0 mkOne
  let b3 : TTerm := mkB1 mkOne
  let b4 : TTerm := mkB0 (mkB0 mkOne)
  have hb0 : ofBinNat 0 = b0 := ofBinNat_zero
  have hb1 : ofBinNat 1 = b1 := ofBinNat_one
  have hb2 : ofBinNat 2 = b2 := (CanonBinPos.even .one).ofBinNat_eq
  have hb3 : ofBinNat 3 = b3 := (CanonBinPos.odd .one).ofBinNat_eq
  have hb4 : ofBinNat 4 = b4 := (CanonBinPos.even (.even .one)).ofBinNat_eq
  let rs : TTerm := mkRoles b2 b3 b4
  let cDef : TTerm := mkEq b4 (mkApp b2 b0 b1)
  let cP1 : TTerm := mkEq b0 (mkApp b0 b0 b1)
  let cP2 : TTerm := mkEq b1 (mkApp b1 b0 b1)
  let cR2 : TTerm := mkEq b2 (mkApp b2 b0 b1)
  let cGoal : TTerm := mkEq b2 (mkApp b4 b0 b1)
  have mkLt01 : ∀ st, SDerivable (MicromathTheory st) [] (.app "bin-lt" [b0, b1]) := fun st =>
    sder_infer (mem_p4 ⟨9, by decide⟩) (by decide) []
      ⟨_, groundSol [mkBz], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide), .nil, rfl⟩
      (fun _ h => nomatch h)
  have mkLt02 : ∀ st, SDerivable (MicromathTheory st) [] (.app "bin-lt" [b0, b2]) := fun st =>
    sder_infer (mem_p4 ⟨8, by decide⟩) (by decide) []
      ⟨_, groundSol [mkOne], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide), .nil, rfl⟩
      (fun _ h => nomatch h)
  have mkLt04 : ∀ st, SDerivable (MicromathTheory st) [] (.app "bin-lt" [b0, b4]) := fun st =>
    sder_infer (mem_p4 ⟨8, by decide⟩) (by decide) []
      ⟨_, groundSol [b2], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide), .nil, rfl⟩
      (fun _ h => nomatch h)
  have mkLt12 : ∀ st, SDerivable (MicromathTheory st) [] (.app "bin-lt" [b1, b2]) := fun st =>
    sder_infer (mem_p4 ⟨13, by decide⟩) (by decide) [.req (.app "bin-lt" [b0, b1])]
      ⟨_, groundSol [b0, b1], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide),
        .cons .atom .nil, rfl⟩
      (fun _ hm => by simp only [List.mem_singleton] at hm; subst hm; exact .req (mkLt01 st))
  have mkLt13 : ∀ st, SDerivable (MicromathTheory st) [] (.app "bin-lt" [b1, b3]) := fun st =>
    sder_infer (mem_p4 ⟨11, by decide⟩) (by decide) [.req (.app "bin-lt" [b0, b1])]
      ⟨_, groundSol [b0, b1], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide),
        .cons .atom .nil, rfl⟩
      (fun _ hm => by simp only [List.mem_singleton] at hm; subst hm; exact .req (mkLt01 st))
  have mkLt14 : ∀ st, SDerivable (MicromathTheory st) [] (.app "bin-lt" [b1, b4]) := fun st =>
    sder_infer (mem_p4 ⟨13, by decide⟩) (by decide) [.req (.app "bin-lt" [b0, b2])]
      ⟨_, groundSol [b0, b2], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide),
        .cons .atom .nil, rfl⟩
      (fun _ hm => by simp only [List.mem_singleton] at hm; subst hm; exact .req (mkLt02 st))
  have mkLt24 : ∀ st, SDerivable (MicromathTheory st) [] (.app "bin-lt" [b2, b4]) := fun st =>
    sder_infer (mem_p4 ⟨10, by decide⟩) (by decide) [.req (.app "bin-lt" [b1, b2])]
      ⟨_, groundSol [b1, b2], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide),
        .cons .atom .nil, rfl⟩
      (fun _ hm => by simp only [List.mem_singleton] at hm; subst hm; exact .req (mkLt12 st))
  have mkLt34 : ∀ st, SDerivable (MicromathTheory st) [] (.app "bin-lt" [b3, b4]) := fun st =>
    sder_infer (mem_p4 ⟨13, by decide⟩) (by decide) [.req (.app "bin-lt" [b1, b2])]
      ⟨_, groundSol [b1, b2], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide),
        .cons .atom .nil, rfl⟩
      (fun _ hm => by simp only [List.mem_singleton] at hm; subst hm; exact .req (mkLt12 st))
  have mkLeLt : ∀ st x y, locallyClosed 0 x = true → noMeta x = true → namesOf x = [] →
      TCalcSpec.HigherOrder.hoIsNormal x = true → TCalcSpec.HigherOrder.hoHasText x = false →
      locallyClosed 0 y = true → noMeta y = true → namesOf y = [] →
      TCalcSpec.HigherOrder.hoIsNormal y = true → TCalcSpec.HigherOrder.hoHasText y = false →
      x ≠ y →
      SDerivable (MicromathTheory st) [] (.app "bin-lt" [x, y]) →
      SDerivable (MicromathTheory st) [] (.app "bin-le" [x, y]) :=
    fun st x y lx nx nx' hnox htx ly ny ny' hnoy hty hne hlt =>
      sder_infer (mem_p4 ⟨15, by decide⟩) (by decide) [.req (.app "bin-lt" [x, y])]
        ⟨_, groundSol [x, y], 0, rfl, rfl,
          groundSol_wf (by simp [lx, ly]) (by simp [nx, ny]) (by simp [nx', ny'])
            (by simp [hnox, hnoy]) (by simp [htx, hty]),
          .cons (.neq (by
            have hx : hoSW (hoMaskWilds (micromathRulesPart4[15]).isWild (groundSol [x, y])) 0 (.loc 0) = x := by
              simp [hoSW, hoSWKey, hoMaskWilds, PaperRule.isWild, isWildName, micromathRulesPart4, groundSol, hoLift]
            have hy : hoSW (hoMaskWilds (micromathRulesPart4[15]).isWild (groundSol [x, y])) 0 (.loc 1) = y := by
              simp [hoSW, hoSWKey, hoMaskWilds, PaperRule.isWild, isWildName, micromathRulesPart4, groundSol, hoLift]
            change hoDiffers 0 plainHOState [] _ _ = true
            rw [hx, hy]
            exact hoDiffers_of_ne_ground hne
              (hoHasUnknown_false_of_noMeta _ nx) (hoHasUnknown_false_of_noMeta _ ny)))
            (.cons .atom .nil),
          by simp [hoSW, hoSWList, hoSWAppFrom, hoSWKey, groundSol, hoLift]⟩
        (fun _ hm => by simp only [List.mem_singleton] at hm; subst hm; exact .req hlt)
  let s0 : TTerm → Prop := fun _ => False
  have st1 : MicromathAdmitStep s0 (.initWorld b4) _ :=
    .initWorld (fun _ h => h) (hb4 ▸ mk_bwf_ofBinNat s0 4)
      (mkLeLt s0 b1 b4 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (mkLt14 s0))
  let s1 := txUpdate s0 [] [.app "frontier" [mkOk, b4]]
  have hcw : SDerivable (MicromathTheory s1) [] (.app "claim-wf" [cDef]) :=
    sder_infer (mem_p3 ⟨2, by decide⟩) (by decide)
      [.req (.app "bin-wf" [b4]), .req (.app "bin-wf" [b2]),
       .req (.app "bin-wf" [b0]), .req (.app "bin-wf" [b1])]
      ⟨_, groundSol [b4, b2, b0, b1], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide),
        .cons .atom (.cons .atom (.cons .atom (.cons .atom .nil))), rfl⟩
      (fun _ hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · exact .req (hb4 ▸ mk_bwf_ofBinNat s1 4)
        · exact .req (hb2 ▸ mk_bwf_ofBinNat s1 2)
        · exact .req (hb0 ▸ mk_bwf_ofBinNat s1 0)
        · exact .req (hb1 ▸ mk_bwf_ofBinNat s1 1))
  have st2 : MicromathAdmitStep s1 (.loadAxiom (.code 0) cDef) _ :=
    .loadAxiom (fval := b4) (by simp [s1, txUpdate])
      (fun _ h => by simp [s1, s0, txUpdate] at h)
      (fun _ h => by simp [s1, s0, txUpdate] at h) hcw
  let s2 := txUpdate s1 [] [.app "slot-val" [.code 0, cDef]]
  have hro2 : SDerivable (MicromathTheory s2) [] (.app "role-ok" [b4, b2]) :=
    sder_infer (mem_p3 ⟨9, by decide⟩) (by decide)
      [.req (.app "bin-wf" [b2]), .req (.app "bin-lt" [b1, b2]), .req (.app "bin-le" [b2, b4])]
      ⟨_, groundSol [b2, b4], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide),
        .cons .atom (.cons .atom (.cons .atom .nil)), rfl⟩
      (fun _ hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact .req (hb2 ▸ mk_bwf_ofBinNat s2 2)
        · exact .req (mkLt12 s2)
        · exact .req (mkLeLt s2 b2 b4 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (mkLt24 s2)))
  have hro3 : SDerivable (MicromathTheory s2) [] (.app "role-ok" [b4, b3]) :=
    sder_infer (mem_p3 ⟨9, by decide⟩) (by decide)
      [.req (.app "bin-wf" [b3]), .req (.app "bin-lt" [b1, b3]), .req (.app "bin-le" [b3, b4])]
      ⟨_, groundSol [b3, b4], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide),
        .cons .atom (.cons .atom (.cons .atom .nil)), rfl⟩
      (fun _ hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact .req (hb3 ▸ mk_bwf_ofBinNat s2 3)
        · exact .req (mkLt13 s2)
        · exact .req (mkLeLt s2 b3 b4 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (mkLt34 s2)))
  have hro4 : SDerivable (MicromathTheory s2) [] (.app "role-ok" [b4, b4]) :=
    sder_infer (mem_p3 ⟨9, by decide⟩) (by decide)
      [.req (.app "bin-wf" [b4]), .req (.app "bin-lt" [b1, b4]), .req (.app "bin-le" [b4, b4])]
      ⟨_, groundSol [b4, b4], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide),
        .cons .atom (.cons .atom (.cons .atom .nil)), rfl⟩
      (fun _ hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact .req (hb4 ▸ mk_bwf_ofBinNat s2 4)
        · exact .req (mkLt14 s2)
        · exact .req (mk_ble_eq s2 (by decide)))
  have hod23 : SDerivable (MicromathTheory s2) [] (.app "opt-distinct" [b2, b3]) :=
    sder_infer (mem_p4 ⟨18, by decide⟩) (by decide) []
      ⟨_, groundSol [b2, b3], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide),
        .cons (.neq (by decide)) (.cons (.neq (by decide)) (.cons (.neq (by decide)) .nil)), rfl⟩
      (fun _ h => nomatch h)
  have hod24 : SDerivable (MicromathTheory s2) [] (.app "opt-distinct" [b2, b4]) :=
    sder_infer (mem_p4 ⟨18, by decide⟩) (by decide) []
      ⟨_, groundSol [b2, b4], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide),
        .cons (.neq (by decide)) (.cons (.neq (by decide)) (.cons (.neq (by decide)) .nil)), rfl⟩
      (fun _ h => nomatch h)
  have hod34 : SDerivable (MicromathTheory s2) [] (.app "opt-distinct" [b3, b4]) :=
    sder_infer (mem_p4 ⟨18, by decide⟩) (by decide) []
      ⟨_, groundSol [b3, b4], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide),
        .cons (.neq (by decide)) (.cons (.neq (by decide)) (.cons (.neq (by decide)) .nil)), rfl⟩
      (fun _ h => nomatch h)
  have hrol : SDerivable (MicromathTheory s2) [] (.app "roles-valid" [b4, rs]) :=
    sder_infer (mem_p3 ⟨10, by decide⟩) (by decide)
      [.req (.app "role-ok" [b4, b2]), .req (.app "role-ok" [b4, b3]),
       .req (.app "role-ok" [b4, b4]), .req (.app "opt-distinct" [b2, b3]),
       .req (.app "opt-distinct" [b2, b4]), .req (.app "opt-distinct" [b3, b4])]
      ⟨_, groundSol [b4, b2, b3, b4], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide),
        .cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom .nil))))), rfl⟩
      (fun _ hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> exact .req ‹_›)
  have hchd : SDerivable (MicromathTheory s2) []
      (.app "check-ch-def" [rs, mkSome (.code 0), mkTt]) :=
    sder_infer (mem_p3 ⟨12, by decide⟩) (by decide)
      [.req (.app "slot-read" [.code 0, cDef]),
       .req (.app "bin-lt" [b2, b4]), .req (.app "bin-lt" [b0, b4]), .req (.app "bin-lt" [b1, b4])]
      ⟨_, groundSol [b2, b3, b4, .code 0, b2, b0, b1], 0, rfl, rfl,
        groundSol_wf (by decide) (by decide) (by decide),
        .cons (.neq (by decide)) (.cons (.neq (by decide)) (.cons (.neq (by decide))
          (.cons .atom (.cons .atom (.cons .atom (.cons .atom .nil)))))), rfl⟩
      (fun _ hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · exact .req (mk_sread_live (by decide) (by decide) (by simp [s2, txUpdate]))
        · exact .req (mkLt24 s2)
        · exact .req (mkLt04 s2)
        · exact .req (mkLt14 s2))
  have st3 : MicromathAdmitStep s2 (.lockSnapshot rs (mkSome (.code 0))) _ :=
    .lockSnapshot (by simp [s2, s1, txUpdate])
      (fun _ h => by simp [s2, s1, s0, txUpdate] at h) hrol hchd
  let s3 := txUpdate s2 []
    [.app "snapshot-locked" [mkOk, mkOk], .app "snap-roles" [mkOk, rs],
     .app "challenge-def" [mkOk, mkTt], .app "last-thm" [mkOk, mkNone]]
  -- slot 1 := proj1(0, 1), slot 2 := proj2(0, 1), slot 3 := refl(2)
  have hp1 : SDerivable (MicromathTheory s3) [] (.app "eval-op" [.app "op-proj1" [b0, b1], cP1]) :=
    sder_infer (mem_p3 ⟨3, by decide⟩) (by decide)
      [.req (.app "bin-wf" [b0]), .req (.app "bin-wf" [b1]), .req (.app "rule-proj1" [b0, b1, cP1])]
      ⟨_, groundSol [b0, b1, cP1], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide),
        .cons .atom (.cons .atom (.cons .atom .nil)), rfl⟩
      (fun _ hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact .req (hb0 ▸ mk_bwf_ofBinNat s3 0)
        · exact .req (hb1 ▸ mk_bwf_ofBinNat s3 1)
        · exact .req (sder_infer (mem_p2 ⟨0, by decide⟩) (by decide) []
            ⟨_, groundSol [b0, b1], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide), .nil, rfl⟩
            (fun _ h => nomatch h)))
  have st4 : MicromathAdmitStep s3 (.inferFirst (.app "op-proj1" [b0, b1]) (.code 1)) _ :=
    .inferFirst (oldLast := mkNone) (by simp [s3, txUpdate]) (by simp [s3, txUpdate])
      (fun _ h => by simp [s3, s2, s1, s0, txUpdate] at h) hp1
  let s4 := txUpdate s3 [.app "last-thm" [mkOk, mkNone]]
    [.app "slot-val" [.code 1, cP1], .app "last-thm" [mkOk, mkSome cP1]]
  have hp2 : SDerivable (MicromathTheory s4) [] (.app "eval-op" [.app "op-proj2" [b0, b1], cP2]) :=
    sder_infer (mem_p3 ⟨4, by decide⟩) (by decide)
      [.req (.app "bin-wf" [b0]), .req (.app "bin-wf" [b1]), .req (.app "rule-proj2" [b0, b1, cP2])]
      ⟨_, groundSol [b0, b1, cP2], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide),
        .cons .atom (.cons .atom (.cons .atom .nil)), rfl⟩
      (fun _ hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact .req (hb0 ▸ mk_bwf_ofBinNat s4 0)
        · exact .req (hb1 ▸ mk_bwf_ofBinNat s4 1)
        · exact .req (sder_infer (mem_p2 ⟨1, by decide⟩) (by decide) []
            ⟨_, groundSol [b0, b1], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide), .nil, rfl⟩
            (fun _ h => nomatch h)))
  have st5 : MicromathAdmitStep s4 (.inferFirst (.app "op-proj2" [b0, b1]) (.code 2)) _ :=
    .inferFirst (oldLast := mkSome cP1) (by simp [s4, s3, txUpdate]) (by simp [s4, txUpdate])
      (fun _ h => by simp [s4, s3, s2, s1, s0, txUpdate] at h) hp2
  let s5 := txUpdate s4 [.app "last-thm" [mkOk, mkSome cP1]]
    [.app "slot-val" [.code 2, cP2], .app "last-thm" [mkOk, mkSome cP2]]
  have hr2 : SDerivable (MicromathTheory s5) [] (.app "eval-op" [.app "op-refl" [b2], cR2]) :=
    sder_infer (mem_p3 ⟨5, by decide⟩) (by decide)
      [.req (.app "bin-wf" [b2]), .req (.app "rule-refl" [b2, cR2])]
      ⟨_, groundSol [b2, cR2], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide),
        .cons .atom (.cons .atom .nil), rfl⟩
      (fun _ hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact .req (hb2 ▸ mk_bwf_ofBinNat s5 2)
        · exact .req (sder_infer (mem_p2 ⟨2, by decide⟩) (by decide) []
            ⟨_, groundSol [b2], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide), .nil, rfl⟩
            (fun _ h => nomatch h)))
  have st6 : MicromathAdmitStep s5 (.inferFirst (.app "op-refl" [b2]) (.code 3)) _ :=
    .inferFirst (oldLast := mkSome cP2) (by simp [s5, s4, s3, txUpdate]) (by simp [s5, txUpdate])
      (fun _ h => by simp [s5, s4, s3, s2, s1, s0, txUpdate] at h) hr2
  let s6 := txUpdate s5 [.app "last-thm" [mkOk, mkSome cP2]]
    [.app "slot-val" [.code 3, cR2], .app "last-thm" [mkOk, mkSome cR2]]
  -- Overwrite challenge-def witness slot 0 IN PLACE via sub2(0, 1, 2, 3) -> slot 0 = ⟨2, 4, 0, 1⟩!
  have hsub2 : SDerivable (MicromathTheory s6) []
      (.app "eval-op" [.app "op-sub2" [mkPair (.code 0) (.code 1), mkPair (.code 2) (.code 3)], cGoal]) :=
    sder_infer (mem_p3 ⟨7, by decide⟩) (by decide)
      [.req (.app "slot-read" [.code 0, cDef]), .req (.app "slot-read" [.code 1, cP1]),
       .req (.app "slot-read" [.code 2, cP2]), .req (.app "slot-read" [.code 3, cR2]),
       .req (.app "rule-sub2" [cDef, cP1, cP2, cR2, cGoal])]
      ⟨_, groundSol [.code 0, cDef, .code 1, cP1, .code 2, cP2, .code 3, cR2, cGoal], 0, rfl, rfl,
        groundSol_wf (by decide) (by decide) (by decide),
        .cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom .nil)))), rfl⟩
      (fun _ hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl
        · exact .req (mk_sread_live (by decide) (by decide) (by simp [s6, s5, s4, s3, s2, txUpdate]))
        · exact .req (mk_sread_live (by decide) (by decide) (by simp [s6, s5, s4, txUpdate]))
        · exact .req (mk_sread_live (by decide) (by decide) (by simp [s6, s5, txUpdate]))
        · exact .req (mk_sread_live (by decide) (by decide) (by simp [s6, txUpdate]))
        · exact .req (sder_infer (mem_p2 ⟨4, by decide⟩) (by decide) []
            ⟨_, groundSol [b4, b2, b0, b1, b0, b0, b1, b1, b2], 0, rfl, rfl,
              groundSol_wf (by decide) (by decide) (by decide), .nil, rfl⟩
            (fun _ h => nomatch h)))
  have st7 : MicromathAdmitStep s6
      (.inferOver (.app "op-sub2" [mkPair (.code 0) (.code 1), mkPair (.code 2) (.code 3)]) (.code 0)) _ :=
    .inferOver (oldSlot := cDef) (oldLast := mkSome cR2)
      (by simp [s6, s5, s4, s3, txUpdate])
      (by simp [s6, s5, s4, s3, s2, txUpdate]) (by simp [s6, txUpdate]) hsub2
  let s7 := txUpdate s6 [.app "slot-val" [.code 0, cDef], .app "last-thm" [mkOk, mkSome cR2]]
    [.app "slot-val" [.code 0, cGoal], .app "last-thm" [mkOk, mkSome cGoal]]
  refine ⟨_, s7, .step (.step (.step (.step (.step (.step (.step .empty st1) st2) st3) st4) st5) st6) st7, ?_⟩
  exact sder_infer (mem_p3 ⟨14, by decide⟩) (by decide)
    [.req (.app "snapshot-locked" [mkOk, mkOk]), .req (.app "challenge-def" [mkOk, mkTt]),
     .req (.app "snap-roles" [mkOk, rs]), .req (.app "last-thm" [mkOk, mkSome cGoal])]
    ⟨_, groundSol [b2, b3, b4, mkOk], 0, rfl, rfl, groundSol_wf (by decide) (by decide) (by decide),
      .cons .atom (.cons .atom (.cons .atom (.cons .atom .nil))), rfl⟩
    (fun _ hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact .req (SDerivable.rule (MicromathTheory.storeFact (by simp [s7, s6, s5, s4, s3, txUpdate])) (fun _ h => nomatch h))
      · exact .req (SDerivable.rule (MicromathTheory.storeFact (by simp [s7, s6, s5, s4, s3, txUpdate])) (fun _ h => nomatch h))
      · exact .req (SDerivable.rule (MicromathTheory.storeFact (by simp [s7, s6, s5, s4, s3, txUpdate])) (fun _ h => nomatch h))
      · exact .req (SDerivable.rule (MicromathTheory.storeFact (by simp [s7, txUpdate])) (fun _ h => nomatch h)))

end Controls

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.MicromathKernelSoundness
