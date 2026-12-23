#!/usr/bin/env python3
"""Package 2a + 2b end-to-end verification gate for MM0-as-GSLT, telescope maps, and controls.

Build the entry points from lean/mettapedia before running the gate:
    lake build Mettapedia.Languages.MM0.LeanLogic.BinderConversion Mettapedia.Languages.MM0.NominalReading Mettapedia.Languages.MM0.LeanLogic.LeanToMM0TMap

Verifies:
  1. Untouched specification sources (core.mm0, alpha.mm0, LeanLogic.module) match pinned SHA-256s.
  2. Exact byte-for-byte parity between kernel-certified SpecTables bytes and upstream tools:
       - SpecTables.coreBytes == on-disk metta/mm0/lean/core.mm0
       - SpecTables.leanAlphaBytes == stdout of stock `mm0-rs join alpha.mm0` (cwd=metta/mm0/lean)
  3. Stock `mm0-rs compile -W` + stock `mm0-c` accept the exact 12,070-byte joined alpha spec,
     the vacuous-binder bound-slot control, and the `ctrl2` GSLT extractor control (accepting
     the extractor's chosen renamed-apart conclusion and refusing `ctrl2SubstX0`).
  4. `#print axioms` audit of the MM0, inference quotient, presentation, telescope map,
     GSLT extractor, and Lean->MM0 TMap compiler results
     (only standard Lean axioms: propext, Classical.choice, Quot.sound; zero sorry/native_decide).
  5. Optional full regression gates: check_arena_013.py and 25-result check.py (without --update).

Inputs (command-line options; the gate reads no fixed local locations):
  --work       Work directory; default: a fresh temporary directory, removed afterwards.
  --transform  Optional directory with the Transform-calculus checkers `mmb_tcalc` and
               `mm0_tcalc`, passed on to check_arena_013.py.
Tools: stock `mm0-c` and `mm0-rs` (MM0 repository) on PATH.
"""

import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import tempfile
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
LEAN = REPO / "lean/mettapedia"
LEAN_LOGIC_MODULE = REPO / "metta/gslt/module/LeanLogic.module"

PINNED_SHA256 = {
    "core.mm0": ("0c27bdb3bf1aadc1c854b45f20fe7c66ef207e4728a31cfbb5bcd52e72afcfae", HERE / "core.mm0"),
    "alpha.mm0": ("0d9fb8d4cfe4313c6dff1675a58b40398bab14f81a6ee202bbaafd842ed2bb80", HERE / "alpha.mm0"),
    "LeanLogic.module": (
        "b924680cb98c07adc7118f09527a430234f2509c828c5744ff775b23eacf7158",
        LEAN_LOGIC_MODULE,
    ),
}

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

AUDIT_THEOREMS = [
    "Mettapedia.Languages.MM0.GSLTPresentation.derives_sound",
    "Mettapedia.Languages.MM0.GSLTPresentation.derives_nil_sound",
    "Mettapedia.Languages.MM0.GSLTPresentation.derives_with_dummies_sound",
    "Mettapedia.Languages.MM0.GSLTCompleteness.derivesAlpha_iff_holds",
    "Mettapedia.Languages.MM0.GSLTCompleteness.derivesAlpha_nil_iff_holds",
    "Mettapedia.Languages.MM0.GSLTCompleteness.derives_iff_holds_of_binderFree",
    "Mettapedia.Languages.MM0.GSLTCompleteness.derives_nil_iff_holds_of_binderFree",
    "Mettapedia.Languages.MM0.LeanLogic.SpecTables.coreTheory_verified",
    "Mettapedia.Languages.MM0.LeanLogic.SpecTables.coreTheory_meaning",
    "Mettapedia.Languages.MM0.LeanLogic.SpecTables.coreTheory_tableWF",
    "Mettapedia.Languages.MM0.LeanLogic.SpecTables.coreTheory_binderSortsNonFree",
    "Mettapedia.Languages.MM0.LeanLogic.SpecTables.coreTheory_counts",
    "Mettapedia.Languages.MM0.LeanLogic.SpecTables.leanAlphaTheory_verified",
    "Mettapedia.Languages.MM0.LeanLogic.SpecTables.leanAlphaTheory_meaning",
    "Mettapedia.Languages.MM0.LeanLogic.SpecTables.leanAlphaTheory_tableWF",
    "Mettapedia.Languages.MM0.LeanLogic.SpecTables.leanAlphaTheory_binderSortsNonFree",
    "Mettapedia.Languages.MM0.LeanLogic.SpecTables.leanAlphaTheory_counts",
    "Mettapedia.Languages.MM0.LeanLogic.SpecTables.leanAlpha_lam_arity",
    "Mettapedia.Languages.MM0.LeanLogic.SpecTables.leanAlpha_pi_arity",
    "Mettapedia.Languages.MM0.LeanLogic.SpecTables.leanAlpha_subst_arity",
    "Mettapedia.Languages.MM0.LeanLogic.GSLTEquivalence.leanAlpha_derivesAlpha_eq_iff_literal",
    "Mettapedia.Languages.MM0.LeanLogic.GSLTEquivalence.leanAlpha_eq_literal_iff",
    "Mettapedia.Languages.MM0.LeanLogic.GSLTEquivalence.leanAlpha_eq_nil_literal_iff",
    "Mettapedia.Languages.MM0.LeanLogic.GSLTEquivalence.worldHypReady_013_pImpliesP",
    "Mettapedia.Languages.MM0.LeanLogic.GSLTControls.ce1Theory_meaning",
    "Mettapedia.Languages.MM0.LeanLogic.GSLTControls.ctrl1_gslt_holds",
    "Mettapedia.Languages.MM0.LeanLogic.GSLTControls.ctrl1_literal_mm0_unprovable",
    "Mettapedia.Languages.MM0.LeanLogic.GSLTControls.ctrl2_x1_derivable",
    "Mettapedia.Languages.MM0.LeanLogic.GSLTControls.ctrl2_same_gslt_reading_and_holds",
    "Mettapedia.Languages.MM0.LeanLogic.GSLTControls.ctrl2_x0_literal_unprovable",
    "Mettapedia.Languages.MM0.LeanLogic.GSLTControls.mutatedAlphaTheory_meaning",
    "Mettapedia.Languages.MM0.LeanLogic.GSLTControls.ctrl3_bytes_ne",
    "Mettapedia.Languages.MM0.LeanLogic.GSLTControls.ctrl3_theories_ne",
    "Mettapedia.Languages.MM0.LeanLogic.GSLTControls.ctrl3_unmutated_gslt_holds",
    "Mettapedia.Languages.MM0.LeanLogic.GSLTControls.ctrl3_mutated_gslt_refused",
    "Mettapedia.Languages.MM0.LeanLogic.GSLTControls.ctrl4_mutated_beta_rules_ne",
    "Mettapedia.Languages.MM0.LeanLogic.GSLTControls.ctrl4_missing_formation_refused",
    "Mettapedia.GSLT.InferenceTheory.pushforward_iff",
    "Mettapedia.GSLT.InferenceTheory.reflects_iff",
    "Mettapedia.GSLT.InferenceTheory.reflects_open_iff",
    "Mettapedia.GSLT.InferenceTheory.kernelPairLimit",
    "Mettapedia.GSLT.InferenceTheory.quotientColimit",
    "Mettapedia.GSLT.InferenceTheory.equivariant",
    "Mettapedia.GSLT.InferenceTheory.BinderExample.uniform",
    "Mettapedia.GSLT.InferenceTheory.BinderExample.separation",
    "Mettapedia.GSLT.InferenceTheory.pushforward_comp",
    "Mettapedia.GSLT.InferenceTheory.pushforward_iff_of_injective",
    "Mettapedia.GSLT.InferenceTheory.EquivariantRules.derives",
    "Mettapedia.GSLT.InferenceTheory.EquivariantRules.supports",
    "Mettapedia.GSLT.InferenceTheory.EquivariantRules.fresh_abstraction",
    "Mettapedia.GSLT.InferenceTheory.BinderExample.identity_uniform",
    "Mettapedia.GSLT.InferenceTheory.BinderExample.identity_separation",
    "Mettapedia.GSLT.Compilation.Correctness.Presentation.IsQuotient.sourceIso",
    "Mettapedia.GSLT.Compilation.Correctness.Presentation.IsQuotient.under_iff",
    "Mettapedia.GSLT.Compilation.Correctness.Presentation.IsQuotient.holds_iff",
    "Mettapedia.GSLT.Compilation.Correctness.Presentation.IsQuotient.transform_iff",
    "Mettapedia.GSLT.Compilation.Correctness.Presentation.IsQuotient.reflects_iff",
    "Mettapedia.GSLT.Compilation.Correctness.Presentation.representatives_under_iff",
    "Mettapedia.GSLT.Compilation.Correctness.Presentation.isQuotient_comp",
    "Mettapedia.GSLT.Compilation.Correctness.Presentation.NamedJudgment.finite_support",
    "Mettapedia.GSLT.Compilation.Correctness.Presentation.NamedJudgment.toNative_eq_iff",
    "Mettapedia.GSLT.Compilation.Correctness.Presentation.NamedJudgment.toNative_smul",
    "Mettapedia.GSLT.Compilation.Correctness.Presentation.NamedJudgment.quotientEquiv",
    "Mettapedia.GSLT.Compilation.Correctness.Presentation.NamedJudgment.representatives_equivariant",
    "Mettapedia.GSLT.Compilation.Correctness.Presentation.NamedJudgment.representatives_transform_iff",
    "Mettapedia.GSLT.Compilation.Correctness.Presentation.NamedJudgment.conversion_iff",
    "Mettapedia.GSLT.Compilation.Correctness.Presentation.NamedJudgment.transform_iff",
    "Mettapedia.Languages.MM0.Kernel.ContextPermutation.swap",
    "Mettapedia.Languages.MM0.Kernel.ContextPermutation.one_sided_dependency",
    "Mettapedia.Languages.MM0.Kernel.ContextPermutation.admissible",
    "Mettapedia.Languages.MM0.Kernel.ContextPermutation.derives_iff",
    "Mettapedia.Languages.MM0.Kernel.ContextPermutation.derives_fixed_hypotheses",
    "Mettapedia.Languages.MM0.Kernel.ContextPermutation.checks",
    "Mettapedia.Languages.MM0.BindingArguments.interleave_collect",
    "Mettapedia.Languages.MM0.BindingArguments.hasVar_iff",
    "Mettapedia.Languages.MM0.BindingArguments.shared_slot",
    "Mettapedia.Languages.MM0.BindingArguments.covered_iff",
    "Mettapedia.Languages.MM0.BindingArguments.recover_args",
    "Mettapedia.Languages.MM0.BindingArguments.Vacuous.admissible",
    "Mettapedia.Languages.MM0.BindingArguments.Vacuous.distinguishes",
    "Mettapedia.Languages.MM0.GSLTQuotient.hasVar_does_not_descend",
    "Mettapedia.Languages.MM0.GSLTQuotient.literal_iff",
    "Mettapedia.Languages.MM0.GSLTQuotient.literal_permute_iff",
    "Mettapedia.Languages.MM0.GSLTQuotient.read_eq_iff",
    "Mettapedia.Languages.MM0.GSLTQuotient.saturation_iff",
    "Mettapedia.Languages.MM0.GSLTQuotient.modulo_iff_holds",
    "Mettapedia.Languages.MM0.LeanLogic.BinderConversion.equality_iff",
    "Mettapedia.Languages.MM0.LeanLogic.BinderConversion.subst_separation",
    "Mettapedia.Languages.MM0.LeanLogic.BinderConversion.subst_no_uniform_rename",
    "Mettapedia.Languages.MM0.LeanLogic.BinderConversion.intermediate_conversion",
    "Mettapedia.Languages.MM0.LeanLogic.BinderConversion.slots_covered",
    "Mettapedia.Languages.MM0.NominalReading.annotate_total",
    "Mettapedia.Languages.MM0.NominalReading.exists_agrees",
    "Mettapedia.Languages.MM0.NominalReading.read_commutes",
    "Mettapedia.Languages.MM0.NominalReading.class_eq_iff_alpha",
    "Mettapedia.Languages.MM0.NominalReading.judgment_commutes",
    "Mettapedia.Languages.MM0.NominalReading.judgment_of_statement",
    "Mettapedia.Languages.MM0.NominalReading.transform_iff",
    "Mettapedia.Languages.MM0.NominalReading.Controls.vacuous",
    "Mettapedia.Languages.MM0.NominalReading.Controls.shared_scopes",
    "Mettapedia.Languages.MM0.NominalReading.Controls.shared_alpha",
    # Package 2b: Telescope maps, GSLT extraction, Lean→MM0 TMap, direct Arena reconstruction
    "Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps.DerivFrom.holds",
    "Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps.DerivFrom.holds_of_leaves",
    "Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps.TMap.transport_holds",
    "Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps.TMap.Natural.transport_hyp_weaken",
    "Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps.TMap.transport_compDerivable",
    "Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps.AdmissibleTMap.transport",
    "Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps.Controls.DoublingTMap.doubling_transported",
    "Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps.Controls.HypImp.id_transported",
    "Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps.Controls.HypImp.k_transported",
    "Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps.Controls.HypImp.k_transported_composed",
    "Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps.Controls.AdmissibleNotComposable.not_admissible_GK",
    "Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps.Controls.AdmissibleNotComposable.no_theoryMap_GK",
    "Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps.Controls.AdmissibleNotComposable.not_derivable_GH",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct.reconstructTheorem_sound",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct.reconstructTheorem_leanLogicSource",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct.reconstructTheorem_type_constRefs_in_hist",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct.reconstructTheorem_allCited",
    "Mettapedia.Languages.MM0.GSLTAlphaExtract.AlphaDeriv.toDerivesAlpha",
    "Mettapedia.Languages.MM0.GSLTAlphaExtract.derivFromToAlphaDeriv",
    "Mettapedia.Languages.MM0.GSLTAlphaExtract.derivFromToAlphaDeriv_encoded",
    "Mettapedia.Languages.MM0.LeanLogic.GSLTExtract.extractDerivFrom_checks",
    "Mettapedia.Languages.MM0.LeanLogic.GSLTExtract.extractDerivFrom_check_eq_true",
    "Mettapedia.Languages.MM0.LeanLogic.GSLTExtract.extractDerivFrom_reads",
    "Mettapedia.Languages.MM0.LeanLogic.GSLTExtract.extractEq_checks",
    "Mettapedia.Languages.MM0.LeanLogic.GSLTExtract.extractEq_check_eq_true",
    "Mettapedia.Languages.MM0.LeanLogic.GSLTExtract.extractEq_of_equality_iff_hyps_checks",
    "Mettapedia.Languages.MM0.LeanLogic.GSLTExtract.ctrl2_extract_checks",
    "Mettapedia.Languages.MM0.LeanLogic.GSLTExtract.ctrl2_extract_check_eq_true",
    "Mettapedia.Languages.MM0.LeanLogic.GSLTExtract.ctrl2_extract_reads_ctrl2SubstX0",
    "Mettapedia.Languages.MM0.LeanLogic.GSLTExtract.ctrl2_extract_ne_ctrl2SubstX0",
    "Mettapedia.Languages.MM0.LeanLogic.LeanToMM0TMap.leanToMM0TMap",
    "Mettapedia.Languages.MM0.LeanLogic.LeanToMM0TMap.leanToMM0TMap_statementConclusion",
    "Mettapedia.Languages.MM0.LeanLogic.LeanToMM0TMap.compileViaTMap",
    "Mettapedia.Languages.MM0.LeanLogic.LeanToMM0TMap.compileViaTMap_checks",
    "Mettapedia.Languages.MM0.LeanLogic.LeanToMM0TMap.compileViaTMap_check_eq_true",
    "Mettapedia.Languages.MM0.LeanLogic.LeanToMM0TMap.compileViaTMap_derives",
    "Mettapedia.Languages.MM0.LeanLogic.LeanToMM0TMap.reconstructTheorem_total_checks",
    # Lane 1: Conservativity & Trust Theorems (byte-certified core.mm0 + alpha.mm0 -> Lean)
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaSemantics.g_leanAlpha_rule_preserves_allExpr",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaSemantics.exprG_LeanAlphaTheory_holds_iff",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaSemantics.dummySite_sound",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaAxiomSoundness.leanAlphaTheory_thm_eq_axOf",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaAxiomSoundness.all_axioms_sound",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaAxiomSoundness.worldHyp_sound",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaAxiomSoundness.mm0ToLeanTranslation",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaAxiomSoundness.g_leanAlpha_holds_semJudgment",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.g_leanAlpha_eq_sound",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.mm0_derivesAlpha_judgmentApart_sound",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.mm0_derives_judgmentApart_sound",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.mm0_checks_judgmentApart_sound",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.mm0_literal_judgmentApart_sound",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.mm0_modulo_judgmentApart_sound",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.lean_mm0_conservativity_iff",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.shipped_proofWitness_trust_theorem",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.shipped_mmb_replay_trust_theorem",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.shipped_mmb_replay_history_wf",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.ctrlP1_013_pImpliesP_roundtrip",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.ctrlP1_013_thmProof_roundtrip",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.ctrlP1_013_formation_roundtrip",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.ctrlP2_universe_byCases_roundtrip",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.ctrlP2_ho_beta_roundtrip",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.ctrlP3_013_conservativity_iff",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.ctrlN1_forged_has_refused",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.ctrlN2_forged_equation_refused",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.ctrlN3_mutated_mm0_axiom_breaks_soundness",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.ctrlN4_equiv_zero_succ_refused",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.ctrlN4_prop_type_conservativity",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.ctrlN5_ctrl2_semClaim_vs_literal",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.ctrlN6_sortAsTheorem_formation_control",
    # Package 2c Item 1: Theorem-type-in-Prop formation certification & replay
    "Mettapedia.Languages.MM0.LeanLogic.ArenaStatement.statementFormation_meaning",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaStatement.statementFormation_injective",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaStatement.varsBelow_statementFormation",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaStatement.buildStatements_formation_spec",
    "Mettapedia.Languages.MM0.LeanLogic.WorldHypBridge.buildStatements_formation_worldHypReady",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct.reconstructTheoremWithFormation_sound",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct.reconstructTheoremWithFormation_leanLogicSource",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct.reconstructTheoremWithFormation_type_constRefs_in_hist",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct.reconstructTheoremWithFormation_allCited",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaReplay.licensed_type",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaReplay.replay_at_with_formation",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaReplay.replay_at_with_sorts",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaReplay.reconstruction_formation",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaReplay.history_wf",
    # Package 2c Item 2: Safe non-mutual Lean definitions (delta unfolding) & mixed replay
    "Mettapedia.Languages.MM0.LeanLogic.ArenaStatement.equationApart_injective",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaStatement.declConclusion_meaning",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaStatement.declConclusion_injective",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaStatement.buildDeclStatements_spec",
    "Mettapedia.Languages.MM0.LeanLogic.WorldHypBridge.buildDeclStatements_worldHypReady",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct.envClosed_of_declHistory",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct.checkDeclWorldFacts_licensed_apart",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct.checkDeclWorldFacts_reflect_constant_apart",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct.checkDeclWorldFacts_reflect_equation_apart",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct.altered_def_equation_unlicensed",
    "Mettapedia.Languages.MM0.LeanLogic.BoundedReconstruct.reconstructDeclBounded_sound",
    "Mettapedia.Languages.MM0.LeanLogic.BoundedReconstruct.reconstructDeclBounded_leanLogicSource",
    "Mettapedia.Languages.MM0.LeanLogic.BoundedReconstruct.checkDeclDepRefsInHist_sound",
    "Mettapedia.Languages.MM0.LeanLogic.BoundedReconstruct.CitedLetDerivList.allCited",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaReplay.decl_history_and_nodup",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaReplay.decl_statement_at_withBlocks",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaReplay.licensed_decl_facts_withBlocks",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaReplay.replay_decl_at_withBlocks",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaReplay.addInduct_envOfDeclHistory",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.extra_licensed_hyps_harmless",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.shipped_mmb_replay_decl_trust_theorem",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.shipped_mmb_replay_decl_history_wf",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.ctrlP4_def_delta_roundtrip",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.ctrlN7_forged_def_equation_refused",
    "Mettapedia.Languages.MM0.LeanLogic.DummyCompaction.compactProofWitness_checks",
    # Package 2c Item 3: Safe axioms, sort-pattern matching, proof irrelevance & zero-True Trust Theorem
    "Mettapedia.Languages.MM0.LeanLogic.ArenaStatement.decodeNum?_some_iff",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaStatement.decodeLevel?_some_iff",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaStatement.matchAxiomFormation?_some_iff",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaStatement.axiomFormation_meaning",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaStatement.axiomFormation_injective",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct.missing_or_altered_decl_constant_unlicensed",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.ctrlP5_axiom_citation_roundtrip",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.ctrlN8_missing_or_forged_axiom_refused",
    # Package 2c Item 4: `let` / zeta-reduction, scoped obligations, ScopeRebase & CoreTrExprS bridge
    "Mettapedia.Tools.Formats.Lean.ArenaNDJSON.zetaEnv_closedN",
    "Mettapedia.Tools.Formats.Lean.ArenaNDJSON.zeta_ofVExpr",
    "Mettapedia.Tools.Formats.Lean.ArenaNDJSON.lookupZeta_eq_find?",
    "Mettapedia.Tools.Formats.Lean.ArenaNDJSON.collectLetObligations_ofVExpr",
    "Mettapedia.Languages.MM0.LeanLogic.ScopeEncoding.scopeApart_allVarsIn",
    "Mettapedia.Languages.MM0.LeanLogic.ScopeEncoding.exprApartInScope_reads",
    "Mettapedia.Languages.MM0.LeanLogic.ScopeEncoding.exprApartInScope_injective",
    "Mettapedia.Languages.MM0.LeanLogic.ScopeEncoding.scopeApart_injective",
    "Mettapedia.Languages.MM0.LeanLogic.ScopeEncoding.judgmentApartInScope_injective",
    "Mettapedia.Languages.MM0.LeanLogic.ScopeRebase.compileViaTMapInScope",
    "Mettapedia.Languages.MM0.LeanLogic.ScopeRebase.compileViaTMapInScope_checks",
    "Mettapedia.Languages.MM0.LeanLogic.ScopeRebase.compileViaTMapInScope_check_eq_true",
    "Mettapedia.Languages.MM0.LeanLogic.ScopeRebase.compileViaTMapInScope_derives",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct.LetDerivList.sound",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct.LetDerivList.leanLogicSource",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.mm0_derivesAlpha_judgmentApartInScope_sound",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.mm0_derives_judgmentApartInScope_sound",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.mm0_checks_judgmentApartInScope_sound",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.coreTrExprS_of_hasType_and_letObligations",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.ctrlP6_let_under_binder_roundtrip",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.ctrlN9_illTyped_unused_let_refused",
    # Package 2c Item 5a: Non-recursive inductive types, Check.checkDecl_sound & named IsErasure invariant
    "Mettapedia.Languages.MM0.LeanLogic.InductiveAdmission.inductStepVerdict_ok_iff",
    "Mettapedia.Languages.MM0.LeanLogic.InductiveAdmission.checkInductStep_sound",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaInductAdmit.checkAdmittedEntryClosed_sound",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaInductAdmit.admitInductBlocks5a_allAdmitted",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaStatement.buildDeclStatementsWithBlocks_spec",
    "Mettapedia.Languages.MM0.LeanLogic.WorldHypBridge.buildDeclStatementsWithBlocks_worldHypReady",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.shipped_mmb_replay_decl_prefix_isErasure",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.shipped_mmb_replay_decl_history_isErasure",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.ctrlN10_forged_largeElim_prop_refused",
]


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def run(*cmd, cwd=HERE, input_bytes=None, input_text=None):
    from verdict_check import assert_arena_verdict
    if input_bytes is not None:
        proc = subprocess.run(cmd, cwd=cwd, input=input_bytes, capture_output=True)
    else:
        proc = subprocess.run(cmd, cwd=cwd, input=input_text, text=True, capture_output=True)
    assert_arena_verdict(cmd, proc)
    if proc.returncode != 0:
        out = proc.stdout.decode(errors="replace") if isinstance(proc.stdout, bytes) else proc.stdout
        err = proc.stderr.decode(errors="replace") if isinstance(proc.stderr, bytes) else proc.stderr
        raise RuntimeError(f"command failed ({proc.returncode}): {cmd}\n{out}\n{err}")
    return proc


def check_sources():
    print("=== 1. Untouched source SHA-256 verification ===")
    for label, (expected, path) in PINNED_SHA256.items():
        actual = sha256_bytes(path.read_bytes())
        if actual != expected:
            raise RuntimeError(f"SHA-256 mismatch for {label}: expected {expected}, got {actual}")
        print(f"  [PASS] {label}: {actual} ({path.stat().st_size} bytes)")


def check_byte_parity(work: Path):
    print("\n=== 2. Byte-for-byte parity: SpecTables vs on-disk core.mm0 and upstream `mm0-rs join alpha.mm0` ===")
    core_disk = (HERE / "core.mm0").read_bytes()
    joined_proc = run("mm0-rs", "join", "alpha.mm0", cwd=HERE, input_bytes=b"")
    alpha_stock = joined_proc.stdout

    lean_snippet = """
import Mettapedia.Languages.MM0.LeanLogic.SpecTables
open Mettapedia.Languages.MM0.LeanLogic.SpecTables in
#eval IO.println (String.intercalate "," (coreBytes.map (fun b => toString b.toNat)))
open Mettapedia.Languages.MM0.LeanLogic.SpecTables in
#eval IO.println (String.intercalate "," (leanAlphaBytes.map (fun b => toString b.toNat)))
"""
    res = run("lake", "env", "lean", "--stdin", cwd=LEAN, input_text=lean_snippet)
    lines = [ln.strip() for ln in res.stdout.splitlines() if ln.strip()]
    if len(lines) != 2:
        raise RuntimeError(f"expected 2 byte lines from Lean, got {len(lines)}:\n{res.stdout}")
    core_lean = bytes(int(x) for x in lines[0].split(","))
    alpha_lean = bytes(int(x) for x in lines[1].split(","))

    if core_lean != core_disk:
        raise RuntimeError(
            f"coreBytes mismatch: lean={len(core_lean)} ({sha256_bytes(core_lean)}) "
            f"vs disk={len(core_disk)} ({sha256_bytes(core_disk)})"
        )
    print(f"  [PASS] SpecTables.coreBytes == core.mm0 ({len(core_disk)} bytes, sha256={sha256_bytes(core_disk)})")

    if alpha_lean != alpha_stock:
        raise RuntimeError(
            f"leanAlphaBytes mismatch: lean={len(alpha_lean)} ({sha256_bytes(alpha_lean)}) "
            f"vs mm0-rs join={len(alpha_stock)} ({sha256_bytes(alpha_stock)})"
        )
    print(
        f"  [PASS] SpecTables.leanAlphaBytes == `mm0-rs join alpha.mm0` "
        f"({len(alpha_stock)} bytes, sha256={sha256_bytes(alpha_stock)})"
    )

    print("\n=== 3. Stock mm0-rs compile -W + stock mm0-c check on joined alpha spec ===")
    work.mkdir(parents=True, exist_ok=True)
    joined_mm0 = work / "alpha_joined.mm0"
    empty_mm1 = work / "alpha_joined_empty.mm1"
    empty_mmb = work / "alpha_joined_empty.mmb"
    joined_mm0.write_bytes(alpha_lean)
    empty_mm1.write_text('import "alpha_joined.mm0";\n', encoding="utf-8")
    run("mm0-rs", "compile", "-W", str(empty_mm1), str(empty_mmb), cwd=work)
    run("mm0-c", str(empty_mmb), cwd=work, input_bytes=alpha_lean)
    print("  [PASS] stock mm0-rs compile -W + stock mm0-c accepted exact SpecTables.leanAlphaBytes")


def check_vacuous_binder(work: Path):
    """Keep x and y fixed in T. Change only the unused bound slot of vac."""
    spec = """delimiter $ ( $ $ ) $;
sort expr;
strict provable sort wff;
term vac {x: expr}: expr;
term T : expr > expr > expr > wff;
axiom a {x y: expr}: $ (T x y (vac x)) $;
"""
    proof = """import "vac.mm0";
pub theorem demo {x y: expr}: $ (T x y (vac x)) $ = '(! a $ x $ $ y $);
"""
    statement = "theorem demo {x y: expr}: $ (T x y (vac x)) $;\n"
    work.mkdir(parents=True, exist_ok=True)
    (work / "vac.mm0").write_text(spec, encoding="utf-8")
    (work / "vac.mm1").write_text(proof, encoding="utf-8")
    run("mm0-rs", "compile", "-W", "vac.mm1", "vac.mmb", cwd=work)
    run("mm0-c", "vac.mmb", cwd=work, input_text=spec + statement)
    changed = spec + statement.replace("(vac x)", "(vac y)")
    rejected = subprocess.run(
        ["mm0-c", "vac.mmb"], cwd=work, input=changed, text=True, capture_output=True
    )
    output = rejected.stdout + rejected.stderr
    if rejected.returncode <= 0 or "at demo: expression mismatch" not in output:
        raise RuntimeError(f"expected a statement mismatch at demo, got {rejected.returncode}\n{output}")
    print("  [PASS] stock mm0-c accepted vac x and rejected the same proof against vac y at demo")


def check_ctrl2_extractor(work: Path):
    """Evaluate GSLTExtract.ctrl2_extract_result to MM1 against alpha_joined.mm0:
    stock mm0-c MUST ACCEPT the extracted chosen renamed-apart conclusion and
    MUST REFUSE the same MMB against ctrl2SubstX0."""
    lean_snippet = """
import Mettapedia.Languages.MM0.LeanLogic.GSLTExtract
import Mettapedia.Languages.MM0.LeanLogic.AlphaCompiler
open Mettapedia.Languages.MM0.LeanLogic.GSLTExtract
open Mettapedia.Languages.MM0.LeanLogic.AlphaCompiler
open Mettapedia.Languages.MM0.LeanLogic.GSLTControls
#eval do
  let r := ctrl2_extract_result
  let totalVars := 2 + r.numDummies
  let idents := (List.range totalVars).map (fun i => s!"x{i}")
  let usedIdents := (List.range totalVars).filter (fun i => occursVar i r.chosen)
    |>.map (fun i => s!"x{i}")
  match renderAlphaTerm idents r.chosen, renderAlphaTerm idents ctrl2SubstX0, renderAlphaProof idents "  " r.proof with
  | .ok ch, .ok x0, .ok pf =>
    IO.println s!"USED\t{String.intercalate " " usedIdents}"
    IO.println s!"CHOSEN\t{ch}"
    IO.println s!"X0\t{x0}"
    IO.println s!"PROOF\t{pf.replace "\n" " "}"
  | _, _, _ => throw (IO.userError "failed to render ctrl2_extract_result")
"""
    res = run("lake", "env", "lean", "--stdin", cwd=LEAN, input_text=lean_snippet)
    fields = {}
    for ln in res.stdout.splitlines():
        if "\t" in ln:
            k, v = ln.split("\t", 1)
            fields[k.strip()] = v.strip()
    for req in ("USED", "CHOSEN", "X0", "PROOF"):
        if req not in fields:
            raise RuntimeError(f"missing {req} from ctrl2 extractor eval:\n{res.stdout}")
    used_binders = fields["USED"]
    chosen = fields["CHOSEN"]
    x0 = fields["X0"]
    proof = fields["PROOF"]
    if chosen == x0:
        raise RuntimeError(f"ctrl2 extractor unexpectedly emitted ctrl2SubstX0: {chosen}")
    if len(used_binders.split()) != 2:
        raise RuntimeError(f"expected 2 distinct bound variables in ctrl2 chosen term, got {used_binders!r}")

    alpha_joined_text = (work / "alpha_joined.mm0").read_text(encoding="utf-8")
    ctrl2_mm1 = work / "ctrl2_extracted.mm1"
    ctrl2_mmb = work / "ctrl2_extracted.mmb"
    ctrl2_mm1.write_text(
        'import "alpha_joined.mm0";\n'
        f"pub theorem ctrl2_extracted {{{used_binders}: expr}}:\n"
        f"  $ {chosen} $ =\n"
        f"  '{proof};\n",
        encoding="utf-8",
    )
    run("mm0-rs", "compile", "-W", str(ctrl2_mm1), str(ctrl2_mmb), cwd=work)

    chosen_spec = alpha_joined_text + f"\ntheorem ctrl2_extracted {{{used_binders}: expr}}: $ {chosen} $;\n"
    run("mm0-c", str(ctrl2_mmb), cwd=work, input_text=chosen_spec)

    # Same 2-binder signature {x0 x1: expr}, replacing chosen with ctrl2SubstX0 (colliding binder x0)
    x0_spec = alpha_joined_text + f"\ntheorem ctrl2_extracted {{x0 x1: expr}}: $ {x0} $;\n"
    rejected = subprocess.run(
        ["mm0-c", str(ctrl2_mmb)], cwd=work, input=x0_spec, text=True, capture_output=True
    )
    output = rejected.stdout + rejected.stderr
    if rejected.returncode <= 0 or "at ctrl2_extracted: expression mismatch" not in output:
        raise RuntimeError(
            f"expected stock mm0-c expression mismatch for ctrl2SubstX0 at ctrl2_extracted, got {rejected.returncode}\n{output}"
        )
    reason_line = next(
        (ln.strip() for ln in output.splitlines() if "at ctrl2_extracted:" in ln),
        output.strip().splitlines()[0],
    )

    bad_mm1 = work / "ctrl2_x0_attempt.mm1"
    bad_mm1.write_text(
        'import "alpha_joined.mm0";\n'
        "pub theorem ctrl2_x0_attempt {x0: expr}:\n"
        f"  $ {x0} $ =\n"
        "  '(! substFresh $ x0 $ $ (univ base) $ $ (lam x0 (univ base) x0) $);\n",
        encoding="utf-8",
    )
    bad_rs = subprocess.run(
        ["mm0-rs", "compile", "-W", str(bad_mm1), str(work / "ctrl2_x0_attempt.mmb")],
        cwd=work, text=True, capture_output=True,
    )
    if bad_rs.returncode == 0 or "disjoint variable violation" not in (bad_rs.stdout + bad_rs.stderr):
        raise RuntimeError(f"expected mm0-rs DV violation on ctrl2SubstX0:\n{bad_rs.stdout}\n{bad_rs.stderr}")
    print(
        f"  [PASS] ctrl2 GSLT extractor: stock mm0-c accepted chosen {chosen} "
        f"and refused ctrl2SubstX0 ({reason_line}); mm0-rs refused direct ctrl2SubstX0 (DV violation)"
    )


def check_axioms():
    print(f"\n=== 4. #print axioms audit ({len(AUDIT_THEOREMS)} declarations) ===")
    imports = "\n".join([
        "import Mettapedia.Languages.MM0.GSLTPresentation",
        "import Mettapedia.Languages.MM0.GSLTSoundness",
        "import Mettapedia.Languages.MM0.GSLTCompleteness",
        "import Mettapedia.Languages.MM0.LeanLogic.SpecTables",
        "import Mettapedia.Languages.MM0.LeanLogic.GSLTEquivalence",
        "import Mettapedia.Languages.MM0.LeanLogic.GSLTControls",
        "import Mettapedia.GSLT.Compilation.Correctness.PresentationQuotient",
        "import Mettapedia.Languages.MM0.LeanLogic.BinderConversion",
        "import Mettapedia.Languages.MM0.NominalReading",
        "import Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps",
        "import Mettapedia.Tools.Formats.Lean.ArenaNDJSON",
        "import Mettapedia.Languages.MM0.LeanLogic.InductiveAdmission",
        "import Mettapedia.Languages.MM0.LeanLogic.ArenaInductAdmit",
        "import Mettapedia.Languages.MM0.LeanLogic.ScopeEncoding",
        "import Mettapedia.Languages.MM0.LeanLogic.ArenaStatement",
        "import Mettapedia.Languages.MM0.LeanLogic.WorldHypBridge",
        "import Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct",
        "import Mettapedia.Languages.MM0.LeanLogic.BoundedReconstruct",
        "import Mettapedia.Languages.MM0.LeanLogic.ArenaReplay",
        "import Mettapedia.Languages.MM0.LeanLogic.DummyCompaction",
        "import Mettapedia.Languages.MM0.GSLTAlphaExtract",
        "import Mettapedia.Languages.MM0.LeanLogic.GSLTExtract",
        "import Mettapedia.Languages.MM0.LeanLogic.LeanToMM0TMap",
        "import Mettapedia.Languages.MM0.LeanLogic.ScopeRebase",
        "import Mettapedia.Languages.MM0.LeanLogic.LeanAlphaSemantics",
        "import Mettapedia.Languages.MM0.LeanLogic.LeanAlphaAxiomSoundness",
        "import Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity",
    ])
    prints = "\n".join(f"#print axioms {thm}" for thm in AUDIT_THEOREMS)
    res = run("lake", "env", "lean", "--stdin", cwd=LEAN, input_text=f"{imports}\n\n{prints}\n")

    # Join wrapped lines from Lean's axiom printer
    normalized = re.sub(r"\n\s+", " ", res.stdout)
    seen = set()
    for line in normalized.splitlines():
        m_none = re.match(r"^'([^']+)' does not depend on any axioms$", line.strip())
        if m_none:
            seen.add(m_none.group(1))
            continue
        m_ax = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line.strip())
        if m_ax:
            name = m_ax.group(1)
            axs = {a.strip() for a in m_ax.group(2).split(",") if a.strip()}
            bad = axs - ALLOWED_AXIOMS
            if bad:
                raise RuntimeError(f"disallowed axioms for {name}: {sorted(bad)}")
            seen.add(name)
    missing = [t for t in AUDIT_THEOREMS if t not in seen]
    if missing:
        raise RuntimeError(f"missing axiom audit output for: {missing}")
    print(f"  [PASS] all {len(AUDIT_THEOREMS)} declarations use only allowed axioms {sorted(ALLOWED_AXIOMS)}")


def check_regressions(work: Path, transform: Path | None, iters: int):
    print("\n=== 5. Regression gates: check_arena_013.py + 25-result check.py (without --update) ===")
    cmd = [
        sys.executable,
        str(HERE / "check_arena_013.py"),
        "--work",
        str(work / "arena013"),
        "--iters",
        str(iters),
    ]
    if transform is not None:
        cmd += ["--transform", str(transform)]
    res = run(*cmd, cwd=HERE)
    for ln in res.stdout.splitlines():
        if ln.startswith("[PASS]") or ln.startswith("DIRECT_TIMING") or "baseline gate" in ln:
            print(f"  {ln}")
    print("  [PASS] check_arena_013.py + 25-result check.py (without --update) green!")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, default=None, help="work directory (default: a fresh temporary directory, removed afterwards)")
    parser.add_argument("--transform", type=Path, help="directory containing mmb_tcalc and mm0_tcalc")
    parser.add_argument("--iters", type=int, default=11, help="benchmark iterations passed to check_arena_013.py")
    parser.add_argument("--skip-regressions", action="store_true", help="skip check_arena_013.py and check.py")
    args = parser.parse_args()
    work_tmp = None
    if args.work is None:
        work_tmp = tempfile.TemporaryDirectory(prefix="check_gslt_2a_")
        args.work = Path(work_tmp.name)

    check_sources()
    check_byte_parity(args.work.resolve())
    check_vacuous_binder(args.work.resolve() / "vacuous")
    check_ctrl2_extractor(args.work.resolve())
    check_axioms()
    if not args.skip_regressions:
        check_regressions(
            args.work.resolve(),
            args.transform.resolve() if args.transform else None,
            args.iters,
        )
    print("\nALL PACKAGE 2a CHECKS PASSED.")


if __name__ == "__main__":
    main()
