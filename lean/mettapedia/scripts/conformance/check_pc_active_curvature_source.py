#!/usr/bin/env python3
"""Check the executable boundary of the deep-ePC active-curvature probe."""

from __future__ import annotations

import argparse
import ast
import hashlib
import importlib
import json
import sys
from pathlib import Path
from typing import Iterable


HERE = Path(__file__).resolve().parent
FIXTURE = HERE.parent.parent / "artifacts" / "conformance" / "pc_active_curvature_source_v1.json"
THEOREM_ROOT = HERE.parent.parent


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def parse(path: Path) -> ast.Module:
    return ast.parse(path.read_text(encoding="utf-8"), filename=str(path))


def unique_function(tree: ast.AST, name: str) -> ast.FunctionDef:
    found = [
        node
        for node in ast.walk(tree)
        if isinstance(node, ast.FunctionDef) and node.name == name
    ]
    if len(found) != 1:
        raise AssertionError(f"expected one function {name}, found {len(found)}")
    return found[0]


def require_fragments(node: ast.AST, fragments: Iterable[str]) -> None:
    rendered = ast.unparse(node)
    for fragment in fragments:
        if fragment not in rendered:
            raise AssertionError(f"missing source contract fragment: {fragment}")


def called_attributes(tree: ast.AST) -> set[str]:
    return {
        node.func.attr
        for node in ast.walk(tree)
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute)
    }


def module_string_assignment(tree: ast.Module, name: str) -> str:
    found: list[str] = []
    for node in tree.body:
        if (
            isinstance(node, (ast.Assign, ast.AnnAssign))
            and isinstance(node.value, ast.Constant)
            and isinstance(node.value.value, str)
        ):
            targets = node.targets if isinstance(node, ast.Assign) else [node.target]
            if any(isinstance(target, ast.Name) and target.id == name for target in targets):
                found.append(node.value.value)
    if len(found) != 1:
        raise AssertionError(f"expected one string assignment {name}, found {len(found)}")
    return found[0]


def check(source_root: Path) -> dict[str, bool]:
    fixture = json.loads(FIXTURE.read_text(encoding="utf-8"))
    checks: dict[str, bool] = {}
    for entry in fixture["source_files"]:
        path = source_root / entry["file"]
        checks[f"source_hash:{entry['file']}"] = path.is_file() and sha256(path) == entry["sha256"]
    for entry in fixture["theorem_files"]:
        path = THEOREM_ROOT / entry["file"]
        checks[f"theorem_hash:{entry['file']}"] = (
            path.is_file() and sha256(path) == entry["sha256"]
        )
    for entry in fixture["generated_artifacts"]:
        path = THEOREM_ROOT / entry["file"]
        checks[f"artifact_hash:{entry['file']}"] = (
            path.is_file() and sha256(path) == entry["sha256"]
        )

    source = parse(source_root / "eval/tgad_pc_active_curvature_probe.py")
    generator = parse(source_root / "eval/tgad_rational_activation_enclosure.py")
    word_reports = parse(source_root / "eval/tgad_float32_word_reports.py")
    batch_emitter = parse(source_root / "eval/tgad_emit_activation_replay_batch.py")
    affine_emitter = parse(source_root / "eval/tgad_emit_affine_replay_batch.py")
    coverage_assembler = parse(
        source_root / "eval/tgad_assemble_activation_replay_coverage.py"
    )
    composed_assembler = parse(
        source_root / "eval/tgad_assemble_affine_silu_replay.py"
    )
    hidden_assembler = parse(
        source_root / "eval/tgad_assemble_hidden_stage_replay.py"
    )
    full_assembler = parse(
        source_root
        / "eval/tgad_assemble_three_hidden_stage_readout_replay.py"
    )
    checks["diagnostic_status_is_explicit"] = module_string_assignment(
        source, "CERTIFICATE_STATUS"
    ) == "DIAGNOSTIC_LOCAL_RITZ_VALUES_NOT_UNIFORM_SPECTRAL_BOUNDS"

    float32_report = unique_function(source, "exact_float32_entrywise_l1_report")
    require_fragments(
        float32_report,
        (
            "value.dtype != torch.float32",
            "value.ndim not in (1, 2, 3)",
            "value.detach().cpu().contiguous()",
            "tensor.view(torch.int32).reshape(-1).tolist()",
            "word = int(signed_word) & 4294967295",
            "exponent = word >> 23 & 255",
            "mantissa = word & 8388607",
            "exponent == 255",
            "(1 << 23 | mantissa) << exponent - 1",
            "unsigned_words.append(word)",
            "'word_encoding': 'unsigned_ieee754_binary32'",
            "'words_unsigned': unsigned_words",
            "'byte_order': sys.byteorder",
            "'common_denominator_power_of_two': 149",
        ),
    )
    affine_reports = unique_function(source, "trained_affine_float32_certificates")
    require_fragments(
        affine_reports,
        (
            "model.gen9_residual_adapter.layers",
            "'base_hidden_transition'",
            "'error_dependent_hidden_transition'",
            "'final_affine_readout'",
            "weight[output,input]; output = weight * input + bias",
            "exact_float32_entrywise_l1_report(layer.weight)",
            "exact_float32_entrywise_l1_report(layer.bias)",
        ),
    )
    checks["exact_binary32_affine_reports"] = True

    word_decoder = unique_function(generator, "decode_binary32_word")
    require_fragments(
        word_decoder,
        (
            "0 <= word < 1 << 32",
            "word >> 31",
            "word >> 23 & 255",
            "word & 8388607",
            "exponent == 255",
            "_pow_two(-149)",
            "_pow_two(exponent - 150)",
        ),
    )
    range_generator = unique_function(generator, "range_reduced_exp_enclosure")
    require_fragments(
        range_generator,
        (
            "while abs(reduced_argument) > 1",
            "halvings >= max_halvings",
            "exp_taylor(selected_terms, reduced_argument)",
            "exp_taylor_error(selected_terms, reduced_argument)",
            "reduced_lower > 0",
            "scale = 1 << halvings",
            "reduced_lower ** scale",
            "reduced_upper ** scale",
        ),
    )
    activation_generator = unique_function(generator, "activation_enclosure_from_words")
    require_fragments(
        activation_generator,
        (
            "decode_binary32_word(input_word)",
            "decode_binary32_word(output_word)",
            "range_reduced_exp_enclosure(-argument",
            "_activation_interval",
            "local_error = max",
        ),
    )
    generator_checker = unique_function(generator, "check_activation_enclosure_record")
    require_fragments(
        generator_checker,
        (
            "decode_binary32_word(record['input_word_unsigned']) != argument",
            "decode_binary32_word(record['output_word_unsigned']) != runtime_value",
            "reduced_argument * scale != full_argument",
            "exp_lower > reduced_lower ** scale",
            "full_argument != -argument",
            "runtime_value - local_error <= output_lower",
        ),
    )
    checks["exact_rational_activation_certificate_generator"] = True

    word_report_validator = unique_function(word_reports, "validate_word_report")
    require_fragments(
        word_report_validator,
        (
            "report.get('schema') != WORD_REPORT_SCHEMA",
            "'unsigned_ieee754_binary32'",
            "'contiguous_row_major'",
            "report.get('entry_count') != shape_count",
            "len(words) != shape_count",
            "is_sha256(report.get('tensor_sha256'))",
            "tensor_sha256_from_words(report, words) != report['tensor_sha256']",
        ),
    )
    tensor_digest = unique_function(word_reports, "tensor_sha256_from_words")
    require_fragments(
        tensor_digest,
        (
            "byte_order not in ('little', 'big')",
            "digest.update(b'torch.float32')",
            "json.dumps(report['shape'], separators=(',', ':'))",
            "not 0 <= word < 1 << 32",
            "word.to_bytes(4, byteorder=byte_order, signed=False)",
        ),
    )
    activation_site = unique_function(batch_emitter, "_activation_site")
    require_fragments(
        activation_site,
        (
            "not isinstance(sites, list)",
            "len(matching) != 1",
            "site.get('activation') != 'silu'",
            "site.get('source_hidden_block_exact_match') is not True",
            "validate_word_report(input_report)",
            "validate_word_report(output_report)",
            "input_report['shape'] != output_report['shape']",
        ),
    )
    batch_generator = unique_function(batch_emitter, "activation_replay_batch_from_probe")
    require_fragments(
        batch_generator,
        (
            "_activation_site(probe, site_index)",
            "count <= 0",
            "stop > len(input_words)",
            "for flat_index in range(start, stop)",
            "activation_enclosure_from_words",
            "'source_probe_json_sha256': source_probe_json_sha256",
            "'slice_stop_exclusive': stop",
        ),
    )
    batch_checker = unique_function(batch_emitter, "check_activation_replay_batch_record")
    require_fragments(
        batch_checker,
        (
            "count <= 0",
            "stop != start + count",
            "len(records) != count",
            "record['flat_index'] != start + offset",
            "check_activation_enclosure_record(record['certificate'])",
        ),
    )
    batch_renderer = unique_function(batch_emitter, "render_activation_replay_batch_lean")
    require_fragments(
        batch_renderer,
        (
            "_IDENTIFIER.fullmatch(namespace) is None",
            "Float32ActivationReplayBatchCertificate",
            "expectedCount :=",
            "certificateBatch_is_accepted",
            "certificateBatch_total_error_is_bounded",
            "#print axioms certificateBatch_is_accepted",
        ),
    )
    exclusive_writer = unique_function(batch_emitter, "_write_exclusive")
    require_fragments(exclusive_writer, ("path.open('x', encoding='utf-8')",))
    checks["counted_contiguous_untrusted_batch_emitter"] = True

    affine_generator = unique_function(
        affine_emitter, "affine_replay_batch_from_probe"
    )
    require_fragments(
        affine_generator,
        (
            "len(matching_layers) != 1",
            "len(matching_sites) != 1",
            "layer.get('role') == 'final_affine_readout'",
            "probe.get('audited_final_readout_float32_certificate')",
            "final.get('source_expression') != 'linear(third_hidden_center)'",
            "final.get('source_final_affine_exact_match') is not True",
            "weight[output,input]; output = weight * input + bias",
            "site.get('source_hidden_block_exact_match') is not True",
            "validate_word_report(weight_report)",
            "validate_word_report(bias_report)",
            "validate_word_report(input_report)",
            "validate_word_report(output_report)",
            "output_shape != [*input_shape[:-1], rows]",
            "decoded_weight[row * columns + column] * vector[column]",
            "local_error = sum",
            "'source_probe_json_sha256': source_probe_json_sha256",
        ),
    )
    affine_checker = unique_function(
        affine_emitter, "check_affine_replay_batch_record"
    )
    require_fragments(
        affine_checker,
        (
            "validate_word_report(batch['weight'])",
            "validate_word_report(batch['bias'])",
            "validate_word_report(batch['input'])",
            "validate_word_report(batch['output'])",
            "batch['weight']['shape'] != [rows, columns]",
            "batch['output']['shape'] != [*batch['input']['shape'][:-1], rows]",
            "decoded_weight[row * columns + column] * vector[column]",
            "record['ideal_output']",
            "_record_fraction(record['local_error']) != local_error",
        ),
    )
    affine_renderer = unique_function(
        affine_emitter, "render_affine_replay_batch_lean"
    )
    require_fragments(
        affine_renderer,
        (
            "_IDENTIFIER.fullmatch(namespace) is None",
            "Float32AffineReplayCertificate",
            "sharedWeight",
            "sharedBias",
            "expectedCount :=",
            "certificateBatch_is_accepted",
            "certificateBatch_total_error_is_bounded",
            "#print axioms certificateBatch_is_accepted",
        ),
    )
    affine_exclusive_writer = unique_function(affine_emitter, "_write_exclusive")
    require_fragments(
        affine_exclusive_writer, ("path.open('x', encoding='utf-8')",)
    )
    checks["exact_decoded_real_affine_replay_emitter"] = True

    coverage_builder = unique_function(
        coverage_assembler, "activation_replay_coverage_from_paths"
    )
    require_fragments(
        coverage_builder,
        (
            "if not batch_paths",
            "batch = _load_batch(path)",
            "candidate_source != source",
            "start != cursor",
            "relation = 'overlap' if start < cursor else 'gap'",
            "cursor = stop",
            "cursor != source['source_entry_count']",
            "'batch_json_sha256': _sha256(path)",
            "'covered_entry_count': cursor",
        ),
    )
    coverage_checker = unique_function(
        coverage_assembler, "check_activation_replay_coverage_manifest"
    )
    require_fragments(
        coverage_checker,
        (
            "manifest.get('schema') != COVERAGE_SCHEMA",
            "manifest['batch_count'] != len(rows)",
            "_source_identity(batch) != source",
            "row['batch_json_sha256'] != _sha256(path)",
            "row['slice_start'] != cursor",
            "cursor == source['source_entry_count']",
            "manifest['covered_entry_count'] == cursor",
        ),
    )
    coverage_writer = unique_function(coverage_assembler, "_write_exclusive")
    require_fragments(coverage_writer, ("path.open('x', encoding='utf-8')",))
    checks["source_homogeneous_gap_free_activation_replay_coverage"] = True

    composed_builder = unique_function(
        composed_assembler, "affine_silu_replay_batch_from_sidecars"
    )
    require_fragments(
        composed_builder,
        (
            "not check_affine_replay_batch_record(affine_batch)",
            "if not activation_batches",
            "len(activation_batches) != len(activation_batch_json_sha256s)",
            "not check_activation_replay_batch_record(batch)",
            "batch['source_probe_json_sha256'] != source_hash",
            "batch['source_input_tensor_sha256'] != output_digest",
            "start != cursor",
            "relation = 'overlap' if start < cursor else 'gap'",
            "cursor != entry_count",
            "activation['certificate']['input_word_unsigned'] != output_words[row]",
            "radius = max([Fraction(0), *map(abs, observed), *map(abs, ideal)])",
            "'affine_batch_json_sha256': affine_batch_json_sha256",
            "'activation_batch_json_sha256s': list(activation_batch_json_sha256s)",
        ),
    )
    composed_checker = unique_function(
        composed_assembler, "check_affine_silu_replay_batch_record"
    )
    require_fragments(
        composed_checker,
        (
            "batch.get('schema') not in (COMPOSED_BATCH_SCHEMA, COMPOSED_SELECTION_SCHEMA)",
            "affine_silu_replay_batch_from_sidecars",
            "return batch == expected",
        ),
    )
    composed_path_checker = unique_function(
        composed_assembler, "check_affine_silu_replay_batch_against_paths"
    )
    require_fragments(
        composed_path_checker,
        (
            "affine = _load_object(affine_batch_path)",
            "activations = [_load_object(path) for path in activation_batch_paths]",
            "affine_batch_json_sha256=_sha256(affine_batch_path)",
            "_sha256(path) for path in activation_batch_paths",
            "return batch == expected",
        ),
    )
    composed_renderer = unique_function(
        composed_assembler, "render_affine_silu_replay_batch_lean"
    )
    require_fragments(
        composed_renderer,
        (
            "_IDENTIFIER.fullmatch(namespace) is None",
            "Float32AffineSiLUReplayCertificate",
            "Sidecar hashes are provenance metadata; the kernel checks the payload below.",
            "Float32AffineSiLUReplayBatch",
            "expectedCount :=",
            "certificateBatch_is_accepted",
            "certificateBatch_total_error_is_bounded",
            "#print axioms certificateBatch_is_accepted",
        ),
    )
    composed_exclusive_writer = unique_function(composed_assembler, "_write_exclusive")
    require_fragments(
        composed_exclusive_writer, ("path.open('x', encoding='utf-8')",)
    )
    checks["source_bound_word_connected_affine_silu_replay_composition"] = True

    boolean_report = unique_function(source, "boolean_mask_report")
    require_fragments(
        boolean_report,
        (
            "value.dtype != torch.bool",
            "value.ndim not in (2, 3)",
            "value.detach().cpu().contiguous()",
            "'schema': 'boolean-coordinate-mask.v1'",
            "'tensor_sha256': _tensor_sha256(tensor)",
            "'values': values",
        ),
    )
    hidden_builder = unique_function(
        hidden_assembler, "hidden_stage_replay_batch_from_sources"
    )
    require_fragments(
        hidden_builder,
        (
            "not check_affine_silu_replay_batch_record(affine_silu_batch)",
            "affine_silu_batch['source_probe_json_sha256'] != source_probe_json_sha256",
            "affine_silu_batch['source_binding'] != _source_binding(probe)",
            "(silu(linear(previous_center)) + error_site) * node_mask",
            "validate_word_report(activation_report)",
            "validate_word_report(error_report)",
            "validate_word_report(sum_report)",
            "validate_boolean_mask_report(mask_report)",
            "validate_word_report(center_report)",
            "_hidden_stage_replay_batch_from_bound_reports",
        ),
    )
    hidden_bound_builder = unique_function(
        hidden_assembler, "_hidden_stage_replay_batch_from_bound_reports"
    )
    require_fragments(
        hidden_bound_builder,
        (
            "not check_affine_silu_replay_batch_record(affine_silu_batch)",
            "affine_silu_batch['source_probe_json_sha256'] != source_probe_json_sha256",
            "affine_silu_batch['source_binding'] != source_binding",
            "validate_word_report(activation_report)",
            "validate_word_report(error_report)",
            "validate_word_report(sum_report)",
            "validate_boolean_mask_report(mask_report)",
            "validate_word_report(center_report)",
            "_activation_output_words(affine_silu_batch) != activation_words",
            "add_error = abs(observed_sum - (activation + error))",
            "mask_error = abs(observed_center - int(active) * observed_sum)",
            "'addition_local_error': _fraction_record(add_error)",
            "'mask_local_error': _fraction_record(mask_error)",
        ),
    )
    hidden_checker = unique_function(
        hidden_assembler, "check_hidden_stage_replay_batch_record"
    )
    require_fragments(
        hidden_checker,
        (
            "batch.get('schema') not in (HIDDEN_STAGE_BATCH_SCHEMA, HIDDEN_STAGE_SELECTION_SCHEMA)",
            "_hidden_stage_replay_batch_from_bound_reports",
            "return batch == expected",
        ),
    )
    hidden_path_checker = unique_function(
        hidden_assembler, "check_hidden_stage_replay_batch_against_paths"
    )
    require_fragments(
        hidden_path_checker,
        (
            "sha256_file(source_probe_path)",
            "sha256_file(affine_silu_batch_path)",
            "return batch == expected",
        ),
    )
    hidden_renderer = unique_function(
        hidden_assembler, "render_hidden_stage_replay_batch_lean"
    )
    require_fragments(
        hidden_renderer,
        (
            "_IDENTIFIER.fullmatch(namespace) is None",
            "_IDENTIFIER.fullmatch(upstream_namespace) is None",
            "_MODULE.fullmatch(upstream_module) is None",
            "Float32HiddenStageReplayCertificate",
            "Float32AddMaskReplay.check_eq_true_iff",
            "Float32HiddenStageReplayBatch",
            "certificateBatch_is_accepted",
            "certificateBatch_total_error_is_bounded",
            "#print axioms certificateBatch_is_accepted",
        ),
    )
    checks["source_bound_word_connected_complete_hidden_stage_replay"] = True

    full_builder = unique_function(
        full_assembler,
        "three_hidden_stage_readout_replay_batch_from_sources",
    )
    require_fragments(
        full_builder,
        (
            "len(hidden_stage_batches) != 3",
            "len(hidden_stage_batch_json_sha256s) != 3",
            "not check_hidden_stage_replay_batch_record(batch)",
            "not check_affine_replay_batch_record(readout_affine_batch)",
            "[batch['site_index'] for batch in hidden_stage_batches] != [0, 1, 2]",
            "readout_affine_batch['layer_role'] != 'final_affine_readout'",
            "second['columns'] != hidden_dim",
            "third['columns'] != hidden_dim",
            "first_output != second_input",
            "second_output != third_input",
            "third_output != readout_input",
            "'hidden_stage_batch_json_sha256s': list(hidden_stage_batch_json_sha256s)",
            "'readout_affine_batch_json_sha256': readout_affine_batch_json_sha256",
        ),
    )
    full_checker = unique_function(
        full_assembler,
        "check_three_hidden_stage_readout_replay_batch_record",
    )
    require_fragments(
        full_checker,
        (
            "batch.get('schema') not in (FULL_REPLAY_BATCH_SCHEMA, FULL_REPLAY_SELECTION_SCHEMA)",
            "three_hidden_stage_readout_replay_batch_from_sources",
            "return batch == expected",
        ),
    )
    full_path_checker = unique_function(
        full_assembler,
        "check_three_hidden_stage_readout_replay_batch_against_paths",
    )
    require_fragments(
        full_path_checker,
        (
            "len(hidden_stage_batch_paths) != 3",
            "len(hidden_affine_silu_batch_paths) != 3",
            "check_hidden_stage_replay_batch_against_paths",
            "affine_replay_batch_from_probe",
            "site_index=3",
            "sha256_file(path) for path in hidden_stage_batch_paths",
            "return batch == expected",
        ),
    )
    full_renderer = unique_function(
        full_assembler,
        "render_three_hidden_stage_readout_replay_batch_lean",
    )
    require_fragments(
        full_renderer,
        (
            "_IDENTIFIER.fullmatch(namespace) is None",
            "len(hidden_namespaces) != 3",
            "len(hidden_modules) != 3",
            "_IDENTIFIER.fullmatch(readout_namespace) is None",
            "_MODULE.fullmatch(readout_module) is None",
            "Float32ThreeHiddenStageReadoutReplayCertificate",
            "Float32ThreeHiddenStageReadoutReplayBatch",
            "certificateBatch_is_accepted",
            "#print axioms certificateBatch_is_accepted",
        ),
    )
    full_exclusive_writer = unique_function(full_assembler, "_write_exclusive")
    require_fragments(
        full_exclusive_writer,
        ("path.open('x', encoding='utf-8')",),
    )
    checks["source_bound_three_hidden_stage_and_readout_replay"] = True

    probe_fixture_path = (
        source_root / "tests/fixtures/activation_replay_probe_fixture_v1.json"
    )
    batch_fixture_path = (
        THEOREM_ROOT / "artifacts/conformance/pc_activation_replay_batch_fixture_v1.json"
    )
    coverage_fixture_path = (
        THEOREM_ROOT / "artifacts/conformance/pc_activation_replay_coverage_fixture_v1.json"
    )
    lean_fixture_path = (
        THEOREM_ROOT
        / "Mettapedia/MachineLearning/NeuralNetworks/CreditTransport/"
        "Float32ActivationReplayBatchGeneratedFixture.lean"
    )
    affine_probe_fixture_path = (
        source_root / "tests/fixtures/affine_replay_probe_fixture_v1.json"
    )
    affine_batch_fixture_path = (
        THEOREM_ROOT / "artifacts/conformance/pc_affine_replay_batch_fixture_v1.json"
    )
    affine_lean_fixture_path = (
        THEOREM_ROOT
        / "Mettapedia/MachineLearning/NeuralNetworks/CreditTransport/"
        "Float32AffineReplayBatchGeneratedFixture.lean"
    )
    composed_probe_fixture_path = (
        source_root / "tests/fixtures/affine_silu_replay_probe_fixture_v1.json"
    )
    composed_affine_fixture_path = (
        THEOREM_ROOT
        / "artifacts/conformance/pc_affine_silu_affine_batch_fixture_v1.json"
    )
    composed_activation_fixture_path = (
        THEOREM_ROOT
        / "artifacts/conformance/pc_affine_silu_activation_batch_fixture_v1.json"
    )
    composed_batch_fixture_path = (
        THEOREM_ROOT
        / "artifacts/conformance/pc_affine_silu_replay_batch_fixture_v1.json"
    )
    composed_lean_fixture_path = (
        THEOREM_ROOT
        / "Mettapedia/MachineLearning/NeuralNetworks/CreditTransport/"
        "Float32AffineSiLUReplayBatchGeneratedFixture.lean"
    )
    hidden_probe_fixture_path = (
        source_root / "tests/fixtures/hidden_stage_replay_probe_fixture_v1.json"
    )
    hidden_affine_fixture_path = (
        THEOREM_ROOT
        / "artifacts/conformance/pc_hidden_stage_affine_batch_fixture_v1.json"
    )
    hidden_activation_fixture_path = (
        THEOREM_ROOT
        / "artifacts/conformance/pc_hidden_stage_activation_batch_fixture_v1.json"
    )
    hidden_affine_silu_fixture_path = (
        THEOREM_ROOT
        / "artifacts/conformance/pc_hidden_stage_affine_silu_batch_fixture_v1.json"
    )
    hidden_batch_fixture_path = (
        THEOREM_ROOT
        / "artifacts/conformance/pc_hidden_stage_replay_batch_fixture_v1.json"
    )
    hidden_affine_silu_lean_fixture_path = (
        THEOREM_ROOT
        / "Mettapedia/MachineLearning/NeuralNetworks/CreditTransport/"
        "Float32AffineSiLUMessyReplayBatchGeneratedFixture.lean"
    )
    hidden_lean_fixture_path = (
        THEOREM_ROOT
        / "Mettapedia/MachineLearning/NeuralNetworks/CreditTransport/"
        "Float32HiddenStageReplayBatchGeneratedFixture.lean"
    )
    full_probe_fixture_path = (
        source_root
        / "tests/fixtures/three_hidden_stage_readout_probe_fixture_v1.json"
    )
    full_affine_fixture_paths = [
        THEOREM_ROOT
        / "artifacts/conformance/"
        f"pc_three_hidden_stage_site{site}_affine_batch_fixture_v1.json"
        for site in range(3)
    ]
    full_activation_fixture_paths = [
        THEOREM_ROOT
        / "artifacts/conformance/"
        f"pc_three_hidden_stage_site{site}_activation_batch_fixture_v1.json"
        for site in range(3)
    ]
    full_affine_silu_fixture_paths = [
        THEOREM_ROOT
        / "artifacts/conformance/"
        f"pc_three_hidden_stage_site{site}_affine_silu_batch_fixture_v1.json"
        for site in range(3)
    ]
    full_hidden_fixture_paths = [
        THEOREM_ROOT
        / "artifacts/conformance/"
        f"pc_three_hidden_stage_site{site}_hidden_stage_batch_fixture_v1.json"
        for site in range(3)
    ]
    full_affine_lean_fixture_paths = [
        THEOREM_ROOT
        / "Mettapedia/MachineLearning/NeuralNetworks/CreditTransport/"
        f"Float32ThreeHiddenStageSite{site}AffineReplayBatchGeneratedFixture.lean"
        for site in range(3)
    ]
    full_activation_lean_fixture_paths = [
        THEOREM_ROOT
        / "Mettapedia/MachineLearning/NeuralNetworks/CreditTransport/"
        f"Float32ThreeHiddenStageSite{site}ActivationReplayBatchGeneratedFixture.lean"
        for site in range(3)
    ]
    full_affine_silu_lean_fixture_paths = [
        THEOREM_ROOT
        / "Mettapedia/MachineLearning/NeuralNetworks/CreditTransport/"
        f"Float32ThreeHiddenStageSite{site}AffineSiLUReplayBatchGeneratedFixture.lean"
        for site in range(3)
    ]
    full_hidden_lean_fixture_paths = [
        THEOREM_ROOT
        / "Mettapedia/MachineLearning/NeuralNetworks/CreditTransport/"
        f"Float32ThreeHiddenStageSite{site}HiddenStageReplayBatchGeneratedFixture.lean"
        for site in range(3)
    ]
    full_readout_fixture_path = (
        THEOREM_ROOT
        / "artifacts/conformance/"
        "pc_three_hidden_stage_readout_affine_batch_fixture_v1.json"
    )
    full_readout_lean_fixture_path = (
        THEOREM_ROOT
        / "Mettapedia/MachineLearning/NeuralNetworks/CreditTransport/"
        "Float32ThreeHiddenStageReadoutAffineReplayBatchGeneratedFixture.lean"
    )
    full_batch_fixture_path = (
        THEOREM_ROOT
        / "artifacts/conformance/"
        "pc_three_hidden_stage_readout_replay_batch_fixture_v1.json"
    )
    full_lean_fixture_path = (
        THEOREM_ROOT
        / "Mettapedia/MachineLearning/NeuralNetworks/CreditTransport/"
        "Float32ThreeHiddenStageReadoutReplayBatchGeneratedFixture.lean"
    )
    sys.path.insert(0, str(source_root))
    try:
        emitter_module = importlib.import_module("eval.tgad_emit_activation_replay_batch")
        coverage_module = importlib.import_module(
            "eval.tgad_assemble_activation_replay_coverage"
        )
        affine_module = importlib.import_module("eval.tgad_emit_affine_replay_batch")
        composed_module = importlib.import_module(
            "eval.tgad_assemble_affine_silu_replay"
        )
        hidden_module = importlib.import_module(
            "eval.tgad_assemble_hidden_stage_replay"
        )
        full_module = importlib.import_module(
            "eval.tgad_assemble_three_hidden_stage_readout_replay"
        )
        reproduced_batch = emitter_module.activation_replay_batch_from_probe(
            json.loads(probe_fixture_path.read_text(encoding="utf-8")),
            source_probe_json_sha256=sha256(probe_fixture_path),
            site_index=0,
            start=0,
            count=2,
            terms=5,
        )
        reproduced_lean = emitter_module.render_activation_replay_batch_lean(
            reproduced_batch,
            namespace="GeneratedActivationReplayBatchFixture",
        )
        reproduced_coverage = coverage_module.activation_replay_coverage_from_paths(
            [batch_fixture_path]
        )
        reproduced_affine_batch = affine_module.affine_replay_batch_from_probe(
            json.loads(affine_probe_fixture_path.read_text(encoding="utf-8")),
            source_probe_json_sha256=sha256(affine_probe_fixture_path),
            site_index=0,
        )
        reproduced_affine_lean = affine_module.render_affine_replay_batch_lean(
            reproduced_affine_batch,
            namespace="GeneratedAffineReplayBatchFixture",
        )
        composed_probe = json.loads(
            composed_probe_fixture_path.read_text(encoding="utf-8")
        )
        composed_source_hash = sha256(composed_probe_fixture_path)
        reproduced_composed_affine = affine_module.affine_replay_batch_from_probe(
            composed_probe,
            source_probe_json_sha256=composed_source_hash,
            site_index=0,
        )
        reproduced_composed_activation = (
            emitter_module.activation_replay_batch_from_probe(
                composed_probe,
                source_probe_json_sha256=composed_source_hash,
                site_index=0,
                start=0,
                count=2,
                terms=5,
            )
        )
        reproduced_composed_batch = (
            composed_module.affine_silu_replay_batch_from_sidecars(
                reproduced_composed_affine,
                [reproduced_composed_activation],
                affine_batch_json_sha256=sha256(composed_affine_fixture_path),
                activation_batch_json_sha256s=[
                    sha256(composed_activation_fixture_path)
                ],
            )
        )
        reproduced_composed_lean = (
            composed_module.render_affine_silu_replay_batch_lean(
                reproduced_composed_batch,
                namespace="GeneratedAffineSiLUReplayBatchFixture",
            )
        )
        hidden_probe = json.loads(
            hidden_probe_fixture_path.read_text(encoding="utf-8")
        )
        hidden_source_hash = sha256(hidden_probe_fixture_path)
        reproduced_hidden_affine = affine_module.affine_replay_batch_from_probe(
            hidden_probe,
            source_probe_json_sha256=hidden_source_hash,
            site_index=0,
        )
        reproduced_hidden_activation = (
            emitter_module.activation_replay_batch_from_probe(
                hidden_probe,
                source_probe_json_sha256=hidden_source_hash,
                site_index=0,
                start=0,
                count=2,
                terms=8,
            )
        )
        reproduced_hidden_affine_silu = (
            composed_module.affine_silu_replay_batch_from_sidecars(
                reproduced_hidden_affine,
                [reproduced_hidden_activation],
                affine_batch_json_sha256=sha256(hidden_affine_fixture_path),
                activation_batch_json_sha256s=[
                    sha256(hidden_activation_fixture_path)
                ],
            )
        )
        reproduced_hidden_affine_silu_lean = (
            composed_module.render_affine_silu_replay_batch_lean(
                reproduced_hidden_affine_silu,
                namespace="GeneratedAffineSiLUMessyReplayBatchFixture",
            )
        )
        reproduced_hidden_batch = hidden_module.hidden_stage_replay_batch_from_sources(
            reproduced_hidden_affine_silu,
            hidden_probe,
            source_probe_json_sha256=hidden_source_hash,
            affine_silu_batch_json_sha256=sha256(hidden_affine_silu_fixture_path),
        )
        reproduced_hidden_lean = hidden_module.render_hidden_stage_replay_batch_lean(
            reproduced_hidden_batch,
            namespace="GeneratedHiddenStageReplayBatchFixture",
            upstream_namespace="GeneratedAffineSiLUMessyReplayBatchFixture",
            upstream_module=(
                "Mettapedia.MachineLearning.NeuralNetworks.CreditTransport."
                "Float32AffineSiLUMessyReplayBatchGeneratedFixture"
            ),
        )
        full_probe = json.loads(
            full_probe_fixture_path.read_text(encoding="utf-8")
        )
        full_source_hash = sha256(full_probe_fixture_path)
        reproduced_full_affines = []
        reproduced_full_activations = []
        reproduced_full_affine_silus = []
        reproduced_full_hidden = []
        reproduced_full_affine_lean = []
        reproduced_full_activation_lean = []
        reproduced_full_affine_silu_lean = []
        reproduced_full_hidden_lean = []
        for site in range(3):
            affine = affine_module.affine_replay_batch_from_probe(
                full_probe,
                source_probe_json_sha256=full_source_hash,
                site_index=site,
            )
            activation = emitter_module.activation_replay_batch_from_probe(
                full_probe,
                source_probe_json_sha256=full_source_hash,
                site_index=site,
                start=0,
                count=2,
                terms=8,
            )
            affine_silu = composed_module.affine_silu_replay_batch_from_sidecars(
                affine,
                [activation],
                affine_batch_json_sha256=sha256(
                    full_affine_fixture_paths[site]
                ),
                activation_batch_json_sha256s=[
                    sha256(full_activation_fixture_paths[site])
                ],
            )
            hidden = hidden_module.hidden_stage_replay_batch_from_sources(
                affine_silu,
                full_probe,
                source_probe_json_sha256=full_source_hash,
                affine_silu_batch_json_sha256=sha256(
                    full_affine_silu_fixture_paths[site]
                ),
            )
            reproduced_full_affines.append(affine)
            reproduced_full_activations.append(activation)
            reproduced_full_affine_silus.append(affine_silu)
            reproduced_full_hidden.append(hidden)
            reproduced_full_affine_lean.append(
                affine_module.render_affine_replay_batch_lean(
                    affine,
                    namespace=(
                        f"GeneratedThreeHiddenStageSite{site}AffineReplayBatchFixture"
                    ),
                )
            )
            reproduced_full_activation_lean.append(
                emitter_module.render_activation_replay_batch_lean(
                    activation,
                    namespace=(
                        f"GeneratedThreeHiddenStageSite{site}ActivationReplayBatchFixture"
                    ),
                )
            )
            reproduced_full_affine_silu_lean.append(
                composed_module.render_affine_silu_replay_batch_lean(
                    affine_silu,
                    namespace=(
                        f"GeneratedThreeHiddenStageSite{site}AffineSiLUReplayBatchFixture"
                    ),
                )
            )
            reproduced_full_hidden_lean.append(
                hidden_module.render_hidden_stage_replay_batch_lean(
                    hidden,
                    namespace=(
                        f"GeneratedThreeHiddenStageSite{site}HiddenStageReplayBatchFixture"
                    ),
                    upstream_namespace=(
                        f"GeneratedThreeHiddenStageSite{site}AffineSiLUReplayBatchFixture"
                    ),
                    upstream_module=(
                        "Mettapedia.MachineLearning.NeuralNetworks.CreditTransport."
                        f"Float32ThreeHiddenStageSite{site}AffineSiLUReplayBatchGeneratedFixture"
                    ),
                )
            )
        reproduced_full_readout = affine_module.affine_replay_batch_from_probe(
            full_probe,
            source_probe_json_sha256=full_source_hash,
            site_index=3,
        )
        reproduced_full_readout_lean = (
            affine_module.render_affine_replay_batch_lean(
                reproduced_full_readout,
                namespace=(
                    "GeneratedThreeHiddenStageReadoutAffineReplayBatchFixture"
                ),
            )
        )
        reproduced_full_batch = (
            full_module.three_hidden_stage_readout_replay_batch_from_sources(
                reproduced_full_hidden,
                reproduced_full_readout,
                source_probe_json_sha256=full_source_hash,
                hidden_stage_batch_json_sha256s=[
                    sha256(path) for path in full_hidden_fixture_paths
                ],
                readout_affine_batch_json_sha256=sha256(
                    full_readout_fixture_path
                ),
            )
        )
        reproduced_full_lean = (
            full_module.render_three_hidden_stage_readout_replay_batch_lean(
                reproduced_full_batch,
                namespace="GeneratedThreeHiddenStageReadoutReplayBatchFixture",
                hidden_namespaces=[
                    f"GeneratedThreeHiddenStageSite{site}HiddenStageReplayBatchFixture"
                    for site in range(3)
                ],
                hidden_modules=[
                    "Mettapedia.MachineLearning.NeuralNetworks.CreditTransport."
                    f"Float32ThreeHiddenStageSite{site}HiddenStageReplayBatchGeneratedFixture"
                    for site in range(3)
                ],
                readout_namespace=(
                    "GeneratedThreeHiddenStageReadoutAffineReplayBatchFixture"
                ),
                readout_module=(
                    "Mettapedia.MachineLearning.NeuralNetworks.CreditTransport."
                    "Float32ThreeHiddenStageReadoutAffineReplayBatchGeneratedFixture"
                ),
            )
        )
    finally:
        sys.path.pop(0)
    checks["generated_batch_json_reproduces_exactly"] = reproduced_batch == json.loads(
        batch_fixture_path.read_text(encoding="utf-8")
    )
    checks["generated_batch_lean_reproduces_exactly"] = (
        reproduced_lean == lean_fixture_path.read_text(encoding="utf-8")
    )
    checks["generated_coverage_json_reproduces_exactly"] = (
        reproduced_coverage
        == json.loads(coverage_fixture_path.read_text(encoding="utf-8"))
    )
    checks["generated_coverage_rechecks_exact_sidecars"] = (
        coverage_module.check_activation_replay_coverage_manifest(
            reproduced_coverage, [batch_fixture_path]
        )
    )
    checks["generated_affine_batch_json_reproduces_exactly"] = (
        reproduced_affine_batch
        == json.loads(affine_batch_fixture_path.read_text(encoding="utf-8"))
    )
    checks["generated_affine_batch_lean_reproduces_exactly"] = (
        reproduced_affine_lean
        == affine_lean_fixture_path.read_text(encoding="utf-8")
    )
    checks["generated_affine_batch_rechecks_exactly"] = (
        affine_module.check_affine_replay_batch_record(reproduced_affine_batch)
    )
    checks["generated_composed_affine_json_reproduces_exactly"] = (
        reproduced_composed_affine
        == json.loads(composed_affine_fixture_path.read_text(encoding="utf-8"))
    )
    checks["generated_composed_activation_json_reproduces_exactly"] = (
        reproduced_composed_activation
        == json.loads(composed_activation_fixture_path.read_text(encoding="utf-8"))
    )
    checks["generated_composed_batch_json_reproduces_exactly"] = (
        reproduced_composed_batch
        == json.loads(composed_batch_fixture_path.read_text(encoding="utf-8"))
    )
    checks["generated_composed_batch_rechecks_exact_sidecars"] = (
        composed_module.check_affine_silu_replay_batch_against_paths(
            reproduced_composed_batch,
            composed_affine_fixture_path,
            [composed_activation_fixture_path],
        )
    )
    checks["generated_composed_lean_reproduces_exactly"] = (
        reproduced_composed_lean
        == composed_lean_fixture_path.read_text(encoding="utf-8")
    )
    checks["generated_hidden_affine_json_reproduces_exactly"] = (
        reproduced_hidden_affine
        == json.loads(hidden_affine_fixture_path.read_text(encoding="utf-8"))
    )
    checks["generated_hidden_activation_json_reproduces_exactly"] = (
        reproduced_hidden_activation
        == json.loads(hidden_activation_fixture_path.read_text(encoding="utf-8"))
    )
    checks["generated_hidden_affine_silu_json_reproduces_exactly"] = (
        reproduced_hidden_affine_silu
        == json.loads(hidden_affine_silu_fixture_path.read_text(encoding="utf-8"))
    )
    checks["generated_hidden_affine_silu_lean_reproduces_exactly"] = (
        reproduced_hidden_affine_silu_lean
        == hidden_affine_silu_lean_fixture_path.read_text(encoding="utf-8")
    )
    checks["generated_hidden_batch_json_reproduces_exactly"] = (
        reproduced_hidden_batch
        == json.loads(hidden_batch_fixture_path.read_text(encoding="utf-8"))
    )
    checks["generated_hidden_batch_rechecks_exact_paths"] = (
        hidden_module.check_hidden_stage_replay_batch_against_paths(
            reproduced_hidden_batch,
            hidden_affine_silu_fixture_path,
            hidden_probe_fixture_path,
        )
    )
    checks["generated_hidden_lean_reproduces_exactly"] = (
        reproduced_hidden_lean
        == hidden_lean_fixture_path.read_text(encoding="utf-8")
    )
    checks["generated_hidden_nonzero_addition_error_is_exact"] = (
        reproduced_hidden_batch["records"][0]["coordinates"][0][
            "addition_local_error"
        ]
        == {"numerator_decimal": "1", "denominator_decimal": "134217728"}
    )
    checks["generated_full_hidden_affine_json_reproduces_exactly"] = all(
        value == json.loads(path.read_text(encoding="utf-8"))
        for value, path in zip(
            reproduced_full_affines,
            full_affine_fixture_paths,
            strict=True,
        )
    )
    checks["generated_full_hidden_activation_json_reproduces_exactly"] = all(
        value == json.loads(path.read_text(encoding="utf-8"))
        for value, path in zip(
            reproduced_full_activations,
            full_activation_fixture_paths,
            strict=True,
        )
    )
    checks["generated_full_hidden_affine_silu_json_reproduces_exactly"] = all(
        value == json.loads(path.read_text(encoding="utf-8"))
        for value, path in zip(
            reproduced_full_affine_silus,
            full_affine_silu_fixture_paths,
            strict=True,
        )
    )
    checks["generated_full_hidden_json_reproduces_exactly"] = all(
        value == json.loads(path.read_text(encoding="utf-8"))
        for value, path in zip(
            reproduced_full_hidden,
            full_hidden_fixture_paths,
            strict=True,
        )
    )
    checks["generated_full_hidden_affine_lean_reproduces_exactly"] = all(
        value == path.read_text(encoding="utf-8")
        for value, path in zip(
            reproduced_full_affine_lean,
            full_affine_lean_fixture_paths,
            strict=True,
        )
    )
    checks["generated_full_hidden_activation_lean_reproduces_exactly"] = all(
        value == path.read_text(encoding="utf-8")
        for value, path in zip(
            reproduced_full_activation_lean,
            full_activation_lean_fixture_paths,
            strict=True,
        )
    )
    checks["generated_full_hidden_affine_silu_lean_reproduces_exactly"] = all(
        value == path.read_text(encoding="utf-8")
        for value, path in zip(
            reproduced_full_affine_silu_lean,
            full_affine_silu_lean_fixture_paths,
            strict=True,
        )
    )
    checks["generated_full_hidden_lean_reproduces_exactly"] = all(
        value == path.read_text(encoding="utf-8")
        for value, path in zip(
            reproduced_full_hidden_lean,
            full_hidden_lean_fixture_paths,
            strict=True,
        )
    )
    checks["generated_full_readout_json_reproduces_exactly"] = (
        reproduced_full_readout
        == json.loads(full_readout_fixture_path.read_text(encoding="utf-8"))
    )
    checks["generated_full_readout_lean_reproduces_exactly"] = (
        reproduced_full_readout_lean
        == full_readout_lean_fixture_path.read_text(encoding="utf-8")
    )
    checks["generated_full_chain_json_reproduces_exactly"] = (
        reproduced_full_batch
        == json.loads(full_batch_fixture_path.read_text(encoding="utf-8"))
    )
    checks["generated_full_chain_rechecks_exact_paths"] = (
        full_module.check_three_hidden_stage_readout_replay_batch_against_paths(
            reproduced_full_batch,
            full_hidden_fixture_paths,
            full_affine_silu_fixture_paths,
            full_readout_fixture_path,
            full_probe_fixture_path,
        )
    )
    checks["generated_full_chain_lean_reproduces_exactly"] = (
        reproduced_full_lean == full_lean_fixture_path.read_text(encoding="utf-8")
    )
    checks["generated_full_chain_retains_nonzero_local_error"] = (
        reproduced_full_batch["hidden_stage_batches"][0]["records"][0]
        ["coordinates"][0]["addition_local_error"]
        == {"numerator_decimal": "1", "denominator_decimal": "134217728"}
    )

    center_reports = unique_function(
        source, "audited_hidden_center_float32_certificates"
    )
    require_fragments(
        center_reports,
        (
            "len(errors) != adapter.hidden_sites",
            "preactivation = adapter.layers[index](value)",
            "prediction = torch.nn.functional.silu(preactivation)",
            "adapter._hidden_block(index, value)",
            "torch.equal(prediction, source_prediction)",
            "error.shape != prediction.shape",
            "detached_error = error.detach()",
            "pre_mask_sum = prediction + detached_error",
            "expanded_mask = _expanded_active_mask(node_mask, prediction)",
            "value = (pre_mask_sum * expanded_mask.to(dtype=prediction.dtype)).detach()",
            "exact_float32_entrywise_l1_report(value)",
            "exact_float32_entrywise_l1_report(preactivation)",
            "exact_float32_entrywise_l1_report(prediction)",
            "exact_float32_entrywise_l1_report(detached_error)",
            "exact_float32_entrywise_l1_report(pre_mask_sum)",
            "boolean_mask_report(expanded_mask)",
            "float32 evaluation equals the ideal decoded-real map",
        ),
    )
    checks["audited_hidden_centers_follow_source_recurrence"] = True

    final_readout_report = unique_function(
        source,
        "audited_final_readout_float32_certificate",
    )
    require_fragments(
        final_readout_report,
        (
            "len(errors) != adapter.hidden_sites",
            "prediction = adapter._hidden_block(index, value)",
            "_expanded_active_mask(node_mask, prediction)",
            "affine_input = value",
            "affine_output = adapter.layers[-1](affine_input)",
            "adapter.forward_with_errors(parent_memory, node_mask, errors)",
            "torch.equal(affine_output, source_output)",
            "masked_output = (affine_output * expanded_mask.to(dtype=affine_output.dtype)).detach()",
            "model.residual_from_errors(parent_memory, node_mask, errors)",
            "torch.equal(masked_output, source_residual)",
            "'source_expression': 'linear(third_hidden_center)'",
            "'source_residual_expression': 'linear(third_hidden_center) * node_mask'",
            "'source_final_affine_exact_match': True",
            "'source_masked_residual_exact_match': True",
        ),
    )
    checks["audited_final_readout_separates_affine_and_mask"] = True

    validator = unique_function(source, "_validate_error_tuple")
    require_fragments(validator, ("len(errors) != 3", "_expanded_active_mask"))
    require_fragments(validator, ("error.shape != first.shape", "share one storage shape"))
    pack = unique_function(source, "pack_active_errors")
    unpack = unique_function(source, "unpack_active_errors")
    require_fragments(pack, ("_validate_error_tuple", "error.masked_select", "torch.cat"))
    require_fragments(
        unpack,
        (
            "_validate_error_tuple",
            "torch.zeros_like(template).masked_scatter",
            "offset != active.numel()",
        ),
    )
    checks["three_site_masked_isometry_boundary"] = True

    layout = unique_function(source, "active_layout_report")
    require_fragments(
        layout,
        (
            "node_mask_sha256",
            "site_active_dimensions",
            "site_order",
            "within_site_order",
            "flat_index_formula",
            "active_layout_sha256",
            "norm_isometry_absolute_error",
            "inactive_reconstruction_maximum_absolute_value",
        ),
    )
    checks["layout_provenance_is_hashed"] = True

    hvp = unique_function(source, "hessian_vector_product")
    require_fragments(
        hvp,
        (
            "torch.autograd.grad(value, variable, create_graph=True)[0]",
            "torch.autograd.grad(directional, variable, allow_unused=True)[0]",
        ),
    )
    lanczos = unique_function(source, "lanczos_ritz_probe")
    require_fragments(
        lanczos,
        (
            "for vector in basis:",
            "torch.linalg.eigh(tridiagonal)",
            "symmetry_residual",
            "minimum_residual",
            "maximum_residual",
        ),
    )
    checks["exact_local_hvp_and_diagnostic_ritz"] = True

    build = unique_function(source, "build_active_curvature_probe")
    require_fragments(
        build,
        (
            "model_before = nested_state_hash(model.state_dict())",
            "templates = tuple((error.detach() for error in inferred.errors))",
            "with frozen_parameters(model):",
            "center_variable = active_point.detach().clone().requires_grad_(True)",
            "center_gradient = torch.autograd.grad(center_total_energy, center_variable)[0].detach()",
            "hypothetical_next = active_point - accepted_rate * center_gradient",
            "total_hvp(shift_direction) - task_hvp(shift_direction) - registered_config.precision * shift_direction",
            "certificate_status",
            "center_is_assumed_stationary",
            "OBSERVATIONS_EMITTED_PREMISES_OPEN",
            "certified_uniform_jacobian_variation_on_the_declared_ball",
            "nonlinear_readout_transport_obligation",
            "threeSiteResidualBallBudget",
            "declared_error_coordinate_center_and_positive_radius",
            "trained_affine_float32_certificates",
            "audited_hidden_center_float32_certificates",
            "audited_final_readout_float32_certificate",
            "kernel_replay_of_hash_bound_float32_word_matrices",
            "certified_torch_linear_row_major_layout_bridge",
            "certified_runtime_to_exact_initial_hidden_input_mismatch_bound",
            "authenticated_campaign_full_hidden_stage_replay_and_endpoint_binding_for_each_hidden_stage",
            "authenticated_campaign_final_readout_probe_and_kernel_replay",
            "kernel_replay_of_hash_bound_audited_center_word_vectors",
            "certified_frozen_task_gradient_lipschitz_on_readout_image",
            "certified_frozen_task_gradient_norm_on_readout_image",
            "three_site_residual_r_j_h_bounds_compose_by_the_exact_masked_recurrence",
            "masked_affine_silu_r_j_h_rates_follow_from_linear_norm_and_region_radius",
            "zero_one_node_mask_is_nonexpansive_with_constant_jacobian",
            "intermediate_site_balls_are_derived_from_error_ball_and_injection_norms",
            "finite_matrix_operator_norm_is_bounded_by_entrywise_l1",
            "audited_runtime_center_mismatch_adds_to_the_hidden_ball_radius",
            "local_evaluation_and_input_mismatch_compose_by_nested_rate_recurrence",
            "coordinatewise_interval_errors_sum_to_a_euclidean_local_error_certificate",
            "scalar_expression_range_and_evaluation_error_certificates_replay_add_multiply_mask_and_unary_nodes",
            "registered_square_sigmoid_and_silu_have_exact_real_semantics_and_regional_rate_bounds",
            "rational_wire_checker_accepts_only_the_supported_algebraic_certificate_subset",
            "rational_exp_enclosure_checker_proves_interval_containment_on_its_declared_region",
            "power_of_two_range_reduction_lifts_checked_small_region_exp_enclosures",
            "rational_sigmoid_and_silu_enclosure_checkers_prove_exact_real_output_intervals",
            "direct_and_range_reduced_activation_certificates_share_one_checked_sum_type",
            "rational_unary_wire_checker_composes_algebraic_input_error_with_activation_enclosure_error",
            "rational_mixed_expression_checker_recursively_composes_algebraic_mask_and_checked_unary_nodes",
            "binary32_activation_replay_checker_binds_exact_input_and_output_words_to_a_rational_activation_enclosure",
            "finite_nonempty_activation_replay_batches_check_count_every_member_and_summed_error",
            "complete_activation_replay_coverage_checks_source_identity_no_gaps_no_overlaps_exact_count_and_global_error",
            "binary32_affine_replay_recomputes_exact_decoded_real_dot_products_and_supplies_local_evaluation_error",
            "word_connected_affine_silu_batches_compose_pointwise_local_error_and_summed_batch_error",
            "word_connected_hidden_stage_batches_compose_affine_silu_error_addition_and_boolean_mask_error",
            "word_connected_three_hidden_stage_replay_transports_local_errors_by_declared_point_pair_rates",
            "word_connected_final_affine_readout_extends_the_three_hidden_stage_error_recurrence",
            "registered_silu_and_sigmoid_wire_nodes_require_an_explicit_rational_enclosure_and_remain_unbound_to_the_float32_backend",
            "emitted_activation_word_pairs_are_replay_inputs_not_backend_correctness_certificates",
            "generated_sidecar_hash_comments_are_metadata_not_kernel_evidence",
            "synthetic_full_hidden_stage_replay_does_not_establish_authenticated_campaign_execution",
            "synthetic_three_hidden_stage_and_readout_replay_does_not_establish_authenticated_campaign_execution",
            "euclidean_runtime_center_norm_is_bounded_by_entrywise_l1",
            "ball_admission_inequality",
            "no adaptive or accelerated training rule is executed",
            "model state changed during active-curvature probing",
        ),
    )
    checks["read_only_probe_and_nonclaims"] = True

    loader = unique_function(source, "_load_checkpoint_probe")
    require_fragments(
        loader,
        (
            "rule = 'error_coordinate_pc'",
            "payload.get('schema') != 'tgad.gen9_pc.partial_checkpoint.v1'",
            "campaign.resolved_ledger(seed, generation, registration_sha)",
            "checkpoint_sha256",
            "active_storage_boundary",
            "spectrum_polynomial",
            "curvature_drift",
            "regional_linearization",
            "nonlinear_readout_transport",
            "compositional_jacobian_bounds",
            "runtime_center_transport",
            "finite_precision_evaluation_error",
            "finite_coordinate_error_certificate",
            "finite_precision_expression_certificate",
            "registered_unary_expression_certificate",
            "rational_expression_certificate_checker",
            "rational_exp_enclosure_certificate",
            "rational_range_reduced_exp_enclosure_certificate",
            "rational_activation_enclosure_certificate",
            "rational_range_reduced_activation_enclosure_certificate",
            "rational_unary_wire_certificate_checker",
            "rational_mixed_expression_certificate_checker",
            "float32_activation_replay_certificate",
            "float32_activation_replay_batch_certificate",
            "float32_activation_replay_coverage_certificate",
            "float32_affine_replay_certificate",
            "float32_affine_silu_replay_certificate",
            "float32_add_mask_replay_certificate",
            "float32_hidden_stage_replay_certificate",
            "float32_three_hidden_stage_replay_certificate",
            "float32_three_hidden_stage_readout_replay_certificate",
            "silu_transition_bounds",
            "finite_matrix_operator_bounds",
            "masked_three_site_layout",
            "float32_checkpoint_matrix",
        ),
    )
    checks["sealed_checkpoint_and_theorem_binding"] = True

    calls = called_attributes(source)
    checks["no_parameter_update_call"] = "backward" not in calls and "step" not in calls
    required_missing = set(fixture["required_missing_certificates"])
    rendered_build = ast.unparse(build)
    checks["all_required_missing_certificates_emitted"] = all(
        repr(item) in rendered_build for item in required_missing
    )

    if not all(checks.values()):
        failed = sorted(name for name, passed in checks.items() if not passed)
        raise AssertionError(f"active-curvature source conformance failed: {failed}")
    return checks


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--source-root", required=True, type=Path)
    args = parser.parse_args()
    checks = check(args.source_root.resolve())
    print("Deep-ePC active-curvature source conformance: PASS")
    for name in sorted(checks):
        print(f"  {name}: PASS")


if __name__ == "__main__":
    main()
