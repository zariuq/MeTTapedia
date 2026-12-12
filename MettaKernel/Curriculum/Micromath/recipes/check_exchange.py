#!/usr/bin/env python3
"""Check an exchange between reusable Dedukti recipes and stock Micromath."""

import argparse
import json
import shutil
import subprocess
from pathlib import Path

from pack import (
    CURRICULUM, dictionary_bytes, packed_bytes, proof_occurrences, read_proof,
    schedule, verify_and_expand, with_layout,
)
from check_micromath_cetta import digest
from check_micromath_declarations import PROFILES, recorded
from check_micromath_dedukti import native_check, submission
from dedukti import write_solution, write_templates
from lower_dedukti import lower
from render_lean import render_lean
from render_machine import render_machine
from render_transform import render_transform

HERE = Path(__file__).resolve().parent


def native_verdict(checker, challenge, proof, expected, *output):
    result = subprocess.run(
        [checker, challenge, proof, *output], check=True, stdout=subprocess.PIPE, text=True,
    )
    if result.stdout.strip() != expected:
        raise ValueError(f"{checker.name}: wrong verdict {result.stdout.strip()!r}")


def build_machine(out, stock, paper_source=None):
    command = ["cc", "-O2", "-flto", "-Wall", "-Wextra", f"-I{stock}", f"-I{out}"]
    source_files = [stock / (name + ".c") for name in ("kernel", "snapshot", "proof-stream", "proof-file")]
    name = "recipe-check" if paper_source is None else "recipe-paper"
    if paper_source is not None:
        command += ["-DRECIPE_PAPER", "-Wno-unused-function", f"-I{paper_source}"]
        source_files.append(out / "transform.c")
    checker = out / name
    subprocess.run([*command, HERE / "recipe_checker.c", *source_files, "-o", checker], check=True)
    return checker


def exchange(opts):
    challenge_id = digest(opts.challenge)
    if challenge_id not in PROFILES:
        raise ValueError("the receiving Dedukti context needs a registered declaration manifest")
    authority, state = recorded(opts.challenge, opts.declarations, PROFILES[challenge_id])
    data = submission(opts.wire, opts.journal)
    header, slots, events, _, _, info = data
    roles = authority["roles"]
    if header != [authority["last_const"], len(authority["slots"]), roles["truth"],
                  roles["falsity"], roles["challenge"]] or slots != authority["slots"]:
        raise ValueError("the proof receipts use a different starting snapshot")
    if any(event["op"] == "OPAQUE" for event in events):
        raise ValueError("this source fragment requires all proof-time symbols to be compositions")
    with_layout(events, opts.layout)
    stream, shapes, visible = schedule(events, libraries=opts.library_size)
    visible = max(visible, len(slots))
    if not shapes:
        raise ValueError("the proof has no recurring primitive blocks to factor")
    expected = list(proof_occurrences(verify_and_expand(events, state, stream, visible)))
    native = opts.stock / "check-solution"
    native_verdict(native, opts.challenge, opts.layout, info["verdict"])

    out = opts.output
    out.mkdir()
    shutil.copyfile(CURRICULUM / "MmEquality.dk", out / "MmEquality.dk")
    write_templates(out / "ProofTemplates.dk", shapes)
    root_grants, grants = write_solution(out, data, stream, state)
    for name in ("MmEquality.dk", "Challenge.dk", "ProofTemplates.dk", "Solution.dk"):
        native_check(opts.dedukti, name, out)

    dictionary = dictionary_bytes(shapes)
    (out / "templates.bin").write_bytes(dictionary)
    package = packed_bytes(stream, visible, dictionary)
    proof = out / "proof.mir"
    proof.write_bytes(package)
    (out / "recipe_image.h").write_text(render_machine(shapes, dictionary))
    render_lean(out / "RecipeCertificates.lean", shapes)
    render_transform(out / "ProofTemplates.tcalc", shapes)

    artifacts = [out / "from-dedukti.ump", out / "expanded.ump"]
    lower(out / "Solution.dk", out / "templates.bin", opts.wire, artifacts[0])
    checker = build_machine(out, opts.stock)
    native_verdict(checker, opts.challenge, proof, info["verdict"], artifacts[1])
    if opts.rulec:
        subprocess.run(
            [opts.rulec, "--tcalc-paper", out / "ProofTemplates.tcalc",
             "--emit", out / "transform.c", "--emit-h", out / "transform.h"], check=True,
        )
        checker = build_machine(out, opts.stock, opts.cetta_source)
        artifacts.append(out / "paper-expanded.ump")
        native_verdict(checker, opts.challenge, proof, info["verdict"], artifacts[-1])
    for result in artifacts:
        native_verdict(native, opts.challenge, result, info["verdict"])
        realized = list(proof_occurrences(read_proof(result.read_bytes())[1]))
        if realized != expected:
            raise ValueError(f"{result.name} changed the ordered primitive proof")
    summary = {
        "challenge_sha256": challenge_id,
        "conclusion": info["root"],
        "grant_slots_in_root": root_grants,
        "declared_grants": grants,
        "primitive_instructions": len(events),
        "recipe_count": len(shapes),
        "calls": sum(shape is not None for _, _, _, shape in stream),
        "packed_instructions": len(stream),
        "packed_bytes_including_dictionary": len(package),
        "expanded_bytes": artifacts[1].stat().st_size,
        "stock_verified": [result.name for result in artifacts],
    }
    (out / "exchange.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--challenge", type=Path, required=True)
    cli.add_argument("--declarations", type=Path, required=True, help="registered builder provenance")
    cli.add_argument("--wire", type=Path, required=True, help="decoded trusted snapshot and native proof")
    cli.add_argument("--journal", type=Path, required=True, help="CeTTa receipt directory")
    cli.add_argument("--layout", type=Path, required=True, help="native proof with the input slot allocation")
    cli.add_argument("--stock", type=Path, required=True, help="Micromath sources and built check-solution")
    cli.add_argument("--dedukti", type=Path, required=True)
    cli.add_argument("--output", type=Path, required=True, help="a new output directory")
    cli.add_argument("--library-size", type=int, default=248)
    cli.add_argument("--rulec", type=Path)
    cli.add_argument("--cetta-source", type=Path, help="CeTTa headers used to build the rulec backend")
    opts = cli.parse_args()
    if bool(opts.rulec) != bool(opts.cetta_source):
        cli.error("--rulec and --cetta-source must be supplied together")
    for option in vars(opts):
        path = getattr(opts, option)
        if isinstance(path, Path):
            setattr(opts, option, path.resolve())
    exchange(opts)


if __name__ == "__main__":
    main()
