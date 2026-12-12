#!/usr/bin/env python3
"""Transport native Micromath challenge solutions through DAG, flat and cited-frame replay."""

import argparse
import hashlib
import json
import os
import shlex
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[2]
LEAN = PROJECT / "lean/mettapedia"
SET_FRAGMENTS = {"cantor": [], "cantor-finitary": ["--fragment", "finitary"]}
CASES = {
    **{name: "challenge proven" for name in SET_FRAGMENTS},
    "unsat5": "challenge proven",
    "sat5": "challenge disproven",
}
PRESENTATIONS = ("dag", "flat", "frames")


def run(argv, **kwargs):
    return subprocess.run(argv, check=True, **kwargs)


def require_refusal(argv, **kwargs):
    result = subprocess.run(argv, check=False, capture_output=True, **kwargs)
    if result.returncode != 1:
        raise ValueError(
            f"{Path(argv[0]).name} gave exit {result.returncode} for a required refusal"
        )
    return result


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def compile_adapter(upstream: Path, adapter: Path) -> Path:
    run(
        [
            *shlex.split(os.environ.get("CC", "cc")),
            "-O2",
            "-std=gnu11",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-I",
            upstream,
            HERE / "native_micromath.c",
            *(upstream / n for n in ("kernel.c", "snapshot.c", "proof-stream.c", "proof-file.c")),
            "-o",
            adapter,
        ]
    )
    return adapter


def prepare(upstream, work, cases):
    targets = ["check-solution"]
    if cases:
        targets.append("build-axioms")
    if any(c in SET_FRAGMENTS for c in cases):
        targets += ["definitions/build-cantor-bernstein-challenge", "prover/prove-cantor-bernstein"]
    if any(c not in SET_FRAGMENTS for c in cases):
        targets += ["sat/build-challenge"]
    if "sat5" in cases:
        targets += ["sat/disprove-model"]
    if "unsat5" in cases:
        targets += ["sat/prove-lrat"]
    run(["make", "-C", upstream, *targets])
    adapter = compile_adapter(upstream, work / "native_micromath")
    for case in cases:
        if case in SET_FRAGMENTS:
            run([upstream / "build-axioms", *SET_FRAGMENTS[case], work / (case + "-axioms.umd")])
    if any(c not in SET_FRAGMENTS for c in cases):
        run([upstream / "build-axioms", "--boolean", work / "boolean.umd"])
    return adapter


def generate(upstream, work, case, snapshot, proof):
    if case in SET_FRAGMENTS:
        run(
            [
                upstream / "definitions/build-cantor-bernstein-challenge",
                work / (case + "-axioms.umd"),
                snapshot,
            ]
        )
        run([upstream / "prover/prove-cantor-bernstein", snapshot, proof])
    else:
        examples = upstream / "sat/examples"
        run(
            [
                upstream / "sat/build-challenge",
                work / "boolean.umd",
                examples / (case + ".cnf"),
                snapshot,
            ]
        )
        if case == "sat5":
            run([upstream / "sat/disprove-model", snapshot, examples / "sat5.model", proof])
        else:
            run([upstream / "sat/prove-lrat", snapshot, examples / "unsat5.lrat", proof])


def stock_readout(upstream, adapter, manifest, proof, expected):
    verdict = run(
        [upstream / "check-solution", manifest, proof], capture_output=True, text=True
    ).stdout.strip()
    if verdict != expected:
        raise ValueError(f"unexpected stock verdict {verdict!r}")
    tag, *claim = run(
        [adapter, "observe", manifest, proof], capture_output=True, text=True
    ).stdout.split()
    if tag != "LAST" or len(claim) != 4:
        raise ValueError("stock replay did not deliver a theorem body")
    return [int(n) for n in claim]


def encode(adapter, manifest, wire, out):
    with wire.open("rb") as src, out.open("xb") as dst:
        run([adapter, "encode", manifest], stdin=src, stdout=dst)


def decode(adapter, manifest, proof, wire):
    with wire.open("xb") as dst:
        run([adapter, "decode", manifest, proof], stdout=dst)


def tier0_command(executable, work):
    if executable:
        return [executable.resolve()]
    # Freeze the source once for every receive, including the refusal controls.
    # This file lives outside the Lake library, so build its project imports.
    exchange = work / "MicromathExchange.lean"
    shutil.copyfile(HERE / exchange.name, exchange)
    modules = []
    for line in exchange.read_text().splitlines():
        if line.startswith("import "):
            modules.extend(name for name in line.split()[1:] if name.startswith("Mettapedia."))
    if modules:
        run(["lake", "build", *modules], cwd=LEAN)
    return ["lake", "env", "lean", "--run", exchange]


def native_controls(
    upstream, adapter, manifest, proof, wire, directory, expected, root, *, cetta=None
):
    rows = wire.read_text().splitlines()

    def data(changed):
        return ("\n".join(changed) + "\n").encode()

    def alter(i, arg, new):
        fields = rows[i].split()
        fields[arg] = str(new)
        return rows[:i] + [" ".join(fields)] + rows[i + 1 :]

    def refused_by_cetta(candidate, reason):
        if cetta is None:
            return
        from check_micromath_cetta import replay_wire

        with tempfile.TemporaryDirectory(dir=directory) as tmp:
            tmp = Path(tmp)
            submitted = tmp / "candidate.wire"
            submitted.write_bytes(data(candidate))
            out = tmp / "received"
            try:
                replay_wire(cetta, submitted, out, trusted_wire=wire)
            except ValueError as fail:
                if reason not in str(fail) or out.exists():
                    raise
            else:
                raise ValueError("unexpected CeTTa admission")

    for rows_with_false_authority in (alter(0, 3, 0), alter(1, 2, int(rows[1].split()[2]) + 1)):
        require_refusal([adapter, "encode", manifest], input=data(rows_with_false_authority))
        refused_by_cetta(rows_with_false_authority, "snapshot differs")

    truncated_manifest = directory / "truncated.umd"
    truncated_manifest.write_bytes(manifest.read_bytes()[:-1])
    require_refusal([adapter, "decode", truncated_manifest, proof])
    require_refusal([upstream / "check-solution", truncated_manifest, proof])

    def refused_program(name, candidate):
        saved = directory / (name + ".ump")
        with saved.open("xb") as out:
            run([adapter, "encode", manifest], input=data(candidate), stdout=out)
        result = require_refusal([upstream / "check-solution", manifest, saved])
        if result.stdout.strip() != b"invalid solution":
            raise ValueError(f"unexpected stock refusal for {name}")
        refused_by_cetta(candidate, "CeTTa refused")

    first_def = next(i for i, line in enumerate(rows) if line.startswith("DEF "))
    refused_program("wrong-fresh", alter(first_def, 1, int(rows[first_def].split()[1]) + 1))
    first_sub = next(i for i, line in enumerate(rows) if line.startswith(("SUB1 ", "SUB2 ")))
    refused_program("wrong-parent", alter(first_sub, 2, (1 << 64) - 1))
    refused_program("last-refl", rows[:-1] + ["REFL 0 0", "END"])

    overflow = data(alter(first_def, 1, 1 << 64))
    require_refusal([adapter, "encode", manifest], input=overflow)
    with_trailing = directory / "after-end.ump"
    with_trailing.write_bytes(proof.read_bytes() + b"\0")
    require_refusal([adapter, "decode", manifest, with_trailing])
    require_refusal([upstream / "check-solution", manifest, with_trailing])

    frontier = int(rows[0].split()[1])
    for row in rows:
        if row.startswith(("DEF ", "OPAQUE ")):
            frontier = int(row.split()[1])
    after_opaque = directory / "after-opaque.ump"
    with after_opaque.open("xb") as out:
        run(
            [adapter, "encode", manifest],
            input=data(rows[:-1] + [f"OPAQUE {frontier + 1}", "END"]),
            stdout=out,
        )
    if stock_readout(upstream, adapter, manifest, after_opaque, expected) != root:
        raise ValueError("a final opaque allocation changed the last theorem")

    # The upstream reader accepts a redundant zero ULEB group. The transport
    # preserves the decoded instruction and canonicalizes its binary spelling.
    redundant = bytearray(proof.read_bytes())
    end = 9  # Eight magic bytes and the first command byte.
    while redundant[end] & 128:
        end += 1
    redundant[end] |= 128
    redundant.insert(end + 1, 0)
    noncanonical = directory / "redundant.ump"
    noncanonical.write_bytes(redundant)
    canonical_wire = directory / "redundant.wire"
    decode(adapter, manifest, noncanonical, canonical_wire)
    if (
        digest(canonical_wire) != digest(wire)
        or stock_readout(upstream, adapter, manifest, noncanonical, expected) != root
    ):
        raise ValueError("redundant ULEB group changed a decoded proof instruction")

    compressed = directory / "compressed.ump.zst"
    run(["zstd", "-q", "--check", "-o", compressed, proof])
    compressed_wire = directory / "compressed.wire"
    decode(adapter, manifest, compressed, compressed_wire)
    if (
        digest(compressed_wire) != digest(wire)
        or stock_readout(upstream, adapter, manifest, compressed, expected) != root
    ):
        raise ValueError("compressed native transport changed the proof")
    frames = bytearray(compressed.read_bytes())
    frames[-1] ^= 1
    damaged = directory / "damaged.ump.zst"
    damaged.write_bytes(frames)
    require_refusal([adapter, "decode", manifest, damaged])
    require_refusal([upstream / "check-solution", manifest, damaged])


def reject_artifact(cli, source, artifact, presentation):
    submitted = json.loads(artifact.read_text())
    if presentation == "dag":
        # The goal and every local rule remain the same after forging an origin.
        submitted["nodes"][0][0][1] += 1
    elif presentation == "flat":
        address, row = next((i, row) for i, row in enumerate(submitted["code"]) if row[2])
        row[2][0] = address
    else:
        commands = submitted["blocks"][0][1]
        if commands[-1] != ["ret"]:
            raise ValueError("unexpected frame block terminator")
        commands.pop()
    tampered = artifact.with_suffix(".corrupt.json")
    tampered.write_text(json.dumps(submitted) + "\n")
    output = artifact.with_suffix(".corrupt.wire")
    require_refusal([*cli, "receive", source, tampered, output], cwd=LEAN)
    if output.exists():
        raise ValueError(f"{presentation} published a returned proof after refusing the artifact")


def live_check(cetta, wire, work, verdict, root, trusted_wire=None):
    from check_micromath_cetta import replay_wire

    observed = replay_wire(cetta, wire, work, trusted_wire=trusted_wire)
    if observed != (verdict, tuple(root)):
        raise ValueError(
            f"live CeTTa delivered {observed!r} for {wire.name}, stock delivered {(verdict, tuple(root))!r}"
        )
    return digest(work / "receipts.jsonl")


def dedukti_return(dk, upstream, manifest, source, directory, verdict, root, supplied):
    from check_micromath_cetta import authority
    from check_micromath_dedukti import check_journal

    with source.open() as stream:
        header, slots = authority(stream)
    if any(max(claim) > header[0] for claim in slots):
        if not supplied:
            raise ValueError("the upstream fixture lost its initially scoped theory")
        return {"checked": False, "reason": "an initial theorem mentions an unissued symbol"}
    out = directory / "dedukti"
    if check_journal(
        dk, source, directory / "cetta-source", out, challenge=manifest, upstream=upstream
    ) != (verdict, tuple(root)):
        raise ValueError("Dedukti returned a different stock verdict or theorem")
    answer = {"checked": True}
    for label, saved in (("full", out), ("root_slice", out / "root-slice")):
        theory = saved / "Challenge.dk"
        with theory.open() as f:
            grants = sum(line.startswith("h") for line in f)
        answer[label] = {
            "initial_grants": grants,
            "context_sha256": digest(theory),
            "solution_sha256": digest(saved / "Solution.dk"),
        }
    support_file = out / "root-slice/support.json"
    support = json.loads(support_file.read_text())
    if len(support["snapshot_slots"]) != answer["root_slice"]["initial_grants"]:
        raise ValueError("the sliced Dedukti authority differs from its selected source grants")
    answer["support_sha256"] = digest(support_file)
    return answer


def check_support(cli, source, directory, test_refusal):
    from check_micromath_cetta import authority
    from check_micromath_dedukti import support_manifest

    with source.open() as stream:
        _, slots = authority(stream)
    with (directory / "cetta-source/receipts.jsonl").open() as receipts:
        events = [json.loads(row) for row in receipts]
    definitions = {e["args"][0]: e["args"][1:4] for e in events if e["op"] == "DEF"}
    support, _ = support_manifest(events, slots, definitions)
    manifest = directory / "support.json"
    manifest.write_text(json.dumps(support, separators=(",", ":")) + "\n")
    run([*cli, "support", source, manifest], cwd=LEAN)
    if test_refusal:
        wrong = directory / "changed-support.json"
        wrong.write_text(json.dumps({**support, "uses_unset": not support["uses_unset"]}) + "\n")
        require_refusal([*cli, "support", source, wrong], cwd=LEAN)
    return {
        "manifest_sha256": digest(manifest),
        "command_occurrences": len(support["command_occurrences"]),
        "snapshot_slots": len(support["snapshot_slots"]),
        "definitions": len(support["definitions"]),
        "uses_unset": support["uses_unset"],
    }


def tier0_return(
    cli,
    cetta,
    upstream,
    adapter,
    manifest,
    source,
    canonical,
    directory,
    verdict,
    root,
    test_refusal,
):
    artifacts = directory / "tier0"
    artifacts.mkdir()
    run([*cli, "emit", source, artifacts], cwd=LEAN)
    from check_micromath_cetta import compare_journal

    dag = artifacts / "dag.json"
    source_live = directory / "cetta-source"
    count = compare_journal(source_live, dag)
    source_sha = digest(source_live / "receipts.jsonl")
    receipts = {}
    for presentation in PRESENTATIONS:
        proof = artifacts / (presentation + ".json")
        wire = artifacts / (presentation + ".wire")
        native = artifacts / (presentation + ".ump")
        run([*cli, "receive", source, proof, wire], cwd=LEAN)
        # Reconstruct only the proof. The sole grant is the original stock snapshot.
        encode(adapter, manifest, wire, native)
        if stock_readout(upstream, adapter, manifest, native, verdict) != root:
            raise ValueError(f"{presentation} changed the stock kernel's last theorem")
        if native.read_bytes() != canonical.read_bytes():
            raise ValueError(f"{presentation} changed the canonical native instruction history")
        live_directory = artifacts / ("cetta-" + presentation)
        live = live_check(cetta, wire, live_directory, verdict, root, trusted_wire=source)
        if compare_journal(live_directory, dag) != count or live != source_sha:
            raise ValueError(f"{presentation} changed a live instruction receipt")
        receipts[presentation] = {
            "artifact_sha256": digest(proof),
            "ump_sha256": digest(native),
            "cetta_receipts_sha256": live,
            "compared_dag_nodes": count,
        }
        if test_refusal:
            reject_artifact(cli, source, proof, presentation)
    for from_mode in PRESENTATIONS:
        routes = {}
        for to_mode in PRESENTATIONS:
            if from_mode == to_mode:
                continue
            crossed = artifacts / (from_mode + "-to-" + to_mode + ".json")
            direct = artifacts / (to_mode + ".json")
            run(
                [*cli, "transport", source, artifacts / (from_mode + ".json"), to_mode, crossed],
                cwd=LEAN,
            )
            if crossed.read_bytes() != direct.read_bytes():
                raise ValueError(f"{from_mode} to {to_mode} differs from direct target emission")
            routes[to_mode] = digest(crossed)
        receipts[from_mode]["target_artifacts"] = routes
    return receipts


def finish_registered_profiles(adapter, upstream, work, receipt):
    from check_micromath_declarations import PROFILES
    from check_micromath_profiles import check_profiles

    paths = {}
    for case, entry in receipt["cases"].items():
        profile = PROFILES.get(entry["initial_snapshot_sha256"])
        if profile is None or not entry.get("dedukti", {}).get("checked"):
            continue
        directory = work / case
        theory = directory / "dedukti/builder-theory"
        record = theory / "authority.json"
        authority = json.loads(record.read_text())
        entry["dedukti"]["builder_theory"] = {
            "authority_sha256": digest(record),
            "events_sha256": authority["events_sha256"],
            "grant_slots": len(authority["full"]["grant_slots"]),
            "root_grant_slots": len(authority["root"]["grant_slots"]),
        }
        if case in SET_FRAGMENTS:
            trace = theory / "capture" / (profile[0].replace("-", "_") + ".decl_provenance.json")
            paths[case] = (
                directory / (case + ".umd"),
                directory / (case + ".ump"),
                directory / (case + ".wire"),
                trace,
            )
    if "cantor-finitary" in paths and "cantor" in paths:
        receipt["profile_transports"] = check_profiles(
            adapter,
            upstream,
            [paths["cantor-finitary"], paths["cantor"]],
            work / "cantor-profile-routes",
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, default=PROJECT.parent / "repos/Micromath")
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--case", choices=CASES, action="append", dest="cases")
    selection.add_argument(
        "--source",
        nargs=2,
        type=Path,
        metavar=("TRUSTED.umd", "PROOF.ump"),
        help="exchange an existing upstream solution and its original trusted snapshot",
    )
    parser.add_argument(
        "--output", type=Path, help="retain the artifacts in a fresh directory under this parent"
    )
    parser.add_argument(
        "--upstream-only",
        action="store_true",
        help="run the native format and foundation controls alone",
    )
    parser.add_argument("--tier0", type=Path, help="compiled MicromathExchange executable")
    parser.add_argument(
        "--cetta",
        type=Path,
        default=PROJECT.parent / "hyperon/cetta-megalodon-source-20261104/cetta",
    )
    parser.add_argument("--dk", default="dk", help="stock Dedukti executable")
    parser.add_argument(
        "--no-dedukti", action="store_true", help="run the native and three Tier-0 crossings only"
    )
    args = parser.parse_args()
    args.upstream = args.upstream.resolve()
    cases = [] if args.source else list(dict.fromkeys(args.cases or CASES))
    if args.output:
        args.output.mkdir(parents=True, exist_ok=True)
        work = Path(tempfile.mkdtemp(dir=args.output.resolve(), prefix="micromath-native-"))
        temp = None
    else:
        temp = tempfile.TemporaryDirectory(prefix="micromath-native-")
        work = Path(temp.name)
    try:
        adapter = prepare(args.upstream, work, cases)
        cli = None if args.upstream_only else tier0_command(args.tier0, work)
        receipt = {
            "stock_checker_sha256": digest(args.upstream / "check-solution"),
            "upstream_only": args.upstream_only,
            "cases": {},
        }
        revision = subprocess.run(
            ["git", "-C", args.upstream, "rev-parse", "HEAD"],
            check=False,
            capture_output=True,
            text=True,
        )
        if revision.returncode == 0:
            receipt["upstream_revision"] = revision.stdout.strip()
        for case in ["provided"] if args.source else cases:
            directory = work / case
            directory.mkdir()
            source = directory / (case + ".wire")
            if args.source:
                supplied_snapshot, supplied_proof = args.source
                manifest = directory / "trusted.umd"
                proof = directory / (
                    "original.ump.zst" if supplied_proof.suffix == ".zst" else "original.ump"
                )
                shutil.copyfile(supplied_snapshot, manifest)
                shutil.copyfile(supplied_proof, proof)
                verdict = run(
                    [args.upstream / "check-solution", manifest, proof],
                    capture_output=True,
                    text=True,
                ).stdout.strip()
                if verdict not in {
                    "challenge proven",
                    "challenge disproven",
                    "Inconsistency proven!",
                }:
                    raise ValueError("unknown admission verdict from upstream checker")
            else:
                manifest = directory / (case + ".umd")
                proof = directory / (case + ".ump")
                generate(args.upstream, work, case, manifest, proof)
                verdict = CASES[case]
            root = stock_readout(args.upstream, adapter, manifest, proof, verdict)
            decode(adapter, manifest, proof, source)
            returned = directory / "codec-return.ump"
            encode(adapter, manifest, source, returned)
            returned_wire = directory / "codec-return.wire"
            decode(adapter, manifest, returned, returned_wire)
            if (
                digest(source) != digest(returned_wire)
                or stock_readout(args.upstream, adapter, manifest, returned, verdict) != root
            ):
                raise ValueError(f"native codec round trip differs for {case}")
            if not args.source:
                if proof.read_bytes() != returned.read_bytes():
                    raise ValueError(
                        f"re-encoding the canonical upstream program changed its bytes for {case}"
                    )
                native_controls(
                    args.upstream,
                    adapter,
                    manifest,
                    proof,
                    source,
                    directory,
                    verdict,
                    root,
                    cetta=None if args.upstream_only else args.cetta.resolve(),
                )
            rows = source.read_text().splitlines()
            count = len(rows) - int(rows[0].split()[2]) - 2
            item = {
                "initial_snapshot_sha256": digest(manifest),
                "ump_sha256": digest(proof),
                "canonical_ump_sha256": digest(returned),
                "commands": count,
                "stock_verdict": verdict,
                "stock_root": root,
            }
            if not args.upstream_only:
                item["cetta_source_receipts_sha256"] = live_check(
                    args.cetta.resolve(), source, directory / "cetta-source", verdict, root
                )
                item["returned"] = tier0_return(
                    cli,
                    args.cetta.resolve(),
                    args.upstream,
                    adapter,
                    manifest,
                    source,
                    returned,
                    directory,
                    verdict,
                    root,
                    test_refusal=bool(cases) and case == cases[-1],
                )
                item["reduced_root"] = check_support(
                    cli, source, directory, test_refusal=bool(cases) and case == cases[-1]
                )
                if not args.no_dedukti:
                    dk = str(Path(args.dk).resolve()) if os.path.dirname(args.dk) else args.dk
                    item["dedukti"] = dedukti_return(
                        dk,
                        args.upstream,
                        manifest,
                        source,
                        directory,
                        verdict,
                        root,
                        bool(args.source),
                    )
                    if not item["dedukti"]["checked"]:
                        print(
                            f"{case}: Dedukti skipped because {item['dedukti']['reason']}",
                            flush=True,
                        )
                else:
                    item["dedukti"] = {"checked": False, "reason": "disabled by caller"}
            receipt["cases"][case] = item
            print(f"{case}: {count} commands, {verdict}, root {root}", flush=True)
        swaps = []
        for a, b in (("sat5", "unsat5"), ("cantor", "cantor-finitary")):
            if a in cases and b in cases:
                for authority, other in ((a, b), (b, a)):
                    refusal = require_refusal(
                        [
                            args.upstream / "check-solution",
                            work / authority / (authority + ".umd"),
                            work / other / (other + ".ump"),
                        ]
                    )
                    if refusal.stdout.strip() != b"invalid solution":
                        raise ValueError(
                            f"unexpected stock refusal for {authority} with {other}'s program"
                        )
                    swaps.append(
                        {"challenge": authority, "program": other, "verdict": "invalid solution"}
                    )
        receipt["refused_snapshot_swaps"] = swaps
        if not args.upstream_only and not args.no_dedukti:
            finish_registered_profiles(adapter, args.upstream, work, receipt)
        (work / "native-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
        if args.output:
            print(f"Receipt in {work}", flush=True)
    finally:
        if temp is not None:
            temp.cleanup()


if __name__ == "__main__":
    main()
