#!/usr/bin/env python3
"""Report differing dependency fingerprints in a reference-import snapshot."""

import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

from freeze_lean_imports import stamp


IMPORT_FACET = re.compile(r"^(.+):(importAllArts|importArts(?: \(meta\))?)$")
OLEAN_OUTPUT = re.compile(r"^[0-9a-f]{16}\.olean$")


def trace_inputs(items):
    for label, value in items:
        if isinstance(value, list):
            yield from trace_inputs(value)
        else:
            yield label, value


def read_input_trace(path, expected):
    trace_path = path.with_suffix(".trace")
    stamp_path = path.with_suffix(".olean.hash")
    try:
        if stamp(path) != expected:
            return "displaced", ()
        trace_identity = stamp(trace_path)
        stamp_identity = stamp(stamp_path)
        with trace_path.open() as stream:
            trace = json.load(stream)
        outputs = trace.get("outputs", {}).get("o", [])
        output_hash = stamp_path.read_text().strip()
        if not outputs or not OLEAN_OUTPUT.fullmatch(outputs[0]) or outputs[0] != output_hash + ".olean":
            return "unlinked_trace", ()
        inputs = tuple(trace_inputs(trace.get("inputs", [])))
        if (stamp(path) != expected or stamp(trace_path) != trace_identity
                or stamp(stamp_path) != stamp_identity):
            return "displaced", ()
    except (OSError, ValueError, TypeError, AttributeError, KeyError):
        return "unavailable_trace", ()
    return "matched_trace", inputs


def audit(manifest):
    artifacts = {
        Path(row["root"]) / row["path"]: tuple(row["identity"])
        for row in manifest["files"] if row["identity"] is not None
    }
    fingerprints = defaultdict(lambda: defaultdict(set))
    coverage = Counter()
    for reader in manifest["modules"]:
        path = Path(reader["object"])
        expected = artifacts.get(path)
        if expected is None:
            coverage["no_captured_artifact"] += 1
            continue
        status, inputs = read_input_trace(path, expected)
        coverage[status] += 1
        direct = set(reader["imports"])
        for label, fingerprint in inputs:
            if not isinstance(label, str) or not isinstance(fingerprint, str):
                continue
            match = IMPORT_FACET.fullmatch(label)
            if match and match[1] in direct:
                fingerprints[match[1], match[2]][fingerprint].add(reader["name"])

    mixed = [
        {
            "module": module,
            "facet": facet,
            "readers_by_fingerprint": {
                fingerprint: sorted(readers) for fingerprint, readers in sorted(variants.items())
            },
        }
        for (module, facet), variants in sorted(fingerprints.items()) if len(variants) > 1
    ]
    return {"coverage": dict(coverage), "observed_facets": len(fingerprints),
            "mixed_import_fingerprints": mixed}


def main():
    parser = argparse.ArgumentParser(
        description=__doc__,
        epilog="A mismatch identifies inputs to investigate. Lean determines whether the artifacts can be imported together.",
    )
    parser.add_argument("snapshot", type=Path, help="snapshot.json captured with --reference-imports")
    parser.add_argument("--output", type=Path, help="write the report to a new file")
    args = parser.parse_args()
    content = args.snapshot.read_bytes()
    manifest = json.loads(content)
    if "reference_imports" not in manifest:
        parser.error("the snapshot does not record referenced import artifacts")
    report = audit(manifest)
    if args.snapshot.read_bytes() != content:
        parser.error("the snapshot changed while reading its traces")
    report["snapshot_sha256"] = sha256(content).hexdigest()
    if args.output:
        with args.output.open("x") as stream:
            json.dump(report, stream, indent=2)
            stream.write("\n")
    else:
        json.dump(report, sys.stdout, indent=2)
        print()


if __name__ == "__main__":
    main()
