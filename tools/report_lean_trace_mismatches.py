#!/usr/bin/env python3
"""Report differing dependency fingerprints in a reference-import snapshot."""

import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

from lean_lake_trace import read_input_trace


IMPORT_FACET = re.compile(r"^(.+):(importAllArts|importArts(?: \(meta\))?)$")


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
