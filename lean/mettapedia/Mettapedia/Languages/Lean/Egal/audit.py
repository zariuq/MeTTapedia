#!/usr/bin/env python3
"""Audit Megalodon's checked proof terms and replay with a restricted Egal signature."""

import argparse
from collections import defaultdict
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[5]
REFERENCE = os.environ.get("MEGALODON", ROOT / "megalodon/bin/megalodon")
SECOND = os.environ.get("MG_CHECK", "mg-check")
BASE = set("""Eps_i_ax func_ext prop_ext set_ext In_ind EmptyAx UnionEq PowerEq ReplEq
              UnivOf_In UnivOf_TransSet UnivOf_ZF_closed UnivOf_Min""".split())
AXIOM = re.compile(r"^Axiom\s+([^\s:]+)[\s:].*?\.[ \t]*$", re.M | re.S)


def proof_inventory(signature, document):
    """Expand KNOWN references through completed earlier proofs, by proposition hash."""
    names = defaultdict(list)
    proofs = {}
    pending = None
    results = []
    cmd = [REFERENCE, "-sexprinfo", "-I", signature, document]
    with subprocess.Popen(cmd, stdout=subprocess.PIPE, text=True) as proc:
        for line in proc.stdout:
            tag = line.partition(" ")[0].strip("()\n")
            if tag == "AXIOM":
                _, name, _, key, _ = line.split('"', 4)
                names[key].append(name)
            elif tag == "THM":
                if pending:
                    raise ValueError("unfinished theorem")
                _, name, _, key, _ = line.split('"', 4)
                pending = (name, key)
            elif tag == "PROOF":
                name, key = pending
                if line.split('"', 2)[1] != name:
                    raise ValueError(f"{name} has no matching proof")
                deps = set()
                for ref in re.findall(r'\(KNOWN "([^"]+)"\)', line):
                    # An alias may have the same normalized proposition hash.
                    # Charge a signature assumption whenever that hash was imported.
                    if ref in names:
                        deps.add(ref)
                    else:
                        deps.update(proofs[ref])
                proofs[key] = deps
                results.append((name, key, deps))
            elif tag == "QED":
                if not pending or pending != results[-1][:2]:
                    raise ValueError("unmatched Qed")
                pending = None
            elif re.fullmatch(r"WARNING: \S+ was not (transparent|opaque), so not made (opaque|transparent)\.\n", line):
                continue
            elif tag not in ("PRIM", "PARAM", "DEF", "DELTA", "USESKNOWN"):
                raise ValueError(f"unrecognized proof event {line[:160]}")
        if proc.wait() or pending or not results:
            raise ValueError("incomplete Megalodon run")
    return names, results


def verify(signature, document, count):
    run = subprocess.run([SECOND, "-I", signature, document], text=True, check=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if "verdict: verified" not in run.stdout or f"{count} verified" not in run.stdout:
        raise ValueError(run.stdout)


def missing_universe_step(work, signature, document):
    """Check that the general proof really uses the reported chain axiom."""
    required = "Axiom UnivOf_In : forall N:set, N :e UnivOf N."
    text = signature.read_text()
    if text.count(required) != 1:
        raise ValueError("the restricted preamble lost UnivOf_In")
    altered = work / "MissingStep.mgs"
    altered.write_text(text.replace(required, ""))
    for checker in (REFERENCE, SECOND):
        run = subprocess.run([checker, "-I", altered, document], text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if run.returncode <= 0 or "Unknown proof UnivOf_In" not in run.stdout:
            raise ValueError(f"expected a missing UnivOf_In proof from {checker}")
    print("Both checkers refused the universe construction without UnivOf_In.")


def audit(work, document, output, full):
    general = document is None and not full
    digest, relative = (HERE / "Foundation.sha256").read_text().split()
    signature = ROOT / relative
    if sha256(signature.read_bytes()).hexdigest() != digest:
        raise ValueError("Egal signature differs from Foundation.sha256")
    if full:
        document = work / "library.mg"
        with document.open("wb") as stream:
            subprocess.run(["bash", HERE / "check.sh", "--assemble"], stdout=stream, check=True)
    elif document is None:
        document = work / "general.mg"
        parts = ["Library/Conversion", "Library/Quotients", "Library/EquivalenceClosure",
                 "Library/RankedRecursion", "LeanInEgal"]
        document.write_bytes(b"".join((HERE / (name + ".mg")).read_bytes() for name in parts))
    names, results = proof_inventory(signature, document)
    verify(signature, document, len(results))
    text = signature.read_text()
    imported = AXIOM.findall(text)
    seen = [name for group in names.values() for name in group]
    if len(imported) != 1752 or sorted(imported) != sorted(seen) or set(imported[:13]) != BASE:
        raise ValueError("unexpected signature or added document axioms")
    used = set().union(*(deps for _, _, deps in results))
    keep = {name for h in used for name in names[h]}
    smaller = work / "Restricted.mgs"
    smaller.write_text(AXIOM.sub(lambda m: m[0] if m[1] in keep else "", text))
    actual, replay = proof_inventory(smaller, document)
    if actual != {key: names[key] for key in used} or replay != results:
        raise ValueError("restricted signature changed proof dependencies or results")
    verify(smaller, document, len(results))
    if general:
        missing_universe_step(work, smaller, document)
    lines = ["theorem\tproposition hash\tbase assumptions\tlibrary assumptions"]
    for name, key, deps in results:
        base, library = [], []
        for h in sorted(deps, key=lambda x: names[x][0]):
            (base if names[h][0] in BASE else library).append("=".join(names[h]))
        lines.append("\t".join([name, key, ",".join(base) or "-", ",".join(library) or "-"]))
    data = "\n".join(lines) + "\n"
    if output:
        output.write_text(data)
    elif data != (HERE / ("generated/Assumptions.tsv" if full else "Assumptions.tsv")).read_text():
        raise ValueError("stale Assumptions.tsv")
    print(f"{len(results)} proofs checked twice by both checkers. "
          f"{len(used)} proposition hashes, {len(keep)} of {len(imported)} declarations "
          f"({len(keep & BASE)} base, {len(keep - BASE)} library).")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--full", action="store_true", help="audit the complete generated library")
    source.add_argument("--document", type=Path, help="another combined Egal document")
    parser.add_argument("--output", type=Path, help="write the inventory after successful replay")
    args = parser.parse_args()
    if args.document and not args.output:
        parser.error("--document requires --output")
    with tempfile.TemporaryDirectory() as path:
        audit(Path(path), args.document, args.output, args.full)
