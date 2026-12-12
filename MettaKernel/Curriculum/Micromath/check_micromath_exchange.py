#!/usr/bin/env python3
"""Check the six directed Tier-0 transports and proof-relevant refusal controls."""

import argparse
import json
from pathlib import Path
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[2] / "lean" / "mettapedia"
CLI = HERE / "MicromathExchange.lean"
MODES = ("dag", "flat", "frames")


def run(*args, refusal=None):
    p = subprocess.run(["lake", "env", "lean", "--run", CLI, *args], cwd=PROJECT,
                       text=True, capture_output=True)
    if refusal is None and p.returncode:
        raise RuntimeError(p.stdout + p.stderr)
    if refusal is not None and (not p.returncode or refusal not in p.stdout + p.stderr):
        raise ValueError(f"expected {refusal!r}: {p.stdout} {p.stderr}")


def equal_parent(nodes):
    """Find an available, equal-valued theorem with another occurrence ID."""
    previous = {}
    for i, (_, _, conclusion, parents) in enumerate(nodes):
        for position, parent in enumerate(parents):
            for other in previous[tuple(nodes[parent][2])]:
                if parent != other:
                    return i, position, other
        previous.setdefault(tuple(conclusion), []).append(i)
    raise ValueError("the source must exercise distinct equal-valued premises")


def checks(source, out):
    run("emit", source, out)
    for left in MODES:
        for right in MODES:
            if left == right:
                continue
            crossed = out / f"{left}-to-{right}.json"
            run("transport", source, out / f"{left}.json", right, crossed)
            if crossed.read_bytes() != (out / f"{right}.json").read_bytes():
                raise ValueError(f"different wire proof through {left} -> {right}")
            returned = out / f"{left}-to-{right}.wire"
            run("receive", source, crossed, returned)
            if returned.read_bytes() != source.read_bytes():
                raise ValueError(f"different native slot trace through {left} -> {right}")

    index, position, replacement = equal_parent(json.loads((out / "dag.json").read_text())["nodes"])
    for kind in MODES:
        document = json.loads((out / f"{kind}.json").read_text())
        if kind == "dag":
            document["nodes"][index][3][position] = replacement
        elif kind == "flat":
            document["code"][index][2][position] = replacement
        else:
            document["blocks"][index][1][1 + 2 * position][1] = replacement
        forged = out / f"equal-valued-{kind}.json"
        forged.write_text(json.dumps(document))
        refused = out / f"refused-{kind}.wire"
        run("receive", source, forged, refused, refusal="native proof occurrence differs")
        if refused.exists():
            raise ValueError(f"{kind} published a rejected proof")

    # The saved frontier does not imply a dense array of imported names.
    maximum = (1 << 64) - 1
    huge = out / "high-frontier.wire"
    huge.write_text(f"SNAP {maximum-2} 1 5 3 2\nSLOT 0 2 0 0 0\n"
                    f"DEF {maximum-1} 0 1 0 0\nPROJ2 0 3 1\nOPAQUE {maximum}\nEND\n")
    high = out / "high"
    run("emit", huge, high)
    for kind in MODES:
        path = high / f"{kind}.wire"
        run("receive", huge, high / f"{kind}.json", path)
        if path.read_bytes() != huge.read_bytes():
            raise ValueError(f"{kind} lost the high frontier or trailing allocation")
    # The second definition depends on the first through its RHS. A trailing
    # opaque allocation cannot supply the source theorem or erase its dependencies.
    support_wire = out / "high-support.wire"
    support_wire.write_text(f"SNAP {maximum-4} 0 5 3 2\n"
                            f"DEF {maximum-3} 0 1 0 0\nOPAQUE {maximum-2}\n"
                            f"DEF {maximum-1} {maximum-3} 1 {maximum-2} 2\n"
                            f"OPAQUE {maximum}\nEND\n")
    manifest = {"snapshot_slots": [], "command_occurrences": [2], "uses_unset": False,
                "definitions": [maximum-3, maximum-1]}
    support = out / "high-support.json"
    support.write_text(json.dumps(manifest))
    run("support", support_wire, support)
    manifest["definitions"] = [maximum-1]
    support.write_text(json.dumps(manifest))
    run("support", support_wire, support, refusal="support disagrees")
    over = out / "overflow.wire"
    over.write_text(huge.read_text().replace("END\n", f"OPAQUE {maximum+1}\nEND\n"))
    run("emit", over, out / "overflow", refusal="exceeds 64 bits")
    print(f"six identical triangles, three equal-valued parent refusals at row {index}, "
          "and uint64 frontier controls passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="canonical native exchange input with shared equal claims")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    subprocess.run(["lake", "build", "Mettapedia.Logic.TierZero.Adequacy.MicromathGrantSlice"],
                   cwd=PROJECT, check=True, stdout=subprocess.DEVNULL)
    if args.output:
        args.output.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=args.output) as directory:
        checks(args.source.resolve(), Path(directory))


if __name__ == "__main__":
    main()
