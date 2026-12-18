#!/usr/bin/env python3
"""Check a grammar extension over the module corpus, retaining both packets.

This checks unique parsing and exact decoded data for previously accepted
files. Refusals remain visible. It is finite evidence, not a proof of packed
parser completeness or universal grammar equivalence.
"""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess

from emit_module_read_packets import read_with_grammar


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def main():
    tools = Path(__file__).resolve().parent
    gslt, repo = tools.parent, tools.parents[2]
    lean = repo / "lean/mettapedia"
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--cetta", type=Path, required=True)
    parser.add_argument("--library-root", type=Path)
    parser.add_argument("--reference-grammar", type=Path, required=True)
    parser.add_argument("--grammar", type=Path, default=gslt / "module/module_v1.cf")
    parser.add_argument("--timeout", type=float, help="optional timeout in seconds for each invocation")
    args = parser.parse_args()
    work = args.output.resolve()
    work.mkdir(parents=True, exist_ok=False)
    binary = args.cetta.resolve()
    library_root = (args.library_root or binary.parent / "lib").resolve()
    library = library_root / "tcalc_gslt_ident.metta"
    files = sorted((gslt / "module").rglob("*.module"))
    if not files:
        raise RuntimeError("empty module corpus")
    grammars = [args.reference_grammar.resolve(), args.grammar.resolve()]
    checker = tools / "check_module_corpus.lean"
    inputs = [Path(__file__), tools / "emit_module_read_packets.py", binary, checker, *grammars, *files, *library_root.rglob("*.metta")]
    pins = {str(path): sha(path) for path in inputs}
    inventory = work / "files.txt"
    inventory.write_text("\n".join(map(str, files)) + "\n")
    packets = []
    for label, grammar in zip(["reference", "current"], grammars):
        rows = read_with_grammar(binary, library, grammar, files, work / (label + ".metta"),
                                 timeout=args.timeout)
        packet = work / (label + "-packet.metta")
        packet.write_bytes(b"(ModuleReads " + b" ".join(row[1:-1] for row in rows) + b")\n")
        packets.append(packet)
    replay = subprocess.run(["lake", "env", "lean", "--run", str(checker), str(inventory),
                             *map(str, packets)], cwd=lean, capture_output=True, text=True, timeout=args.timeout)
    (work / "compare.out").write_text(replay.stdout)
    (work / "compare.err").write_text(replay.stderr)
    replay.check_returncode()
    rows = json.loads(replay.stdout)
    changed = [name for name, digest in pins.items() if sha(name) != digest]
    record = {"passed": not changed, "files": len(files), "rows": rows, "input_pins": pins,
              "changed_inputs": changed, "accepted": sum(row["accepted"] for row in rows),
              "newly_accepted": sum(row["accepted"] and not row["previouslyAccepted"] for row in rows),
              "refused": [row["file"] for row in rows if not row["accepted"]],
              "universal_parser_completeness": False}
    (work / "qualification.json").write_text(json.dumps(record, indent=2) + "\n")
    print(json.dumps({key: record[key] for key in ["passed", "files", "accepted", "newly_accepted", "refused"]}))
    if not record["passed"]:
        raise RuntimeError("grammar qualification inputs changed")


if __name__ == "__main__":
    main()
