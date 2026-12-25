"""Produce a cover report for a problem with propositional split atoms (untrusted; check with branches.py).

  python3 -I -B make_cover.py PROBLEM.p OUT.json --split ATOM ... [--upper P ...]
"""
import argparse, itertools, json, sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from branches import falsified, reduce
from construct import construct
from regular import Program, parse_atom
from tptp import read_problem


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("problem", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("--split", nargs="+", required=True)
    ap.add_argument("--upper", nargs="*", default=[])
    a = ap.parse_args()
    clauses = read_problem(a.problem)
    split = [parse_atom(s) for s in a.split]
    report = {"schema": "readout-cover/1", "split": a.split, "branches": [], "eliminated": []}
    for values in itertools.product([False, True], repeat=len(split)):
        value = dict(zip(split, values))
        hit = next((n for n, _, c, _ in clauses if falsified(c, split, value)), None)
        if hit:
            report["eliminated"].append({"assignment": list(values), "clause": hit})
            continue
        prog = Program(reduce(clauses, split, value))
        report["branches"].append({"assignment": list(values), "certificate": construct(prog, a.upper)})
    a.out.write_text(json.dumps(report, indent=1) + "\n")
    print(json.dumps({"branches": len(report["branches"]), "eliminated": len(report["eliminated"])}))


if __name__ == "__main__":
    main()
