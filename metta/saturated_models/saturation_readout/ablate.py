"""What the saturation contributes: remove each derived positive unit and check the model again.

  python3 -I -B ablate.py PROBLEM.p OUTPUT --tptp TPTP

A positive unit of the output is derived if it is not, up to renaming of variables, a clause of the
problem. Each derived unit is removed in turn, the positive units left define the model, and every clause
of the problem is checked. The report counts the units whose removal makes the model fail some input
clause (needed), leaves it a model (redundant for the model), or leaves the check open.
"""
import argparse, json, sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import negsel
from eqlogic import canonical
from tptp import read_output, read_problem, show_clause


def key(clause):
    pos, atom = clause[0]
    if atom[0] == "=":
        return ("=", *sorted([str(canonical(atom[1], {})), str(canonical(atom[2], {}))]))
    return (str(canonical(atom, {})),)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("problem", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--tptp", type=Path, required=True)
    a = ap.parse_args()
    given = read_problem(a.problem, a.tptp)
    text = a.output.read_text()
    if "SZS output start Saturation" in text:
        text = text.split("SZS output start Saturation")[1].split("SZS output end Saturation")[0]
    final = read_output(text)
    inputs = {key(c) for _, _, c, _ in given if len(c) == 1 and c[0][0]}
    derived = [i for i, (_, _, c) in enumerate(final) if len(c) == 1 and c[0][0] and key(c) not in inputs]
    out = {"positive units": sum(1 for _, _, c in final if len(c) == 1 and c[0][0]), "derived": len(derived),
           "needed": [], "redundant": 0, "open": []}
    for i in derived:
        rest = [x for j, x in enumerate(final) if j != i]
        try:
            model, eqs = negsel.read_model(rest, given)
        except negsel.Outside as e:
            out["open"].append([show_clause(final[i][2]), f"outside: {e}"])
            continue
        bad = [name for name, role, clause, origin in given if model.check_clause(clause)["result"] != "holds"]
        if bad:
            out["needed"].append([show_clause(final[i][2]), bad[:3]])
        else:
            out["redundant"] += 1
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
