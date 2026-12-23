"""A finite model of the source equations is one thing, a finite quotient of the saturated system another.

    quotients.py [CASES.json]                 the cases of this directory
    quotients.py --certificates DIRECTORY     files in the format finite_image_cert_v1

A case has the source equations, the rules that saturation ended with (possibly with new symbols), two ground
terms without the new symbols, and a table. Each question is answered on its own:

  apart in normal forms   the rules make terms smaller and all critical pairs join, and the two terms have
                          different normal forms; so they differ in some model, usually an infinite one
  source model            the table satisfies the source equations
  apart in the table      the two terms have different values
  quotient                the table satisfies the rules too, so its generated part is an image of the normal-form
                          algebra; if the table lacks the new symbols, all ways to add them are tried
  generated               number of elements that are values of ground terms in the old symbols
  source follows          both sides of each source equation have the same normal form

The rest of the evidence for a case (proofs that rules follow from the source, bounds that hold for all finite
models) is not the business of this program.
"""
import argparse
import itertools
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
for d in ("../mixed", "../finite_search"):
    sys.path.insert(0, str(HERE / d))
import check as mixed
import exact
from exact import Refused, need

LIMIT = 100_000


def equations(texts, prefix):
    out = []
    for i, t in enumerate(texts):
        c = mixed.clause(t, f"{prefix}{i}")
        need(len(c[2]) == 1 and c[2][0][0] == "eq" and c[2][0][1], f"{prefix}{i} is not an equation")
        out.append(c)
    return out


def rules(problem, weights):
    """Each equation from the larger side to the smaller one, without repetitions up to renaming."""
    out = {}
    for name, role, ((_, _, l, r),) in problem:
        if mixed.size(l, weights) < mixed.size(r, weights):
            l, r = r, l
        order = {}
        for x in (*exact.variables(l), *exact.variables(r)):
            order.setdefault(x, ("var", f"X{len(order)}"))
        rule = "eq", True, mixed.put(l, order), mixed.put(r, order)
        out.setdefault(rule, (name, role, [rule]))
    return list(out.values())


def generated(cells):
    """The values of the ground terms, from the entries (symbol, arguments, value)."""
    seen, new = set(), True
    while new:
        new = {v for _, args, v in cells if seen.issuperset(args)} - seen
        seen |= new
    return seen


def expansions(system, problem, tables, missing):
    """All ways to add the missing operations so that the rules hold."""
    n = tables["size"]
    cells = [(f, a) for f, k in missing.items() for a in itertools.product(range(n), repeat=k)]
    if n ** len(cells) > LIMIT:
        return None
    found = []
    for vs in itertools.product(range(n), repeat=len(cells)):
        t = {"size": n, "fns": tables["fns"] | {f: nested(n, k, {a: v for (g, a), v in zip(cells, vs) if g == f}) for f, k in missing.items()}}
        if not exact.failures(system, *mixed.structure(problem, system[0], t))[1]:
            found.append(t)
    return found


def nested(n, k, values, args=()):
    return values[args] if k == len(args) else [nested(n, k, values, (*args, i)) for i in range(n)]


def examine(case):
    source, system = equations(case["source"], "source"), equations(case["rules"], "rule")
    goal = mixed.clause("{} != {}".format(*case["terms"]), "goal")
    need(not mixed.clause_vars(goal[2]), "the two terms are not ground")
    old, new = exact.signature([*source, goal])[0], exact.signature([*source, goal, *system])[0]
    need(set(old) <= set(new), "symbols")
    table, weights, out = case["table"], case.get("weights", {}), {}

    system = rules(system, weights)
    try:
        ordered = mixed.convergent(system, weights)
        out["apart in normal forms"] = mixed.normal_forms(system, goal, weights)
        out["source follows"] = all(mixed.normal(c[0][2], ordered) == mixed.normal(c[0][3], ordered) for _, _, c in source)
    except Refused as e:
        out["apart in normal forms"] = f"open: {e}"

    reduct = {"size": table["size"], "fns": {f: t for f, t in table["fns"].items() if f in old}}
    n, sem = mixed.structure(source, goal, reduct)
    out["source model"] = not exact.failures(source, n, sem)[1]
    out["apart in the table"] = not exact.failures([goal], n, sem)[1]
    out["generated"] = len(generated([(f, a, v) for (f, _), op in sem["fns"].items() for a, v in op.items()]))
    missing = {f: k for f, k in new.items() if f not in table["fns"]}
    if missing:
        found = expansions(system, [*source, goal, *system], reduct, missing)
        out["quotient"] = "open: too many ways to add " + " ".join(missing) if found is None else \
            f"{len(found)} ways to add " + " ".join(missing)
    else:
        bad = exact.failures(system, *mixed.structure([*source, *system], goal, table))[1]
        out["quotient"] = f"no: {mixed.show_literal(next(c for m, _, c in system if m == bad[0][0])[0])} fails" if bad else True
    return out


def certificate(d):
    """A case from a file in the format finite_image_cert_v1."""
    need(d.get("schema") == "finite_image_cert_v1", "schema")
    need(all(a == b for m in d["alphabet"]["inclusion"].values() for a, b in m.items()), "renamed symbols")

    def show(t):
        need(t[0] in ("V", "C", "F"), "term")
        return t[1] if t[0] != "F" else f"{t[1]}({','.join(map(show, t[2]))})"

    def pairs(name):
        return [f"{show(l)} = {show(r)}" for l, r in d[name]]
    need(len(d["goal_distinctions"]) == 1, "more than one pair of terms")
    n, sig = d["carrier_size"], d["alphabet"]["signature"]
    fns = {c: d["const_table"][c] for c in sig["constants"]}
    for f, k in sig["functions"].items():
        cells = {tuple(e["args"]): e["val"] for e in d["func_tables"][f]}
        need(len(cells) == len(d["func_tables"][f]) == n ** k, f"entries of {f}")
        fns[f] = nested(n, k, cells)
    return {"source": pairs("source_obligations"), "rules": pairs("final_equations"),
            "terms": [show(t) for t in d["goal_distinctions"][0]], "table": {"size": n, "fns": fns}}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cases", nargs="?", type=Path, default=HERE / "cases.json")
    ap.add_argument("--certificates", type=Path)
    a = ap.parse_args()
    if a.certificates:
        files = sorted(a.certificates.glob("*.json"))
        need(files, "no files")
        cases = {f.stem: (certificate(json.loads(f.read_text())), None) for f in files}
    else:
        cases = {n: (c, c["expect"]) for n, c in json.loads(a.cases.read_text()).items()}
    wrong = 0
    for name, (case, expect) in cases.items():
        got = examine(case)
        print(f"{name}\n   " + ", ".join(f"{k}: {v}" for k, v in got.items()))
        if expect is None:
            ok = all(got.get(k) is True for k in ("apart in normal forms", "source follows", "source model", "apart in the table", "quotient")) \
                and got["generated"] == case["table"]["size"]
        else:
            ok = got == expect
        wrong += not ok
        if not ok:
            print(f"   DIFFERS from {expect}")
    print(f"{len(cases)} cases, {wrong} not as expected")
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
