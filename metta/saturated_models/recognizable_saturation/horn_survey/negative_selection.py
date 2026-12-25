"""Horn runs whose final set is an explicit model by construction.

  python3 -I -B negative_selection.py OUT.ndjson --eprover E --tptp DIRECTORY [--seconds N] [--jobs N] [--memory MB]
  python3 -I -B negative_selection.py OUT.ndjson --eprover E --files F.p ...   other problems
  python3 -I -B negative_selection.py OUT.ndjson            print the counts for an existing file

If a negative literal is selected in every clause that has one, only units can give facts. As for unit
equations, the positive units of a finished run are then an explicit model: a closed atom is evaluated by
ordered rewriting with the equations and by matching with the other units.

E has two strategies of this kind, SelectSmallestNegLit and SelectLargestNegLit. NoSelection is run for
comparison. The problems are those of survey.py. For every finished run with such a selection the model is
also checked against all input clauses, with the reading of bottom_up.py. This needs an order that orients
all unit equations; a few simple ones are tried. "checked" is null if the method does not apply, with the
reason.
"""
import argparse, json, re, subprocess, sys, time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from bottom_up import NotCovered, false_clauses, instance, joins, places, rename, settled
from survey import lpo, problems, read_clause, read_problem

STRATEGIES = ("SelectSmallestNegLit", "SelectLargestNegLit", "NoSelection")
ORDERS = {"lpo": "LPO4", "kbo": "KBO6"}


def clauses(text):
    """The clauses of E's output; its variables are X1, X2, ..."""
    return [read_clause(c) for c in re.findall(r"^cnf\([^,]+,\s*\w+,\s*\((.*)\)\)\.$", text, re.M)]


def shrinks(s, t):
    """Fewer symbols for all values of the variables."""
    size = lambda u: 1 if isinstance(u, str) else 1 + sum(map(size, u[1:]))
    count = lambda u: Counter([u]) if isinstance(u, str) else sum(map(count, u[1:]), Counter())
    return size(s) > size(t) and not count(t) - count(s)


def orient(equations):
    seen = Counter(u[0] for e in equations for side in e for u, _ in places(side))
    arity = {u[0]: len(u) - 1 for e in equations for side in e for u, _ in places(side)}
    greater = [shrinks]
    for key in (lambda f: (arity[f], f), lambda f: (-arity[f], f), lambda f: (seen[f], f), lambda f: (-seen[f], f)):
        rank = {f: i for i, f in enumerate(sorted(seen, key=key))}
        greater.append(lambda s, t, rank=rank: lpo(s, t, rank))
    for gt in greater:
        if all(gt(s, t) or gt(t, s) for s, t in equations):
            return [(s, t) if gt(s, t) else (t, s) for s, t in equations]
    raise NotCovered("no order found")


def unit_model(units, given):
    """The input clauses that fail in the model of the positive units."""
    atoms = [c[0][1] for c in units if len(c) == 1 and c[0][0]]
    rules = orient([a[1:] for a in atoms if a[0] == "="])
    if not joins(rules):
        raise NotCovered("critical pair")
    facts = []
    for a in atoms:
        if a[0] != "=":
            a = rename(settled(a, rules), {}, "V")
            if not any(instance(a, f) for f in facts):
                facts.append(a)
    return {"equations": len(rules), "facts": len(facts), "false input clauses": len(false_clauses(given, facts, rules))}


def attempt(a, problem, strategy, order):
    base = [a.eprover, "--tptp3-format", *([f"--memory-limit={a.memory}"] if a.memory else [])]
    cmd = [*base, f"--cpu-limit={a.seconds}", f"--literal-selection-strategy={strategy}", f"--term-ordering={ORDERS[order]}",
           "--no-eq-unfolding", "--silent", "--print-saturated=eigEIG", str(problem)]
    t = time.monotonic()
    out = subprocess.run(cmd, capture_output=True, text=True, env={"TPTP": str(a.tptp or problem.parent)}).stdout
    szs = re.search(r"SZS status (\w+)", out)
    rec = {"problem": problem.stem, "strategy": strategy, "order": order, "status": szs[1] if szs else None,
           "seconds": round(time.monotonic() - t, 2)}
    if rec["status"] == "Satisfiable":
        final = clauses(out)
        rec["final"] = len(final)
        if strategy != "NoSelection":
            given = read_problem(problem, a.tptp)
            try:
                rec |= {"input clauses": len(given), "checked": unit_model(final, given)}
            except NotCovered as e:
                rec |= {"checked": None, "reason": str(e)}
    return rec


def summary(rows):
    lines = []
    for s, o in dict.fromkeys((r["strategy"], r["order"]) for r in rows):
        mine = [r for r in rows if (r["strategy"], r["order"]) == (s, o)]
        done = [r for r in mine if r["status"] == "Satisfiable"]
        good = [r for r in done if r.get("checked") and not r["checked"]["false input clauses"]]
        bad = [r["problem"] for r in done if r.get("checked") and r["checked"]["false input clauses"]]
        why = Counter(r["reason"] for r in done if r.get("reason"))
        lines.append(f"{s}, {o}: {len(done)} of {len(mine)} finished" + ("" if s == "NoSelection" else
                     f"; model checked {len(good)}, wrong {len(bad)} {' '.join(bad)}; not covered {dict(why)}"))
    done = lambda f: {r["problem"] for r in rows if r["status"] == "Satisfiable" and f(r)}
    lines.append(f"with a negative literal selected: {len(done(lambda r: r['strategy'] != 'NoSelection'))}; "
                 f"without selection: {len(done(lambda r: r['strategy'] == 'NoSelection'))}; either: {len(done(lambda r: True))}")
    return "\n".join(lines)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("out", type=Path)
    ap.add_argument("--eprover")
    ap.add_argument("--tptp", type=Path)
    ap.add_argument("--seconds", type=int, default=5)
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--memory", type=int)
    ap.add_argument("--only", nargs="+", help="names of problems")
    ap.add_argument("--files", nargs="+", type=Path, help="problem files instead of the survey")
    a = ap.parse_args()
    if a.eprover:
        chosen = a.files or [p for p in problems(a.tptp) if not a.only or p.stem in a.only]
        todo = [(p, s, o) for p in chosen for s in STRATEGIES for o in ORDERS]
        with open(a.out, "w") as log, ThreadPoolExecutor(a.jobs) as pool:
            for rec in pool.map(lambda x: attempt(a, *x), todo):
                log.write(json.dumps(rec) + "\n")
                log.flush()
    print(summary([json.loads(line) for line in a.out.read_text().splitlines()]))


if __name__ == "__main__":
    main()
