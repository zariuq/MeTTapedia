"""One row per problem of the 158-problem survey, with what each source of evidence gives, kept apart.

  python3 -I -B survey_table.py --manifest e-survey-frozen.json --check CHECK.ndjson --second SECOND.ndjson
                                --vampire results.ndjson --upward upwards.ndjson [--finite FINITE.ndjson] OUT.json

Columns, never merged:
  unit-only        the earlier survey's reader on the same E runs (recorded: horn_survey/negative.ndjson)
  e designated     this E run's designated model, checked against every input clause (first reader)
  second reader    the bounded second reader on the same runs: no counterexample / false / unconfirmed
  vampire          Vampire 5.0.1 finished (recorded survey), by order
  downward         a Vampire final set without a missing variable: eligible downwards by the variable test
                   alone (recorded), which is not a check against the input
  upward           the least model of the Vampire final set computed upwards and checked (recorded survey)
  finite           a finite model of the input found by a finite-model finder (fallback; closes no row)
The counts are recomputed from these rows.
"""
import argparse, json
from collections import Counter
from pathlib import Path


def lines(path):
    return [json.loads(l) for l in Path(path).read_text().splitlines() if l.strip()] if path else []


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--manifest", type=Path, required=True)
    ap.add_argument("--check", type=Path, required=True)
    ap.add_argument("--second", type=Path)
    ap.add_argument("--vampire", type=Path, required=True)
    ap.add_argument("--upward", type=Path, required=True)
    ap.add_argument("--finite", type=Path)
    ap.add_argument("--unit-only", type=Path, help="horn_survey/negative.ndjson")
    ap.add_argument("out", type=Path)
    a = ap.parse_args()
    names = [p["name"] for p in json.loads(a.manifest.read_text())["tptp"]]
    rows = {n: {"problem": n, "e runs checked": 0, "e runs finished": 0, "second reader": Counter(),
                "unit-only runs checked": 0, "vampire": [], "downward": [], "upward": [], "finite": None} for n in names}
    for r in lines(a.unit_only):
        if r["problem"] in rows and isinstance(r.get("checked"), dict) and r["checked"].get("false input clauses") == 0:
            rows[r["problem"]]["unit-only runs checked"] += 1
    for r in lines(a.check):
        if r["problem"] in rows:
            rows[r["problem"]]["e runs finished"] += 1
            rows[r["problem"]]["e runs checked"] += r.get("result") == "checked"
    for r in lines(a.second):
        if r["problem"] in rows:
            rows[r["problem"]]["second reader"][r["second reader"]] += 1
    for r in lines(a.vampire):
        if r["problem"] in rows and r.get("status") == "Satisfiable":
            rows[r["problem"]]["vampire"].append(r["order"])
            if r.get("with missing variables") == []:
                rows[r["problem"]]["downward"].append(r["order"])
    for r in lines(a.upward):
        if r["problem"] in rows and r.get("result") == "model" and not r.get("false input clauses"):
            rows[r["problem"]]["upward"].append(r["order"])
    for r in lines(a.finite):
        if r["problem"] in rows:
            rows[r["problem"]]["finite"] = r.get("result")
    out = []
    for n in names:
        r = rows[n]
        r["second reader"] = dict(r["second reader"])
        out.append(r)
    e = [r for r in out if r["e runs checked"]]
    counts = {
        "problems": len(out),
        "E finished with a negative selection": sum(1 for r in out if r["e runs finished"]),
        "unit-only reader checked (recorded)": sum(1 for r in out if r["unit-only runs checked"]),
        "E designated model checked": len(e),
        "second reader without counterexample on every checked run":
            sum(1 for r in e if r["second reader"] and set(r["second reader"]) == {"no counterexample"}),
        "Vampire finished (either order)": sum(1 for r in out if r["vampire"]),
        "Vampire finished, LPO / KBO": [sum("lpo" in r["vampire"] for r in out), sum("kbo" in r["vampire"] for r in out)],
        "downward eligible by variables only (not a check)": sum(1 for r in out if r["downward"]),
        "downward eligible, LPO / KBO": [sum("lpo" in r["downward"] for r in out), sum("kbo" in r["downward"] for r in out)],
        "upward model checked (Vampire LPO)": sum(1 for r in out if r["upward"]),
        "Vampire only (no E finish)": sorted(r["problem"] for r in out if r["vampire"] and not r["e runs finished"]),
        "E only (no Vampire finish)": sorted(r["problem"] for r in out if r["e runs finished"] and not r["vampire"]),
        "no finished run": sum(1 for r in out if not r["vampire"] and not r["e runs finished"]),
        "finite model of the input (fallback)": sum(1 for r in out if r["finite"] == "finite model"),
    }
    a.out.write_text(json.dumps({"counts": counts, "rows": out}, indent=1) + "\n")
    print(json.dumps(counts, indent=1))


if __name__ == "__main__":
    main()
