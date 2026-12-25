"""Check every finished run of a survey with negsel.py, and compare with the recorded survey.

  python3 -I -B check_survey.py RUNS_DIR OUT.ndjson --tptp TPTP --clocked DIR --previous NEGATIVE.ndjson [--jobs 2]

RUNS_DIR holds receipts.ndjson and the outputs of e_runs.py. For each run with status Satisfiable and a
negative selection, negsel.py checks the model of its positive units against every clause of the problem,
in its own process with a time limit. A problem counts as checked if one of its runs is checked
with no false and no open clause. The summary keeps the TPTP problems and the clocked controls apart and
lists, against the earlier survey, every problem that was checked before and is not now (a downgrade).
"""
import argparse, hashlib, json, subprocess, sys
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent


def one(a, r):
    out = a.runs / r["output"]
    root = a.clocked if r.get("source") == a.clocked.name else a.tptp
    problem = root / r["command"][-1]
    cert = a.certs / (Path(r["output"]).stem + ".json")
    for path, digest in [(out, r["output sha256"]), (problem, r["problem sha256"]),
                         *((a.tptp / name, h) for name, h in r["includes"].items())]:
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"{path.name}: digest differs from the survey receipt")
    cmd = ["timeout", str(a.seconds), sys.executable, "-I", "-B", str(HERE / "negsel.py"), str(problem), str(out),
           "--tptp", str(a.tptp), "--json", str(cert)]
    p = subprocess.run(cmd, capture_output=True, text=True)
    first = p.stdout.splitlines()[0] if p.stdout else ""
    rec = {"problem": r["problem"], "strategy": r["strategy"], "order": r["order"], "rc": p.returncode}
    try:
        d = json.loads(first)
    except json.JSONDecodeError:
        d = {"result": "timeout or crash" if p.returncode in (124, 137, -9) else "error",
             "detail": (p.stderr or "")[-300:]}
    if "holds" in d:
        passed = p.returncode == 0 and not d["false"] and not d["open"] and d["holds"] == d["input clauses"]
        rec |= {"result": "checked" if passed else ("false" if d["false"] else "open"),
                "holds": d["holds"], "input clauses": d["input clauses"], "false": d["false"], "open": d["open"],
                "rules": d["rules"], "facts": d["facts"], "order used": d["order"], "seconds": d["seconds"]}
    else:
        rec |= {"result": d.get("result"), "why": d.get("why") or d.get("detail")}
    return rec


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("runs", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("--tptp", type=Path, required=True)
    ap.add_argument("--clocked", type=Path, required=True)
    ap.add_argument("--previous", type=Path, required=True)
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--seconds", type=int, default=600)
    ap.add_argument("--expect-all", type=int, help="Require exactly N distinct runs, all checked")
    a = ap.parse_args()
    a.certs = a.out.parent / (a.out.stem + "-certificates")
    a.certs.mkdir(parents=True, exist_ok=True)
    receipts = [json.loads(l) for l in (a.runs / "receipts.ndjson").read_text().splitlines()]
    todo = [r for r in receipts if r["status"] == "Satisfiable" and r["strategy"] != "NoSelection"]
    keys = {(r["problem"], r["strategy"], r["order"]) for r in todo}
    if not todo or len(keys) != len(todo) or len({r["output"] for r in todo}) != len(todo):
        sys.exit("Empty or duplicate survey")
    if a.expect_all is not None and len(todo) != a.expect_all:
        sys.exit(f"Expected {a.expect_all} distinct runs, found {len(todo)}")
    with open(a.out, "w") as log, ThreadPoolExecutor(a.jobs) as pool:
        rows = []
        for rec in pool.map(lambda r: one(a, r), todo):
            log.write(json.dumps(rec) + "\n")
            log.flush()
            rows.append(rec)
            print(rec["problem"], rec["strategy"], rec["order"], rec["result"], rec.get("holds", ""),
                  rec.get("why", "") or "", flush=True)
    clocked = {r["problem"] for r in receipts if r.get("source") == a.clocked.name}
    by = defaultdict(list)
    for r in rows:
        by[r["problem"]].append(r)
    checked = {p for p, rs in by.items() if any(r["result"] == "checked" for r in rs)}
    old = [json.loads(l) for l in a.previous.read_text().splitlines()]
    old_checked = {r["problem"] for r in old if r.get("checked") and not r["checked"]["false input clauses"]}
    old_finished = {r["problem"] for r in old if r["status"] == "Satisfiable" and r["strategy"] != "NoSelection"}
    tptp = set(by) - clocked
    summary = {
        "runs checked": len(rows), "results by run": dict(Counter(r["result"] for r in rows)),
        "TPTP problems finished with a negative selection": len(tptp),
        "TPTP problems with a checked model": len(checked & tptp),
        "TPTP problems finished but not checked": sorted(tptp - checked),
        "clocked controls finished": sorted(set(by) & clocked),
        "clocked controls checked": sorted(checked & clocked),
        "finished before and now": [len(old_finished - clocked), len(tptp)],
        "checked before": len(old_checked - clocked),
        "downgraded (checked before, not now)": sorted((old_checked - clocked) - checked),
        "newly checked": sorted((checked & tptp) - old_checked),
    }
    (a.out.parent / (a.out.stem + "-summary.json")).write_text(json.dumps(summary, indent=1) + "\n")
    print(json.dumps(summary, indent=1))
    failed = a.expect_all is not None and any(r["result"] != "checked" for r in rows)
    sys.exit(1 if failed or summary["downgraded (checked before, not now)"] else 0)


if __name__ == "__main__":
    main()
