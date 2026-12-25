"""The second reader on every fresh run whose model the first reader checked, against the same complete clauses.

  python3 -I -B fresh_second_reader.py DIR OUT.ndjson --eprover E --vampire V --tptp TPTP [--jobs 2] [--cap 5000]

The certificate (the name and precedence of the order) is made again by negsel.py; second_reader.py shares no code
with it. One line per run.
"""
import argparse, collections, json, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from fresh_check import capped, complete_clauses, stopped


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("dir", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("--eprover", required=True)
    ap.add_argument("--vampire", required=True)
    ap.add_argument("--tptp", type=Path, required=True)
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--cap", type=int, default=5000, help="assignments per clause")
    a = ap.parse_args()
    items = {i["name"]: i for i in json.loads((a.dir / "manifest.json").read_text())["items"]}
    output = {(q["item"], q["route"], bool(q.get("rerun"))): a.dir / "out" / q["output"]
              for f in ("runs.ndjson", "rerun.ndjson", "rerun-cnf.ndjson") if (a.dir / f).exists()
              for q in map(json.loads, (a.dir / f).read_text().splitlines()) if "output" in q}
    todo = [(r, kind) for r in map(json.loads, (a.dir / "readout.ndjson").read_text().splitlines())
            for kind in ("mixed", "avatar") if r.get(kind, {}).get("result") == "checked"]

    def one(x):
        r, kind = x
        item = items[r["item"]]
        problem = complete_clauses(a, item, (a.tptp if item["pool"] != "B" else a.dir) / item["file"], "eprover" if kind == "mixed" else "vampire")
        f = output[r["item"], r["route"], bool(r.get("rerun"))]
        units = f.with_name(f.name + ".with-definitions") if r["definitions added"] else f
        rec = {"item": r["item"], "pool": r["pool"], "route": r["route"], "definitions added": r["definitions added"]}
        py = [sys.executable, "-I", "-B"]
        with tempfile.TemporaryDirectory() as d:
            c = Path(d) / "certificate.json"
            subprocess.run(capped([*py, str(HERE / "negsel.py"), str(problem), str(units), "--tptp", str(a.tptp), "--json", str(c)]), capture_output=True)
            if not c.exists():
                return {**rec, "second reader": "no certificate"}
            p = subprocess.run(capped([*py, str(HERE / "second_reader.py"), str(problem), str(units), str(c), "--tptp", str(a.tptp), "--cap", str(a.cap)],
                                      3072, 600), capture_output=True, text=True)
        try:
            d = json.loads(p.stdout)
        except ValueError:
            return {**rec, "second reader": stopped(p.returncode) or "error", "why": p.stderr[-200:]}
        return {**rec, "second reader": d["result"], "false": d.get("false clauses"), "reason": d.get("reason"),
                "clauses": len(d.get("clauses", [])), "instances": sum(c["instances"] for c in d.get("clauses", []))}

    with ThreadPoolExecutor(a.jobs) as pool:
        rows = list(pool.map(one, todo))
    a.out.write_text("".join(json.dumps(r) + "\n" for r in rows))
    print(len(rows), "checked runs of", len({r["item"] for r in rows}), "problems:", dict(collections.Counter(r["second reader"] for r in rows)))
    sys.exit(0 if all(r["second reader"] == "no counterexample" for r in rows) else 1)


if __name__ == "__main__":
    main()
