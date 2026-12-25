"""The two readers of the earlier Vampire survey on the fresh Horn problems: downward by the variable test, upward by a model.

  python3 -I -B fresh_horn_routes.py DIR --eprover E --vampire V --tptp TPTP --instructions N [--jobs 2]

These routes were not in the frozen plan of the fresh corpus; they are added so that all readers are compared on
the same problems. Options, the variable test (`judge`) and the upward model (`explicit_model`) are those of
../recognizable_saturation/horn_survey, imported and not changed. Input is the complete clausal form of each problem
whose clauses are Horn (nothing removed or unfolded, see fresh_check.py), and the upward model is checked against it.

  downward    no final clause with a selected positive literal has a variable that the literal lacks. This is a
              condition on the final set; nothing is checked against the problem.
  upward      facts are collected from the final clauses until nothing is new; the model is checked. In the survey
              this was tried only where the downward test fails; here it is tried on every finished run.

One line per run goes to DIR/horn-routes.ndjson.
"""
import argparse, collections, json, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
SURVEY = HERE.parent / "recognizable_saturation" / "horn_survey"
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(SURVEY))
from fresh_check import capped, complete_clauses, stopped
from survey import FLAGS, judge

UP = """import sys, json
sys.path.insert(0, sys.argv[1])
from pathlib import Path
from bottom_up import NotCovered, explicit_model
from survey import read_problem
try:
    print(json.dumps(explicit_model(Path(sys.argv[2]).read_text(), read_problem(Path(sys.argv[3]), Path(".")), sys.argv[4], 2000)))
except NotCovered as e:
    print(json.dumps({"result": "not covered: " + str(e)}))
"""


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("dir", type=Path)
    ap.add_argument("--eprover", required=True)
    ap.add_argument("--vampire", required=True)
    ap.add_argument("--tptp", type=Path, required=True)
    ap.add_argument("--instructions", type=int, required=True)
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--only", nargs="*")
    ap.add_argument("--out", type=Path, help="default DIR/horn-routes.ndjson")
    a = ap.parse_args()
    items = {i["name"]: i for i in json.loads((a.dir / "manifest.json").read_text())["items"]}
    horn = sorted({r["item"] for r in map(json.loads, (a.dir / "readout.ndjson").read_text().splitlines()) if r["horn"]})

    def run(job):
        name, order = job
        full = complete_clauses(a, items[name], a.tptp / items[name]["file"], "eprover")
        rec = {"item": name, "order": order}
        if not full:
            return {**rec, "status": "no complete clause list"}
        t = time.monotonic()
        text = subprocess.run(capped([a.vampire, "--mode", "vampire", "-t", "180", "-i", str(a.instructions), "-m", "3000", "-to", order, *FLAGS,
                                      str(full)], 3584, 300), capture_output=True, text=True).stdout
        szs, burned = re.search(r"SZS status (\w+)", text), re.search(r"Instructions burned:\s*(\d+)", text)
        rec |= {"status": szs[1] if szs else None, "instructions": int(burned[1]) if burned else None, "seconds": round(time.monotonic() - t, 2)}
        if rec["status"] != "Satisfiable":
            return rec
        f = a.dir / "out" / f"{name}--Vampire-s11-{order}.out"
        f.write_text(text)
        try:
            j = judge(text, order)
            rec |= {"final": j["final"], "downward": not j["with missing variables"], "missing": len(j["with missing variables"])}
        except (ValueError, IndexError, KeyError) as e:
            rec["unread"] = f"{type(e).__name__}: {e}"[:160]
        p = subprocess.run(capped([sys.executable, "-I", "-B", "-c", UP, str(SURVEY), str(f), str(full), order], 3072, 300), capture_output=True, text=True)
        try:
            rec["upward"] = json.loads(p.stdout.splitlines()[-1])
        except (ValueError, IndexError):
            rec["upward"] = {"result": stopped(p.returncode) or "error: " + (p.stderr.strip().splitlines() or ["?"])[-1][:120]}
        return rec

    jobs = [(n, o) for n in horn for o in ("lpo", "kbo") if not a.only or n in a.only]
    rows = []
    with open(a.out or a.dir / "horn-routes.ndjson", "w") as log, ThreadPoolExecutor(a.jobs) as pool:
        for r in pool.map(run, jobs):
            rows.append(r)
            log.write(json.dumps(r) + "\n")
            log.flush()
            print(r, flush=True)
    done = [r for r in rows if r["status"] == "Satisfiable"]
    good = lambda r: r["upward"]["result"] == "model" and not r["upward"]["false input clauses"]
    names = lambda f: len({r["item"] for r in done if f(r)})
    print(len(horn), "Horn problems; finished", names(lambda r: True), {o: sum(r["order"] == o for r in done) for o in ("lpo", "kbo")},
          "downward", names(lambda r: r.get("downward")), "upward and checked", names(good), "either", names(lambda r: r.get("downward") or good(r)),
          "upward results", dict(collections.Counter(r["upward"]["result"] for r in done)))


if __name__ == "__main__":
    main()
