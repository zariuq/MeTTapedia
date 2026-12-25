"""Run the second reader on every checked run of the survey and compare with the first reader.

  python3 -I -B second_reader_survey.py CHECK.ndjson RUNS_DIR CERT_DIR OUT.ndjson --tptp TPTP --clocked DIR

CHECK.ndjson is the first reader's result (check_survey.py); RUNS_DIR holds the outputs and receipts;
CERT_DIR the certificates, of which the second reader uses only the order. One line per run.
"""
import argparse, json, subprocess, sys, time
from pathlib import Path

HERE = Path(__file__).resolve().parent


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("check", type=Path)
    ap.add_argument("runs", type=Path)
    ap.add_argument("certs", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("--tptp", type=Path, required=True)
    ap.add_argument("--clocked", type=Path, required=True)
    ap.add_argument("--cap", type=int, default=20000)
    a = ap.parse_args()
    receipts = {}
    for line in (a.runs / "receipts.ndjson").read_text().splitlines():
        r = json.loads(line)
        receipts[(r["problem"], r["strategy"], r["order"])] = r
    rows = [json.loads(l) for l in a.check.read_text().splitlines() if l.strip()]
    done = set()
    if a.out.exists():
        done = {(r["problem"], r["strategy"], r["order"]) for r in map(json.loads, a.out.read_text().splitlines())}
    with a.out.open("a") as f:
        for r in rows:
            key = (r["problem"], r["strategy"], r["order"])
            if key in done or r.get("result") != "checked":
                continue
            rec = receipts[key]
            clocked = rec.get("source") == a.clocked.name
            problem = (a.clocked / f"{r['problem']}.p") if clocked else (a.tptp / "Problems" / r["problem"][:3] / f"{r['problem']}.p")
            output = a.runs / f"{r['problem']}-{r['strategy']}-{r['order']}.out"
            cert = a.certs / f"{r['problem']}-{r['strategy']}-{r['order']}.json"
            t = time.time()
            p = subprocess.run([sys.executable, "-I", "-B", str(HERE / "second_reader.py"), str(problem), str(output),
                                str(cert), "--tptp", str(a.tptp), "--cap", str(a.cap)],
                               capture_output=True, text=True, timeout=1800)
            try:
                rep = json.loads(p.stdout)
            except ValueError:
                rep = {"result": "error", "stderr": p.stderr[-400:]}
            rep.pop("clauses", None)
            line = {"problem": r["problem"], "strategy": r["strategy"], "order": r["order"],
                    "first reader": r["result"], "second reader": rep.get("result"),
                    "seconds": round(time.time() - t, 2), **{k: v for k, v in rep.items() if k != "result"}}
            f.write(json.dumps(line) + "\n")
            f.flush()
            print(r["problem"], r["strategy"], r["order"], rep.get("result"), flush=True)


if __name__ == "__main__":
    main()
