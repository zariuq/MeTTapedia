"""Repeat the recorded Vampire survey of the 158 Horn problems under a load-independent limit and compare.

  python3 -I -B vampire_survey.py OUT.ndjson --vampire V --tptp TPTP --instructions N --recorded results.ndjson

Problems, options and the reading of the final clauses are those of ../recognizable_saturation/horn_survey/
survey.py, which is imported and not changed. The recorded survey used 5 s of wall-clock time; here the limit
is N million instructions, so that other work on the machine does not decide the outcome. The summary counts
runs with the recorded status, runs that finish only now and runs that finished only then, by order.
"""
import argparse, json, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "recognizable_saturation" / "horn_survey"))
from survey import FLAGS, judge, problems


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("out", type=Path)
    ap.add_argument("--vampire", required=True)
    ap.add_argument("--tptp", type=Path, required=True)
    ap.add_argument("--instructions", type=int, required=True, help="million instructions per run")
    ap.add_argument("--recorded", type=Path, required=True)
    ap.add_argument("--jobs", type=int, default=2)
    a = ap.parse_args()
    done = {(r["problem"], r["order"]) for r in map(json.loads, a.out.read_text().splitlines())} if a.out.exists() else set()
    todo = [(p, o) for p in problems(a.tptp) for o in ("lpo", "kbo") if (p.stem, o) not in done]

    def run(job):
        p, order = job
        cmd = [a.vampire, "--mode", "vampire", "-t", "180", "-i", str(a.instructions), "-m", "3000", "-to", order, *FLAGS,
               "--include", str(a.tptp), str(p)]
        t = time.monotonic()
        out = subprocess.run(["systemd-run", "--user", "--scope", "-q", "-p", "MemoryMax=3584M", "-p", "MemorySwapMax=0", "--",
                              "timeout", "240", *cmd], capture_output=True, text=True).stdout
        szs, why = re.search(r"SZS status (\w+)", out), re.search(r"Termination reason: (.*)", out)
        burned = re.search(r"Instructions burned:\s*(\d+)", out)
        rec = {"problem": p.stem, "order": order, "status": szs[1] if szs else None, "reason": why[1].strip() if why else None,
               "instructions": int(burned[1]) if burned else None, "seconds": round(time.monotonic() - t, 2)}
        if rec["status"] == "Satisfiable":
            try:
                rec |= judge(out, order)
            except (ValueError, KeyError, IndexError) as e:
                rec["unread"] = f"{type(e).__name__}: {str(e)[:200]}"
        return rec

    with a.out.open("a") as log, ThreadPoolExecutor(a.jobs) as pool:
        for rec in pool.map(run, todo):
            log.write(json.dumps(rec) + "\n")
            log.flush()
    now = {(r["problem"], r["order"]): r for r in map(json.loads, a.out.read_text().splitlines())}
    then = {(r["problem"], r["order"]): r for r in map(json.loads, a.recorded.read_text().splitlines())}
    fin = lambda rows, o: {k[0] for k, r in rows.items() if k[1] == o and r["status"] == "Satisfiable"}
    summary = {"instructions limit (million)": a.instructions, "runs": len(now)}
    for o in ("lpo", "kbo"):
        n, t = fin(now, o), fin(then, o)
        summary[o] = {"finished now": len(n), "finished in the recorded survey": len(t), "both": len(n & t),
                      "only now": sorted(n - t), "only recorded": sorted(t - n),
                      "with a missing variable now": sorted(p for p in n if now[(p, o)].get("with missing variables"))}
    summary["finished with at least one order"] = [len(fin(now, "lpo") | fin(now, "kbo")), len(fin(then, "lpo") | fin(then, "kbo"))]
    a.out.with_name(a.out.stem + "-summary.json").write_text(json.dumps(summary, indent=1) + "\n")
    print(json.dumps(summary, indent=1))


if __name__ == "__main__":
    main()
