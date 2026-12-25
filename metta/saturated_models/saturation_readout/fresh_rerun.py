"""Rerun Vampire's time-outs of the fresh corpus with a budget that does not depend on the machine's load.

  python3 -I -B fresh_rerun.py DIR --vampire V --tptp TPTP [--jobs 2]
  python3 -I -B fresh_rerun.py DIR --eprover E --tptp TPTP [--jobs 2]        the clausifications (rerun-cnf.ndjson)

Vampire's -t is wall-clock time, so under load a run that "timed out after 5 s" may have done little work.
E's limit is CPU time and is not rerun. The frozen results stay as they are; this script writes rerun.ndjson
beside them. Rule, fixed before the first rerun: every Vampire run of the frozen evaluation that ended
without a status is repeated once with the same options, an instruction limit equal to the largest number of
instructions any of these runs reached within its 5 seconds, and a wall limit of 180 s that only guards
against hanging. fresh_check.py then reports both tables.

The clausification step had a guard of 60 s of wall-clock time as well. Where it cut E off, the clause list is
empty, and E calls an empty list satisfiable; such a run says nothing about the problem. With --eprover these
problems are clausified again with 60 CPU seconds, and E's five routes are run on the result.
"""
import argparse, hashlib, json, os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fresh_check import capped, stopped

ROUTES = {"Vampire AVATAR": ["-av", "on", "-p", "tptp"], "Vampire fmb": ["-sa", "fmb"]}


def instructions(text):
    m = re.search(r"Instructions burned:\s*(\d+)", text)
    return int(m[1]) if m else None


def clausify(a, manifest, items, names):
    b, out = manifest["budget"], a.dir / "out"
    env = {**os.environ, "TPTP": str(a.tptp)}

    def run(name):
        it = items[name]
        src = (a.tptp if it["pool"] != "B" else a.dir) / it["file"]
        p = subprocess.run(capped([a.eprover, "--cnf", "--tptp3-format", str(src)], 2048, 60), capture_output=True, text=True, env=env)
        clauses = len(re.findall(r"^cnf\(", p.stdout, re.M)) if p.returncode == 0 else 0
        rows = [{"item": name, "pool": it["pool"], "route": "cnf", "rerun": True, "clauses": clauses,
                 "ended": "time limit" if p.returncode == 8 else stopped(p.returncode)}]  # 8 is E's own code for it
        if clauses:
            cnf = out / f"{name}.rerun.cnf"
            cnf.write_text(p.stdout)
            for s, o in [(s, o) for s in ("SelectSmallestNegLit", "SelectLargestNegLit") for o in ("lpo", "kbo")] + [("NoSelection", "kbo")]:
                cmd = [a.eprover, "--tptp3-format", f"--memory-limit={b['eprover memory MB']}", f"--cpu-limit={b['eprover seconds']}",
                       "--no-eq-unfolding", "--silent", "--print-saturated=eigEIG", f"--literal-selection-strategy={s}",
                       f"--term-ordering={ {'lpo': 'LPO4', 'kbo': 'KBO6'}[o]}", str(cnf)]
                t = subprocess.run(capped(cmd, b["eprover memory MB"] + 512, 60), capture_output=True, text=True, env=env).stdout
                f = f"{name}--E-{s}-{o}-rerun.out"
                (out / f).write_text(t)
                szs = re.search(r"SZS status (\w+)", t)
                rows.append({"item": name, "pool": it["pool"], "route": f"E {s} {o}", "rerun": True, "status": szs[1] if szs else None,
                             "cnf": cnf.name, "output": f, "output sha256": hashlib.sha256(t.encode()).hexdigest()})
        return rows

    with (a.dir / "rerun-cnf.ndjson").open("w") as f, ThreadPoolExecutor(a.jobs) as pool:
        for rows in pool.map(run, names):
            for r in rows:
                f.write(json.dumps(r) + "\n")
            f.flush()
            print(rows[0]["item"], rows[0]["clauses"], rows[0]["ended"], [(r["route"], r["status"]) for r in rows[1:]], flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("dir", type=Path)
    ap.add_argument("--vampire")
    ap.add_argument("--eprover")
    ap.add_argument("--tptp", type=Path, required=True)
    ap.add_argument("--jobs", type=int, default=2)
    a = ap.parse_args()
    manifest = json.loads((a.dir / "manifest.json").read_text())
    items = {i["name"]: i for i in manifest["items"]}
    mem = manifest["budget"]["vampire memory MB"]
    rows = [json.loads(l) for l in (a.dir / "runs.ndjson").read_text().splitlines()]
    if len({r["item"] for r in rows}) != len(items):
        raise SystemExit("the frozen evaluation has not finished")
    if a.eprover:
        return clausify(a, manifest, items, [r["item"] for r in rows if r["route"] == "cnf" and not r["clauses"]])
    todo = [r for r in rows if r["route"] in ROUTES and r.get("status") is None]
    burned = [n for r in todo if (n := instructions((a.dir / "out" / r["output"]).read_text(errors="replace")))]
    limit = max(burned)
    log = a.dir / "rerun.ndjson"
    done = {(r["item"], r["route"]) for r in map(json.loads, log.read_text().splitlines())} if log.exists() else set()
    print(f"{len(todo)} runs without a status; instructions burned {min(burned)}..{limit} million; limit {limit}", flush=True)

    def run(r):
        it = items[r["item"]]
        src = (a.tptp if it["pool"] != "B" else a.dir) / it["file"]
        cmd = [a.vampire, "--mode", "vampire", *ROUTES[r["route"]], "-t", "180", "-i", str(limit), "-m", str(mem),
               "--include", str(a.tptp), str(src)]
        t = time.monotonic()
        p = subprocess.run(["systemd-run", "--user", "--scope", "-q", "-p", f"MemoryMax={mem + 512}M", "-p", "MemorySwapMax=0",
                            "--", "timeout", "240", *cmd], capture_output=True, text=True, env={**os.environ, "TPTP": str(a.tptp)})
        name = r["output"].replace(".out", "-rerun.out")
        (a.dir / "out" / name).write_text(p.stdout)
        szs = re.search(r"SZS status (\w+)", p.stdout)
        why = re.search(r"Termination reason: (.*)", p.stdout)
        return {"item": r["item"], "pool": r["pool"], "route": r["route"], "rerun": True, "status": szs[1] if szs else None,
                "reason": why[1].strip() if why else None, "instructions limit": limit, "instructions": instructions(p.stdout),
                "seconds": round(time.monotonic() - t, 2), "output": name,
                "output sha256": hashlib.sha256(p.stdout.encode()).hexdigest()}

    with log.open("a") as f, ThreadPoolExecutor(a.jobs) as pool:
        for row in pool.map(run, [r for r in todo if (r["item"], r["route"]) not in done]):
            f.write(json.dumps(row) + "\n")
            f.flush()
            print(row["item"], row["route"], row["status"], row["reason"], row["instructions"], flush=True)


if __name__ == "__main__":
    main()
