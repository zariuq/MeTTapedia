"""Run the declared routes on the frozen fresh items, keeping every output.

  python3 -I -B fresh_runs.py DIR --manifest-sha256 HEX --eprover E --vampire V --tptp TPTP [--jobs 2]

DIR holds manifest.json from fresh_corpus.py; the run refuses if its digest is not HEX. For each item:

  cnf         E's clausal form (--cnf), the input of the E routes. It is shorter than the problem: tautologies
              and definitions are gone. A model is therefore checked against the complete list (fresh_check.py),
              never against this one
  E routes    on the clausal form, the four negative selections of the survey and NoSelection with KBO
  Vampire     the default strategy with AVATAR on, and finite model building, on the original problem

One JSON line per run goes to DIR/runs.ndjson: route, status, seconds, number of final clauses, the output
file and its digest.
"""
import argparse, hashlib, json, os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path


def sha(b):
    return hashlib.sha256(b).hexdigest()


def capped(cmd, mem, seconds):
    return ["systemd-run", "--user", "--scope", "-q", "-p", f"MemoryMax={mem}M", "-p", "MemorySwapMax=0", "--",
            "timeout", str(seconds), *cmd]


def run_item(a, item, budget):
    src = (a.tptp / item["file"]) if item["pool"] != "B" else (a.dir / item["file"])
    name = item["name"]
    out = a.dir / "out"
    rows = []
    t = time.monotonic()
    cnf = subprocess.run(capped([a.eprover, "--cnf", "--tptp3-format", str(src)], 2048, 60),
                         capture_output=True, text=True, env={**os.environ, "TPTP": str(a.tptp)}).stdout
    (out / f"{name}.cnf").write_text(cnf)
    rows.append({"item": name, "route": "cnf", "seconds": round(time.monotonic() - t, 2),
                 "clauses": len(re.findall(r"^cnf\(", cnf, re.M)), "output sha256": sha(cnf.encode())})
    eflags = ["--tptp3-format", f"--memory-limit={budget['eprover memory MB']}", f"--cpu-limit={budget['eprover seconds']}",
              "--no-eq-unfolding", "--silent", "--print-saturated=eigEIG"]
    routes = [(f"E {s} {o}", [a.eprover, *eflags, f"--literal-selection-strategy={s}",
                              f"--term-ordering={ {'lpo': 'LPO4', 'kbo': 'KBO6'}[o]}", str(out / f"{name}.cnf")])
              for s in ("SelectSmallestNegLit", "SelectLargestNegLit") for o in ("lpo", "kbo")]
    routes.append(("E NoSelection kbo", [a.eprover, *eflags, "--literal-selection-strategy=NoSelection",
                                         "--term-ordering=KBO6", str(out / f"{name}.cnf")]))
    vs = budget["vampire seconds"]
    routes.append(("Vampire AVATAR", [a.vampire, "--mode", "vampire", "-t", str(vs), "-m", str(budget["vampire memory MB"]),
                                      "-av", "on", "-p", "tptp", "--include", str(a.tptp), str(src)]))
    routes.append(("Vampire fmb", [a.vampire, "--mode", "vampire", "-sa", "fmb", "-t", str(budget["fmb seconds"]),
                                   "-m", str(budget["vampire memory MB"]), "--include", str(a.tptp), str(src)]))
    for route, cmd in routes:
        t = time.monotonic()
        p = subprocess.run(capped(cmd, budget["vampire memory MB"] + 512, 60), capture_output=True, text=True,
                           env={**os.environ, "TPTP": str(a.tptp)})
        text = p.stdout
        fname = f"{name}--{route.replace(' ', '-')}.out"
        (out / fname).write_text(text)
        szs = re.search(r"SZS status (\w+)", text)
        rows.append({"item": name, "pool": item["pool"], "route": route, "status": szs[1] if szs else None,
                     "seconds": round(time.monotonic() - t, 2), "final": len(re.findall(r"^cnf\(", text, re.M)),
                     "output": fname, "output sha256": sha(text.encode())})
    return rows


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("dir", type=Path)
    ap.add_argument("--manifest-sha256", required=True)
    ap.add_argument("--eprover", required=True)
    ap.add_argument("--vampire", required=True)
    ap.add_argument("--tptp", type=Path, required=True)
    ap.add_argument("--jobs", type=int, default=2)
    a = ap.parse_args()
    raw = (a.dir / "manifest.json").read_bytes()
    if not sha(raw).startswith(a.manifest_sha256):
        raise SystemExit("the manifest changed since it was frozen")
    manifest = json.loads(raw)
    (a.dir / "out").mkdir(exist_ok=True)
    done = {}
    if (a.dir / "runs.ndjson").exists():
        for line in (a.dir / "runs.ndjson").read_text().splitlines():
            r = json.loads(line)
            done[r["item"]] = done.get(r["item"], 0) + 1
    todo = [it for it in manifest["items"] if done.get(it["name"], 0) < 8]
    with open(a.dir / "runs.ndjson", "a") as log, ThreadPoolExecutor(a.jobs) as pool:
        for rows in pool.map(lambda it: run_item(a, it, manifest["budget"]), todo):
            for r in rows:
                log.write(json.dumps(r) + "\n")
            log.flush()
            print(rows[0]["item"], [(r["route"], r.get("status")) for r in rows[1:]], flush=True)


if __name__ == "__main__":
    main()
