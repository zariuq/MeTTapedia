"""Fresh E runs with negative literal selection, kept in full.

  python3 -I -B e_runs.py OUT --eprover E --tptp TPTP PROBLEM ... [--seconds 5] [--memory 2048] [--previous NDJSON]
  python3 -I -B e_runs.py OUT --eprover E --tptp TPTP --manifest FROZEN.json --clocked DIR --all-strategies --jobs 2

For each problem, both selections that always pick a negative literal and both orders of the survey are run
with the options of the survey (negative_selection.py in ../recognizable_saturation/horn_survey). Each run
writes its complete output to OUT/PROBLEM-STRATEGY-ORDER.out and one JSON line to OUT/receipts.ndjson: the
command without host paths, digests of the prover, of the problem and of every included file, status,
time and the number of final clauses. With --previous, the status and number of final clauses are compared
with an older record of the same run and any difference is listed as drift.
"""
import argparse, hashlib, json, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

STRATEGIES = ("SelectSmallestNegLit", "SelectLargestNegLit")
ALL_STRATEGIES = STRATEGIES + ("NoSelection",)
ORDERS = {"lpo": "LPO4", "kbo": "KBO6"}


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def includes(problem, tptp):
    """Every file the problem includes, transitively, relative to the TPTP root."""
    seen, todo = [], [problem]
    while todo:
        for name in re.findall(r"^include\('([^']+)'", Path(todo.pop()).read_text(), re.M):
            if name not in seen:
                seen.append(name)
                todo.append(tptp / name)
    return seen


def run(a, problem, strategy, order, root=None):
    args = ["--tptp3-format", f"--memory-limit={a.memory}", f"--cpu-limit={a.seconds}",
            f"--literal-selection-strategy={strategy}", f"--term-ordering={ORDERS[order]}",
            "--no-eq-unfolding", "--silent", "--print-saturated=eigEIG"]
    t = time.monotonic()
    out = subprocess.run([a.eprover, *args, str(problem)], capture_output=True, text=True,
                         env={"TPTP": str(a.tptp)}).stdout
    seconds = round(time.monotonic() - t, 2)
    name = f"{problem.stem}-{strategy}-{order}.out"
    (a.out / name).write_text(out)
    szs = re.search(r"SZS status (\w+)", out)
    final = len(re.findall(r"^cnf\(", out, re.M))
    root = root or a.tptp
    rel = problem.relative_to(root)
    return {"problem": problem.stem, "strategy": strategy, "order": order,
            "status": szs[1] if szs else None, "seconds": seconds, "final": final, "output": name,
            "output sha256": hashlib.sha256(out.encode()).hexdigest(),
            "command": ["eprover", *args, str(rel)], "eprover sha256": digest(a.eprover),
            "problem sha256": digest(problem),
            "includes": {n: digest(a.tptp / n) for n in includes(problem, a.tptp)}, "source": str(root.name)}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("out", type=Path)
    ap.add_argument("problems", nargs="*")
    ap.add_argument("--manifest", type=Path)
    ap.add_argument("--clocked", type=Path)
    ap.add_argument("--all-strategies", action="store_true")
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--eprover", required=True)
    ap.add_argument("--tptp", type=Path, required=True)
    ap.add_argument("--seconds", type=int, default=5)
    ap.add_argument("--memory", type=int, default=2048)
    ap.add_argument("--previous", type=Path)
    a = ap.parse_args()
    a.out.mkdir(parents=True, exist_ok=True)
    old = {}
    if a.previous:
        for line in a.previous.read_text().splitlines():
            r = json.loads(line)
            old[(r["problem"], r["strategy"], r["order"])] = r
    todo = []
    if a.manifest:
        frozen = json.loads(a.manifest.read_text())
        todo += [(a.tptp / e["file"], a.tptp) for e in frozen["tptp"]]
        todo += [(a.clocked / e["file"], a.clocked) for e in frozen["clocked"]]
    for name in a.problems:
        todo.append((next((a.tptp / "Problems").glob(f"*/{name}.p")), a.tptp))
    strategies = ALL_STRATEGIES if a.all_strategies else STRATEGIES
    jobs = [(p, root, s, o) for p, root in todo for s in strategies for o in ORDERS]
    rows = []
    with open(a.out / "receipts.ndjson", "w") as log, ThreadPoolExecutor(a.jobs) as pool:
        for r in pool.map(lambda j: run(a, j[0], j[2], j[3], j[1]), jobs):
            before = old.get((r["problem"], r["strategy"], r["order"]))
            if before:
                r["drift"] = {k: [before.get(k), r[k]] for k in ("status", "final") if before.get(k, r[k]) != r[k]}
            log.write(json.dumps(r) + "\n")
            log.flush()
            rows.append(r)
            print(r["problem"], r["strategy"], r["order"], r["status"], r["final"], r["seconds"], r.get("drift", ""), flush=True)
    sys.exit(0 if all(r["status"] for r in rows) else 1)


if __name__ == "__main__":
    main()
