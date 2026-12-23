#!/usr/bin/env python3
"""Replay the smallest-model result from the Lean sources.

    replay.py [--largest N] [--jobs J] [--work DIRECTORY]

Builds the theorems and the case program, prints the axioms, evaluates the tables, compares the formulas
with an independent description, and then produces and checks a proof for every case with at most N
vertices (default 16, which is what the theorems need). The solver is the one shipped with Lean.
"""
import argparse
import concurrent.futures
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import time

HERE = pathlib.Path(__file__).resolve().parent
PROJECT = HERE.parents[2] / "lean" / "mettapedia"
CASES = "Mettapedia.Logic.SaturatedModels.AsymmetricImages.Law1486Cases"
PROGRAM = "Mettapedia.Validation.SaturatedModels.Law1486Cases"
MINIMUM = "Mettapedia/Logic/SaturatedModels/AsymmetricImages/Law1486Minimum.lean"
THEOREMS = {"table18_law", "minimum1486", "minimum2126", "minimum_of_proofs"}
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def call(*args, **kw):
    r = subprocess.run([str(a) for a in args], cwd=PROJECT, capture_output=True, text=True, **kw)
    if r.returncode:
        sys.exit(f"FAILED: {' '.join(map(str, args))}\n{r.stdout[-3000:]}{r.stderr[-3000:]}")
    return r.stdout


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--largest", type=int, default=16)
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--work", type=pathlib.Path)
    a = ap.parse_args()
    work = a.work or pathlib.Path(tempfile.mkdtemp(prefix="law1486-"))
    work.mkdir(parents=True, exist_ok=True)
    print("tables", flush=True)
    print(call(sys.executable, "-I", HERE / "check_tables.py"), end="")
    print("theorems", flush=True)
    call("lake", "build", PROGRAM, "Mettapedia.Logic.SaturatedModels.AsymmetricImages.Law1486Sizes")
    out = call("lake", "env", "lean", "-DwarningAsError=true", MINIMUM)
    found = re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]", out)
    if {n.split(".")[-1] for n, _ in found} != THEOREMS or any(not set(x.replace("\n", " ").replace(" ", "").split(",")) <= STANDARD for _, x in found):
        sys.exit("FAILED: axioms\n" + out)
    for name, axioms in found:
        print("  ", name.split(".")[-1], "uses", " ".join(axioms.split()))
    ir = PROJECT / ".lake/build/ir"
    program = work / "law1486"
    call("lake", "env", "leanc", "-O3", "-DNDEBUG", "-o", program,
         *[ir / (m.replace(".", "/") + ".c") for m in (CASES, PROGRAM)])
    solver = pathlib.Path(call("lake", "env", "printenv", "LEAN_SYSROOT").strip()) / "bin/cadical"
    print("solver", solver.name, call(solver, "--version").strip(), flush=True)
    print("formulas and refusals", flush=True)
    r = subprocess.run([sys.executable, "-I", HERE / "check_cases.py", program, solver, work], text=True)
    if r.returncode:
        sys.exit("FAILED: check_cases.py")
    print("cases", flush=True)
    jobs = [("cover", n) for n in range(a.largest, 1, -1)] + [("plain", n) for n in range(min(a.largest, 10), 1, -1)]

    def one(job):
        t = time.time()
        r = subprocess.run([program, "all", job[0], str(job[1]), solver, work], capture_output=True, text=True)
        (work / f"{job[0]}-{job[1]}.txt").write_text(r.stdout + r.stderr)
        return job, r.returncode, r.stdout.splitlines()[-1] if r.stdout else r.stderr, round(time.time() - t, 1)

    bad = 0
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
        for job, code, line, secs in pool.map(one, jobs):
            print("  ", line, f"({secs} s)", flush=True)
            bad += code != 0
    if bad:
        sys.exit("FAILED: some case was not accepted")
    if a.largest < 16:
        print(f"checked up to {a.largest} vertices only; the theorems need all cases up to 16")
    else:
        print("all cases needed by the theorems are accepted: least sizes 18 (ten equations) and 11 (68 equations)")
    if not a.work:
        shutil.rmtree(work)


if __name__ == "__main__":
    main()
