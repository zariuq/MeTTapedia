"""Check the recorded runs and the witnesses for recognizing computable models, without a prover.

    python3 -O -I replay_all.py --lean-root LEAN [--fixture GATE.json] [--with-mutations]
    python3 -O -I replay_all.py --python-only

1. The gate in `../clocked-gate-v1.json` is run from its description and compared with the expected answers.
2. Lean writes the partition witnesses; `check_positive_cert.py` reads them independently and must refuse
   nine altered ones.
3. The seven recorded runs in `runs/` pass the verified checks of `GateProblems.lean`, and `GateRuns.lean`,
   which reads them inside the kernel, is compiled again with standard axioms only.
4. If `out/` has the runs of `discover_vampire.py` on all 16 systems, the log is compared with the raw
   outputs, and all finished runs pass the same checks.

With --python-only the parts that need Lean are left out; witnesses are then taken from `out/`.
"""
import argparse
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
RECORDED = ["gatev1-open", "gatev1-blocked", "gatev1-cycling", "flip-hard", "flip-easy", "mod-3", "fenced-zero"]
PROFILES = ("fixed", "fixed-trace", "default", "kbo", "fmb")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CLI = ["lake", "env", "lean", "--run", "Mettapedia/Tools/Formats/SaturatedModels/Recognition/GateProblems.lean"]
GATE_RUNS = "Mettapedia/Validation/SaturatedModels/Recognition/GateRuns.lean"


def step(label, cmd, cwd):
    p = subprocess.run([str(c) for c in cmd], cwd=cwd, capture_output=True, text=True)
    if p.returncode:
        raise SystemExit(f"FAIL {label} (exit {p.returncode}):\n{p.stdout}\n{p.stderr}")
    print(f"ok   {label}: {(p.stdout.strip().splitlines() or [''])[-1][:160]}", flush=True)
    return p.stdout + p.stderr


def check_grid(runs):
    """The log of `discover_vampire.py` against the raw outputs: 16 systems, 5 profiles, none missing."""
    def rows(name):
        return [json.loads(l) for l in (runs / name).read_text().splitlines() if l.strip()]
    sizes = {}
    for l in (runs / "syntactic_stats.tsv").read_text().splitlines()[1:]:
        if not l.startswith("flip_profiles_equal="):
            name, _, _, inputs, final, *_ = l.split("\t")
            sizes[name + "-111"] = int(inputs), int(final)
    attempts = {(r["problem"], r["conf"]): r for r in rows("attempts.ndjson")}
    if len(sizes) != 16 or set(attempts) != {(n, c) for n in sizes for c in PROFILES}:
        raise SystemExit("FAIL the log does not have exactly 16 systems with 5 profiles")
    for (n, c), r in attempts.items():
        raw = (runs / "raw" / f"{n}.{c}.txt").read_text()
        said = re.findall(r"^% SZS status (\w+) for (\S+)", raw, re.M), re.findall(r"^% Termination reason: (.+)$", raw, re.M)
        if said != ([(r["status"], n)] if r["status"] else [], [r["reason"]]) or \
                len(re.findall(r"^cnf\(", raw, re.M)) != r["cnf_clauses"]:
            raise SystemExit(f"FAIL the raw output of {n}, {c} is not what the log says")
        if c == "fixed":
            given = (runs / "problems" / f"{n}.p").read_text()
            if (len(re.findall(r"^cnf\(", given, re.M)), r["cnf_clauses"]) != sizes[n] or r["status"] != "Satisfiable":
                raise SystemExit(f"FAIL {n}: other sizes than Lean predicts, or not finished")
    print(f"ok   {len(attempts)} attempts: log and raw outputs agree; "
          + ", ".join(f"{c} {sum(r['status'] == 'Satisfiable' for (_, k), r in attempts.items() if k == c)}" for c in PROFILES)
          + " of 16 finished")
    return [n.removesuffix("-111") for n in sizes]


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--fixture", type=Path, default=HERE.parent / "clocked-gate-v1.json")
    ap.add_argument("--lean-root", type=Path, default=HERE.parents[2] / "lean" / "mettapedia")
    ap.add_argument("--python-only", action="store_true")
    ap.add_argument("--with-mutations", action="store_true", help="also alter the Lean files and the runs; slow")
    a = ap.parse_args()
    lean, fixture, py = a.lean_root.resolve(), a.fixture.resolve(), [sys.executable, "-O", "-I", "-B"]

    step("the gate", [*py, "verify_clocked_gate_v1.py", fixture], HERE)
    with tempfile.TemporaryDirectory() as tmp:
        witnesses = HERE / "out" / "positive_witnesses.json"
        if not a.python_only:
            witnesses = Path(tmp) / "positive_witnesses.json"
            step("witnesses written by Lean", [*CLI, "dump-witnesses", witnesses], lean)
        if witnesses.exists():
            step("witnesses read independently", [*py, "check_positive_cert.py", witnesses, "--mutations"], HERE)
        else:
            print("--   witnesses: skipped, Lean writes them")

    grid = check_grid(HERE / "out") if (HERE / "out" / "attempts.ndjson").exists() else []
    if not grid:
        print("--   runs on all 16 systems: skipped, out/ is empty (../make_runs.py)")
    if not a.python_only:
        step("recorded runs", [*CLI, "check-all", HERE / "runs", "111", *RECORDED], lean)
        if grid:
            step("runs on all systems", [*CLI, "check-all", HERE / "out", "111", *grid], lean)
        with tempfile.TemporaryDirectory() as tmp:  # compiled afresh: the build does not notice a changed text file
            out = step("recorded runs read by the kernel", ["lake", "env", "lean", "-j1", "-M", "8192", "-DwarningAsError=true",
                       "-o", Path(tmp) / "GateRuns.olean", GATE_RUNS], lean)
        used = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out)
        extra = [n for n, x in used if not {y.strip() for y in x.split(",") if y.strip()} <= AXIOMS]
        if not used or extra:
            raise SystemExit(f"FAIL axioms: {extra or 'no report'}")
        print(f"ok   {len(used)} theorems about the recorded runs use standard axioms only")
        if a.with_mutations:
            step("altered copies", [*py, "mutate_recognition.py", "--lean-root", lean], HERE)
    print("all checks passed")


if __name__ == "__main__":
    main()
