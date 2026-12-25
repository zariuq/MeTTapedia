"""Run provers on the clocked problems as clauses and as unit equations, and record every attempt.

  python3 -I -B run.py OUT.ndjson --vampire V [--eprover E] [--problems DIR] [--seconds N] [--memory-mb M]

DIR has the problems that ../clocked_machine/run_family.py prints. Every line of the output gives the problem, the form, the configuration, the exact flags, the SZS
status, the termination reason and the wall time.
"""
import argparse
import collections
import json
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "finite_search")]
from encode import text, unit_equations  # noqa: E402
from exact import read_problem  # noqa: E402

OFF = ["-av", "off", "-updr", "off", "-fde", "none", "-bce", "off"]


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("out", type=Path)
    ap.add_argument("--vampire", required=True)
    ap.add_argument("--eprover")
    ap.add_argument("--problems", type=Path, default=HERE.parent / "clocked_machine" / "out" / "family" / "problems")
    ap.add_argument("--seconds", type=int, default=5)
    ap.add_argument("--memory-mb", type=int, default=3000)
    a = ap.parse_args()
    V = [shutil.which(a.vampire) or a.vampire, "--mode", "vampire", "-t", str(a.seconds), "-m", str(a.memory_mb)]
    confs = {"vampire, default": V,
             "vampire, lpo": [*V, "-to", "lpo", "-sp", "frequency", "-s", "11", *OFF],
             "vampire, kbo": [*V, "-to", "kbo", "-s", "11", *OFF]}
    if a.eprover:
        E = [shutil.which(a.eprover) or a.eprover, "--tptp3-format", "-s", f"--cpu-limit={a.seconds}", f"--memory-limit={a.memory_mb}"]
        confs |= {"E, auto": [*E, "--auto"], "E, lpo": [*E, "-tLPO4"], "E, kbo": [*E, "-tKBO6"]}
    done = collections.Counter()
    with tempfile.TemporaryDirectory() as tmp, open(a.out, "w") as f:
        for path in sorted(p for p in a.problems.glob("*.p") if p.stem.split("-")[0] in ("machine", "compare", "parity")):
            clauses = read_problem(path)
            forms = {"clauses": path.read_text(), "equations": text(unit_equations(clauses)),
                     "equations, own functions": text(unit_equations(clauses, True))}
            for form, src in forms.items():
                problem = Path(tmp) / "problem.p"
                problem.write_text(src)
                for conf, cmd in confs.items():
                    t = time.monotonic()
                    try:
                        p = subprocess.run([*cmd, str(problem)], capture_output=True, text=True, timeout=a.seconds + 30)
                        out, code = p.stdout + p.stderr, p.returncode
                    except subprocess.TimeoutExpired:
                        out, code = "", "stopped from outside"
                    szs = re.search(r"SZS status (\w+)", out)
                    why = re.search(r"Termination reason: (.*)", out)
                    rec = {"problem": path.stem, "form": form, "configuration": conf, "flags": cmd[1:],
                           "status": szs and szs[1], "reason": why and why[1].strip(), "exit": code,
                           "wall": round(time.monotonic() - t, 3)}
                    f.write(json.dumps(rec) + "\n")
                    f.flush()
                    if rec["status"] in ("Satisfiable", "CounterSatisfiable"):
                        done[path.stem.split("-")[0], form, conf] += 1
                    elif rec["status"] in ("Unsatisfiable", "Theorem"):
                        raise SystemExit(f"{path.stem}, {form}, {conf}: {rec['status']}, but a model exists")
    print(f"finished within {a.seconds} s, of 8 problems per system")
    for form in ("clauses", "equations", "equations, own functions"):
        for conf in confs:
            print(f"  {form:25s} {conf:17s}", "  ".join(f"{s} {done[s, form, conf]}" for s in ("machine", "compare", "parity")))


if __name__ == "__main__":
    main()
