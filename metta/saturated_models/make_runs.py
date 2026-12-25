"""Ask the provers and solvers for everything that the checks in these folders read.

    python3 make_runs.py --vampire V --eprover E --cadical C --clingo G --minisat M --cetta T
                         [--cetta-source DIR] [--tptp DIR] [--lean-root LEAN] [--seconds N] [--only PART ...]

Nothing that a program writes is kept in the repository, except the few recorded runs that Lean theorems are
about. This script writes the rest into folders `out/`, which git ignores. Lean prints the problems and the
numbered clauses. A part is left out if one of its programs is not given, or if its result is already there;
delete it to make it again. CaDiCaL comes with Lean (`$(lean --print-prefix)/bin/cadical`).
"""
import argparse
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
RS = "recognizable_saturation"
SEARCH = ["aliases.p:2", "both-signs.p:2", "exchange-bac.p:2", "exchange-bac.p:3", "exchange-bc.p:2", "squares.json:2",
          "squares.json:4"]
VALUES = SEARCH + ["../clocked_machine/universal.p:2", "../clocked_machine/nodist.p:2", "clock-two-points.p:2"]


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    programs = ("vampire", "eprover", "cadical", "clingo", "minisat", "cetta")
    for p in programs:
        ap.add_argument(f"--{p}", type=Path)
    ap.add_argument("--cetta-source", type=Path, help="the checkout that the binary was built from, for its examples/atp")
    ap.add_argument("--tptp", type=Path, help="TPTP 9.2.1, for the surveys; they take an hour or more")
    ap.add_argument("--lean-root", type=Path, default=HERE.parents[1] / "lean" / "mettapedia")
    ap.add_argument("--seconds", type=int, default=5, help="limit for one run of Vampire or E")
    ap.add_argument("--only", nargs="+", metavar="PART", help="names of parts as printed")
    a = ap.parse_args()
    for p in (*programs, "cetta_source", "tptp", "lean_root"):
        if getattr(a, p):
            setattr(a, p, getattr(a, p).resolve())
    s, lean = str(a.seconds), a.lean_root
    tools = "Mettapedia/Tools/Formats/SaturatedModels"
    clocked = ["env", "-C", lean, "lake", "env", "lean", "--run", f"{tools}/ClockedProblems.lean"]
    give = lambda *names: [x for n in names if getattr(a, n) for x in (f"--{n.replace('_', '-')}", getattr(a, n))]
    parts = [  # folder, result, programs it cannot do without, command
        (f"{RS}/finite_search", "out/search", ["cadical", "clingo", "minisat", "cetta"],
         ["search.py", "out/search", *SEARCH, "--encoder", f"lake env lean --run {tools}/FiniteModels.lean", "--encoder-dir",
          lean, *give("cadical", "clingo", "minisat", "cetta")]),
        (f"{RS}/finite_search", "out/values", ["cadical", "cetta"],
         ["values.py", "out/values", *VALUES, "--lean-root", lean, *give("cadical", "cetta")]),
        (f"{RS}/clocked_machine", "out/family", ["vampire"],
         ["run_family.py", "out/family", *give("vampire", "eprover"), "--seconds", s, "--checker", *clocked]),
        (f"{RS}/clocked_machine", "out/restarts", ["vampire"],
         ["run_restarts.py", "out/restarts", *give("vampire"), "--seconds", s, "--checker", *clocked]),
        (f"{RS}/clocked_machine", "out/clocks", ["vampire"], ["run_clocks.py", "out/clocks", *give("vampire"), "--seconds", s]),
        (f"{RS}/unit_equations", "out/attempts.ndjson", ["vampire"],
         ["run.py", "out/attempts.ndjson", *give("vampire", "eprover"), "--seconds", s]),
        (f"{RS}/mixed", "out/evidence.json", ["cetta", "cetta_source"], ["produce.py", *give("cetta", "cetta_source")]),
        ("recognition", "out", ["vampire"], ["discover_vampire.py", *give("vampire"), "--lean-root", lean, "--seconds", s]),
        (f"{RS}/horn_survey", "out/results.ndjson", ["vampire", "tptp"],
         ["survey.py", "out/results.ndjson", *give("vampire", "tptp")]),
        (f"{RS}/horn_survey", "out/upwards.ndjson", ["vampire", "tptp"],
         ["bottom_up.py", "out/results.ndjson", "out/upwards.ndjson", *give("vampire", "tptp")]),
        (f"{RS}/horn_survey", "out/negative.ndjson", ["eprover", "tptp"],
         ["negative_selection.py", "out/negative.ndjson", *give("eprover", "tptp"), "--jobs", "4", "--memory", "2048"])]
    failed = []
    for folder, result, needs, cmd in parts:
        name, missing = f"{folder}/{result}", [n for n in needs if not getattr(a, n)]
        if a.only and name not in a.only:
            continue
        if missing or (HERE / name).exists():
            print(f"--   {name}: " + (f"needs --{', --'.join(m.replace('_', '-') for m in missing)}" if missing else "already there"))
            continue
        (HERE / name).parent.mkdir(parents=True, exist_ok=True)
        t = time.monotonic()
        p = subprocess.run([sys.executable, "-B", *map(str, cmd)], cwd=HERE / folder, capture_output=True, text=True)
        said = (p.stdout.strip().splitlines() or p.stderr.strip().splitlines() or [""])[-1]
        print(f"{'ok  ' if not p.returncode else 'FAIL'} {name} ({time.monotonic() - t:.0f} s): {said[:150]}", flush=True)
        if p.returncode:
            failed.append(name)
            print(p.stderr[-1500:])
    sys.exit(f"failed: {', '.join(failed)}" if failed else 0)


if __name__ == "__main__":
    main()
