"""Ask several solvers for models with exactly n elements and store what they answer.

    python3 search.py OUT --lean COMMAND... [--] with the options below

Each task PROBLEM:N gets a directory with the numbered clauses (printed by the Lean encoder), the
inputs given to each solver and the raw answers. Nothing is judged here; `replay.py` checks the
answers without running a solver. Every attempt is recorded, including timeouts and errors.
"""
import argparse
import hashlib
import json
from pathlib import Path
import shlex
import subprocess
import time
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import exact

HERE = Path(__file__).resolve().parent


def run(cmd, seconds, cwd=None):
    start = time.monotonic()
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=seconds, cwd=cwd)
        code, out, err = p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        code, out, err = "timeout", "", ""
    return code, out, err, round(time.monotonic() - start, 2)


def cell(atom):
    """`m(0,1)=2` as (cell m (0 1) 2), `q(0,1)` as (holds q (0 1))."""
    head, _, value = atom.partition("=")
    f, args = head[:-1].split("(")
    args = " ".join(args.split(",")) if args else ""
    return f"(cell {f} ({args}) {value})" if value else f"(holds {f} ({args}))"


def sat_text(clauses, table):
    def side(c, sign):
        return "(" + " ".join(cell(table[abs(l)]) for l in c if (l > 0) == sign) + ")"
    return ("!(import! &self sat)\n!(sat:solve (\n"
            + "\n".join(f"(clause {side(c, True)} {side(c, False)})" for c in clauses) + "))\n")


def asp_text(clauses, table):
    def side(c, sign):
        return "(" + " ".join(cell(table[abs(l)]) for l in c if (l > 0) == sign) + ")"
    lines = [f"(choice {cell(table[i])} () ())" for i in sorted(table)]
    lines += [f"(constraint {side(c, False)} {side(c, True)})" for c in clauses]
    return "!(import! &self asp)\n!(asp:solve (\n" + "\n".join(lines) + "))\n"


def clingo_text(clauses, table):
    lines = [f"{{x({i})}}." for i in sorted(table)]
    lines += [":- " + ", ".join(f"not x({l})" if l > 0 else f"x({-l})" for l in c) + "." for c in clauses]
    return "\n".join(lines) + "\n"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("out", type=Path)
    ap.add_argument("tasks", nargs="+", help="PROBLEM:N")
    ap.add_argument("--encoder", required=True, help="command that runs FiniteModels.lean")
    ap.add_argument("--encoder-dir", required=True)
    for s in ("minisat", "cadical", "clingo", "cetta"):
        ap.add_argument("--" + s)
    ap.add_argument("--seconds", type=float, default=60)
    a = ap.parse_args()
    a.out.mkdir(parents=True, exist_ok=True)
    log = a.out / "attempts.ndjson"
    for task in a.tasks:
        name, _, n = task.partition(":")
        problem, n = HERE / "problems" / name, int(n)
        d = a.out / f"{problem.name}-{n}"
        d.mkdir(exist_ok=True)
        cnf = d / "clauses.cnf"

        def note(service, code, wall, **more):
            files = {f.name: hashlib.sha256(f.read_bytes()).hexdigest() for f in sorted(d.iterdir())
                     if f.name.startswith(service)}
            rec = {"problem": problem.name, "n": n, "service": service, "exit": code, "seconds": wall,
                   "files": files, **more}
            with log.open("a") as g:
                g.write(json.dumps(rec) + "\n")
            print(f"{problem.name} n={n} {service}: exit {code}, {wall} s", flush=True)

        code, out, err, wall = run([*shlex.split(a.encoder), "cnf", str(problem), str(n), str(cnf.resolve())],
                                   10 * a.seconds, a.encoder_dir)
        note("clauses", code, wall, said=out.strip(), error=err.strip()[-300:])
        if code != 0:
            continue
        clauses, _, table = exact.read_dimacs(cnf.read_text(), Path(f"{cnf}.map").read_text())
        if a.minisat:
            code, out, err, wall = run([a.minisat, "-verb=0", str(cnf), str(d / "minisat.model")], a.seconds)
            (d / "minisat.txt").write_text(out)
            note("minisat", code, wall)
        if a.cadical:
            code, out, err, wall = run([a.cadical, "-q", "--lrat", "--no-binary", str(cnf), str(d / "cadical.lrat")],
                                       a.seconds)
            (d / "cadical.txt").write_text(out)
            if code != 20:
                (d / "cadical.lrat").unlink(missing_ok=True)
            note("cadical", code, wall)
        if a.clingo:
            (d / "clingo.lp").write_text(clingo_text(clauses, table))
            code, out, err, wall = run([a.clingo, "1", "--outf=2", "clingo.lp"], a.seconds, d)
            (d / "clingo.txt").write_text(out)
            note("clingo", code, wall)
        if a.cetta:
            for service, text in (("cetta-sat", sat_text), ("cetta-asp", asp_text)):
                (d / f"{service}.metta").write_text(text(clauses, table))
                code, out, err, wall = run([a.cetta, f"{service}.metta"], a.seconds, d)
                (d / f"{service}.txt").write_text(out)
                note(service, code, wall, error=err.strip()[-300:])


if __name__ == "__main__":
    main()
