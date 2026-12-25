"""Altered answers for the clauses with atoms for values must be refused, each for the stated reason.

    python3 -I -B test_values.py --lean-root DIR

The answers in `out/values`, made by `../../make_runs.py`, are copied to a temporary directory, altered there and
judged by `values.py`.
A wrong cell is chosen so that the evaluation in `exact.py` finds a false instance, and Lean must refuse it too.
"""
import argparse
import re
import shutil
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import exact
import values
from exact import Refused

ANSWERS = HERE / "out" / "values"
checks = wrong = 0


def expect(name, judge, task, reason):
    global checks, wrong
    checks += 1
    try:
        got = judge(task)
        ok, said = False, got
    except Refused as e:
        ok, said = reason in str(e), str(e)
    wrong += not ok
    print(f"{'ok   ' if ok else 'WRONG'} {name}: {said}")


def show(e):
    """Print an expression read by `exact.read_expr`."""
    return "(" + " ".join(show(x) for x in e) + ")" if type(e) is tuple else str(e)


def wrong_cell(task):
    """The stored model of a task with one cell moved to another value, such that some instance is false."""
    text = (task.dir / "cadical.txt").read_text()
    true = {int(w) for l in text.splitlines() if l.startswith("v ") for w in l.split()[1:] if int(w) > 0}
    names = {i: s for i, s in task.names.items() if not s.startswith("x")}
    by_name = {exact.show(a): a for a in exact.atoms(task.problem_clauses, int(task.n))}
    number = {s: i for i, s in names.items()}
    for i in sorted(true & set(names)):
        m = re.fullmatch(r"(.*)=(\d+)", names[i])
        if not m:
            continue
        for v in range(int(task.n)):
            other = number.get(f"{m[1]}={v}")
            if other is None or other == i:
                continue
            moved = (true - {i}) | {other}
            tables = exact.tables_of(task.problem_clauses, int(task.n), {by_name[names[j]] for j in moved if j in names})
            if exact.failures(task.problem_clauses, int(task.n), tables)[1]:
                return moved, names[i], f"{m[1]}={v}"
    raise SystemExit("test is out of date: no cell change breaks the stored model")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lean-root", type=Path, required=True)
    a = ap.parse_args()
    if not ANSWERS.is_dir():
        sys.exit(f"no answers in {ANSWERS}; ../../make_runs.py asks the solvers")
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        shutil.copytree(ANSWERS, out, dirs_exist_ok=True)
        args = argparse.Namespace(out=out, lean_root=a.lean_root)

        def task(spec):
            """A fresh copy of the stored answers of one task."""
            t = values.Task(args, spec)
            shutil.rmtree(t.dir)
            shutil.copytree(ANSWERS / t.dir.name, t.dir)
            t.encode()
            t.problem_clauses = exact.read_problem(t.problem)
            return t

        t = task("clock-two-points.p:2")
        moved, old, new = wrong_cell(t)
        (t.dir / "cadical.txt").write_text("s SATISFIABLE\nv " + " ".join(map(str, sorted(moved))) + " 0\n")
        expect(f"the clock model with {old} moved to {new}", values.Task.cadical, t, "the model is refused")

        t = task("../clocked_machine/universal.p:2")
        proof = t.dir / "cadical.lrat"
        lines = proof.read_text().splitlines()
        empty = [k for k, l in enumerate(lines) if l.split()[1:2] == ["0"]]
        if len(empty) != 1:
            raise SystemExit("test is out of date: the proof does not end with one empty clause")
        proof.write_text("\n".join(lines[:empty[0]] + lines[empty[0] + 1:]) + "\n")
        expect("the exclusion without its empty clause", values.Task.cadical, t, "the proof is refused")

        t = task("../clocked_machine/universal.p:2")
        f = t.dir / "cetta-sat.metta"
        f.write_text(f.read_text().replace("(clause ", "(clause () ())\n(clause ", 1))
        expect("an answer of sat:solve for other clauses", values.Task.cetta_sat, t, "cetta-sat: other input")

        t = task("../clocked_machine/universal.p:2")
        f = t.dir / "cetta-sat.txt"
        head, cert = f.read_text().strip().splitlines()
        kind, steps = exact.read_expr(cert)
        if kind != "unsat" or steps[0] != "certificate" or len(steps) < 3:
            raise SystemExit("test is out of date: no certificate of sat:solve")
        f.write_text(head + "\n" + show(("unsat", steps[:-1])) + "\n")
        expect("a certificate of sat:solve without its last step", values.Task.cetta_sat, t,
               "the proof does not end with the empty clause")
    print(f"{checks} checks, {wrong} wrong")
    sys.exit(1 if wrong else 0)


if __name__ == "__main__":
    main()
