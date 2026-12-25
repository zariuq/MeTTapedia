"""Models with exactly n elements, with atoms for values: write the clauses, ask solvers, check the answers.

    python3 -I -B values.py OUT PROBLEM:N ... --lean-root DIR [--cadical PATH] [--cetta PATH] [--seconds S]
                            [--expect TASK=VERDICT ...]

For each task the Lean tool writes `encodeV` (`FiniteValues.lean`) as numbered clauses. CaDiCaL answers with a
model or an LRAT proof; `sat:solve` and `asp:solve` of CeTTa get the same clauses and answer with a model or a
certificate. Every answer is checked, none is trusted:

    model       decoded into tables, and every clause of the problem evaluated in them by Lean (`model`, the
                hypotheses of `satisfies_of_checkTables`)
    excluded    an LRAT proof checked by Lean against the clauses and their numbering (`lratv`, the hypotheses
                of `no_model_of_lratV`), or a certificate of `sat:solve` / `asp:solve` checked by `exact.py`
    unanswered  a timeout or no answer

Without --cadical and --cetta, the answers that are already in OUT are judged again. PROBLEM is a path, or a
name in `problems/`. With --expect, each listed task must end with that verdict for every service that answered.
"""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import exact
from exact import need, Refused
from search import asp_text, sat_text

HERE = Path(__file__).resolve().parent
TOOL = "Mettapedia/Tools/Formats/SaturatedModels/FiniteModels.lean"


def run(cmd, cwd, seconds=None):
    start = time.monotonic()
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, cwd=cwd, timeout=seconds)
        return p.returncode, p.stdout, p.stderr, round(time.monotonic() - start, 2)
    except subprocess.TimeoutExpired:
        return "timeout", "", "", round(time.monotonic() - start, 2)


class Task:
    def __init__(self, a, task):
        name, _, n = task.rpartition(":")
        self.a, self.n = a, n
        self.problem = Path(name) if Path(name).exists() else HERE / "problems" / name
        self.name = f"{self.problem.name}:{n}"
        self.dir = a.out / f"{self.problem.name}-{n}"
        self.dir.mkdir(parents=True, exist_ok=True)
        self.cnf = (self.dir / "values.cnf").resolve()

    def lean(self, *args):
        return run(["lake", "env", "lean", "--run", TOOL, *args], self.a.lean_root.resolve())

    def encode(self):
        code, out, err, wall = self.lean("cnfv", str(self.problem.resolve()), self.n, str(self.cnf))
        need(code == 0, f"encoder: exit {code}: {err.strip()[-300:]}")
        self.clauses, _, names = exact.read_dimacs(self.cnf.read_text(), Path(f"{self.cnf}.map").read_text())
        # cells and relations keep their names; the other atoms become nullary relations x1, x2, ...
        self.names = {i: (f"x{i}()" if s.startswith(("val[", "lit[")) else s) for i, s in names.items()}
        self.number = {s: i for i, s in self.names.items()}
        return out.strip(), wall

    def check_model(self, true_numbers, service):
        f = self.dir / f"{service}.solution"
        f.write_text(" ".join(map(str, sorted(true_numbers))) + " 0\n")
        code, out, _, _ = self.lean("model", str(self.problem.resolve()), self.n, str(f.resolve()))
        (self.dir / f"{service}.check.txt").write_text(out)
        need(code == 0 and out.rstrip().endswith("checked"), f"{service}: the model is refused")
        return "model"

    def cadical(self):
        text = (self.dir / "cadical.txt").read_text()
        if "s UNSATISFIABLE" in text:
            code, out, _, _ = self.lean("lratv", str(self.problem.resolve()), self.n,
                                        str((self.dir / "cadical.lrat").resolve()))
            (self.dir / "cadical.check.txt").write_text(out)
            need(code == 0 and out.rstrip().endswith("checked"), "cadical: the proof is refused")
            return "excluded"
        if "s SATISFIABLE" in text:
            words = [int(w) for l in text.splitlines() if l.startswith("v ") for w in l.split()[1:]]
            return self.check_model({w for w in words if w > 0}, "cadical")
        return "unanswered"

    def answer(self, service, text):
        need((self.dir / f"{service}.metta").read_text() == text(self.clauses, self.names), f"{service}: other input")
        lines = (self.dir / f"{service}.txt").read_text().strip().splitlines()
        if len(lines) < 2:
            return None
        need(lines[0] == "true" and len(lines) == 2, f"{service}: unexpected output")
        e = exact.read_expr(lines[1])
        need(type(e) is tuple and len(e) == 2 and e[0] in ("model", "unsat"), f"{service}: neither model nor refutation")
        return e

    def true_numbers(self, atoms):
        out = set()
        for x in atoms:
            need(type(x) is tuple and x and x[0] in ("cell", "holds"), "answer: unknown atom")
            atom = (str(x[1]), x[2]) + ((x[3],) if x[0] == "cell" else ())
            out.add(self.number[exact.show(atom)])
        return out

    def statements(self):
        atom = {i: (s[:-2], ()) if s.startswith("x") and s.endswith("()") and s[1:-2].isdigit() else s
                for i, s in self.names.items()}
        lits = [[(atom[abs(l)], l > 0) for l in c] for c in self.clauses]
        return exact.program([atom[i] for i in sorted(atom)], lits)

    def cetta_sat(self):
        e = self.answer("cetta-sat", sat_text)
        if e is None:
            return "unanswered"
        if e[0] == "model":
            return self.check_model(self.true_numbers(e[1]), "cetta-sat")
        order = list(dict.fromkeys(abs(l) for c in self.clauses for l in [x for x in c if x > 0] + [x for x in c if x < 0]))
        num = {v: i for i, v in enumerate(order, 1)}
        exact.check_steps([[num[abs(l)] * (1 if l > 0 else -1) for l in c] for c in self.clauses],
                          exact.metta_steps(e[1]))
        return "excluded"

    def cetta_asp(self):
        e = self.answer("cetta-asp", asp_text)
        if e is None:
            return "unanswered"
        if e[0] == "model":
            return self.check_model(self.true_numbers(e[1]), "cetta-asp")
        exact.Completion(exact.normal_rules(self.statements())).check(exact.metta_steps(e[1]))
        return "excluded"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("out", type=Path)
    ap.add_argument("tasks", nargs="+", help="PROBLEM:N")
    ap.add_argument("--lean-root", type=Path, required=True)
    ap.add_argument("--cadical")
    ap.add_argument("--cetta")
    ap.add_argument("--seconds", type=float, default=600)
    ap.add_argument("--expect", nargs="*", default=[], help="TASK=model or TASK=excluded")
    a = ap.parse_args()
    a.out.mkdir(parents=True, exist_ok=True)
    expect = dict(x.split("=", 1) for x in a.expect)
    live = bool(a.cadical or a.cetta)
    wrong = 0
    for spec in a.tasks:
        t = Task(a, spec)
        rec = {"task": t.name}
        try:
            rec["clauses"], rec["encode_seconds"] = t.encode()
        except Refused as e:
            rec["verdicts"] = {"encoder": f"REFUSED: {e}"}
            wrong += 1
            print(f"{t.name}: {rec['verdicts']}", flush=True)
            continue
        if a.cadical:
            code, out, _, wall = run([a.cadical, "-q", "--lrat", "--no-binary", str(t.cnf),
                                      str((t.dir / "cadical.lrat").resolve())], t.dir, a.seconds)
            (t.dir / "cadical.txt").write_text(out)
            if code != 20:
                (t.dir / "cadical.lrat").unlink(missing_ok=True)
            rec["cadical_seconds"] = wall
        if a.cetta:
            for service, text in (("cetta-sat", sat_text), ("cetta-asp", asp_text)):
                (t.dir / f"{service}.metta").write_text(text(t.clauses, t.names))
                code, out, _, wall = run([a.cetta, f"{service}.metta"], t.dir, a.seconds)
                (t.dir / f"{service}.txt").write_text(out)
                rec[f"{service}_seconds"] = wall
        verdicts = {}
        for service, judge in (("cadical", Task.cadical), ("cetta-sat", Task.cetta_sat), ("cetta-asp", Task.cetta_asp)):
            if not (t.dir / f"{service}.txt").exists():
                continue
            try:
                verdicts[service] = judge(t)
            except Refused as e:
                verdicts[service] = f"REFUSED: {e}"
        rec["verdicts"] = verdicts
        if t.name in expect:
            rec["expected"] = expect[t.name]
            wrong += any(v not in (expect[t.name], "unanswered") for v in verdicts.values()) or \
                all(v == "unanswered" for v in verdicts.values())
        if live:
            with (a.out / "attempts.ndjson").open("a") as g:
                g.write(json.dumps(rec) + "\n")
        print(f"{t.name}: {rec['clauses']}; " + ", ".join(f"{s} {v}" for s, v in verdicts.items())
              + (f" (expected {rec['expected']})" if "expected" in rec else ""), flush=True)
    print(f"{len(a.tasks)} tasks, {wrong} against the expectation")
    raise SystemExit(1 if wrong else 0)


if __name__ == "__main__":
    main()
