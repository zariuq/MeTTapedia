"""Check stored answers without running a solver.

    python3 replay.py RUNS [--encoder COMMAND --encoder-dir DIR]

For each task the numbered clauses are compared with an independent encoding of the problem. A model
is turned into tables and evaluated in every clause of the problem. A refutation is accepted only with
a proof, checked against the clauses that this script numbers itself. Outcomes:

    model       tables of size n, checked by evaluation
    excluded    no model of size n, proof checked
    no proof    the solver said so, nothing to check
    unanswered  timeout or no answer

With --encoder, LRAT proofs are also checked by the Lean program, against its own encoding.
"""
import argparse
import json
from pathlib import Path
import re
import shlex
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import exact
from exact import Refused, need
from search import asp_text, clingo_text, sat_text

HERE = Path(__file__).resolve().parent


def uncell(e):
    """(cell m (0 1) 2) -> ("m", (0, 1), 2)"""
    need(type(e) is tuple and e and e[0] in ("cell", "holds"), "answer: unknown atom")
    need(len(e) == (4 if e[0] == "cell" else 3) and type(e[2]) is tuple, "answer: malformed atom")
    return (str(e[1]), e[2]) + ((e[3],) if e[0] == "cell" else ())


class Task:
    def __init__(self, d, problem=None):
        self.dir = d
        m = re.fullmatch(r"(.+)-(\d+)", d.name)
        need(m, f"{d.name}: not a task directory")
        self.n = int(m[2])
        self.path = problem or HERE / "problems" / m[1]
        self.problem = exact.read_problem(self.path)
        self.clauses, table = exact.same_problem(
            self.problem, self.n, (d / "clauses.cnf").read_text(), (d / "clauses.cnf.map").read_text())
        by_name = {exact.show(a): a for a in exact.atoms(self.problem, self.n)}
        self.table = {i: by_name[s] for i, s in table.items()}
        self.names = table

    def model(self, true):
        tables = exact.tables_of(self.problem, self.n, true)
        count, bad = exact.failures(self.problem, self.n, tables)
        need(not bad, f"the tables fail {len(bad)} of {count} instances")
        for c in self.clauses:
            need(any((self.table[abs(l)] in true) == (l > 0) for l in c), "a numbered clause is false")
        self.tables = tables
        return "model"

    def from_literals(self, words):
        lits = [int(w) for w in words]
        need(lits and lits[-1] == 0 and {abs(l) for l in lits[:-1]} == set(self.table)
             and len(lits) == len(self.table) + 1, "answer: not a complete assignment")
        return self.model({self.table[l] for l in lits[:-1] if l > 0})

    def minisat(self):
        f = self.dir / "minisat.model"
        words = f.read_text().split() if f.exists() else []
        if not words or words[0] not in ("SAT", "UNSAT"):
            return "unanswered"
        return "no proof" if words[0] == "UNSAT" else self.from_literals(words[1:])

    def cadical(self):
        text = (self.dir / "cadical.txt").read_text()
        if "s UNSATISFIABLE" in text:
            exact.check_steps(self.clauses, exact.read_lrat((self.dir / "cadical.lrat").read_text()))
            return "excluded"
        if "s SATISFIABLE" in text:
            return self.from_literals([w for l in text.splitlines() if l.startswith("v ") for w in l.split()[1:]])
        return "unanswered"

    def clingo(self):
        need((self.dir / "clingo.lp").read_text() == clingo_text(self.clauses, self.names), "clingo: other input")
        text = (self.dir / "clingo.txt").read_text()
        if not text.strip():
            return "unanswered"
        j = json.loads(text)
        if j["Result"] == "UNSATISFIABLE":
            return "no proof"
        if j["Result"] != "SATISFIABLE":
            return "unanswered"
        true = {self.table[int(re.fullmatch(r"x\((\d+)\)", v)[1])] for v in j["Call"][-1]["Witnesses"][-1]["Value"]}
        return self.stable(true)

    def statements(self):
        lits = [[(self.table[abs(l)], l > 0) for l in c] for c in self.clauses]
        return exact.program([self.table[i] for i in sorted(self.table)], lits)

    def stable(self, true):
        need(exact.stable_answer(self.statements(), true), "not a stable model")
        return self.model(true)

    def answer(self, service, text):
        need((self.dir / f"{service}.metta").read_text() == text(self.clauses, self.names), f"{service}: other input")
        lines = (self.dir / f"{service}.txt").read_text().strip().splitlines()
        if len(lines) < 2:
            return None
        need(lines[0] == "true" and len(lines) == 2, f"{service}: unexpected output")
        e = exact.read_expr(lines[1])
        need(type(e) is tuple and len(e) == 2 and e[0] in ("model", "unsat"), f"{service}: neither model nor refutation")
        return e

    def cetta_sat(self):
        e = self.answer("cetta-sat", sat_text)
        if e is None:
            return "unanswered"
        if e[0] == "model":
            return self.model({uncell(x) for x in e[1]})
        order = list(dict.fromkeys(abs(l) for c in self.clauses for l in [x for x in c if x > 0] + [x for x in c if x < 0]))
        num = {v: i for i, v in enumerate(order, 1)}
        inputs = [[num[abs(l)] * (1 if l > 0 else -1) for l in c] for c in self.clauses]
        exact.check_steps(inputs, exact.metta_steps(e[1]))
        return "excluded"

    def cetta_asp(self):
        e = self.answer("cetta-asp", asp_text)
        if e is None:
            return "unanswered"
        if e[0] == "model":
            return self.stable({uncell(x) for x in e[1]})
        exact.Completion(exact.normal_rules(self.statements())).check(exact.metta_steps(e[1]))
        return "excluded"


SERVICES = {"minisat": Task.minisat, "cadical": Task.cadical, "clingo": Task.clingo,
            "cetta-sat": Task.cetta_sat, "cetta-asp": Task.cetta_asp}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("runs", type=Path)
    ap.add_argument("--encoder")
    ap.add_argument("--encoder-dir")
    a = ap.parse_args()
    failed, results = 0, []
    order = lambda d: (d.name.rsplit("-", 1)[0], int(d.name.rsplit("-", 1)[1]))
    for d in sorted((d for d in a.runs.iterdir() if d.is_dir()), key=order):
        row = {}
        if not (d / "clauses.cnf").exists():
            results.append({"task": d.name, "clauses": "not written"})
            print(f"{d.name:32}clauses: not written, so nothing is claimed", flush=True)
            continue
        try:
            t = Task(d)
            for name, check in SERVICES.items():
                if (d / f"{name}.txt").exists():
                    try:
                        row[name] = check(t)
                    except (Refused, ValueError, KeyError, OSError) as e:
                        row[name] = f"REFUSED: {e}"
            if a.encoder and row.get("cadical") == "excluded":
                p = subprocess.run([*shlex.split(a.encoder), "lrat", str(t.path), str(t.n), str((d / "cadical.lrat").resolve())],
                                   capture_output=True, text=True, cwd=a.encoder_dir)
                ok = p.returncode == 0 and f"no model of size {t.n}: checked" in p.stdout
                row["lean"] = "excluded" if ok else f"REFUSED: {(p.stdout + p.stderr).strip()[-200:]}"
        except (Refused, OSError) as e:
            row["clauses"] = f"REFUSED: {e}"
        if not set(row) & (set(SERVICES) | {"clauses"}):
            row["answers"] = "REFUSED: none recorded"
        said = {v for v in row.values() if v in ("model", "excluded")}
        if len(said) == 2:
            row["agreement"] = "REFUSED: a model and an exclusion for the same size"
        elif "model" in said and "no proof" in row.values():
            row["agreement"] = "REFUSED: a solver denied a model that exists"
        failed += any(v.startswith("REFUSED") for v in row.values())
        results.append({"task": d.name, **row})
        print(f"{d.name:32}" + "  ".join(f"{k}: {v}" for k, v in row.items()), flush=True)
    (a.runs / "replay.json").write_text(json.dumps(results, indent=1) + "\n")
    print(f"{len(results)} tasks, {failed} with a refusal")
    sys.exit(1 if failed or not results else 0)


if __name__ == "__main__":
    main()
