"""Controls for the finite encoding, with live solvers. Every answer is checked with `exact` and `replay`.

    controls.py OUT --cetta CETTA --cadical CADICAL --clingo CLINGO [--seconds S]

  tables    the four-element table is accepted in both encodings; with one entry changed it is refuted
  labels    a normal form for element names may be added only if every model can be renamed into it:
            the guarded form keeps the answer of the plain problem, the unguarded one does not
  clock     the machine without `dist` and `c2` has a two-element model with l != p(l,l); evaluated directly
  counts    the number of answers equals the number of models found by trying all tables
  cycle     clauses written as rules lose a model that the choice encoding keeps
"""
import argparse
import itertools
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import exact
from exact import need
from replay import Task, uncell
from search import asp_text, clingo_text, run, sat_text

HERE = Path(__file__).resolve().parent
M = "m"


def cell(x, y, v):
    return (M, (x, y), v)


def guarded(n):
    """Either every element is a square, or 0 is not a square and 0*0 = 1."""
    return ([[(cell(v, v, 0), False)] + [(cell(w, w, x), True) for w in range(n)] for x in range(1, n) for v in range(n)]
            + [[(cell(w, w, 0), True) for w in range(n)] + [(cell(0, 0, 1), True)]])


def unguarded(n):
    """0 is not a square and 0*0 = 1."""
    return [[(cell(v, v, 0), False)] for v in range(n)] + [[(cell(0, 0, 1), True)]]


class Extended(Task):
    """The encoding of a problem together with extra clauses that are named separately."""

    def __init__(self, d, path, n, extra):
        d.mkdir(parents=True, exist_ok=True)
        self.dir, self.n, self.problem = d, n, exact.read_problem(path)
        atoms = sorted(exact.atoms(self.problem, n), key=repr)
        num = {a: i for i, a in enumerate(atoms, 1)}
        self.table = {i: a for a, i in num.items()}
        self.names = {i: exact.show(a) for a, i in num.items()}
        clauses = sorted(sorted(num[a] * (1 if s else -1) for a, s in c) for c in exact.encode(self.problem, n))
        extra = [[num[a] * (1 if s else -1) for a, s in c] for c in extra]
        self.clauses = clauses + extra
        (d / "clauses.cnf").write_text(f"p cnf {len(num)} {len(self.clauses)}\n"
                                       + "".join(" ".join(map(str, [*c, 0])) + "\n" for c in self.clauses))
        (d / "clauses.cnf.map").write_text("".join(f"{i} {a}\n" for i, a in self.names.items()))
        numbered, _, table = exact.read_dimacs((d / "clauses.cnf").read_text(), (d / "clauses.cnf.map").read_text())
        need(numbered == self.clauses and table == self.names, "written clauses")

    def solve(self, a):
        d, out = self.dir, {}
        for f in d.glob("cadical.*"):
            f.unlink()
        _, text, _, _ = run([a.cadical, "-q", "--lrat", "--no-binary", str(d / "clauses.cnf"), str(d / "cadical.lrat")], a.seconds)
        (d / "cadical.txt").write_text(text)
        out["cadical"] = self.cadical()
        (d / "clingo.lp").write_text(clingo_text(self.clauses, self.names))
        _, text, _, _ = run([a.clingo, "1", "--outf=2", "clingo.lp"], a.seconds, d)
        (d / "clingo.txt").write_text(text)
        out["clingo"] = self.clingo()
        for s, make, check in (("cetta-sat", sat_text, self.cetta_sat), ("cetta-asp", asp_text, self.cetta_asp)):
            (d / f"{s}.metta").write_text(make(self.clauses, self.names))
            _, text, _, _ = run([a.cetta, f"{s}.metta"], a.seconds, d)
            (d / f"{s}.txt").write_text(text)
            out[s] = check()
        return out


def expect(name, answers, want, record):
    """Every service gives a checked answer of the wanted kind; clingo gives no proof of an exclusion."""
    for s, r in answers.items():
        need(r == want or (s, r, want) == ("clingo", "no proof", "excluded"), f"{name}: {s} says {r}, expected {want}")
    record.append({"control": name, "answers": answers})
    print(f"  {name}: {want}", flush=True)


def brute(problem, n):
    """Number of total tables over n elements that satisfy the problem."""
    fns, rels = exact.signature(problem)
    cells = [("fns", s, a) for s in fns.items() for a in itertools.product(range(n), repeat=s[1])]
    cells += [("rels", s, a) for s in rels.items() for a in itertools.product(range(n), repeat=s[1])]
    count = 0
    for vs in itertools.product(*[range(n) if k == "fns" else (False, True) for k, _, _ in cells]):
        t = {"fns": {s: {} for s in fns.items()}, "rels": {s: {} for s in rels.items()}}
        for (k, s, a), v in zip(cells, vs):
            t[k][s][a] = v
        count += not exact.failures(problem, n, t)[1]
    return count


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("out", type=Path)
    for s in ("cetta", "cadical", "clingo"):
        ap.add_argument("--" + s, required=True)
    ap.add_argument("--seconds", type=float, default=120)
    a = ap.parse_args()
    P, record = HERE / "problems", []

    print("tables")
    _, problem, (n, tables) = exact.read_case((P / "squares.json").read_text())
    count, bad = exact.failures(problem, n, tables)
    need((count, len(bad)) == (65, 0), "the table should satisfy all 64 instances of the law and the query")
    changed = json.loads((P / "squares.json").read_text())
    need(changed["model"]["table"][0][0] == 0, "entry (0,0) of the table")
    changed["model"]["table"][0][0] = 1
    wrong = exact.read_case(json.dumps(changed))[2][1]
    _, bad = exact.failures(problem, n, wrong)
    need(len(bad) == 6 and all(name == "law" for name, _ in bad), "the change should break six instances of the law")
    print("  64 of 64 instances hold; six fail after the change:",
          " ".join("".join(str(e[x]) for x in sorted(e)) for _, e in bad))
    t = Extended(a.out / "table", P / "squares.json", n, exact.pin(tables))
    expect("table", t.solve(a), "model", record)
    need(t.tables == tables, "the answer is not the pinned table")
    expect("table, one entry changed", Extended(a.out / "table-changed", P / "squares.json", n, exact.pin(wrong)).solve(a),
           "excluded", record)

    print("labels")
    for name, sizes in (("squares", (2, 3, 4)), ("squares-mirror", (2, 3, 4)), ("nonsquare", (2, 3, 4)), ("nonsquare-mirror", (2, 3, 4))):
        for n in sizes:
            want = "model" if name.startswith("squares") and n == 4 else "excluded"
            for label, extra, w in (("plain", [], want), ("guarded", guarded(n), want), ("unguarded", unguarded(n), "excluded")):
                t = Extended(a.out / f"{name}-{n}-{label}", P / f"{name}.json", n, extra)
                expect(f"{name}, {n} elements, {label}", t.solve(a), w, record)
                if w == "model":
                    sq = {v for (x, y), v in t.tables["fns"][M, 2].items() if x == y}
                    need(sq == set(range(n)), "all elements should be squares")

    print("clock")
    problem, D = exact.read_problem(P / "clock-two-points.p"), (0, 1)
    t = {"fns": {("z", 0): {(): 0}, ("h0", 0): {(): 0}, ("h1", 0): {(): 0}, ("l", 0): {(): 1},
                 ("s", 1): {(x,): 1 for x in D}, ("step", 1): {(x,): 0 for x in D},
                 ("p", 2): {(x, y): 0 for x in D for y in D}, ("run", 2): {(x, y): 0 if x else y for x in D for y in D}},
         "rels": {("sep", 1): {(x,): True for x in D}}}
    count, bad = exact.failures(problem, 2, t)
    need(not bad, "the two-element clock model")
    print(f"  {count} instances of {len(problem)} clauses hold in the two-element model")
    for f, at, v, clause in ((("h1", 0), (), 1, "halt1"), (("z", 0), (), 1, "run0"), (("l", 0), (), 0, "two"), (("p", 2), (0, 0), 1, "m0")):
        old, t["fns"][f][at] = t["fns"][f][at], v
        names = {n for n, _ in exact.failures(problem, 2, t)[1]}
        need(clause in names, f"clock: changing {f[0]} should break {clause}")
        print(f"  with {f[0]}{at or ''} = {v}: {', '.join(sorted(names))} fail")
        t["fns"][f][at] = old
    record.append({"control": "clock", "instances": count})

    print("counts")
    for name, n in (("squares.json", 2), ("nonsquare.json", 2), ("exchange-bc.p", 2), ("exchange-bac.p", 2), ("exchange-bac.p", 3),
                    ("exchange-bac-without-gf.p", 2), ("aliases.p", 2), ("both-signs.p", 2), ("both-signs.p", 3), ("both-signs.p", 4)):
        t = Extended(a.out / f"count-{name}-{n}", P / name, n, [])
        (t.dir / "clingo.lp").write_text(clingo_text(t.clauses, t.names))
        _, text, _, _ = run([a.clingo, "0", "-q", "--outf=2", "clingo.lp"], a.seconds, t.dir)
        j = json.loads(text)
        got, want = j["Models"]["Number"], brute(t.problem, n)
        need(j["Models"]["More"] == "no" and got == want, f"{name}, {n}: {got} answers, {want} models")
        record.append({"control": f"count {name} {n}", "models": want})
        print(f"  {name}, {n} elements: {want} models, {got} answers", flush=True)

    print("cycle")
    d = a.out / "cycle"
    d.mkdir(exist_ok=True)

    def ask(name, statements):
        """The answer to a ground program, its rules, and the kinds of the steps of a checked refutation."""
        side = lambda xs: "(" + " ".join(xs) + ")"
        text = " ".join(f"({' '.join([s[0], *(x if type(x) is str else side(x) for x in s[1:])])})" for s in statements)
        (d / f"{name}.metta").write_text(f"!(import! &self asp)\n!(asp:solve ({text}))\n")
        _, out, _, _ = run([a.cetta, f"{name}.metta"], a.seconds, d)
        (d / f"{name}.txt").write_text(out)
        e, rules = exact.read_expr(out.strip().splitlines()[-1]), exact.normal_rules(statements)
        if e[0] == "model":
            need(exact.stable_answer(statements, set(map(str, e[1]))), f"{name}: not a stable model")
            return e, rules, []
        exact.Completion(rules).check(exact.metta_steps(e[1]))
        return e, rules, [s[0] for s in exact.metta_steps(e[1])]

    both = ("constraint", (), ("a", "b"))
    e, rules, kinds = ask("rules", [("rule", "a", ("b",), ()), ("rule", "b", ("a",), ()), both])
    c = exact.Completion(rules)
    true = {c.number["a"], c.number["b"]}
    need(e[0] == "unsat" and "loop" in kinds, "rules: expected a refutation with a loop step")
    need(all(any((abs(l) in true) == (l > 0) for l in k) for k in c.inputs), "rules: {a,b} should satisfy the completion")
    e, _, _ = ask("choices", [("choice", "a", (), ()), ("choice", "b", (), ()), ("constraint", ("b",), ("a",)),
                              ("constraint", ("a",), ("b",)), both])
    need(e[0] == "model" and set(e[1]) == {"a", "b"}, "choices: expected the model {a,b}")
    print("  the same three clauses: no answer as rules (loop step checked), the model {a,b} with choices")
    inside = lambda p, h: f"in{p}{h}"
    e, _, kinds = ask("pigeons", [("choice", inside(p, h), (), ()) for p in range(4) for h in range(3)]
                      + [("constraint", (), tuple(inside(p, h) for h in range(3))) for p in range(4)]
                      + [("constraint", (inside(p, h), inside(q, h)), ()) for h in range(3) for q in range(4) for p in range(q)])
    need(e[0] == "unsat" and "hall" in kinds, f"pigeons: expected a refutation with a Hall step, got {kinds}")
    print("  four pigeons in three holes: refuted, Hall step checked")
    record += [{"control": n} for n in ("cycle as rules", "cycle with choices", "pigeons")]
    (a.out / "controls.json").write_text(json.dumps(record, indent=1) + "\n")
    print(len(record), "controls as expected")


if __name__ == "__main__":
    try:
        main()
    except exact.Refused as e:
        print("FAILED:", e)
        sys.exit(1)
